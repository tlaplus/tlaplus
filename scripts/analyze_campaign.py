#!/usr/bin/env python3
"""Analyze mutation-campaign CSVs produced by TransformingTLC --csv-out.

Reads one or more campaign CSVs (columns: spec,operator,line,index,outcome,
details,time_ms) and reports per-file and per-operator kill statistics, plus an
optional diff between two levels (which mutants changed outcome).

Usage:
  scripts/analyze_campaign.py FILE.csv [FILE2.csv ...]
  scripts/analyze_campaign.py --diff BASE.csv STRONGER.csv
  scripts/analyze_campaign.py --by-operator FILE.csv [FILE2.csv ...]
  scripts/analyze_campaign.py --cost FILE.csv [FILE2.csv ...]
  scripts/analyze_campaign.py --oracle FILE.csv [FILE2.csv ...]
  scripts/analyze_campaign.py --subsume CFG1.csv CFG2.csv [CFG3.csv ...]

With multiple files, --by-operator and --cost aggregate across the whole set
(corpus-wide E3/E4 tables).

--oracle reinterprets an oracle-scoped strengthening campaign (run with
--target-oracle --strengthen): there a SURVIVED mutant means the strengthened
invariant still holds on the unmodified spec, i.e. the stated invariant is
weaker than necessary (a strengthening candidate), while a KILLED mutant means
the invariant is already tight at that site.
"""
import argparse
import csv
import statistics
import sys
from collections import defaultdict


def load(path):
    with open(path, newline="") as f:
        return list(csv.DictReader(f))


def score(rows):
    killed = sum(1 for r in rows if r["outcome"] == "KILLED")
    survived = sum(1 for r in rows if r["outcome"] == "SURVIVED")
    error = sum(1 for r in rows if r["outcome"] == "ERROR")
    scored = killed + survived
    pct = (100.0 * killed / scored) if scored else float("nan")
    return killed, survived, error, pct


def summarize(path):
    rows = load(path)
    killed, survived, error, pct = score(rows)
    print(f"{path}")
    print(f"  sites={len(rows)} killed={killed} survived={survived} "
          f"error={error} score={pct:.1f}%")
    return rows


def by_operator(paths):
    rows = [r for p in paths for r in load(p)]
    agg = defaultdict(lambda: [0, 0, 0])  # killed, survived, error
    for r in rows:
        op = r["operator"]
        if r["outcome"] == "KILLED":
            agg[op][0] += 1
        elif r["outcome"] == "SURVIVED":
            agg[op][1] += 1
        else:
            agg[op][2] += 1
    label = paths[0] if len(paths) == 1 else f"{len(paths)} files (aggregated)"
    print(f"# per-operator kill rates for {label}")
    print(f"{'operator':<28} {'killed':>6} {'surv':>5} {'err':>4} {'kill%':>7}")
    for op in sorted(agg):
        k, s, e = agg[op]
        denom = k + s
        pct = (100.0 * k / denom) if denom else float("nan")
        print(f"{op:<28} {k:>6} {s:>5} {e:>4} {pct:>6.1f}%")


def cost(paths):
    rows = [r for p in paths for r in load(p)]
    times = [int(r["time_ms"]) for r in rows if r.get("time_ms", "").isdigit()]
    if not times:
        print("no timing data")
        return
    times.sort()
    label = paths[0] if len(paths) == 1 else f"{len(paths)} files (aggregated)"
    print(f"# per-mutant TLC time (ms) for {label}")
    print(f"  n={len(times)} total={sum(times)}ms "
          f"mean={statistics.mean(times):.0f} median={statistics.median(times):.0f}")
    p = lambda q: times[min(len(times) - 1, int(q * len(times)))]
    print(f"  min={times[0]} p25={p(.25)} p50={p(.5)} p75={p(.75)} "
          f"p95={p(.95)} max={times[-1]}")


def key(r):
    return (r["operator"], r["line"], r["index"])


def diff(base_path, strong_path):
    base = {key(r): r["outcome"] for r in load(base_path)}
    strong = {key(r): r["outcome"] for r in load(strong_path)}
    kb, sb, eb, pb = score(load(base_path))
    ks, ss, es, ps = score(load(strong_path))
    print(f"BASE     {base_path}: score={pb:.1f}% (killed={kb} survived={sb})")
    print(f"STRONGER {strong_path}: score={ps:.1f}% (killed={ks} survived={ss})")
    print(f"delta score: {ps - pb:+.1f} pp")
    newly_killed = [k for k in base
                    if base[k] == "SURVIVED" and strong.get(k) == "KILLED"]
    regressed = [k for k in base
                 if base[k] == "KILLED" and strong.get(k) == "SURVIVED"]
    print(f"\nnewly killed by stronger config: {len(newly_killed)}")
    for op, line, idx in sorted(newly_killed):
        print(f"  + {op} at line {line} [index {idx}]")
    if regressed:
        print(f"\nWARNING regressed (killed->survived): {len(regressed)} "
              f"(violates monotonicity!)")
        for op, line, idx in sorted(regressed):
            print(f"  - {op} at line {line} [index {idx}]")
    else:
        print("\nmonotone: no killed->survived regressions.")


def oracle(paths):
    """Report the strengthenable rate of an oracle-scoped strengthening campaign.

    In such a campaign KILLED/SURVIVED carry the *inverse* of the usual meaning:
      SURVIVED -> the strengthened invariant still holds => strengthenable
                  (the stated invariant is weaker than necessary at this site)
      KILLED   -> the strengthened invariant is violated => already tight here
    """
    rows = [r for p in paths for r in load(p)]
    tight = sum(1 for r in rows if r["outcome"] == "KILLED")
    strengthenable = sum(1 for r in rows if r["outcome"] == "SURVIVED")
    error = sum(1 for r in rows if r["outcome"] == "ERROR")
    scored = tight + strengthenable
    rate = (100.0 * strengthenable / scored) if scored else float("nan")
    label = paths[0] if len(paths) == 1 else f"{len(paths)} files (aggregated)"
    print(f"# invariant-strengthening (oracle-mutation) analysis for {label}")
    print(f"  oracle sites={len(rows)} tight(KILLED)={tight} "
          f"strengthenable(SURVIVED)={strengthenable} error={error}")
    print(f"  strengthenable rate={rate:.1f}%  "
          f"(SURVIVED / (SURVIVED + KILLED))")
    cand = [r for r in rows if r["outcome"] == "SURVIVED"]
    if cand:
        print("\ncandidate strengthenings (stated invariant is weaker than necessary):")
        for r in sorted(cand, key=lambda r: (r["spec"], int(r["line"]), r["operator"])):
            print(f"  ~ {r['spec']}: {r['operator']} at line {r['line']} "
                  f"[index {r['index']}]")
    else:
        print("\nno strengthenable sites: the checked invariant is tight "
              "under this operator set.")


def _config_label(path):
    base = path.rsplit("/", 1)[-1]
    return base[:-4] if base.endswith(".csv") else base


def subsume(paths):
    """Dynamic subsumption / redundancy analysis over a multi-config kill matrix.

    Each input CSV is treated as one "test" (a distinct config/oracle applied to
    the *same* spec, so mutants align by (operator,line,index)). For every mutant
    m we form its kill-vector killvec(m) = { configs that report KILLED }.

    Following dynamic subsumption (Ammann et al. 2014; Papadakis et al. 2016):
      * m is *killable* iff killvec(m) is non-empty.
      * m1 subsumes m2 iff killvec(m1) is a subset of killvec(m2) (detecting the
        harder mutant m1 guarantees detecting m2).
      * mutants with identical kill-vectors are mutually subsuming => *redundant*
        (only one representative is worth keeping).
      * the *subsuming (minimal) mutant set* keeps one representative per distinct
        kill-vector that is minimal under set-inclusion (no other distinct vector
        is a proper subset of it). A suite that kills all subsuming mutants kills
        every killable mutant, so the raw mutation score over-counts redundant
        mutants; the subsuming score does not.

    Reports the redundancy reduction (killable -> subsuming) and which operators
    retain non-redundant killing power.
    """
    if len(paths) < 2:
        print("--subsume needs >=2 config CSVs over the same spec "
              "(one 'test' each)", file=sys.stderr)
        sys.exit(1)
    labels = [_config_label(p) for p in paths]
    # kill matrix: mutant key -> {label: outcome}
    matrix = defaultdict(dict)
    specs = set()
    for path, lab in zip(paths, labels):
        for r in load(path):
            matrix[key(r)][lab] = r["outcome"]
            specs.add(r["spec"])

    total = len(matrix)
    killvec = {}      # mutant -> frozenset(labels that KILLED it)
    always_error = 0
    for k, row in matrix.items():
        killed_in = frozenset(lab for lab, out in row.items() if out == "KILLED")
        if killed_in:
            killvec[k] = killed_in
        elif all(row.get(lab) == "ERROR" for lab in labels):
            always_error += 1
    killable = len(killvec)
    surviving = total - killable - always_error

    # group killable mutants by identical kill-vector (redundancy classes)
    by_vec = defaultdict(list)
    for k, v in killvec.items():
        by_vec[v].append(k)
    distinct = set(by_vec)
    # minimal (subsuming) kill-vectors: no other distinct vector is a proper subset
    subsuming_vecs = [v for v in distinct
                      if not any(w < v for w in distinct if w != v)]
    redundant = killable - len(distinct)

    label = f"{len(paths)} configs over " + \
            (next(iter(specs)) if len(specs) == 1 else f"{len(specs)} specs")
    print(f"# dynamic subsumption / redundancy analysis ({label})")
    print(f"  configs (tests): {', '.join(labels)}")
    print(f"  mutants={total} killable={killable} surviving={surviving} "
          f"always-error={always_error}")
    print(f"  distinct kill-vectors={len(distinct)} "
          f"redundant mutants={redundant} "
          f"subsuming set={len(subsuming_vecs)}")
    if killable:
        print(f"  redundancy reduction: {killable} killable -> "
              f"{len(subsuming_vecs)} subsuming "
              f"({100.0 * (killable - len(subsuming_vecs)) / killable:.1f}% pruned)")

    print("\nkill-vector classes (subset order; '*' = subsuming/minimal):")
    for v in sorted(distinct, key=lambda s: (len(s), sorted(s))):
        mark = "*" if v in subsuming_vecs else " "
        members = by_vec[v]
        cfgs = "{" + ",".join(sorted(v)) + "}"
        print(f"  {mark} {cfgs:<28} mutants={len(members)}")

    print("\nsubsuming mutants (minimal set — non-redundant killing power):")
    subsuming_ops = defaultdict(int)
    for v in sorted(subsuming_vecs, key=lambda s: (len(s), sorted(s))):
        for op, line, idx in sorted(by_vec[v]):
            subsuming_ops[op] += 1
            cfgs = "{" + ",".join(sorted(v)) + "}"
            print(f"  {op} at line {line} [index {idx}]  killed-by={cfgs}")
    if subsuming_ops:
        print("\noperators contributing subsuming mutants:")
        for op in sorted(subsuming_ops, key=lambda o: (-subsuming_ops[o], o)):
            print(f"  {op:<28} {subsuming_ops[op]}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("files", nargs="*")
    ap.add_argument("--diff", nargs=2, metavar=("BASE", "STRONGER"))
    ap.add_argument("--by-operator", nargs="+", metavar="FILE")
    ap.add_argument("--cost", nargs="+", metavar="FILE")
    ap.add_argument("--oracle", nargs="+", metavar="FILE")
    ap.add_argument("--subsume", nargs="+", metavar="FILE",
                    help="multi-config kill matrix over the same spec; reports "
                         "subsuming/redundant mutants")
    args = ap.parse_args()

    if args.diff:
        diff(*args.diff)
    elif args.by_operator:
        by_operator(args.by_operator)
    elif args.cost:
        cost(args.cost)
    elif args.oracle:
        oracle(args.oracle)
    elif args.subsume:
        subsume(args.subsume)
    elif args.files:
        for f in args.files:
            summarize(f)
    else:
        ap.print_help()
        sys.exit(1)


if __name__ == "__main__":
    main()
