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

With multiple files, --by-operator and --cost aggregate across the whole set
(corpus-wide E3/E4 tables).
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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("files", nargs="*")
    ap.add_argument("--diff", nargs=2, metavar=("BASE", "STRONGER"))
    ap.add_argument("--by-operator", nargs="+", metavar="FILE")
    ap.add_argument("--cost", nargs="+", metavar="FILE")
    args = ap.parse_args()

    if args.diff:
        diff(*args.diff)
    elif args.by_operator:
        by_operator(args.by_operator)
    elif args.cost:
        cost(args.cost)
    elif args.files:
        for f in args.files:
            summarize(f)
    else:
        ap.print_help()
        sys.exit(1)


if __name__ == "__main__":
    main()
