#!/usr/bin/env python3
"""Evaluation pipeline for TLA+ specification mutation testing.

Implements the evaluation methodology in EVALUATION.md on top of the per-mutant
CSVs written by ``TransformingTLC --run-campaign`` (via
``scripts/run_campaign_corpus.sh``). All follow-up passes re-run only selected
sites (``--select-sites``) so their results align with the campaign by the site
key ``operator|line|index``.

Subcommands
-----------
  survivors RUN_DIR    Re-run every SURVIVED mutant with reachable-state
                       fingerprint diffing (states_new / states_missing), under
                       the corpus "witnesses" (progress / reachability checks),
                       and under the corpus "cfg_large" (larger bound), if set.
  timeouts RUN_DIR     Re-run TIMEOUT mutants with a larger budget; resolved
                       verdicts replace the timeouts in all later analysis.
  killvec RUN_DIR      Re-run every KILLED mutant with TLC -continue to obtain
                       its kill vector (all violated invariants) for
                       deduplication and subsumption analysis.
  report RUN_DIR       Score ladder, outcome breakdown, survivor taxonomy,
                       per-operator table, subsumption; writes report.md + .json.
  sample RUN_DIR       Stratified random sample of unresolved survivors for
                       manual equivalent-mutant classification by two raters.
  agreement FILE       Cohen's kappa + Wilson CI for a labelled sample; with
                       --run, the equivalent-adjusted score.
  determinism RUN_DIR  Re-run a random sample of mutants and compare verdicts.
  faults               Real-fault (seeded) evaluation from configs/seeded_faults.json:
                       verdicts, detection vectors, mutant coupling.
  stats CSV            Paired / unpaired / correlation tests over a score table.

Run ``scripts/evaluate.py <subcommand> -h`` for options.
"""
import argparse
import csv
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mstats  # noqa: E402

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ENGINE_JAR = os.path.join(REPO, "tlatools/org.lamport.tlatools/dist/mutation-tools.jar")
JAR = os.path.join(REPO, "tlatools/org.lamport.tlatools/dist/tla2tools.jar")
# The engine snapshot (scripts/build_engine.sh) comes first: it is immune to IDE
# rebuilds of class/ and shadows any older engine classes inside tla2tools.jar.
CLASSPATH = ENGINE_JAR + os.pathsep + JAR

JAVA_OPTS = os.environ.get("MT_JAVA_OPTS", "-Xmx2500m").split()
KILL_KINDS = {"safety", "liveness", "deadlock", "assert"}
STARTUP_KINDS = {"assumption", "config"}
CFG_KEYWORDS = {
    "CONSTANT", "CONSTANTS", "INIT", "NEXT", "SPECIFICATION", "INVARIANT", "INVARIANTS",
    "PROPERTY", "PROPERTIES", "CONSTRAINT", "CONSTRAINTS", "ACTION_CONSTRAINT",
    "ACTION_CONSTRAINTS", "SYMMETRY", "VIEW", "CHECK_DEADLOCK", "POSTCONDITION",
    "POSTCONDITIONS", "ALIAS",
}


# ---------------------------------------------------------------------------
# Common helpers
# ---------------------------------------------------------------------------

def java():
    if os.environ.get("JAVA_HOME"):
        return os.path.join(os.environ["JAVA_HOME"], "bin", "java")
    try:
        home = subprocess.check_output(["/usr/libexec/java_home", "-v", "11"], text=True).strip()
        return os.path.join(home, "bin", "java")
    except (OSError, subprocess.CalledProcessError):
        return "java"


def load_corpus(path=None):
    path = path or os.path.join(REPO, "configs/corpus.json")
    with open(path) as f:
        return {s["name"]: s for s in json.load(f)["specs"]}


def read_csv(path):
    with open(path, newline="") as f:
        return list(csv.DictReader(f))


def write_csv(path, rows, fields=None):
    fields = fields or (list(rows[0].keys()) if rows else ["operator", "line", "index"])
    with open(path, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fields, extrasaction="ignore")
        w.writeheader()
        w.writerows(rows)


def key(r):
    return f"{r['operator']}|{r['line']}|{r['index']}"


def spec_dirs(run_dir, only=None):
    out = []
    for name in sorted(os.listdir(run_dir)):
        d = os.path.join(run_dir, name)
        if os.path.isfile(os.path.join(d, "campaign.csv")) and (not only or name in only):
            out.append((name, d))
    return out


def kind_of(r):
    """Outcome kind; derives it for legacy CSVs that predate the 'kind' column."""
    k = r.get("kind")
    if k:
        return k
    o = r["outcome"]
    if o == "SURVIVED":
        return "survived"
    if o == "TIMEOUT":
        return "timeout"
    if o == "KILLED":
        return "safety"
    return "runtime"


def int_or(v, default=-1):
    try:
        return int(v)
    except (TypeError, ValueError):
        return default


def _check_engine():
    if not os.path.exists(ENGINE_JAR):
        sys.exit(f"engine jar not found: {ENGINE_JAR}\nbuild it with scripts/build_engine.sh")


def cfg_has_properties(cfg):
    path = cfg if os.path.isabs(cfg) else os.path.join(REPO, cfg)
    return any(kw in ("PROPERTY", "PROPERTIES") and body.split()
               for kw, body in cfg_sections(open(path).read()))


def run_engine(spec, cfg, out_csv, select=None, extra=(), timeout=60, workdir=None, log=None,
               operators=("--all-operators",), java_props=()):
    """Run TransformingTLC on spec (path with or without .tla) and return the CSV rows.

    Configs with temporal PROPERTYs are run one mutant per JVM: TLC's liveness
    checker keeps static state across in-process runs, which produced spurious
    temporal-property "kills" (EVALUATION.md, section 7). Invariant-only configs
    run in one JVM (verified deterministic with `determinism`)."""
    _check_engine()
    if cfg_has_properties(cfg):
        return _run_engine_isolated(spec, cfg, out_csv, select, extra, timeout, workdir, log, operators)
    return _run_engine_once(spec, cfg, out_csv, select, extra, timeout, workdir, log, operators, java_props)


def _run_engine_once(spec, cfg, out_csv, select, extra, timeout, workdir, log, operators, java_props=()):
    spec_arg = spec[:-4] if spec.endswith(".tla") else spec
    md = tempfile.mkdtemp(prefix="mt-meta-", dir=workdir)
    cmd = [java(), *JAVA_OPTS, *java_props, "-cp", CLASSPATH, "tlc2.tool.TransformingTLC", *operators, "--run-campaign",
           "--timeout", str(timeout), "--csv-out", out_csv, *extra]
    if select:
        cmd += ["--select-sites", select]
    cmd += ["-workers", "1", "-noTE", "-metadir", md, "-config", cfg, spec_arg]
    try:
        with open(log or os.devnull, "a") as lf:
            subprocess.run(cmd, cwd=REPO, stdout=lf, stderr=subprocess.STDOUT, check=False)
    finally:
        shutil.rmtree(md, ignore_errors=True)
    return read_csv(out_csv) if os.path.exists(out_csv) else []


def _run_engine_isolated(spec, cfg, out_csv, select, extra, timeout, workdir, log, operators):
    tmp = tempfile.mkdtemp(prefix="mt-iso-", dir=workdir)
    try:
        if not select:
            sys.exit("configs with PROPERTYs run one mutant per JVM and need a site selection; "
                     "run the full campaign with an invariant-only config first")
        keys = ([key(r) for r in read_csv(select)] if select.endswith(".csv")
                else [l.strip() for l in open(select) if l.strip()])
        rows, meta = [], None
        for i, k in enumerate(keys):
            one = os.path.join(tmp, "one.txt")
            with open(one, "w") as fh:
                fh.write(k + "\n")
            part = os.path.join(tmp, f"part{i}.csv")
            ex = list(extra) if i == 0 or "--state-diff" in extra else list(extra) + ["--no-baseline"]
            got = _run_engine_once(spec, cfg, part, one, ex, timeout, tmp, log, operators)
            rows += got
            if meta is None and os.path.exists(part + ".meta.json"):
                meta = json.load(open(part + ".meta.json"))
        if rows:
            write_csv(out_csv, rows)
        if meta is not None:
            meta["isolated_per_mutant_jvm"] = True
            meta["mutants_run"] = len(rows)
            with open(out_csv + ".meta.json", "w") as fh:
                json.dump(meta, fh, indent=1)
        return rows
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def run_engine_budgeted(spec, cfg, out_csv, rows, budget_s, batch=4, seed=20261102, **kw):
    """Run the engine on `rows` (site rows) in seeded random order, in small batches,
    until `budget_s` seconds are spent; returns the rows obtained. Sites not reached
    within the budget are simply absent (callers keep their previous verdict)."""
    import time
    order = list(rows)
    random.Random(seed).shuffle(order)
    t0, got = time.time(), []
    workdir = kw.get("workdir")
    for i in range(0, len(order), batch):
        if budget_s and time.time() - t0 > budget_s:
            print(f"  budget of {budget_s // 60} min reached after {len(got)} of {len(order)} site(s)")
            break
        sel = out_csv + f".batch{i}.select.csv"
        part = out_csv + f".batch{i}.csv"
        write_csv(sel, order[i:i + batch])
        got += run_engine(spec, cfg, part, select=sel, **kw)
        for f in (sel, part, part + ".meta.json"):
            if os.path.exists(f):
                os.remove(f)
        if got:
            write_csv(out_csv, got)
    meta = {"requested": len(order), "completed": len(got), "budget_seconds": budget_s,
            "elapsed_seconds": round(time.time() - t0), "batch": batch, "seed": seed}
    with open(out_csv + ".budget.json", "w") as f:
        json.dump(meta, f, indent=1)
    return got


def run_tlc(spec, cfg, timeout=600, workdir=None, extra=()):
    """Plain TLC run; returns a verdict dict parsed from TLC's output."""
    spec_arg = spec[:-4] if spec.endswith(".tla") else spec
    md = tempfile.mkdtemp(prefix="mt-meta-", dir=workdir)
    cmd = [java(), *JAVA_OPTS, "-cp", CLASSPATH, "tlc2.TLC", "-workers", "1", "-noTE", "-metadir", md,
           *extra, "-config", cfg, spec_arg]
    try:
        p = subprocess.run(cmd, cwd=REPO, capture_output=True, text=True, timeout=timeout)
        out = p.stdout + p.stderr
        timed_out = False
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
        timed_out = True
    finally:
        shutil.rmtree(md, ignore_errors=True)
    return parse_tlc_output(out, timed_out)


def parse_tlc_output(out, timed_out=False):
    v = {"verdict": "error", "violated": "", "distinct_states": None, "trace_length": None,
         "violated_all": sorted(set(x.rstrip(".:") for x in re.findall(r"Error: Invariant (\S+) is violated", out)))}
    m = re.findall(r"([\d,.]+) distinct states? found", out)
    if m:
        v["distinct_states"] = int(re.sub(r"[,.]", "", m[-1]))
    steps = [int(x) for x in re.findall(r"(?m)^(?:State )?(\d+): ?<", out)]
    if steps:
        v["trace_length"] = max(steps)
    if timed_out:
        v["verdict"] = "timeout"
    elif "No error has been found" in out:
        v["verdict"] = "pass"
    elif (m := re.search(r"Error: Invariant (\S+) is violated", out)):
        v["verdict"], v["violated"] = "invariant", m.group(1).rstrip(".:")
    elif "Error: Deadlock reached" in out:
        v["verdict"] = "deadlock"
    elif (m := re.search(r"Error: Temporal propert(?:y|ies) (.*?) (?:were|was|is) violated", out)):
        v["verdict"], v["violated"] = "property", m.group(1)
    elif re.search(r"Error: Temporal properties were violated|Error: .*[Pp]roperty .* is violated", out):
        v["verdict"] = "property"
    elif re.search(r"Error: The first argument of Assert|Error: Assertion|Failure of assertion", out):
        v["verdict"] = "assert"
    elif "is false" in out and "Assumption" in out:
        v["verdict"] = "assumption"
    return v


# --- .cfg manipulation -------------------------------------------------------

def _strip_cfg_comments(text):
    text = re.sub(r"\(\*.*?\*\)", " ", text, flags=re.S)
    return re.sub(r"\\\*[^\n]*", "", text)


def cfg_sections(text):
    """Split a TLC config into [(KEYWORD, body_text)] in order."""
    t = _strip_cfg_comments(text)
    pat = re.compile(r"(?<![A-Za-z0-9_])(" + "|".join(sorted(CFG_KEYWORDS, key=len, reverse=True))
                     + r")(?![A-Za-z0-9_])")
    out, last_kw, last_end = [], None, 0
    for m in pat.finditer(t):
        if last_kw is not None:
            out.append((last_kw, t[last_end:m.start()]))
        last_kw, last_end = m.group(1), m.end()
    if last_kw is not None:
        out.append((last_kw, t[last_end:]))
    return out


def cfg_invariants(path):
    names = []
    for kw, body in cfg_sections(open(path).read()):
        if kw in ("INVARIANT", "INVARIANTS"):
            names += body.split()
    return names


def cfg_with_invariants(path, invariants, keep_properties=False, check_deadlock=None):
    """Config text identical to ``path`` but checking exactly ``invariants``."""
    parts = []
    for kw, body in cfg_sections(open(path).read()):
        if kw in ("INVARIANT", "INVARIANTS"):
            continue
        if kw in ("PROPERTY", "PROPERTIES") and not keep_properties:
            continue
        if kw == "CHECK_DEADLOCK" and check_deadlock is not None:
            continue
        parts.append(kw + " " + body.strip())
    for inv in invariants:
        parts.append("INVARIANT " + inv)
    if check_deadlock is not None:
        parts.append("CHECK_DEADLOCK " + ("TRUE" if check_deadlock else "FALSE"))
    return "\n".join(parts) + "\n"


def spec_copy_with_defs(tla_path, defs, dest_dir):
    """Copy the spec's directory and append definitions before the root module's
    final ``====`` line. Appending at the end keeps every existing line number,
    so site keys stay aligned with the original campaign."""
    src_dir = os.path.dirname(os.path.join(REPO, tla_path))
    shutil.copytree(src_dir, dest_dir, dirs_exist_ok=True,
                    ignore=shutil.ignore_patterns("states", "*_TTrace_*"))
    dst = os.path.join(dest_dir, os.path.basename(tla_path))
    lines = open(dst).read().split("\n")
    end = max(i for i, l in enumerate(lines) if re.match(r"^={4,}", l))
    lines[end:end] = [f"{n} == {e}" for n, e in defs.items()] + [""]
    with open(dst, "w") as f:
        f.write("\n".join(lines))
    return dst


def effective_rows(d):
    """Campaign rows with TIMEOUTs replaced by their re-run verdict (timeouts.csv),
    when the larger budget produced one. Unresolved timeouts stay TIMEOUT."""
    rows = read_csv(os.path.join(d, "campaign.csv"))
    p = os.path.join(d, "timeouts.csv")
    if not os.path.exists(p):
        return rows
    redo = {key(r): r for r in read_csv(p) if r["outcome"] != "TIMEOUT"}
    out = []
    for r in rows:
        if r["outcome"] == "TIMEOUT" and key(r) in redo:
            n = dict(redo[key(r)])
            n["resolved_timeout"] = "1"
            out.append(n)
        else:
            out.append(r)
    return out


def cmd_timeouts(a):
    """Re-run TIMEOUT mutants with a larger budget (EVALUATION.md section 7)."""
    corpus = load_corpus(a.corpus)
    for name, d in spec_dirs(a.run_dir, a.only):
        spec = corpus.get(name)
        rows = read_csv(os.path.join(d, "campaign.csv"))
        to = [r for r in rows if r["outcome"] == "TIMEOUT"]
        if not spec or not to:
            continue
        out = os.path.join(d, "timeouts.csv")
        if os.path.exists(out) and not a.force:
            continue
        print(f"[{name}] re-running {len(to)} timeout(s) with {a.timeout}s (budget {a.budget_minutes} min)")
        run_engine_budgeted(spec["tla"], spec["cfg"], out, to, a.budget_minutes * 60,
                            extra=["--no-baseline"], timeout=a.timeout, workdir=d,
                            log=os.path.join(d, "timeouts.log"))


# ---------------------------------------------------------------------------
# survivors: state diff, witnesses, larger bound
# ---------------------------------------------------------------------------

def cmd_survivors(a):
    corpus = load_corpus(a.corpus)
    for name, d in spec_dirs(a.run_dir, a.only):
        spec = corpus.get(name)
        if not spec:
            print(f"[{name}] not in corpus manifest; skipped")
            continue
        rows = effective_rows(d)
        surv = [r for r in rows if r["outcome"] == "SURVIVED"]
        if not surv:
            print(f"[{name}] no survivors")
            continue
        sel = os.path.join(d, "survivors.select.csv")
        write_csv(sel, surv)
        timeout = a.timeout or spec.get("timeout_seconds", 60)

        out = os.path.join(d, "survivors.csv")
        if a.force or not os.path.exists(out):
            print(f"[{name}] state diff on {len(surv)} survivor(s)")
            extra = ["--state-diff"]
            if spec.get("observables"):
                extra += ["--observables", ";".join(spec["observables"])]
            run_engine(spec["tla"], spec["cfg"], out, select=sel, extra=extra,
                       timeout=timeout, workdir=d, log=os.path.join(d, "survivors.log"))

        if spec.get("witnesses"):
            out = os.path.join(d, "witness.csv")
            if a.force or not os.path.exists(out):
                print(f"[{name}] progress witnesses {list(spec['witnesses'])}")
                tmp = tempfile.mkdtemp(prefix="mt-wit-", dir=d)
                try:
                    defs = {f"MTWitness_{w}": f"~({e})" for w, e in spec["witnesses"].items()}
                    tla = spec_copy_with_defs(spec["tla"], defs, tmp)
                    # One run per goal: TLC stops at the first violation, so a combined
                    # run would let an easy goal mask a harder one. A goal is reached
                    # iff its witness invariant ~goal is violated.
                    reach, merged = [], {}
                    for g, inv in zip(spec["witnesses"], defs):
                        cfg = os.path.join(tmp, f"witness_{g}.cfg")
                        with open(cfg, "w") as f:
                            f.write(cfg_with_invariants(os.path.join(REPO, spec["cfg"]), [inv]))
                        base = run_tlc(tla, cfg, max(timeout, 300), tmp)
                        if base["verdict"] == "invariant" and base["violated"] == inv:
                            reach.append(g)
                        else:
                            print(f"[{name}] WARNING: witness goal {g} not reachable in the unmutated spec "
                                  f"({base['verdict']}); skipped")
                            continue
                        part = os.path.join(d, f"witness_{g}.csv")
                        for r in run_engine(tla, cfg, part, select=sel, timeout=timeout, workdir=d,
                                            extra=["--no-baseline"], log=os.path.join(d, "witness.log")):
                            m = merged.setdefault(key(r), dict(r, violated_all="", outcome="SURVIVED", timeouts="0"))
                            if r["outcome"] == "KILLED" and r.get("violated") == inv:
                                m["violated_all"] = ";".join(x for x in (m["violated_all"], inv) if x)
                                m["outcome"] = "KILLED"
                            elif r["outcome"] == "TIMEOUT":
                                m["timeouts"] = str(int(m["timeouts"]) + 1)
                    with open(os.path.join(d, "witness.baseline.json"), "w") as f:
                        json.dump({"witnesses": spec["witnesses"], "reachable_in_baseline": reach}, f, indent=1)
                    rows_out = []
                    for m in merged.values():
                        if m["timeouts"] != "0" and m["outcome"] == "SURVIVED":
                            m["outcome"] = "TIMEOUT"  # an unreached goal may just be slow
                        rows_out.append(m)
                    if rows_out:
                        write_csv(out, rows_out)
                finally:
                    shutil.rmtree(tmp, ignore_errors=True)

        if spec.get("cfg_large"):
            out = os.path.join(d, "large.csv")
            if a.force or not os.path.exists(out):
                # Only survivors that could be hidden by the bound: restricting
                # survivors (subset of the original's states) are skipped.
                dp = os.path.join(d, "survivors.csv")
                diff = {key(r): r for r in read_csv(dp)} if os.path.exists(dp) else {}
                cand = [r for r in surv if (r.get("region") or "behaviour") == "behaviour"
                        and survivor_class(r, diff, None, None) in EXPANDING + ("state_equivalent", "unclassified")]
                lsel = os.path.join(d, "large.select.csv")
                write_csv(lsel, cand)
                print(f"[{name}] larger bound {spec['cfg_large']} for {len(cand)} survivor(s)")
                if not cand:
                    continue
                run_engine_budgeted(spec["tla"], spec["cfg_large"], out, cand, a.large_budget_minutes * 60,
                                    timeout=a.large_timeout or max(timeout, 300), workdir=d,
                                    log=os.path.join(d, "large.log"))


# ---------------------------------------------------------------------------
# killvec: per-invariant kill vectors
# ---------------------------------------------------------------------------

def cmd_killvec(a):
    """Kill vectors: re-run every killed mutant once with TLC -continue, which keeps
    exploring after a violation and reports every violated invariant; the engine
    records them in `violated_all`. (One run per mutant instead of one per
    mutant x invariant.)"""
    corpus = load_corpus(a.corpus)
    for name, d in spec_dirs(a.run_dir, a.only):
        spec = corpus.get(name)
        if not spec:
            continue
        rows = effective_rows(d)
        killed = [r for r in rows if r["outcome"] == "KILLED" and kind_of(r) in KILL_KINDS]
        if not killed:
            continue
        kd = os.path.join(d, "killvec")
        os.makedirs(kd, exist_ok=True)
        out = os.path.join(kd, "continue.csv")
        if os.path.exists(out) and not a.force:
            continue
        write_csv(os.path.join(kd, "killed.select.csv"), killed)
        print(f"[{name}] kill vectors (-continue) for {len(killed)} killed mutant(s), "
              f"budget {a.budget_minutes} min (seeded random order)")
        run_engine_budgeted(spec["tla"], spec["cfg"], out, killed, a.budget_minutes * 60, batch=8,
                            extra=["--no-baseline", "-continue"],
                            timeout=a.timeout or spec.get("timeout_seconds", 60), workdir=kd,
                            log=os.path.join(kd, "continue.log"),
                            java_props=["-Dtlc2.tool.Worker.continueWithoutTraces=true"])


def kill_matrix(spec_dir):
    """{site_key: frozenset(violated invariants / <assert> / <deadlock> ...)}."""
    kd = os.path.join(spec_dir, "killvec")
    p = os.path.join(kd, "continue.csv")
    if os.path.exists(p):
        out = {}
        for r in read_csv(p):
            names = [x for x in (r.get("violated_all") or r.get("violated") or "").split(";") if x]
            out[key(r)] = frozenset(n for n in names if n != "<assumption>")
        return out
    if not os.path.isdir(kd):
        return None
    # legacy layout: one CSV per single-invariant config
    vec = defaultdict(set)
    seen = set()
    for f in sorted(os.listdir(kd)):
        if not f.endswith(".csv") or f.endswith(".select.csv"):
            continue
        inv = f[:-4]
        for r in read_csv(os.path.join(kd, f)):
            seen.add(key(r))
            if r["outcome"] != "KILLED":
                continue
            k = kind_of(r)
            if k == "safety" and (r.get("violated") or inv) == inv:
                vec[key(r)].add(inv)
            elif k in ("assert", "deadlock", "liveness"):
                vec[key(r)].add(f"<{k}>")
    return {k: frozenset(vec.get(k, ())) for k in seen}


def subsumption(matrix):
    """Dynamic subsumption over kill vectors (Ammann et al. 2014; Kurtz et al. 2014)."""
    killable = {k: v for k, v in matrix.items() if v}
    distinct = set(killable.values())
    minimal = {v for v in distinct if not any(o < v for o in distinct)}
    reps = {}
    for k, v in sorted(killable.items()):
        if v in minimal and v not in reps:
            reps[v] = k
    return {"sampled": len(matrix), "killable": len(killable), "distinct_vectors": len(distinct),
            "subsuming": len(minimal), "subsuming_sites": sorted(reps.values()),
            "per_invariant_subsuming_score": {
                inv: sum(1 for v in minimal if inv in v) / len(minimal) if minimal else float("nan")
                for inv in sorted({i for v in distinct for i in v})}}


# ---------------------------------------------------------------------------
# report
# ---------------------------------------------------------------------------

def survivor_class(r, diff, witness, large):
    """Survivor taxonomy (EVALUATION.md, section 4)."""
    region = r.get("region") or "behaviour"
    if region == "dead":
        return "dead"
    if region == "config":
        return "config"
    if region == "oracle":
        return "oracle_slack"
    k = key(r)
    if large is not None and k in large and large[k]["outcome"] == "KILLED" and kind_of(large[k]) in KILL_KINDS:
        return "small_scope"
    d = diff.get(k) if diff else None
    if d is None or int_or(d.get("states_new")) < 0:
        return "unclassified"
    new, missing = int_or(d["states_new"]), int_or(d["states_missing"])
    if new == 0 and missing == 0:
        return "state_equivalent"
    if new == 0:
        return "restricting"
    # With an outcome annotation (corpus `observables`), split by whether the mutant
    # reaches a projected outcome the original never reaches (EVALUATION.md, section 4).
    outcomes = int_or(d.get("outcomes_new"))
    if outcomes > 0:
        return "expanding_outcome"
    if outcomes == 0:
        return "expanding_bookkeeping"
    return "expanding"


# Survivor classes that reach new states (gap candidates before outcome triage).
EXPANDING = ("expanding", "expanding_outcome", "expanding_bookkeeping")


LADDER = [
    "raw (engine; assumption kills counted)",
    "strict (violations only)",
    "covered (excl. dead + config regions)",
    "lenient covered (runtime errors as kills)",
    "timeout lower bound (covered)",
    "timeout upper bound (covered)",
    "behaviour region",
    "behaviour, invariant-reachable (excl. state-equivalent + restricting)",
]


def ladder_from(c):
    """Score ladder (EVALUATION.md section 3) from outcome counts."""
    K, S, A = c["K"], c["S"], c["A"]
    Kc, Sc, Tc, Rc, Kb, Sb = c["Kc"], c["Sc"], c["Tc"], c["Rc"], c["Kb"], c["Sb"]
    return dict(zip(LADDER, [
        pct(K + A, K + A + S),
        pct(K, K + S),
        pct(Kc, Kc + Sc),
        pct(Kc + Rc, Kc + Rc + Sc),
        pct(Kc, Kc + Sc + Tc),
        pct(Kc + Tc, Kc + Sc + Tc),
        pct(Kb, Kb + Sb),
        pct(Kb, Kb + Sb - c["blind"]) if c["diffed"] else float("nan"),
    ]))


def lost_goals(spec_dir, witness_rows, k):
    """Witness goals reachable in the baseline but not in mutant k (None if unknown)."""
    if witness_rows is None or k not in witness_rows:
        return None
    bp = os.path.join(spec_dir, "witness.baseline.json")
    if not os.path.exists(bp):
        return None
    base = set(json.load(open(bp))["reachable_in_baseline"])
    r = witness_rows[k]
    if r["outcome"] == "TIMEOUT":
        return None
    got = {x[len("MTWitness_"):] for x in (r.get("violated_all") or "").split(";") if x.startswith("MTWitness_")}
    return sorted(base - got)


def pct(n, d):
    return 100.0 * n / d if d else float("nan")


# Type invariants by naming convention (TypeOK, PaxosTypeOK, TypeInv, TypeInvariant(s));
# a corpus entry can list them explicitly in `type_invariants`.
TYPE_INVARIANT = re.compile(r"Type(OK|Ok|Inv|Invariants?)$")


def type_invariants(name, corpus):
    spec = (corpus or {}).get(name) or {}
    if "type_invariants" in spec:
        return set(spec["type_invariants"])
    return {i for i in spec.get("invariants", []) if TYPE_INVARIANT.search(i)}


def type_kill_counts(rows, matrix, types):
    """Safety kills attributed to type invariants (EVALUATION.md, section 3).

    `type_only`: the full kill vector (-continue pass) contains only type invariants.
    `type_first`: TLC's first reported violation is a type invariant (an upper bound on
    type-only kills where no kill vector was computed)."""
    c = Counter()
    for r in rows:
        if kind_of(r) != "safety":
            continue
        c["safety"] += 1
        if (r.get("violated") or "") in types:
            c["type_first"] += 1
        vec = matrix.get(key(r)) if matrix else None
        if vec:
            c["vector"] += 1
            if vec <= types:
                c["type_only"] += 1
    return dict(c)


def freeze_counts(rows, meta):
    """Oracle-freezing summary (EVALUATION.md, section 4): shared mutants and how they ran."""
    c = Counter()
    for r in rows:
        if r.get("shared") != "true":
            continue
        c["shared"] += 1
        if r.get("frozen") == "true":
            c["frozen"] += 1
            k = kind_of(r)
            c["killed" if k in KILL_KINDS else "survived" if r["outcome"] == "SURVIVED" else "other"] += 1
    status = (meta.get("oracle_freeze") or {}).get("status", "n/a (pre-freezing run)")
    return {"status": status, **dict(c)}


def analyse_spec(name, d, corpus=None):
    rows = effective_rows(d)
    meta_p = os.path.join(d, "campaign.csv.meta.json")
    meta = json.load(open(meta_p)) if os.path.exists(meta_p) else {}

    def load_opt(fn):
        p = os.path.join(d, fn)
        return {key(r): r for r in read_csv(p)} if os.path.exists(p) else None

    diff, witness, large = load_opt("survivors.csv"), load_opt("witness.csv"), load_opt("large.csv")
    kinds = Counter(kind_of(r) for r in rows)
    regions = Counter((r.get("region") or "unknown") for r in rows)

    def count(pred):
        return sum(1 for r in rows if pred(r))

    covered = lambda r: (r.get("region") or "behaviour") in ("behaviour", "oracle")  # noqa: E731
    behav = lambda r: (r.get("region") or "behaviour") == "behaviour"  # noqa: E731
    surv_cls = Counter()
    progress_lost = progress_lost_all = 0
    lost_by_goal = Counter()
    for r in rows:
        if r["outcome"] != "SURVIVED":
            continue
        surv_cls[survivor_class(r, diff, witness, large)] += 1
        lg = lost_goals(d, witness, key(r))
        if lg:
            progress_lost += 1
            lost_by_goal.update(lg)
            bp = json.load(open(os.path.join(d, "witness.baseline.json")))["reachable_in_baseline"]
            if len(lg) == len(bp):
                progress_lost_all += 1
    counts = Counter({
        "K": count(lambda r: kind_of(r) in KILL_KINDS),
        "S": count(lambda r: r["outcome"] == "SURVIVED"),
        "A": kinds["assumption"],
        "Kc": count(lambda r: covered(r) and kind_of(r) in KILL_KINDS),
        "Sc": count(lambda r: covered(r) and r["outcome"] == "SURVIVED"),
        "Tc": count(lambda r: covered(r) and r["outcome"] == "TIMEOUT"),
        "Rc": count(lambda r: covered(r) and kind_of(r) == "runtime"),
        "Kb": count(lambda r: behav(r) and kind_of(r) in KILL_KINDS),
        "Sb": count(lambda r: behav(r) and r["outcome"] == "SURVIVED"),
        "blind": surv_cls["state_equivalent"] + surv_cls["restricting"],
        "diffed": 1 if diff is not None else 0,
    })
    K, S, A = counts["K"], counts["S"], counts["A"]

    matrix = kill_matrix(d)
    sub = subsumption(matrix) if matrix else None
    types = type_invariants(name, corpus)
    ladder = ladder_from(counts)
    per_op = defaultdict(Counter)
    for r in rows:
        c = per_op[r["operator"]]
        c["generated"] += 1
        c[kind_of(r)] += 1
        if (r.get("region") or "") == "dead":
            c["dead_region"] += 1
    if sub:
        for k in sub["subsuming_sites"]:
            per_op[k.split("|")[0]]["subsuming"] += 1
    return {
        "spec": name, "mutants": len(rows), "baseline": meta.get("baseline"),
        "resolved_timeouts": sum(1 for r in rows if r.get("resolved_timeout")),
        "symmetry": meta.get("symmetry"), "kinds": dict(kinds), "regions": dict(regions),
        "killed": K, "survived": S, "assumption_kills": A, "ladder": ladder, "counts": dict(counts),
        "survivor_classes": dict(surv_cls), "progress_lost": progress_lost if witness else None,
        "progress_lost_all": progress_lost_all if witness else None, "lost_by_goal": dict(lost_by_goal),
        "followups": {"state_diff": diff is not None, "witness": witness is not None,
                      "large": large is not None, "killvec": matrix is not None},
        "subsumption": sub, "per_operator": {k: dict(v) for k, v in per_op.items()},
        "type_invariants": sorted(types), "type_kills": type_kill_counts(rows, matrix, types),
        "oracle_freeze": freeze_counts(rows, meta),
    }


def fmt(x):
    return "n/a" if x is None or (isinstance(x, float) and x != x) else (f"{x:.1f}" if isinstance(x, float) else str(x))


def cmd_report(a):
    corpus = load_corpus(a.corpus)
    specs = [analyse_spec(n, d, corpus) for n, d in spec_dirs(a.run_dir, a.only)]
    if not specs:
        sys.exit("no campaign.csv found under " + a.run_dir)
    L = []
    L.append(f"# Mutation-testing evaluation report\n\nRun: `{a.run_dir}`  \nSpecs: {len(specs)}\n")
    L.append("Methodology and definitions: `EVALUATION.md`. Scores are killed / (killed + survived) "
             "unless stated; ERROR and TIMEOUT are never counted as kills except in the explicitly "
             "lenient / bound rows.\n")

    L.append("## 1. Outcome breakdown\n")
    kinds_all = ["safety", "liveness", "deadlock", "assert", "assumption", "survived", "timeout",
                 "stillborn", "config", "runtime", "crash"]
    L.append("| spec | mutants | " + " | ".join(kinds_all) + " | baseline states |")
    L.append("|---|---:|" + "---:|" * len(kinds_all) + "---:|")
    tot = Counter()
    for s in specs:
        tot.update(s["kinds"])
        tot["mutants"] += s["mutants"]
        b = (s["baseline"] or {}).get("distinct_states", "n/a")
        L.append(f"| {s['spec']} | {s['mutants']} | " + " | ".join(str(s['kinds'].get(k, 0)) for k in kinds_all)
                 + f" | {b} |")
    L.append(f"| **total** | {tot['mutants']} | " + " | ".join(str(tot.get(k, 0)) for k in kinds_all) + " | |\n")

    L.append("## 2. Score ladder (%)\n")
    names = LADDER
    L.append("| spec | " + " | ".join(names) + " |")
    L.append("|---|" + "---:|" * len(names))
    for s in specs:
        L.append(f"| {s['spec']} | " + " | ".join(fmt(s["ladder"][n]) for n in names) + " |")
    agg = analyse_rows_aggregate(specs)
    L.append("| **pooled** | " + " | ".join(fmt(agg[n]) for n in names) + " |")
    meds = {n: median([s["ladder"][n] for s in specs]) for n in names}
    L.append("| **median of specs** | " + " | ".join(fmt(meds[n]) for n in names) + " |\n")

    L.append("## 3. Survivor taxonomy\n")
    classes = ["dead", "config", "oracle_slack", "state_equivalent", "restricting", "small_scope",
               "expanding", "expanding_outcome", "expanding_bookkeeping", "unclassified"]
    L.append("| spec | survived | " + " | ".join(classes) + " | lost ≥1 goal | lost all goals |")
    L.append("|---|---:|" + "---:|" * len(classes) + "---:|---:|")
    totc = Counter()
    for s in specs:
        totc.update(s["survivor_classes"])
        L.append(f"| {s['spec']} | {s['survived']} | " + " | ".join(str(s['survivor_classes'].get(c, 0)) for c in classes)
                 + f" | {fmt(s['progress_lost'])} | {fmt(s['progress_lost_all'])} |")
    L.append(f"| **total** | {sum(s['survived'] for s in specs)} | " + " | ".join(str(totc.get(c, 0)) for c in classes)
             + f" | {sum(s['progress_lost'] or 0 for s in specs)} | {sum(s['progress_lost_all'] or 0 for s in specs)} |\n")
    L.append("Progress witnesses (corpus `witnesses`) are goals reachable in the unmutated spec; "
             "a survivor that can no longer reach one has lost protocol behaviour that no safety "
             "invariant can observe.\n")
    L.append("`state_equivalent` and `restricting` survivors cannot be killed by any state invariant "
             "(their reachable states are a subset of the original's); `expanding*` survivors reach new "
             "states without violating an invariant. For specs with an outcome annotation (corpus "
             "`observables`) they are split: `expanding_outcome` reaches a projected outcome the original "
             "never reaches (oracle-gap candidate), `expanding_bookkeeping` changes only bookkeeping state "
             "(likely a safe relaxation); without an annotation they stay `expanding`. These are the "
             "candidates for manual classification (`sample`). `unclassified` = follow-up pass not run "
             "or timed out.\n")

    L.append("## 4. Deduplication and subsumption (per-invariant kill vectors)\n")
    L.append("| spec | killed | kill vectors computed | killable | distinct kill vectors | subsuming | per-invariant subsuming score |")
    L.append("|---|---:|---:|---:|---:|---:|---|")
    for s in specs:
        sub = s["subsumption"]
        if not sub:
            L.append(f"| {s['spec']} | {s['killed']} | n/a | n/a | n/a | n/a | run `evaluate.py killvec` |")
            continue
        per = ", ".join(f"{k} {100*v:.0f}%" for k, v in sub["per_invariant_subsuming_score"].items())
        L.append(f"| {s['spec']} | {s['killed']} | {sub['sampled']} | {sub['killable']} | {sub['distinct_vectors']} | "
                 f"{sub['subsuming']} | {per} |")
    L.append("\nKill vectors come from one TLC `-continue` run per killed mutant (every violated "
             "invariant is recorded); under a per-spec budget they are computed for a seeded random "
             "sample of the killed mutants (`kill vectors computed`). `killable` excludes vectors that "
             "stayed empty (e.g. the -continue run timed out before a violation).\n")

    L.append("## 5. Per-operator (all specs)\n")
    ops = defaultdict(Counter)
    for s in specs:
        for op, c in s["per_operator"].items():
            ops[op].update(c)
    cols = ["generated", "stillborn", "runtime", "config", "assumption", "timeout", "dead_region",
            "killed", "survived", "subsuming"]
    L.append("| operator | " + " | ".join(cols) + " | strict score |")
    L.append("|---|" + "---:|" * len(cols) + "---:|")
    for op in sorted(ops, key=lambda o: -ops[o]["generated"]):
        c = ops[op]
        c["killed"] = sum(c[x] for x in KILL_KINDS)
        L.append(f"| {op} | " + " | ".join(str(c.get(x, 0)) for x in cols)
                 + f" | {fmt(pct(c['killed'], c['killed'] + c['survived']))} |")
    L.append("\n(`killed` = violation kills only; `dead_region` mutants are also counted in their outcome column.)\n")

    L.append("## 6. Kills by type invariants\n")
    L.append("| spec | type invariants | safety kills | first violation a type invariant | kill vectors | type-only (vector) | type-only share of vectors |")
    L.append("|---|---|---:|---:|---:|---:|---:|")
    tk = Counter()
    for s in specs:
        t = s["type_kills"]
        tk.update(t)
        L.append(f"| {s['spec']} | {', '.join(s['type_invariants']) or '—'} | {t.get('safety', 0)} | {t.get('type_first', 0)} | "
                 f"{t.get('vector', 0)} | {t.get('type_only', 0)} | {fmt(pct(t.get('type_only', 0), t.get('vector', 0)))} |")
    L.append(f"| **total** | | {tk['safety']} | {tk['type_first']} | {tk['vector']} | {tk['type_only']} | "
             f"{fmt(pct(tk['type_only'], tk['vector']))} |\n")
    L.append("A type-only kill violates no invariant other than the type invariant(s): a genuine but weak "
             "kill (e.g. a domain constant widened beyond the declared type). `type-only` uses the full kill "
             "vector of the `-continue` pass; `first violation` is an upper bound for mutants without one. "
             "Type invariants are matched by name (`Type(OK|Inv|Invariant(s))`) unless the corpus entry lists "
             "`type_invariants`.\n")

    L.append("## 7. Oracle freezing (shared definitions)\n")
    L.append("| spec | status | shared mutants | run frozen | killed | survived | other |")
    L.append("|---|---|---:|---:|---:|---:|---:|")
    fz = Counter()
    for s in specs:
        f = s["oracle_freeze"]
        fz.update({k: v for k, v in f.items() if k != "status"})
        L.append(f"| {s['spec']} | {f['status']} | {f.get('shared', 0)} | {f.get('frozen', 0)} | {f.get('killed', 0)} | "
                 f"{f.get('survived', 0)} | {f.get('other', 0)} |")
    L.append(f"| **total** | | {fz['shared']} | {fz['frozen']} | {fz['killed']} | {fz['survived']} | {fz['other']} |\n")
    L.append("Mutants in definitions used by both the behaviour and the judging side are checked against "
             "a frozen copy of the original oracle (`EVALUATION.md` section 4, `DECISIONS.md`). `shared` "
             "mutants not run frozen mean freezing was off or unsupported (see status).\n")

    L.append("## 8. Follow-up passes present\n")
    L.append("| spec | state diff | witness | larger bound | kill vectors | symmetry |")
    L.append("|---|---|---|---|---|---|")
    for s in specs:
        f = s["followups"]
        L.append(f"| {s['spec']} | {f['state_diff']} | {f['witness']} | {f['large']} | {f['killvec']} | {s['symmetry']} |")
    report = "\n".join(L) + "\n"
    out_md = a.out or os.path.join(a.run_dir, "report.md")
    with open(out_md, "w") as f:
        f.write(report)
    with open(os.path.splitext(out_md)[0] + ".json", "w") as f:
        json.dump({"specs": specs, "pooled": agg}, f, indent=1, default=list)
    # per-spec score table for `stats`
    with open(os.path.splitext(out_md)[0] + ".scores.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["spec", "mutants", "baseline_states"] + names)
        for s in specs:
            w.writerow([s["spec"], s["mutants"], (s["baseline"] or {}).get("distinct_states", "")]
                       + [f"{s['ladder'][n]:.4f}" for n in names])
    print(report if a.print else f"wrote {out_md}")


def median(xs):
    xs = sorted(x for x in xs if x == x)
    if not xs:
        return float("nan")
    m = len(xs) // 2
    return xs[m] if len(xs) % 2 else (xs[m - 1] + xs[m]) / 2


def analyse_rows_aggregate(specs):
    """Pooled ladder: every rung recomputed from summed counts (not averaged %)."""
    tot = Counter()
    for s in specs:
        c = dict(s["counts"])
        diffed = c.pop("diffed", 0)
        tot.update(c)
        tot["diffed_all"] += diffed
    tot["diffed"] = 1 if tot["diffed_all"] == len(specs) else 0
    return ladder_from(tot)


# ---------------------------------------------------------------------------
# sample / agreement
# ---------------------------------------------------------------------------

def cmd_sample(a):
    pool = []
    corpus = load_corpus(a.corpus)
    for name, d in spec_dirs(a.run_dir, a.only):
        rows = effective_rows(d)
        p = os.path.join(d, "survivors.csv")
        diff = {key(r): r for r in read_csv(p)} if os.path.exists(p) else None
        lp = os.path.join(d, "large.csv")
        large = {key(r): r for r in read_csv(lp)} if os.path.exists(lp) else None
        src = open(os.path.join(REPO, corpus[name]["tla"])).read().split("\n") if name in corpus else []
        for r in rows:
            if r["outcome"] != "SURVIVED":
                continue
            c = survivor_class(r, diff, None, large)
            if c in a.classes:
                ln = int_or(r["line"])
                pool.append({"spec": name, "operator": r["operator"], "line": r["line"], "index": r["index"],
                             "class": c, "source_line": src[ln - 1].strip() if 0 < ln <= len(src) else "",
                             "rater1": "", "rater2": "", "notes": ""})
    if not pool:
        sys.exit("no survivors of the requested classes; run `evaluate.py survivors` first?")
    rng = random.Random(a.seed)
    strata = defaultdict(list)
    for p in pool:
        strata[p["operator"]].append(p)
    n = min(a.n, len(pool))
    # proportional allocation with at least one per stratum (when n allows)
    alloc = {op: max(1, round(n * len(v) / len(pool))) for op, v in strata.items()}
    while sum(alloc.values()) > n:
        big = max(alloc, key=lambda o: alloc[o])
        alloc[big] -= 1
    sample = []
    for op, v in sorted(strata.items()):
        sample += rng.sample(v, min(alloc.get(op, 0), len(v)))
    rng.shuffle(sample)
    write_csv(a.out, sample, ["spec", "operator", "line", "index", "class", "source_line",
                              "rater1", "rater2", "notes"])
    print(f"sampled {len(sample)} of {len(pool)} survivor(s) ({', '.join(a.classes)}) "
          f"over {len(strata)} operator strata, seed {a.seed} -> {a.out}")
    print("Label each row independently: rater1/rater2 in {equivalent, non-equivalent, unsure}.")


def cmd_agreement(a):
    rows = read_csv(a.labels)
    pairs = [(r["rater1"].strip().lower(), r["rater2"].strip().lower()) for r in rows
             if r["rater1"].strip() and r["rater2"].strip()]
    if not pairs:
        sys.exit("no rows labelled by both raters")
    k = mstats.cohen_kappa([p[0] for p in pairs], [p[1] for p in pairs])
    agreed = [p[0] for p in pairs if p[0] == p[1]]
    eq = sum(1 for x in agreed if x == "equivalent")
    lo, hi = mstats.wilson_ci(eq, len(agreed)) if agreed else (float("nan"), float("nan"))
    print(f"labelled by both: {len(pairs)}; raw agreement {100*len(agreed)/len(pairs):.1f}%")
    print(f"Cohen's kappa = {k:.3f} ({mstats.landis_koch(k)}, Landis & Koch 1977)")
    if agreed:
        print(f"equivalent rate among agreed labels: {eq}/{len(agreed)} = {100*eq/len(agreed):.1f}% "
              f"(Wilson 95% CI {100*lo:.1f}-{100*hi:.1f}%)")
    if a.run and agreed:
        specs = [analyse_spec(n, d) for n, d in spec_dirs(a.run, None)]
        K = sum(sum(s["kinds"].get(x, 0) for x in KILL_KINDS) for s in specs)
        pool = sum(s["survivor_classes"].get(c, 0) for s in specs for c in a.classes)
        other = sum(s["survived"] for s in specs) - pool
        p = eq / len(agreed)

        def adj(rate):
            nonequiv = other + pool * (1 - rate)
            return pct(K, K + nonequiv)
        print(f"equivalent-adjusted strict score: {adj(p):.1f}% (95% CI {adj(lo):.1f}-{adj(hi):.1f}%), "
              f"treating {pool} sampled-class survivor(s) at the estimated equivalent rate")


# ---------------------------------------------------------------------------
# determinism
# ---------------------------------------------------------------------------

def cmd_determinism(a):
    corpus = load_corpus(a.corpus)
    rng = random.Random(a.seed)
    agree = total = 0
    for name, d in spec_dirs(a.run_dir, a.only):
        spec = corpus.get(name)
        rows = [r for r in read_csv(os.path.join(d, "campaign.csv")) if r["outcome"] != "TIMEOUT"]
        if not spec or not rows:
            continue
        pick = rng.sample(rows, min(a.n, len(rows)))
        sel = os.path.join(d, "determinism.select.csv")
        write_csv(sel, pick)
        out = os.path.join(d, "determinism.csv")
        again = {key(r): r for r in run_engine(spec["tla"], spec["cfg"], out, select=sel,
                                               extra=["--no-baseline"], workdir=d,
                                               timeout=spec.get("timeout_seconds", 60))}
        for r in pick:
            s = again.get(key(r))
            if s is None:
                continue
            total += 1
            same = s["outcome"] == r["outcome"] and (
                not r.get("distinct_states") or s.get("distinct_states") == r.get("distinct_states")
                or r["outcome"] != "SURVIVED")
            agree += same
            if not same:
                print(f"[{name}] {key(r)}: {r['outcome']}/{r.get('distinct_states')} -> "
                      f"{s['outcome']}/{s.get('distinct_states')}")
    print(f"determinism: {agree}/{total} re-runs reproduced the verdict "
          f"({pct(agree, total):.1f}%)")


# ---------------------------------------------------------------------------
# faults (real-fault ground truth)
# ---------------------------------------------------------------------------

def cmd_faults(a):
    manifest = json.load(open(a.manifest))
    faults = manifest["faults"] if isinstance(manifest, dict) else manifest
    corpus = load_corpus(a.corpus)
    out_dir = a.out
    os.makedirs(out_dir, exist_ok=True)
    results = []
    for f in faults:
        if a.only and f["id"] not in a.only:
            continue
        print(f"[{f['id']}] {f['fault_class']} fault: {f['description'][:80]}")
        r = {"id": f["id"], "spec": f["spec"], "fault_class": f["fault_class"],
             "property_kind": f.get("property_kind"), "evidence": f.get("origin", {}).get("evidence")}
        fx, sd = f["fixed"], f["seeded"]
        r["fixed_corpus_cfg"] = run_tlc(fx["tla"], fx["cfg"], a.tlc_timeout, out_dir)
        r["seeded_corpus_cfg"] = run_tlc(sd["tla"], fx["cfg"], a.tlc_timeout, out_dir)
        if f.get("expensive") and not a.include_expensive:
            skipped = {"verdict": "skipped (expensive; --include-expensive)", "violated": "",
                       "distinct_states": None, "trace_length": None}
            r["fixed_seeded_cfg"] = r["seeded_seeded_cfg"] = skipped
        else:
            r["fixed_seeded_cfg"] = run_tlc(fx["tla"], sd["cfg"], a.tlc_timeout, out_dir)
            r["seeded_seeded_cfg"] = run_tlc(sd["tla"], sd["cfg"], a.tlc_timeout, out_dir)
        expected_fixed = f.get("expected", {}).get("fixed_seeded_cfg", "pass")
        r["sanity_ok"] = (r["fixed_corpus_cfg"]["verdict"] == "pass"
                          and r["fixed_seeded_cfg"]["verdict"] in (expected_fixed,)
                          or r["fixed_seeded_cfg"]["verdict"].startswith("skipped")
                          and r["fixed_corpus_cfg"]["verdict"] == "pass")
        r["detected_by_corpus_oracle"] = r["seeded_corpus_cfg"]["verdict"] not in ("pass", "timeout", "error")
        # Detection under the discovery cfg = a verdict that differs from the fixed
        # spec's (usually pass -> violation; for a bug that *hides* a deadlock the
        # fixed spec deadlocks and the seeded one passes).
        sv, fv = r["seeded_seeded_cfg"]["verdict"], r["fixed_seeded_cfg"]["verdict"]
        undecided = ("timeout", "error") + (() if not sv.startswith("skipped") else (sv,))
        r["detected_under_discovery_cfg"] = sv not in undecided and fv not in undecided and sv != fv

        # detection vector over the corpus invariants (model faults)
        if f["fault_class"] == "model" and r["detected_by_corpus_oracle"]:
            dv = []
            for inv in cfg_invariants(os.path.join(REPO, fx["cfg"])):
                cfg = os.path.join(out_dir, f"{f['id']}.{inv}.cfg")
                with open(cfg, "w") as fh:
                    fh.write(cfg_with_invariants(os.path.join(REPO, fx["cfg"]), [inv]))
                v = run_tlc(sd["tla"], cfg, a.tlc_timeout, out_dir)
                # Credit the invariant only if TLC reports *that* invariant
                # violated; asserts/deadlocks fire under every config and are
                # recorded separately below.
                if v["verdict"] == "invariant" and v["violated"] == inv:
                    dv.append(inv)
            if r["seeded_corpus_cfg"]["verdict"] in ("assert", "deadlock", "property"):
                dv.append("<" + r["seeded_corpus_cfg"]["verdict"] + ">")
            r["detection_vector"] = sorted(set(dv))
        # coupling with mutants of the fixed spec (Just et al. 2014, adapted)
        if a.run and f["fault_class"] == "model":
            sd_dir = os.path.join(a.run, f["spec"])
            m = kill_matrix(sd_dir) if os.path.isdir(sd_dir) else None
            if m is not None and r.get("detection_vector"):
                fv = set(r["detection_vector"])
                coupled = [k for k, v in m.items() if v & fv]
                r["coupled_mutants"] = len(coupled)
                r["killable_mutants"] = sum(1 for v in m.values() if v)
                r["coupled"] = len(coupled) > 0
            elif m is None:
                r["coupling_note"] = "no kill vectors for this spec in --run (run `evaluate.py killvec`)"
            else:
                r["coupling_note"] = "fault not detected by the corpus oracle; coupling undefined"
        # oracle faults: compare mutation scores of the fixed vs seeded oracle, under the
        # corpus config and (if different) under the discovery config, which may check
        # the property the fault lives in when the corpus config does not.
        if f["fault_class"] == "oracle" and a.campaigns:
            r["oracle_comparison"] = {}
            for label, cfg in (("corpus_cfg", fx["cfg"]), ("discovery_cfg", sd["cfg"])):
                if label == "discovery_cfg" and os.path.abspath(sd["cfg"]) == os.path.abspath(fx["cfg"]):
                    continue
                res = {}
                for which, mod in (("fixed", fx["tla"]), ("seeded", sd["tla"])):
                    out = os.path.join(out_dir, f"{f['id']}.{label}.{which}.csv")
                    legacy = os.path.join(out_dir, f"{f['id']}.{which}.csv")
                    if label == "corpus_cfg" and not os.path.exists(out) and os.path.exists(legacy):
                        shutil.copy(legacy, out)
                    if not os.path.exists(out):
                        sel = None
                        if cfg_has_properties(cfg):
                            # one JVM per mutant: select every site of the spec's campaign
                            src = os.path.join(a.run, f["spec"], "campaign.csv") if a.run else None
                            if not src or not os.path.exists(src):
                                res[which] = None
                                continue
                            sel = src
                        run_engine(mod, cfg, out, select=sel, workdir=out_dir,
                                   timeout=corpus.get(f["spec"], {}).get("timeout_seconds", 60),
                                   log=os.path.join(out_dir, f"{f['id']}.{label}.{which}.log"))
                    rows = read_csv(out) if os.path.exists(out) else []
                    res[which] = {key(x): x for x in rows}
                if not res.get("fixed") or not res.get("seeded"):
                    continue
                sc = {}
                for which in ("fixed", "seeded"):
                    rows = res[which].values()
                    K = sum(1 for x in rows if kind_of(x) in KILL_KINDS)
                    S = sum(1 for x in rows if x["outcome"] == "SURVIVED")
                    sc[which] = pct(K, K + S)
                fa, sa = res["fixed"], res["seeded"]
                only = sorted(k for k in fa if k in sa and fa[k]["outcome"] == "KILLED"
                              and kind_of(fa[k]) in KILL_KINDS and sa[k]["outcome"] == "SURVIVED")
                r["oracle_comparison"][label] = {"fixed_score": sc["fixed"], "seeded_score": sc["seeded"],
                                                 "killed_only_by_fixed_oracle": only}
        results.append(r)

    # merge with earlier results (by id) so a --only re-run keeps the other faults
    fj = os.path.join(out_dir, "faults.json")
    if a.only and os.path.exists(fj):
        new = {r["id"]: r for r in results}
        order = [f["id"] for f in faults]
        old_res = {r["id"]: r for r in json.load(open(fj))}
        old_res.update(new)
        results = [old_res[i] for i in order if i in old_res]
    with open(fj, "w") as fh:
        json.dump(results, fh, indent=1)
    L = ["# Real-fault (seeded) evaluation\n",
         "| fault | class | kind | ev. | fixed ok | corpus oracle detects | discovery cfg detects | detection vector | coupled mutants |",
         "|---|---|---|---|---|---|---|---|---|"]
    for r in results:
        cm = (f"{r['coupled_mutants']}/{r['killable_mutants']}" if "coupled_mutants" in r
              else r.get("coupling_note", ""))
        if r["fault_class"] == "oracle" and r.get("oracle_comparison"):
            cm = "; ".join(
                f"{lbl}: score fixed {fmt(c['fixed_score'])}% vs seeded {fmt(c['seeded_score'])}%, "
                f"{len(c['killed_only_by_fixed_oracle'])} mutant(s) killed only by the fixed oracle"
                for lbl, c in r["oracle_comparison"].items())
        L.append(f"| {r['id']} | {r['fault_class']} | {r['property_kind']} | {r['evidence']} | {r['sanity_ok']} | "
                 f"{r['detected_by_corpus_oracle']} ({r['seeded_corpus_cfg']['verdict']}) | "
                 f"{r['detected_under_discovery_cfg']} ({r['seeded_seeded_cfg']['verdict']}) | "
                 f"{', '.join(r.get('detection_vector', [])) or '-'} | {cm} |")
    with open(os.path.join(out_dir, "faults.md"), "w") as fh:
        fh.write("\n".join(L) + "\n")
    print("\n".join(L))


# ---------------------------------------------------------------------------
# inspect: survivor listing for qualitative analysis
# ---------------------------------------------------------------------------

def cmd_inspect(a):
    """Markdown listing of survivors of the requested classes with their source
    lines, state-diff facts and witness / larger-bound verdicts."""
    corpus = load_corpus(a.corpus)
    L = [f"# Survivor inspection ({', '.join(a.classes)})\n", f"Run: `{a.run_dir}`\n"]
    total = 0
    for name, d in spec_dirs(a.run_dir, a.only):
        rows = effective_rows(d)

        def load_opt(fn):
            p = os.path.join(d, fn)
            return {key(r): r for r in read_csv(p)} if os.path.exists(p) else None

        diff, wit, large = load_opt("survivors.csv"), load_opt("witness.csv"), load_opt("large.csv")
        src = open(os.path.join(REPO, corpus[name]["tla"])).read().split("\n") if name in corpus else []
        sel = []
        for r in rows:
            if r["outcome"] != "SURVIVED":
                continue
            c = survivor_class(r, diff, wit, large)
            if c in a.classes:
                sel.append((c, r))
        if not sel:
            continue
        total += len(sel)
        L.append(f"\n## {name} ({len(sel)})\n")
        L.append("| class | operator | line | source | states new / missing | witness goals | larger bound |")
        L.append("|---|---|---:|---|---|---|---|")
        for c, r in sorted(sel, key=lambda x: (x[0], int_or(x[1]["line"]))):
            k = key(r)
            ln = int_or(r["line"])
            text = src[ln - 1].strip().replace("|", "\\|") if 0 < ln <= len(src) else ""
            dd = diff.get(k) if diff else None
            nm = f"{dd['states_new']} / {dd['states_missing']}" if dd else "n/a"
            lg = lost_goals(d, wit, k)
            w = "n/a" if lg is None else ("all reached" if not lg else "lost: " + ", ".join(lg))
            lb = "n/a" if not large or k not in large else large[k]["outcome"] + (
                f" ({large[k].get('violated')})" if large[k].get("violated") else "")
            L.append(f"| {c} | `{r['operator']}` | {ln} | `{text[:90]}` | {nm} | {w} | {lb} |")
    L.insert(2, f"Total listed: {total}\n")
    out = a.out or os.path.join(a.run_dir, "survivors_inspection.md")
    with open(out, "w") as f:
        f.write("\n".join(L) + "\n")
    print(f"wrote {out} ({total} survivor(s))")


# ---------------------------------------------------------------------------
# stats
# ---------------------------------------------------------------------------

def cmd_stats(a):
    rows = read_csv(a.table)

    def col(c, rs=rows):
        return [float(r[c]) for r in rs if r.get(c) not in (None, "", "nan")]

    tests = []
    if a.paired:
        x, y = a.paired
        pr = [r for r in rows if r.get(x) not in ("", "nan") and r.get(y) not in ("", "nan")]
        xs, ys = [float(r[x]) for r in pr], [float(r[y]) for r in pr]
        w = mstats.wilcoxon_signed_rank(xs, ys)
        e = mstats.a12(xs, ys)
        tests.append(w["p"])
        print(f"Wilcoxon signed-rank {x} vs {y}: n={w['n']} W+={w['W']:.1f} p={w['p']:.4g} ({w['method']}); "
              f"A12={e:.3f} ({mstats.a12_magnitude(e)})")
    if a.groups:
        gcol, vcol = a.groups
        groups = defaultdict(list)
        for r in rows:
            if r.get(vcol) not in ("", "nan", None):
                groups[r[gcol]].append(float(r[vcol]))
        gs = sorted(groups)
        for i in range(len(gs)):
            for j in range(i + 1, len(gs)):
                u = mstats.mann_whitney_u(groups[gs[i]], groups[gs[j]])
                e = mstats.a12(groups[gs[i]], groups[gs[j]])
                tests.append(u["p"])
                print(f"Mann-Whitney {gs[i]} vs {gs[j]}: U={u['U']:.1f} p={u['p']:.4g} ({u['method']}); "
                      f"A12={e:.3f} ({mstats.a12_magnitude(e)})")
    if a.corr:
        x, y = a.corr
        pr = [r for r in rows if r.get(x) not in ("", "nan") and r.get(y) not in ("", "nan")]
        s = mstats.spearman([float(r[x]) for r in pr], [float(r[y]) for r in pr])
        tests.append(s["p"])
        print(f"Spearman {x} ~ {y}: rho={s['rho']:.3f} n={s['n']} p={s['p']:.4g} ({s['method']})")
    if len(tests) > 1:
        print("Holm-adjusted p-values:", ", ".join(f"{p:.4g}" for p in mstats.holm(tests)))


# ---------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--corpus", default=None, help="corpus manifest (default configs/corpus.json)")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p = sub.add_parser("survivors", help="state diff / witness / larger-bound re-runs of survivors")
    p.add_argument("run_dir"); p.add_argument("--only", nargs="*")
    p.add_argument("--timeout", type=int); p.add_argument("--large-timeout", type=int)
    p.add_argument("--large-budget-minutes", type=int, default=45,
                   help="per-spec wall-clock budget for the larger-bound recheck")
    p.add_argument("--force", action="store_true")
    p.set_defaults(fn=cmd_survivors)

    p = sub.add_parser("timeouts", help="re-run TIMEOUT mutants with a larger budget")
    p.add_argument("run_dir"); p.add_argument("--only", nargs="*")
    p.add_argument("--timeout", type=int, default=300); p.add_argument("--force", action="store_true")
    p.add_argument("--budget-minutes", type=int, default=30,
                   help="per-spec wall-clock budget; remaining timeouts stay TIMEOUT")
    p.set_defaults(fn=cmd_timeouts)

    p = sub.add_parser("killvec", help="per-invariant kill vectors of killed mutants")
    p.add_argument("run_dir"); p.add_argument("--only", nargs="*")
    p.add_argument("--timeout", type=int); p.add_argument("--force", action="store_true")
    p.add_argument("--budget-minutes", type=int, default=30,
                   help="per-spec budget; kill vectors are computed for a seeded random sample")
    p.set_defaults(fn=cmd_killvec)

    p = sub.add_parser("report", help="score ladder, taxonomy, subsumption, per-operator")
    p.add_argument("run_dir"); p.add_argument("--only", nargs="*")
    p.add_argument("--out"); p.add_argument("--print", action="store_true")
    p.add_argument("--corpus", default=os.path.join(REPO, "configs/corpus.json"))
    p.set_defaults(fn=cmd_report)

    p = sub.add_parser("sample", help="stratified survivor sample for manual equivalence labels")
    p.add_argument("run_dir"); p.add_argument("--only", nargs="*")
    p.add_argument("--n", type=int, default=100); p.add_argument("--seed", type=int, default=20261102)
    p.add_argument("--classes", nargs="*", default=list(EXPANDING) + ["unclassified"])
    p.add_argument("--out", required=True)
    p.set_defaults(fn=cmd_sample)

    p = sub.add_parser("agreement", help="Cohen's kappa, Wilson CI, equivalent-adjusted score")
    p.add_argument("labels"); p.add_argument("--run")
    p.add_argument("--classes", nargs="*", default=list(EXPANDING) + ["unclassified"])
    p.set_defaults(fn=cmd_agreement)

    p = sub.add_parser("determinism", help="re-run a sample of mutants and compare verdicts")
    p.add_argument("run_dir"); p.add_argument("--only", nargs="*")
    p.add_argument("--n", type=int, default=10); p.add_argument("--seed", type=int, default=7)
    p.set_defaults(fn=cmd_determinism)

    p = sub.add_parser("faults", help="real-fault evaluation (configs/seeded_faults.json)")
    p.add_argument("--manifest", default=os.path.join(REPO, "configs/seeded_faults.json"))
    p.add_argument("--run", help="campaign run dir with kill vectors (for coupling)")
    p.add_argument("--out", default=os.path.join(REPO, "results/faults"))
    p.add_argument("--only", nargs="*"); p.add_argument("--tlc-timeout", type=int, default=600)
    p.add_argument("--include-expensive", action="store_true",
                   help="also run discovery configs of faults marked expensive")
    p.add_argument("--campaigns", action="store_true",
                   help="also run fixed-vs-seeded mutation campaigns for oracle faults")
    p.set_defaults(fn=cmd_faults)

    p = sub.add_parser("inspect", help="markdown listing of survivors for qualitative analysis")
    p.add_argument("run_dir"); p.add_argument("--only", nargs="*"); p.add_argument("--out")
    p.add_argument("--classes", nargs="*", default=list(EXPANDING) + ["small_scope", "oracle_slack"])
    p.set_defaults(fn=cmd_inspect)

    p = sub.add_parser("stats", help="statistical tests over a per-spec score table")
    p.add_argument("table")
    p.add_argument("--paired", nargs=2, metavar=("COL_A", "COL_B"))
    p.add_argument("--groups", nargs=2, metavar=("GROUP_COL", "VALUE_COL"))
    p.add_argument("--corr", nargs=2, metavar=("COL_X", "COL_Y"))
    p.set_defaults(fn=cmd_stats)

    a = ap.parse_args()
    a.fn(a)


if __name__ == "__main__":
    main()
