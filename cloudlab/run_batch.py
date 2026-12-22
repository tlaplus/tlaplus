#!/usr/bin/env python3
"""Run one batch of mutants of one spec on a worker (called by cloudlab/master.py).

    python3 cloudlab/run_batch.py --spec NAME --sites SITES.csv --out DIR [--heap MB]
    python3 cloudlab/run_batch.py --calibrate --spec NAME --out DIR [--heap MB]

Batch mode writes DIR/run/<spec>/ in the layout of scripts/run_campaign_corpus.sh
(campaign.csv, timeouts.csv, survivors.csv, witness*.csv, large.csv, killvec/, logs) and
DIR/batch.json (summary). Steps (EVALUATION.md section 1):
  1. campaign on the batch's site keys (the engine runs the spec's baseline first);
  2. timeout re-runs with max(300 s, 3x the spec timeout);
  3. survivors: state diff with outcome projection, progress witnesses, larger bound
     (timeout max(900 s, 3x the spec timeout));
  4. kill vectors of the killed mutants.
Follow-up passes run without time budgets: the batch is small and the cluster has capacity.

Calibration mode model-checks the spec's corpus config and its larger config (cfg_large)
once each with plain TLC and writes DIR/calibration.json (times, distinct states).
"""
import argparse
import json
import os
import re
import socket
import subprocess
import sys
import tempfile
import time
import shutil

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
UNBOUNDED_MIN = 10 ** 6  # "no budget" for the budgeted follow-up passes


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--spec", required=True)
    ap.add_argument("--sites", help="site list (CSV with operator,line,index columns)")
    ap.add_argument("--out", required=True)
    ap.add_argument("--heap", type=int, default=1024, help="Java heap per TLC process (MB)")
    ap.add_argument("--corpus", default=os.path.join(REPO, "configs/corpus.json"))
    ap.add_argument("--calibrate", action="store_true")
    a = ap.parse_args()

    # evaluate.py reads MT_JAVA_OPTS when it is imported.
    os.environ["MT_JAVA_OPTS"] = f"-Xmx{a.heap}m -XX:+UseParallelGC"
    sys.path.insert(0, os.path.join(REPO, "scripts"))
    import evaluate as ev  # noqa: E402

    spec = ev.load_corpus(a.corpus).get(a.spec)
    if spec is None:
        sys.exit(f"unknown spec {a.spec}")
    os.makedirs(a.out, exist_ok=True)
    os.chdir(REPO)
    if a.calibrate:
        return calibrate(ev, spec, a)
    if not a.sites:
        sys.exit("--sites is required")
    return run_batch(ev, spec, a)


def run_batch(ev, spec, a):
    name, timeout = spec["name"], spec.get("timeout_seconds", 60)
    run_dir = os.path.join(a.out, "run")
    d = os.path.join(run_dir, name)
    os.makedirs(d, exist_ok=True)
    expected = len([r for r in ev.read_csv(a.sites)])
    summary = {"spec": name, "host": socket.gethostname(), "sites": expected, "heap_mb": a.heap,
               "started": time.strftime("%Y-%m-%dT%H:%M:%S%z"), "steps": []}

    t0 = time.time()
    rows = ev.run_engine(spec["tla"], spec["cfg"], os.path.join(d, "campaign.csv"), select=a.sites,
                         timeout=timeout, workdir=d, log=os.path.join(d, "campaign.log"),
                         operators=tuple(spec.get("operators", "--all-operators").split()))
    summary["steps"].append({"step": "campaign", "rows": len(rows), "secs": round(time.time() - t0)})
    summary["rows"] = len(rows)
    if len(rows) != expected:
        summary["ok"] = False
        summary["error"] = f"campaign produced {len(rows)} rows for {expected} sites"
        return finish(a, summary, 1)

    follow = [
        ("timeouts", ["--timeout", str(max(300, 3 * timeout)), "--budget-minutes", str(UNBOUNDED_MIN)]),
        ("survivors", ["--large-timeout", str(max(900, 3 * timeout)),
                       "--large-budget-minutes", str(UNBOUNDED_MIN)]),
        ("killvec", ["--budget-minutes", str(UNBOUNDED_MIN)]),
    ]
    for step, extra in follow:
        t0 = time.time()
        with open(os.path.join(d, f"{step}.pass.log"), "w") as log:
            rc = subprocess.run([sys.executable, os.path.join(REPO, "scripts/evaluate.py"), "--corpus", a.corpus,
                                 step, run_dir, "--only", name] + extra,
                                stdout=log, stderr=subprocess.STDOUT).returncode
        summary["steps"].append({"step": step, "rc": rc, "secs": round(time.time() - t0)})
    summary["ok"] = True
    summary["follow_up_errors"] = [s["step"] for s in summary["steps"] if s.get("rc")]
    return finish(a, summary, 0)


def calibrate(ev, spec, a):
    out = {"spec": spec["name"], "host": socket.gethostname(), "timeout_seconds": spec.get("timeout_seconds", 60)}
    for kind, cfg in (("init", spec["cfg"]), ("large", spec.get("cfg_large"))):
        if not cfg:
            continue
        md = tempfile.mkdtemp(prefix="cal-")
        t0 = time.time()
        p = subprocess.run([ev.java(), *ev.JAVA_OPTS, "-cp", ev.CLASSPATH, "tlc2.TLC", "-workers", "1", "-noTE",
                            "-metadir", md, "-config", cfg, spec["tla"][:-4]],
                           capture_output=True, text=True, cwd=REPO)
        shutil.rmtree(md, ignore_errors=True)
        m = re.findall(r"([\d,.]+) distinct states? found", p.stdout)
        out[kind] = {"secs": round(time.time() - t0, 1), "exit": p.returncode,
                     "distinct": int(re.sub(r"[,.]", "", m[-1])) if m else None}
    with open(os.path.join(a.out, "calibration.json"), "w") as f:
        json.dump(out, f, indent=1)
    return 0


def finish(a, summary, rc):
    summary["finished"] = time.strftime("%Y-%m-%dT%H:%M:%S%z")
    with open(os.path.join(a.out, "batch.json"), "w") as f:
        json.dump(summary, f, indent=1)
    return rc


if __name__ == "__main__":
    sys.exit(main())
