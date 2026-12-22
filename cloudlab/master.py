#!/usr/bin/env python3
"""Distributed mutation campaign driver, run on the CloudLab master as user `mt`.

    python3 cloudlab/master.py deploy                 # build the engine, copy the tree to the workers
    python3 cloudlab/master.py calibrate RUN_ID       # time every baseline on worker hardware
    python3 cloudlab/master.py plan RUN_ID            # enumerate sites, split them into batches
    python3 cloudlab/master.py run RUN_ID             # dispatch batches, collect results (resumable)
    python3 cloudlab/master.py status RUN_ID          # progress per spec
    python3 cloudlab/master.py merge RUN_ID           # merge batches per spec, check, report

Cluster description: /mydata/mt/cluster.json (written by the CloudLab profile; --cluster to
override): {"workers": [...], "root": "/mydata/mt", "slots": 0, "heap_mb": 1024, ...}. A worker
entry may be a host name or {"host": ..., "root": ..., "local": true, "slots": N}; local workers
run on this machine (used for testing). Runs live in <root>/runs/<RUN_ID>/ on the master.

Batching: each spec's y mutants are split into ceil(y / b) batches with
b = max(--min-batch, ceil(y / total_slots)), sites assigned round-robin so expensive regions
of a spec are spread over batches. Batches are dispatched through a queue (most expensive specs
first): every worker runs `slots` batches at a time and takes the next one when one finishes, so
slow batches do not hold the others up. A batch is one call of cloudlab/run_batch.py (campaign +
follow-up analysis); results are copied back to the master after each batch. Failed batches are
retried (--retries) on any worker. Interrupting `run` is safe: restart it to resume.
"""
import argparse
import csv
import json
import math
import os
import shlex
import shutil
import subprocess
import sys
import threading
import time
from collections import Counter, OrderedDict
from concurrent.futures import ThreadPoolExecutor

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_CLUSTER = "/mydata/mt/cluster.json"
DIST = "tlatools/org.lamport.tlatools/dist"
SYNC_EXCLUDES = [".git/", "results/", "tlatools/org.lamport.tlatools/class/", "tlatools/org.lamport.tlatools/target/",
                 "tlatools/org.lamport.tlatools/test-class/", "states/", "__pycache__/", "*_TTrace_*"]


# ---------------------------------------------------------------------------
# cluster and hosts
# ---------------------------------------------------------------------------

class Host:
    """A worker reached over ssh/rsync, or a directory on this machine (local=True)."""

    def __init__(self, entry, default_root, default_slots):
        if isinstance(entry, str):
            entry = {"host": entry}
        self.name = entry["host"]
        self.root = entry.get("root", default_root)
        self.local = bool(entry.get("local", False))
        self.slots = int(entry.get("slots", default_slots) or 0)

    def sh(self, cmd, timeout=None):
        argv = ["bash", "-c", cmd] if self.local else ["ssh", "-o", "BatchMode=yes", self.name, cmd]
        return subprocess.run(argv, capture_output=True, text=True, timeout=timeout)

    def _remote(self, path):
        return path if self.local else f"{self.name}:{path}"

    def push(self, src, dst, delete=False, excludes=()):
        argv = ["rsync", "-a"] + (["--delete"] if delete else []) + [f"--exclude={e}" for e in excludes]
        return subprocess.run(argv + [src, self._remote(dst)], capture_output=True, text=True)

    def pull(self, src, dst):
        os.makedirs(dst, exist_ok=True)
        return subprocess.run(["rsync", "-a", self._remote(src), dst], capture_output=True, text=True)


def load_cluster(path):
    with open(path) as f:
        c = json.load(f)
    c.setdefault("root", "/mydata/mt")
    c.setdefault("heap_mb", 1024)
    c.setdefault("slots", 0)
    c["hosts"] = [Host(w, c["root"], c.get("worker_slots", {}).get(w if isinstance(w, str) else w["host"], c["slots"]))
                  for w in c["workers"]]
    return c


def save_cluster(path, c):
    d = {k: v for k, v in c.items() if k != "hosts"}
    with open(path, "w") as f:
        json.dump(d, f, indent=1)


def run_dir(c, run_id):
    return os.path.join(c["root"], "runs", run_id)


def load_corpus(path):
    with open(path) as f:
        return OrderedDict((s["name"], s) for s in json.load(f)["specs"])


def jars():
    return [os.path.join(REPO, DIST, j) for j in ("mutation-tools.jar", "tla2tools.jar")]


def log(msg):
    print(time.strftime("%H:%M:%S"), msg, flush=True)


# ---------------------------------------------------------------------------
# deploy
# ---------------------------------------------------------------------------

def cmd_deploy(a, c):
    if a.prebuilt:
        os.makedirs(os.path.join(REPO, DIST), exist_ok=True)
        for j in ("mutation-tools.jar", "tla2tools.jar"):
            shutil.copy2(os.path.join(a.prebuilt, j), os.path.join(REPO, DIST, j))
    elif not a.skip_build:
        log("building the engine (scripts/build_engine.sh)")
        r = subprocess.run(["bash", os.path.join(REPO, "scripts/build_engine.sh")], cwd=REPO)
        if r.returncode:
            sys.exit("engine build failed; fix it or use --prebuilt DIR (with mutation-tools.jar and tla2tools.jar)")
    missing = [j for j in jars() if not os.path.exists(j)]
    if missing:
        sys.exit(f"missing jars: {missing}")
    commit = subprocess.run(["git", "-C", REPO, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    dirty = subprocess.run(["git", "-C", REPO, "status", "--porcelain"], capture_output=True, text=True).stdout.strip()

    def one(h):
        r = h.sh(f"mkdir -p {shlex.quote(h.root)}/repo {shlex.quote(h.root)}/work")
        if r.returncode:
            return h, None, f"mkdir failed: {r.stderr.strip()}"
        r = h.push(REPO + "/", h.root + "/repo/", delete=True, excludes=SYNC_EXCLUDES)
        if r.returncode:
            return h, None, f"rsync failed: {r.stderr.strip()}"
        r = h.sh("java -version 2>&1 | head -1; python3 --version; nproc")
        if r.returncode:
            return h, None, f"check failed: {r.stderr.strip()}"
        lines = r.stdout.strip().split("\n")
        return h, int(lines[-1]), " | ".join(lines[:-1])

    worker_slots = {}
    with ThreadPoolExecutor(16) as ex:
        for h, cores, info in ex.map(one, c["hosts"]):
            if cores is None:
                sys.exit(f"{h.name}: {info}")
            slots = h.slots or cores
            worker_slots[h.name] = slots
            log(f"{h.name}: {info}; {cores} cores, {slots} slots")
    c["worker_slots"] = worker_slots
    c["deployed"] = {"commit": commit, "dirty": bool(dirty), "at": time.strftime("%Y-%m-%dT%H:%M:%S%z")}
    save_cluster(a.cluster, c)
    log(f"deployed {commit[:12]}{' (with uncommitted changes)' if dirty else ''} to {len(c['hosts'])} worker(s), "
        f"{sum(worker_slots.values())} slots")


def require_deployed(c):
    if "worker_slots" not in c:
        sys.exit("run `master.py deploy` first")


# ---------------------------------------------------------------------------
# plan
# ---------------------------------------------------------------------------

def list_sites(spec, out):
    cp = os.pathsep.join(jars())
    argv = ["java", "-Xmx2g", "-cp", cp, "tlc2.tool.TransformingTLC"] + spec.get("operators", "--all-operators").split() + [
        "--run-campaign", "--list-sites", out, "-config", spec["cfg"], spec["tla"][:-4]]
    r = subprocess.run(argv, cwd=REPO, capture_output=True, text=True)
    if r.returncode or not os.path.exists(out):
        raise RuntimeError(f"{spec['name']}: site listing failed:\n{r.stdout[-2000:]}\n{r.stderr[-2000:]}")
    with open(out, newline="") as f:
        return list(csv.DictReader(f))


def cmd_plan(a, c):
    require_deployed(c)
    rd = run_dir(c, a.run_id)
    if os.path.exists(os.path.join(rd, "plan.json")) and not a.force:
        sys.exit(f"{rd}/plan.json exists (use --force to re-plan; this discards the run state)")
    corpus = load_corpus(a.corpus)
    names = a.only or list(corpus)
    unknown = [n for n in names if n not in corpus]
    if unknown:
        sys.exit(f"unknown specs: {unknown}")
    os.makedirs(os.path.join(rd, "sites"), exist_ok=True)
    total_slots = sum(c["worker_slots"].values())
    with ThreadPoolExecutor(os.cpu_count() or 4) as ex:
        sites = dict(zip(names, ex.map(lambda n: list_sites(corpus[n], os.path.join(rd, "sites", f"{n}.csv")), names)))
    # Most expensive specs first: per-mutant timeout, then number of mutants.
    order = sorted(names, key=lambda n: (-corpus[n].get("timeout_seconds", 60), -len(sites[n])))
    plan = {"run_id": a.run_id, "created": time.strftime("%Y-%m-%dT%H:%M:%S%z"), "deployed": c.get("deployed"),
            "corpus": os.path.relpath(a.corpus, REPO), "total_slots": total_slots, "min_batch": a.min_batch,
            "heap_mb": c["heap_mb"], "specs": OrderedDict(), "batches": []}
    for n in order:
        rows = sites[n]
        if not rows:
            continue
        size = a.batch_size or max(a.min_batch, math.ceil(len(rows) / total_slots))
        k = math.ceil(len(rows) / size)
        groups = [rows[i::k] for i in range(k)]
        plan["specs"][n] = {"mutants": len(rows), "batch_size": size, "batches": k}
        for i, g in enumerate(groups):
            bid = f"{n}/b{i:04d}"
            bd = os.path.join(rd, "batches", bid)
            os.makedirs(bd, exist_ok=True)
            with open(os.path.join(bd, "sites.csv"), "w", newline="") as f:
                w = csv.DictWriter(f, fieldnames=list(g[0].keys()))
                w.writeheader()
                w.writerows(g)
            plan["batches"].append({"id": bid, "spec": n, "sites": len(g)})
    with open(os.path.join(rd, "plan.json"), "w") as f:
        json.dump(plan, f, indent=1)
    if os.path.exists(os.path.join(rd, "state.json")):
        os.remove(os.path.join(rd, "state.json"))
    print(f"{'spec':28s} {'mutants':>8s} {'batch':>6s} {'batches':>8s}")
    for n, s in plan["specs"].items():
        print(f"{n:28s} {s['mutants']:8d} {s['batch_size']:6d} {s['batches']:8d}")
    print(f"total: {sum(s['mutants'] for s in plan['specs'].values())} mutants in {len(plan['batches'])} batches "
          f"for {total_slots} slots; plan in {rd}/plan.json")


# ---------------------------------------------------------------------------
# run (queue-based dispatch)
# ---------------------------------------------------------------------------

class State:
    def __init__(self, path, plan):
        self.path = path
        self.lock = threading.Lock()
        self.s = {}
        if os.path.exists(path):
            with open(path) as f:
                self.s = json.load(f)
        for b in plan["batches"]:
            self.s.setdefault(b["id"], {"status": "pending", "attempts": 0})
        for v in self.s.values():  # interrupted runs: running batches start again
            if v["status"] == "running":
                v["status"] = "pending"
        self.save()

    def save(self):
        tmp = self.path + ".tmp"
        with open(tmp, "w") as f:
            json.dump(self.s, f, indent=1)
        os.replace(tmp, self.path)

    def take(self, order):
        with self.lock:
            for bid in order:
                if self.s[bid]["status"] == "pending":
                    self.s[bid].update(status="running", started=time.time())
                    self.s[bid]["attempts"] += 1
                    self.save()
                    return bid
            return None

    def update(self, bid, **kw):
        with self.lock:
            self.s[bid].update(kw)
            self.save()

    def counts(self):
        with self.lock:
            return Counter(v["status"] for v in self.s.values())


class HostDown(Exception):
    """The worker cannot be reached; the batch did not start there."""


def run_one(c, h, rd, run_id, bid, spec, heap):
    """Run batch `bid` on host h; returns (ok, info). Raises HostDown if h is unreachable."""
    remote = f"{h.root}/work/{run_id}/{bid}"
    local = os.path.join(rd, "batches", bid)
    q = shlex.quote
    r = h.sh(f"rm -rf {q(remote)} && mkdir -p {q(remote)}")
    if r.returncode == 255 and not h.local:  # ssh itself failed
        raise HostDown(r.stderr.strip())
    if r.returncode:
        return False, f"mkdir: {r.stderr.strip()}"
    r = h.push(os.path.join(local, "sites.csv"), remote + "/sites.csv")
    if r.returncode:
        return False, f"push: {r.stderr.strip()}"
    cmd = (f"cd {q(h.root)}/repo && python3 cloudlab/run_batch.py --spec {q(spec)} --sites {q(remote)}/sites.csv "
           f"--out {q(remote)} --heap {heap} > {q(remote)}/batch.log 2>&1")
    rc = h.sh(cmd).returncode
    if os.path.exists(os.path.join(local, "result")):
        shutil.rmtree(os.path.join(local, "result"))
    r = h.pull(remote + "/", os.path.join(local, "result") + "/")
    if r.returncode:
        return False, f"pull: {r.stderr.strip()}"
    try:
        with open(os.path.join(local, "result", "batch.json")) as f:
            summary = json.load(f)
    except (OSError, ValueError):
        return False, f"no batch.json (run_batch exit {rc}; see {local}/result/batch.log)"
    if rc or not summary.get("ok"):
        return False, summary.get("error", f"run_batch exit {rc}")
    h.sh(f"rm -rf {q(remote)}")
    errs = summary.get("follow_up_errors") or []
    return True, ("follow-up errors: " + ",".join(errs)) if errs else ""


def cmd_run(a, c):
    require_deployed(c)
    rd = run_dir(c, a.run_id)
    with open(os.path.join(rd, "plan.json")) as f:
        plan = json.load(f)
    st = State(os.path.join(rd, "state.json"), plan)
    order = [b["id"] for b in plan["batches"]]
    spec_of = {b["id"]: b["spec"] for b in plan["batches"]}
    total = len(order)
    heap = plan.get("heap_mb", c["heap_mb"])
    stop = threading.Event()

    def slot(h):
        while not stop.is_set():
            bid = st.take(order)
            if bid is None:
                return
            t0 = time.time()
            try:
                ok, info = run_one(c, h, rd, a.run_id, bid, spec_of[bid], heap)
            except HostDown as e:
                st.update(bid, status="pending", attempts=st.s[bid]["attempts"] - 1)
                log(f"{h.name} unreachable ({e}); its slot stops, {bid} goes back to the queue")
                return
            except Exception as e:  # noqa: BLE001 -- any failure is retried
                ok, info = False, f"{type(e).__name__}: {e}"
            secs = round(time.time() - t0)
            attempts = st.s[bid]["attempts"]
            if ok:
                st.update(bid, status="done", host=h.name, secs=secs, note=info, finished=time.time())
            else:
                st.update(bid, status="failed" if attempts > a.retries else "pending", host=h.name, secs=secs,
                          error=info)
            n = st.counts()
            log(f"[{n['done']}/{total} done, {n['failed']} failed] {bid} on {h.name}: "
                f"{'ok' if ok else 'FAILED'} {secs}s {info}")

    pending = st.counts()["pending"]
    threads = []
    for h in c["hosts"]:
        for _ in range(c["worker_slots"].get(h.name, 1)):
            t = threading.Thread(target=slot, args=(h,), daemon=True)
            t.start()
            threads.append(t)
    log(f"dispatching {pending} pending batch(es) to {len(threads)} slots on {len(c['hosts'])} worker(s)")
    try:
        while any(t.is_alive() for t in threads):
            time.sleep(2)
    except KeyboardInterrupt:
        stop.set()
        log("interrupted: running batches finish in the background on the workers but are re-run on resume")
        sys.exit(130)
    n = st.counts()
    log(f"finished: {n['done']} done, {n['failed']} failed, {n['pending']} pending")
    if n["failed"]:
        log("failed batches: re-run with `master.py run --retry-failed`, or inspect batches/<spec>/<b>/result/")


def cmd_status(a, c):
    rd = run_dir(c, a.run_id)
    with open(os.path.join(rd, "plan.json")) as f:
        plan = json.load(f)
    path = os.path.join(rd, "state.json")
    s = json.load(open(path)) if os.path.exists(path) else {}
    per = OrderedDict((n, Counter()) for n in plan["specs"])
    secs = []
    for b in plan["batches"]:
        v = s.get(b["id"], {"status": "pending"})
        per[b["spec"]][v["status"]] += 1
        if v["status"] == "done":
            secs.append(v.get("secs", 0))
    print(f"{'spec':28s} {'batches':>8s} {'done':>6s} {'running':>8s} {'pending':>8s} {'failed':>7s}")
    tot = Counter()
    for n, cnt in per.items():
        tot.update(cnt)
        print(f"{n:28s} {plan['specs'][n]['batches']:8d} {cnt['done']:6d} {cnt['running']:8d} {cnt['pending']:8d} "
              f"{cnt['failed']:7d}")
    print(f"{'total':28s} {len(plan['batches']):8d} {tot['done']:6d} {tot['running']:8d} {tot['pending']:8d} "
          f"{tot['failed']:7d}")
    if secs and (tot["pending"] + tot["running"]):
        eta = (tot["pending"] + tot["running"]) * (sum(secs) / len(secs)) / max(1, plan["total_slots"])
        print(f"rough ETA: {eta / 3600:.1f} h (mean batch {sum(secs) / len(secs):.0f} s over {plan['total_slots']} slots; "
              f"expensive specs run first, so this is pessimistic)")
    for bid, v in s.items():
        if v["status"] == "failed":
            print(f"FAILED {bid} ({v.get('host')}): {v.get('error')}")


# ---------------------------------------------------------------------------
# calibrate
# ---------------------------------------------------------------------------

def cmd_calibrate(a, c):
    require_deployed(c)
    corpus = load_corpus(a.corpus)
    names = a.only or list(corpus)
    rd = os.path.join(run_dir(c, a.run_id), "calibration")
    os.makedirs(rd, exist_ok=True)
    hosts = [h for h in c["hosts"] for _ in range(c["worker_slots"].get(h.name, 1))]
    q = shlex.quote

    def one(i_name):
        i, name = i_name
        h = hosts[i % len(hosts)]
        remote = f"{h.root}/work/{a.run_id}-calibration/{name}"
        h.sh(f"rm -rf {q(remote)} && mkdir -p {q(remote)}")
        h.sh(f"cd {q(h.root)}/repo && python3 cloudlab/run_batch.py --calibrate --spec {q(name)} --out {q(remote)} "
             f"--heap {c['heap_mb']} > {q(remote)}/calibrate.log 2>&1")
        h.pull(remote + "/", os.path.join(rd, name) + "/")
        try:
            return json.load(open(os.path.join(rd, name, "calibration.json")))
        except (OSError, ValueError):
            return {"spec": name, "error": "no calibration.json"}

    with ThreadPoolExecutor(len(hosts)) as ex:
        res = list(ex.map(one, enumerate(names)))
    print(f"{'spec':28s} {'timeout':>8s} {'init s':>8s} {'states':>10s} {'large s':>8s} {'states':>10s}  warning")
    rows = []
    for r in res:
        t = r.get("timeout_seconds", 60)
        init, large = r.get("init", {}), r.get("large", {})
        warn = []
        if r.get("error") or init.get("exit"):
            warn.append(r.get("error") or f"baseline exit {init.get('exit')}")
        if init.get("secs", 0) > t / 3:
            warn.append(f"baseline > 1/3 of the {t}s timeout")
        if large and large.get("secs", 0) > max(900, 3 * t) / 3:
            warn.append(f"larger config > 1/3 of its {max(900, 3 * t)}s timeout")
        print(f"{r['spec']:28s} {t:8d} {init.get('secs', ''):>8} {str(init.get('distinct', '')):>10s} "
              f"{large.get('secs', ''):>8} {str(large.get('distinct', '')):>10s}  {'; '.join(warn)}")
        rows.append({"spec": r["spec"], "timeout": t, "init_secs": init.get("secs"), "init_states": init.get("distinct"),
                     "large_secs": large.get("secs"), "large_states": large.get("distinct"), "warning": "; ".join(warn)})
    with open(os.path.join(rd, "calibration.csv"), "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)
    print(f"written to {rd}/calibration.csv; raise `timeout_seconds` in configs/corpus.json for flagged specs, "
          f"commit, and re-deploy before planning the run")


# ---------------------------------------------------------------------------
# merge
# ---------------------------------------------------------------------------

def merge_csvs(paths, out):
    header, rows = [], []
    for p in paths:
        with open(p, newline="") as f:
            r = csv.DictReader(f)
            for h in r.fieldnames or []:
                if h not in header:
                    header.append(h)
            rows.extend(r)
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=header, extrasaction="ignore")
        w.writeheader()
        w.writerows(rows)
    return rows


def merge_meta(paths, out):
    metas = [json.load(open(p)) for p in paths]
    m = json.loads(json.dumps(metas[0]))
    for k in ("mutants_run", "wall_seconds"):
        if k in m:
            m[k] = sum(x.get(k) or 0 for x in metas)
    if isinstance(m.get("selected_sites"), int):
        m["selected_sites"] = sum(x.get("selected_sites") or 0 for x in metas)
    if isinstance(m.get("regions"), dict):
        tot = Counter()
        for x in metas:
            tot.update(x.get("regions") or {})
        m["regions"] = dict(tot)
    if isinstance(m.get("oracle_freeze"), dict):
        m["oracle_freeze"]["mutants_frozen"] = sum((x.get("oracle_freeze") or {}).get("mutants_frozen", 0) for x in metas)
        statuses = sorted({(x.get("oracle_freeze") or {}).get("status", "") for x in metas})
        m["oracle_freeze"]["status"] = statuses[0] if len(statuses) == 1 else "; ".join(statuses)
    m["batches"] = len(metas)
    with open(out, "w") as f:
        json.dump(m, f, indent=1)


def cmd_merge(a, c):
    rd = run_dir(c, a.run_id)
    with open(os.path.join(rd, "plan.json")) as f:
        plan = json.load(f)
    s = json.load(open(os.path.join(rd, "state.json"))) if os.path.exists(os.path.join(rd, "state.json")) else {}
    out_root = os.path.join(rd, "merged")
    if os.path.exists(out_root):
        shutil.rmtree(out_root)
    os.makedirs(out_root)
    problems = []
    by_spec = OrderedDict()
    for b in plan["batches"]:
        by_spec.setdefault(b["spec"], []).append(b["id"])
    for name, bids in by_spec.items():
        done = [bid for bid in bids if s.get(bid, {}).get("status") == "done"]
        if len(done) < len(bids):
            problems.append(f"{name}: {len(bids) - len(done)} of {len(bids)} batches not done")
            if not a.allow_partial:
                continue
        if not done:
            continue
        dirs = [os.path.join(rd, "batches", bid, "result", "run", name) for bid in done]
        out = os.path.join(out_root, name)
        files = OrderedDict()
        for d in dirs:
            for base, _, fs in os.walk(d):
                for f in fs:
                    rel = os.path.relpath(os.path.join(base, f), d)
                    files.setdefault(rel, []).append(os.path.join(base, f))
        for rel, paths in files.items():
            dst = os.path.join(out, rel)
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            if rel.endswith(".csv"):
                merge_csvs(paths, dst)
            elif rel.endswith(".meta.json"):
                merge_meta(paths, dst)
            elif rel == "witness.baseline.json":
                contents = {open(p).read() for p in paths}
                if len(contents) > 1:
                    problems.append(f"{name}: witness baselines differ between batches")
                shutil.copy2(paths[0], dst)
            elif rel.endswith(".log"):
                with open(dst, "w") as o:
                    for p, bid in zip(paths, done):
                        o.write(f"===== {bid} =====\n")
                        o.write(open(p, errors="replace").read())
        # completeness: every planned site exactly once
        planned = set()
        for bid in done:
            with open(os.path.join(rd, "batches", bid, "sites.csv"), newline="") as f:
                planned |= {(r["operator"], r["line"], r["index"]) for r in csv.DictReader(f)}
        got = Counter()
        with open(os.path.join(out, "campaign.csv"), newline="") as f:
            for r in csv.DictReader(f):
                got[(r["operator"], r["line"], r["index"])] += 1
        missing, dup = planned - set(got), [k for k, v in got.items() if v > 1]
        if missing or dup:
            problems.append(f"{name}: {len(missing)} planned site(s) missing, {len(dup)} duplicated")
        log(f"merged {name}: {len(done)} batch(es), {sum(got.values())} mutants")
    run_meta = {"run_id": a.run_id, "plan": {k: plan[k] for k in ("created", "deployed", "total_slots", "min_batch",
                                                                   "heap_mb")},
                "workers": [h.name for h in c["hosts"]], "worker_slots": c.get("worker_slots"),
                "merged_at": time.strftime("%Y-%m-%dT%H:%M:%S%z"), "problems": problems}
    with open(os.path.join(out_root, "run.json"), "w") as f:
        json.dump(run_meta, f, indent=1)
    for p in problems:
        log(f"PROBLEM: {p}")
    if problems and not a.allow_partial:
        sys.exit("merge incomplete; finish the run (or use --allow-partial)")
    r = subprocess.run([sys.executable, os.path.join(REPO, "scripts/evaluate.py"), "--corpus", a.corpus, "report",
                        out_root], cwd=REPO)
    log(f"report: {out_root}/report.md" if r.returncode == 0 else "report failed")


# ---------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cluster", default=DEFAULT_CLUSTER)
    ap.add_argument("--corpus", default=os.path.join(REPO, "configs/corpus.json"))
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("deploy", help="build the engine and copy the tree to every worker")
    p.add_argument("--prebuilt", help="directory with mutation-tools.jar and tla2tools.jar (skips the build)")
    p.add_argument("--skip-build", action="store_true", help="use the jars already in dist/")
    p = sub.add_parser("calibrate", help="model-check every baseline once on the workers")
    p.add_argument("run_id"); p.add_argument("--only", nargs="*")
    p = sub.add_parser("plan", help="enumerate sites and split them into batches")
    p.add_argument("run_id"); p.add_argument("--only", nargs="*")
    p.add_argument("--min-batch", type=int, default=8,
                   help="minimum mutants per batch (each batch re-runs the spec's baselines)")
    p.add_argument("--batch-size", type=int, help="fixed mutants per batch (overrides the automatic size)")
    p.add_argument("--force", action="store_true")
    p = sub.add_parser("run", help="dispatch the batches and collect the results (resumable)")
    p.add_argument("run_id"); p.add_argument("--retries", type=int, default=2)
    p.add_argument("--retry-failed", action="store_true", help="also re-run batches that failed earlier")
    p = sub.add_parser("status", help="progress per spec")
    p.add_argument("run_id")
    p = sub.add_parser("merge", help="merge the batches per spec, check completeness, write the report")
    p.add_argument("run_id"); p.add_argument("--allow-partial", action="store_true")
    a = ap.parse_args()
    c = load_cluster(a.cluster)
    if a.cmd == "run" and a.retry_failed:
        path = os.path.join(run_dir(c, a.run_id), "state.json")
        if os.path.exists(path):
            s = json.load(open(path))
            for v in s.values():
                if v["status"] == "failed":
                    v.update(status="pending", attempts=0)
            json.dump(s, open(path, "w"), indent=1)
    {"deploy": cmd_deploy, "calibrate": cmd_calibrate, "plan": cmd_plan, "run": cmd_run, "status": cmd_status,
     "merge": cmd_merge}[a.cmd](a, c)


if __name__ == "__main__":
    main()
