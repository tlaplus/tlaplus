#!/usr/bin/env bash
# Batch mutation-testing campaign driver.
#
# Runs a mutation campaign for every spec in a corpus manifest (JSON) and writes
# a reproducible, timestamped run directory containing per-spec CSVs, logs, and
# provenance metadata.
#
# Usage:
#   scripts/run_campaign_corpus.sh [corpus.json] [--only NAME] [--out-root DIR]
#                                  [--run-id ID] [--workers N] [--follow-up]
#
# Defaults:
#   corpus.json  -> configs/corpus.json
#   --out-root   -> results
#   --run-id     -> <date>_<git sha>
#   --workers    -> 1   (TLC workers per mutant; fixed so verdicts and state
#                        counts are deterministic and timeouts comparable)
#   --jobs       -> 1   (specs run in parallel, each in its own JVM; largest
#                        state spaces first)
#   --follow-up  -> after the campaigns, run the evaluation follow-up passes
#                   (scripts/evaluate.py timeouts + survivors + killvec) and write
#                   <run dir>/report.md  (see EVALUATION.md)
#
# Each mutant is checked with the same TLC arguments as the baseline; the engine
# first model-checks the unmutated spec and aborts the spec's campaign if that
# baseline is not clean. Per-spec outputs: campaign.csv (+ .meta.json with the
# baseline state count, per-operator site counts and site regions), stdout/stderr
# logs, metadata.json. run.json records the host, CPU, Java and git provenance.
#
# Build first with scripts/build_engine.sh.
# Requires Java 11 (see /memories/repo or DEVELOPING.md). The script auto-selects
# JDK 11 via /usr/libexec/java_home when available; override with JAVA_HOME.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

CORPUS="configs/corpus.json"
OUT_ROOT="results"
ONLY=""
RUN_ID_OVERRIDE=""
WORKERS=1
FOLLOW_UP=false
JOBS=1

# --- parse args -------------------------------------------------------------
POSITIONAL=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --only)      ONLY="$2"; shift 2 ;;
    --out-root)  OUT_ROOT="$2"; shift 2 ;;
    --run-id)    RUN_ID_OVERRIDE="$2"; shift 2 ;;
    --workers)   WORKERS="$2"; shift 2 ;;
    --follow-up) FOLLOW_UP=true; shift ;;
    --jobs)      JOBS="$2"; shift 2 ;;
    -h|--help)   grep '^#' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *)           POSITIONAL+=("$1"); shift ;;
  esac
done
[[ ${#POSITIONAL[@]} -gt 0 ]] && CORPUS="${POSITIONAL[0]}"

[[ -f "$CORPUS" ]] || { echo "error: corpus manifest not found: $CORPUS" >&2; exit 1; }

# --- select Java 11 ---------------------------------------------------------
if [[ -z "${JAVA_HOME:-}" ]] && command -v /usr/libexec/java_home >/dev/null 2>&1; then
  if J11="$(/usr/libexec/java_home -v 11 2>/dev/null)"; then export JAVA_HOME="$J11"; fi
fi
JAVA="${JAVA_HOME:+$JAVA_HOME/bin/}java"
# Per-JVM heap cap so parallel jobs cannot exhaust memory (override via MT_JAVA_OPTS).
export MT_JAVA_OPTS="${MT_JAVA_OPTS:--Xmx2500m}"
JVER="$("$JAVA" -version 2>&1 | head -1)"
case "$JVER" in
  *\"11.*) : ;;
  *) echo "warning: expected Java 11, got: $JVER (set JAVA_HOME to a JDK 11)" >&2 ;;
esac

JAR="tlatools/org.lamport.tlatools/dist/tla2tools.jar"
ENGINE_JAR="tlatools/org.lamport.tlatools/dist/mutation-tools.jar"
[[ -f "$JAR" && -f "$ENGINE_JAR" ]] || { echo "error: tools not built (run scripts/build_engine.sh)" >&2; exit 1; }
# Engine snapshot first: immune to IDE rebuilds of class/ during a long run, and
# it shadows any older engine classes inside tla2tools.jar.
CP="$ENGINE_JAR:$JAR"

# --- provenance -------------------------------------------------------------
GIT_SHA="$(git rev-parse --short HEAD 2>/dev/null || echo unknown)"
GIT_DIRTY=false
[[ -n "$(git status --porcelain 2>/dev/null)" ]] && GIT_DIRTY=true
DATE="$(date +%Y-%m-%d)"
STARTED_AT="$(date -u +%Y-%m-%dT%H:%M:%SZ)"
RUN_ID="${RUN_ID_OVERRIDE:-${DATE}_${GIT_SHA}}"
RUN_DIR="$OUT_ROOT/$RUN_ID"
mkdir -p "$RUN_DIR"

echo "Corpus:   $CORPUS"
echo "Run dir:  $RUN_DIR"
echo "Java:     $JVER"
echo "Git:      $GIT_SHA (dirty=$GIT_DIRTY)"
echo

# --- emit tab-separated (name, tla, cfg, operators) rows via python3 --------
read_corpus() {
  python3 - "$CORPUS" "$ONLY" <<'PY'
import json, sys
corpus, only = sys.argv[1], sys.argv[2]
with open(corpus) as f:
    data = json.load(f)
for s in data.get("specs", []):
    if only and s.get("name") != only:
        continue
    print("\t".join([s["name"], s["tla"], s["cfg"],
                     s.get("operators", "--all-operators"),
                     str(s.get("timeout_seconds", 0))]))
PY
}

TOTAL=0; FAILED=0
if [[ "$JOBS" -gt 1 && -z "$ONLY" ]]; then
  # Parallel mode: one child invocation per spec (largest baseline state space
  # first, from the "N distinct states" in each entry's notes), same run dir.
  echo "Parallel mode: $JOBS jobs"
  python3 - "$CORPUS" <<'PY' > "$RUN_DIR/.order"
import json, re, sys
specs = json.load(open(sys.argv[1]))["specs"]
def size(s):
    m = re.findall(r"([\d,]+) distinct states?", s.get("notes", ""))
    return max((int(x.replace(",", "")) for x in m), default=0)
for s in sorted(specs, key=size, reverse=True):
    print(s["name"])
PY
  set +e
  xargs -P "$JOBS" -I{} "$0" "$CORPUS" --only {} --run-id "$RUN_ID" --out-root "$OUT_ROOT" \
    --workers "$WORKERS" < "$RUN_DIR/.order" > "$RUN_DIR/parallel.log" 2>&1
  set -e
  TOTAL="$(wc -l < "$RUN_DIR/.order" | tr -d ' ')"
  FAILED="$(python3 -c "import json,glob,sys; print(sum(1 for p in glob.glob(sys.argv[1]+'/*/metadata.json') if json.load(open(p))['exit_code']!=0))" "$RUN_DIR")"
  grep -E '^>>>|Score|FAILED' "$RUN_DIR/parallel.log" || true
fi
while [[ "$JOBS" -le 1 || -n "$ONLY" ]] && IFS=$'\t' read -r NAME TLA CFG OPS TIMEOUT; do
  [[ -z "$NAME" ]] && continue
  TOTAL=$((TOTAL + 1))
  SPEC_DIR="$RUN_DIR/$NAME"
  mkdir -p "$SPEC_DIR"
  SPEC_ARG="${TLA%.tla}"   # TransformingTLC wants the module path without .tla
  TIMEOUT_ARGS=()
  [[ -n "$TIMEOUT" && "$TIMEOUT" != "0" ]] && TIMEOUT_ARGS=(--timeout "$TIMEOUT")
  echo ">>> [$NAME] $OPS  $TLA (cfg: $CFG${TIMEOUT:+, timeout: ${TIMEOUT}s})"

  META_DIR="$(mktemp -d "${TMPDIR:-/tmp}/mt-meta.XXXXXX")"
  set +e
  "$JAVA" $MT_JAVA_OPTS -cp "$CP" tlc2.tool.TransformingTLC \
    $OPS --run-campaign ${TIMEOUT_ARGS[@]+"${TIMEOUT_ARGS[@]}"} \
    --csv-out "$SPEC_DIR/campaign.csv" \
    -workers "$WORKERS" -noTE -metadir "$META_DIR" \
    -config "$CFG" "$SPEC_ARG" \
    >"$SPEC_DIR/stdout.log" 2>"$SPEC_DIR/stderr.log"
  RC=$?
  set -e
  rm -rf "$META_DIR"

  # extract the score line if present
  SCORE_LINE="$(grep -m1 'Score:' "$SPEC_DIR/stdout.log" 2>/dev/null || true)"

  ENDED_AT="$(date -u +%Y-%m-%dT%H:%M:%SZ)"
  python3 - "$SPEC_DIR/metadata.json" "$NAME" "$TLA" "$CFG" "$OPS" \
    "$GIT_SHA" "$GIT_DIRTY" "$STARTED_AT" "$ENDED_AT" "$RC" "$JVER" "$SCORE_LINE" <<'PY'
import json, sys
(out, name, tla, cfg, ops, sha, dirty, started, ended, rc, jver, score) = sys.argv[1:13]
json.dump({
    "spec": name, "tla": tla, "cfg": cfg, "operators": ops,
    "git_commit": sha, "git_dirty": (dirty == "true"),
    "started_at": started, "ended_at": ended,
    "exit_code": int(rc), "java": jver,
    "score_line": score.strip(),
    "csv": "campaign.csv", "stdout": "stdout.log", "stderr": "stderr.log",
}, open(out, "w"), indent=2)
PY

  if [[ $RC -ne 0 ]]; then
    FAILED=$((FAILED + 1))
    echo "    FAILED (exit $RC) — see $SPEC_DIR/stderr.log"
  else
    echo "    ${SCORE_LINE:-done}  -> $SPEC_DIR/campaign.csv"
  fi
done < <(read_corpus)

# --- run-level metadata -----------------------------------------------------
python3 - "$RUN_DIR/run.json" "$RUN_ID" "$CORPUS" "$GIT_SHA" "$GIT_DIRTY" \
  "$STARTED_AT" "$JVER" "$TOTAL" "$FAILED" "$WORKERS" <<'PY'
import json, os, platform, subprocess, sys
(out, rid, corpus, sha, dirty, started, jver, total, failed, workers) = sys.argv[1:11]
def sh(*cmd):
    try:
        return subprocess.check_output(cmd, text=True, stderr=subprocess.DEVNULL).strip()
    except Exception:
        return None
json.dump({
    "run_id": rid, "corpus": corpus,
    "git_commit": sha, "git_dirty": (dirty == "true"),
    "started_at": started, "java": jver, "tlc_workers": int(workers),
    "host": {"platform": platform.platform(), "machine": platform.machine(),
             "cpu": sh("sysctl", "-n", "machdep.cpu.brand_string") or platform.processor(),
             "cpus": os.cpu_count(),
             "memory_bytes": sh("sysctl", "-n", "hw.memsize"),
             "load_avg_at_end": os.getloadavg()},
    "specs_total": int(total), "specs_failed": int(failed),
}, open(out, "w"), indent=2)
PY

if $FOLLOW_UP; then
  echo
  echo "Follow-up passes (EVALUATION.md): timeout re-runs, survivor state diff / witnesses / larger bound, kill vectors"
  python3 scripts/evaluate.py --corpus "$CORPUS" timeouts "$RUN_DIR" ${ONLY_ARGS[@]+"${ONLY_ARGS[@]}"}
  ONLY_ARGS=()
  [[ -n "$ONLY" ]] && ONLY_ARGS=(--only "$ONLY")
  python3 scripts/evaluate.py --corpus "$CORPUS" survivors "$RUN_DIR" ${ONLY_ARGS[@]+"${ONLY_ARGS[@]}"}
  python3 scripts/evaluate.py --corpus "$CORPUS" killvec "$RUN_DIR" ${ONLY_ARGS[@]+"${ONLY_ARGS[@]}"}
  python3 scripts/evaluate.py --corpus "$CORPUS" report "$RUN_DIR" ${ONLY_ARGS[@]+"${ONLY_ARGS[@]}"}
fi

echo
echo "Done. $((TOTAL - FAILED))/$TOTAL specs completed. Run dir: $RUN_DIR"
[[ $FAILED -eq 0 ]] || exit 1
