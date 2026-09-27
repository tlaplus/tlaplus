#!/usr/bin/env bash
# Batch mutation-testing campaign driver.
#
# Runs a mutation campaign for every spec in a corpus manifest (JSON) and writes
# a reproducible, timestamped run directory containing per-spec CSVs, logs, and
# provenance metadata.
#
# Usage:
#   scripts/run_campaign_corpus.sh [corpus.json] [--only NAME] [--out-root DIR]
#
# Defaults:
#   corpus.json  -> configs/corpus.json
#   --out-root   -> results
#
# Requires Java 11 (see /memories/repo or DEVELOPING.md). The script auto-selects
# JDK 11 via /usr/libexec/java_home when available; override with JAVA_HOME.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

CORPUS="configs/corpus.json"
OUT_ROOT="results"
ONLY=""

# --- parse args -------------------------------------------------------------
POSITIONAL=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --only)      ONLY="$2"; shift 2 ;;
    --out-root)  OUT_ROOT="$2"; shift 2 ;;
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
JVER="$("$JAVA" -version 2>&1 | head -1)"
case "$JVER" in
  *\"11.*) : ;;
  *) echo "warning: expected Java 11, got: $JVER (set JAVA_HOME to a JDK 11)" >&2 ;;
esac

JAR="tlatools/org.lamport.tlatools/dist/tla2tools.jar"
CLASSES="tlatools/org.lamport.tlatools/class"
[[ -f "$JAR" ]] || { echo "error: jar not built: $JAR (run the ant build first)" >&2; exit 1; }
CP="$JAR:$CLASSES"

# --- provenance -------------------------------------------------------------
GIT_SHA="$(git rev-parse --short HEAD 2>/dev/null || echo unknown)"
GIT_DIRTY=false
[[ -n "$(git status --porcelain 2>/dev/null)" ]] && GIT_DIRTY=true
DATE="$(date +%Y-%m-%d)"
STARTED_AT="$(date -u +%Y-%m-%dT%H:%M:%SZ)"
RUN_ID="${DATE}_${GIT_SHA}"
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
while IFS=$'\t' read -r NAME TLA CFG OPS TIMEOUT; do
  [[ -z "$NAME" ]] && continue
  TOTAL=$((TOTAL + 1))
  SPEC_DIR="$RUN_DIR/$NAME"
  mkdir -p "$SPEC_DIR"
  SPEC_ARG="${TLA%.tla}"   # TransformingTLC wants the module path without .tla
  TIMEOUT_ARGS=()
  [[ -n "$TIMEOUT" && "$TIMEOUT" != "0" ]] && TIMEOUT_ARGS=(--timeout "$TIMEOUT")
  echo ">>> [$NAME] $OPS  $TLA (cfg: $CFG${TIMEOUT:+, timeout: ${TIMEOUT}s})"

  set +e
  "$JAVA" -cp "$CP" tlc2.tool.TransformingTLC \
    $OPS --run-campaign ${TIMEOUT_ARGS[@]+"${TIMEOUT_ARGS[@]}"} \
    --csv-out "$SPEC_DIR/campaign.csv" \
    -config "$CFG" "$SPEC_ARG" \
    >"$SPEC_DIR/stdout.log" 2>"$SPEC_DIR/stderr.log"
  RC=$?
  set -e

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
  "$STARTED_AT" "$JVER" "$TOTAL" "$FAILED" <<'PY'
import json, sys
(out, rid, corpus, sha, dirty, started, jver, total, failed) = sys.argv[1:10]
json.dump({
    "run_id": rid, "corpus": corpus,
    "git_commit": sha, "git_dirty": (dirty == "true"),
    "started_at": started, "java": jver,
    "specs_total": int(total), "specs_failed": int(failed),
}, open(out, "w"), indent=2)
PY

echo
echo "Done. $((TOTAL - FAILED))/$TOTAL specs completed. Run dir: $RUN_DIR"
[[ $FAILED -eq 0 ]] || exit 1
