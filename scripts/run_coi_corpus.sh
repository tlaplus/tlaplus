#!/usr/bin/env bash
# One-off driver: run a COI-only mutation campaign for every corpus spec into
# results/<date>_coi/<name>/campaign.csv, mirroring run_campaign_corpus.sh's
# layout so the CSVs can be merged with an existing --all-operators run.
set -euo pipefail
cd "$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

if [[ -z "${JAVA_HOME:-}" ]] && command -v /usr/libexec/java_home >/dev/null 2>&1; then
  JAVA_HOME="$(/usr/libexec/java_home -v 11 2>/dev/null)"; export JAVA_HOME
fi
JAVA="${JAVA_HOME:+$JAVA_HOME/bin/}java"
CP="tlatools/org.lamport.tlatools/dist/mutation-tools.jar:tlatools/org.lamport.tlatools/dist/tla2tools.jar"  # build with scripts/build_engine.sh
OUT="results/$(date +%Y-%m-%d)_coi"
mkdir -p "$OUT"

while IFS=$'\t' read -r NAME TLA CFG TIMEOUT; do
  [[ -z "$NAME" ]] && continue
  mkdir -p "$OUT/$NAME"
  ARG="${TLA%.tla}"
  TA=(); [[ -n "$TIMEOUT" && "$TIMEOUT" != "0" ]] && TA=(--timeout "$TIMEOUT")
  echo ">>> [$NAME] --coi $TLA"
  "$JAVA" -cp "$CP" tlc2.tool.TransformingTLC --coi --run-campaign \
    ${TA[@]+"${TA[@]}"} --csv-out "$OUT/$NAME/campaign.csv" \
    -config "$CFG" "$ARG" >"$OUT/$NAME/stdout.log" 2>"$OUT/$NAME/stderr.log" || \
    echo "    (exit $?) see $OUT/$NAME/stderr.log"
  echo "    $(grep -m1 'Score:' "$OUT/$NAME/stdout.log" 2>/dev/null || echo done)"
done < <(python3 - <<'PY'
import json
for s in json.load(open("configs/corpus.json"))["specs"]:
    print("\t".join([s["name"], s["tla"], s["cfg"], str(s.get("timeout_seconds",0))]))
PY
)
echo "COI corpus run complete: $OUT"
