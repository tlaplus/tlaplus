#!/usr/bin/env bash
# Build the mutation-testing tool and snapshot it into dist/mutation-tools.jar.
#
# Usage: scripts/build_engine.sh
#
# Why a snapshot jar: IDEs (e.g. the VS Code Java extension / Eclipse JDT) also
# compile into tlatools/org.lamport.tlatools/class/, with a different compiler,
# and can overwrite ant's class files while a long campaign is running, which
# breaks the running JVM (NoSuchMethodError / NoClassDefFoundError on synthetic
# accessors). This script compiles into a private directory and the campaign
# scripts load the engine from the resulting jar, which only this script writes.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TOOLS="$REPO_ROOT/tlatools/org.lamport.tlatools"

if [[ -z "${JAVA_HOME:-}" ]] && command -v /usr/libexec/java_home >/dev/null 2>&1; then
  if J11="$(/usr/libexec/java_home -v 11 2>/dev/null)"; then export JAVA_HOME="$J11"; fi
fi

cd "$TOOLS"
# Compile into a private directory (git-ignored target/) that IDE builders do not
# touch; ant properties given with -D override project.properties.
PRIVATE=target/mt-class
ant -f customBuild.xml -Dclass.dir="$PRIVATE" -Dtest.class.dir=target/mt-test-class compile
# tla2tools.jar (plain TLC) is only built when missing.
[[ -f dist/tla2tools.jar ]] || { ant -f customBuild.xml compile && ant -f customBuild.xml dist; }

JAR_BIN="${JAVA_HOME:+$JAVA_HOME/bin/}jar"
# Write to a temporary file and rename: JVMs that are still running keep reading
# the old (unlinked) jar instead of a file rewritten under them.
"$JAR_BIN" cf dist/mutation-tools.jar.tmp -C "$PRIVATE" .

for c in tlc2/tool/MutationEngine.class tlc2/tool/TransformingTLC.class \
         tlc2/tool/impl/SiteRegions.class tlc2/tool/impl/StateFingerprintCollector.class; do
  unzip -l dist/mutation-tools.jar.tmp "$c" >/dev/null || { echo "error: $c missing from snapshot" >&2; exit 1; }
done
mv -f dist/mutation-tools.jar.tmp dist/mutation-tools.jar
echo "Built $TOOLS/dist/mutation-tools.jar"
