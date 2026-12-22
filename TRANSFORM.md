# TLA+ Spec Transformer

Mutation testing infrastructure for TLA+ specifications. Enumerates operator-swap
mutation sites in a spec, runs TLC independently on each mutant, and reports kill/survive
rates. Also supports single-run all-sites mutation with optional file dump.

All commands are run from the repo root.

## Build

Two separate invocations are required to avoid a stale jar on macOS:

```bash
cd tlatools/org.lamport.tlatools
ant -f customBuild.xml clean compile && ant -f customBuild.xml dist
cd ../..
```

Output: `tlatools/org.lamport.tlatools/dist/tla2tools.jar`

## Mutation campaign (per-site)

Run TLC independently on each `\lor`↔`\land` swap site and report kill/survive rates:

```bash
java -cp tlatools/org.lamport.tlatools/dist/tla2tools.jar tlc2.tool.TransformingTLC \
  --swap-op '\lor' '\land' --run-campaign \
  -config input/TwoPhase.cfg input/TwoPhase
```

Add `--verbose` to see full TLC output for each site:

```bash
java -cp tlatools/org.lamport.tlatools/dist/tla2tools.jar tlc2.tool.TransformingTLC \
  --swap-op '\lor' '\land' --run-campaign --verbose \
  -config input/TwoPhase.cfg input/TwoPhase
```

Flags:
- `--swap-op '\lor' '\land'` — swap every `\lor` to `\land` (reverse to go the other direction)
- `--run-campaign` — enumerate all sites and run TLC per site; print summary at end
- `--verbose` — print full TLC output for each site (default: suppressed)

> **Shell quoting**: always use single-quoted `'\lor'` (one backslash). `'\\lor'` (two
> backslashes) does not match any operator and produces zero sites.

## All-sites single run with file output

Swap all `\lor` → `\land` at once, model-check, and write the mutated spec to a file:

```bash
java -cp tlatools/org.lamport.tlatools/dist/tla2tools.jar tlc2.tool.TransformingTLC \
  --swap-op '\lor' '\land' \
  --dump-transformed /tmp/TwoPhase_mutated.tla \
  -config input/TwoPhase.cfg input/TwoPhase.tla
```

- `--dump-transformed <path>` — write the text-transformed spec to a `.tla` file
- The spec argument may be given with or without `.tla`; missing parent directories of `<path>` are created

## Model check original spec

```bash
java -cp tlatools/org.lamport.tlatools/dist/tla2tools.jar tlc2.TLC \
  -config input/TwoPhase.cfg input/TwoPhase
```

A `.cfg` file with the same base name must exist alongside the `.tla` file.
