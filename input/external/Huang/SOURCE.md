# Huang: source

- **Upstream:** https://github.com/tlaplus/Examples/blob/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications/Huang/Huang.tla (tlaplus/Examples @ `59fd4c8af`, 2026-12-14).
- **Imported:** 2026-12-21 (re-import replacing the earlier copy from tlaplus/tlaplus `test-model` / `general/performance`).
- **License:** tlaplus/Examples: MIT. Vendored CommunityModules: MIT. Vendored tlaplus/tlapm library modules: see the tlapm `LICENSE`.

## Files

| module | source |
|---|---|
| `DyadicRationals.tla` | tlaplus/CommunityModules@1208ecf modules/DyadicRationals.tla |
| `FiniteSetsExt.tla` | tlaplus/CommunityModules@1208ecf modules/FiniteSetsExt.tla |
| `Folds.tla` | tlaplus/CommunityModules@1208ecf modules/Folds.tla |
| `Functions.tla` | tlaplus/CommunityModules@1208ecf modules/Functions.tla |
| `Huang.tla` | tlaplus/Examples@59fd4c8 specifications/Huang/Huang.tla |
| `SequencesExt.tla` | tlaplus/CommunityModules@1208ecf modules/SequencesExt.tla |

All files are byte-identical to the source unless listed under Modifications.

## Modifications

Root module `Huang.tla`:
- Appended `CorpusStateConstraint == \A p \in Procs : weight[p].den <= 7` and pointed `Huang.cfg` at it. Upstream `StateConstraint` was raised to `<= 8` (29,016 states vs 308); `Huang_large.cfg` uses upstream `StateConstraint`.

Corpus config `input/external/Huang/Huang.cfg` (and `input/external/Huang/Huang_large.cfg`): written for the corpus (invariant-only oracle, model bounds); removed `L = L`, `P1 = P1`, … lines (as above).

Baseline (TLC, corpus config): pass, 308 distinct states; large config: pass, 81256 distinct states.
