# Ewd998: source

- **Upstream:** https://github.com/tlaplus/Examples/blob/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications/ewd998/EWD998.tla (tlaplus/Examples @ `59fd4c8af`, 2026-12-14).
- **Imported:** 2026-12-21 (re-import replacing the earlier copy from tlaplus/tlaplus `test-model` / `general/performance`).
- **License:** tlaplus/Examples: MIT. Vendored CommunityModules: MIT. Vendored tlaplus/tlapm library modules: see the tlapm `LICENSE`.

## Files

| module | source |
|---|---|
| `AsyncTerminationDetection.tla` | tlaplus/Examples@59fd4c8 specifications/ewd998/AsyncTerminationDetection.tla |
| `EWD998.tla` | tlaplus/Examples@59fd4c8 specifications/ewd998/EWD998.tla |
| `Folds.tla` | tlaplus/Examples@59fd4c8 specifications/ewd998/Folds.tla |
| `Functions.tla` | tlaplus/CommunityModules@1208ecf modules/Functions.tla |
| `TLAPS.tla` | tlaplus/tlapm@bc735c3 library/TLAPS.tla |

All files are byte-identical to the source unless listed under Modifications.

## Modifications

Root module `EWD998.tla`:
- None to the module. Upstream `StateConstraint` bounds (counter/pending <= 3, token.q <= 9) are used as is: 6,876 states (previous snapshot bounds: 2,278).

Corpus config `input/external/Ewd998/EWD998.cfg` (and `input/external/Ewd998/EWD998_large.cfg`): written for the corpus (invariant-only oracle, model bounds); unchanged by the re-import.

Baseline (TLC, corpus config): pass, 6876 distinct states; large config: pass, 1520618 distinct states.
