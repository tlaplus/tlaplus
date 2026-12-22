# Ewd998ChanID: source

- **Upstream:** https://github.com/tlaplus/Examples/blob/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications/ewd998/EWD998ChanID.tla (tlaplus/Examples @ `59fd4c8af`, 2026-12-14).
- **Imported:** 2026-12-21 (re-import replacing the earlier copy from tlaplus/tlaplus `test-model` / `general/performance`).
- **License:** tlaplus/Examples: MIT. Vendored CommunityModules: MIT. Vendored tlaplus/tlapm library modules: see the tlapm `LICENSE`.

## Files

| module | source |
|---|---|
| `AsyncTerminationDetection.tla` | tlaplus/Examples@59fd4c8 specifications/ewd998/AsyncTerminationDetection.tla |
| `EWD998.tla` | tlaplus/Examples@59fd4c8 specifications/ewd998/EWD998.tla |
| `EWD998Chan.tla` | tlaplus/Examples@59fd4c8 specifications/ewd998/EWD998Chan.tla |
| `EWD998ChanID.tla` | tlaplus/Examples@59fd4c8 specifications/ewd998/EWD998ChanID.tla |
| `FiniteSetsExt.tla` | tlaplus/CommunityModules@1208ecf modules/FiniteSetsExt.tla |
| `Folds.tla` | tlaplus/Examples@59fd4c8 specifications/ewd998/Folds.tla |
| `Functions.tla` | tlaplus/CommunityModules@1208ecf modules/Functions.tla |
| `SequencesExt.tla` | tlaplus/CommunityModules@1208ecf modules/SequencesExt.tla |
| `TLAPS.tla` | tlaplus/tlapm@bc735c3 library/TLAPS.tla |
| `Utils.tla` | tlaplus/Examples@59fd4c8 specifications/ewd998/Utils.tla |

All files are byte-identical to the source unless listed under Modifications.

## Modifications

Root module `EWD998ChanID.tla`:
- None.

Corpus config `input/external/Ewd998ChanID/EWD998ChanID.cfg`: written for the corpus (invariant-only oracle, model bounds); removed `n1 = n1`, … lines (as above).

Baseline (TLC, corpus config): pass, 14 distinct states.
