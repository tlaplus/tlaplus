# BcastByz: source

- **Upstream:** https://github.com/tlaplus/Examples/blob/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications/bcastByz/bcastByz.tla (tlaplus/Examples @ `59fd4c8af`, 2026-12-14).
- **Imported:** 2026-12-21 (re-import replacing the earlier copy from tlaplus/tlaplus `test-model` / `general/performance`).
- **License:** tlaplus/Examples: MIT. Vendored CommunityModules: MIT. Vendored tlaplus/tlapm library modules: see the tlapm `LICENSE`.

## Files

| module | source |
|---|---|
| `FiniteSetTheorems.tla` | tlaplus/tlapm@bc735c3 library/FiniteSetTheorems.tla |
| `Folds.tla` | tlaplus/CommunityModules@1208ecf modules/Folds.tla |
| `FunctionTheorems.tla` | tlaplus/CommunityModules@1208ecf modules/FunctionTheorems.tla |
| `Functions.tla` | tlaplus/CommunityModules@1208ecf modules/Functions.tla |
| `NaturalsInduction.tla` | tlaplus/tlapm@bc735c3 library/NaturalsInduction.tla |
| `SequenceTheorems.tla` | tlaplus/tlapm@bc735c3 library/SequenceTheorems.tla |
| `TLAPS.tla` | tlaplus/tlapm@bc735c3 library/TLAPS.tla |
| `WellFoundedInduction.tla` | tlaplus/tlapm@bc735c3 library/WellFoundedInduction.tla |
| `bcastByz.tla` | tlaplus/Examples@59fd4c8 specifications/bcastByz/bcastByz.tla |

All files are byte-identical to the source unless listed under Modifications.

## Modifications

Root module `bcastByz.tla`:
- None.

Corpus config `input/external/BcastByz/bcastByz.cfg`: written for the corpus (invariant-only oracle, model bounds); unchanged by the re-import.

Baseline (TLC, corpus config): pass, 45 distinct states.
