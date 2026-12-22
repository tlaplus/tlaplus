# KVsnap: source

- **Upstream:** https://github.com/tlaplus/Examples/blob/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications/KeyValueStore/KVsnap.tla (tlaplus/Examples @ `59fd4c8af`, 2026-12-14).
- **Imported:** 2026-12-21 (re-import replacing the earlier copy from tlaplus/tlaplus `test-model` / `general/performance`).
- **License:** tlaplus/Examples: MIT. Vendored CommunityModules: MIT. Vendored tlaplus/tlapm library modules: see the tlapm `LICENSE`.

## Files

| module | source |
|---|---|
| `ClientCentric.tla` | tlaplus/Examples@59fd4c8 specifications/KeyValueStore/ClientCentric.tla |
| `Folds.tla` | tlaplus/CommunityModules@1208ecf modules/Folds.tla |
| `Functions.tla` | tlaplus/CommunityModules@1208ecf modules/Functions.tla |
| `KVsnap.tla` | tlaplus/Examples@59fd4c8 specifications/KeyValueStore/KVsnap.tla |
| `Util.tla` | tlaplus/Examples@59fd4c8 specifications/KeyValueStore/Util.tla |

All files are byte-identical to the source unless listed under Modifications.

## Modifications

Root module `KVsnap.tla`:
- None.

Corpus config `input/external/KVsnap/KVsnap.cfg` (and `input/external/KVsnap/KVsnap_large.cfg`): written for the corpus (invariant-only oracle, model bounds); unchanged by the re-import.

Baseline (TLC, corpus config): pass, 2098 distinct states; large config: pass, 60418 distinct states.
