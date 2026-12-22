# EWD840: source

- **Upstream:** https://github.com/tlaplus/Examples/blob/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications/ewd840/EWD840.tla (tlaplus/Examples @ `59fd4c8af`, 2026-12-14).
- **Imported:** 2026-12-21 (re-import replacing the earlier copy from tlaplus/tlaplus `test-model` / `general/performance`).
- **License:** tlaplus/Examples: MIT. Vendored CommunityModules: MIT. Vendored tlaplus/tlapm library modules: see the tlapm `LICENSE`.

## Files

| module | source |
|---|---|
| `EWD840.tla` | tlaplus/Examples@59fd4c8 specifications/ewd840/EWD840.tla |
| `SyncTerminationDetection.tla` | tlaplus/Examples@59fd4c8 specifications/ewd840/SyncTerminationDetection.tla |
| `TLAPS.tla` | tlaplus/tlapm@bc735c3 library/TLAPS.tla |

All files are byte-identical to the source unless listed under Modifications.

## Modifications

Root module `EWD840.tla`:
- None. The previous corpus copy was the older `general/performance/EWD840` formulation (1,054 states); the official spec gives 1,566 states with the same config.

Corpus config `configs/tier1/EWD840_smoke.cfg` (and `configs/tier1/EWD840_large.cfg`): written for the corpus (invariant-only oracle, model bounds); unchanged by the re-import.

Baseline (TLC, corpus config): pass, 1566 distinct states; large config: pass, 7742 distinct states.
