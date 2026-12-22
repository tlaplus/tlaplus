# AsyncTerminationDetection: source

- **Upstream:** https://github.com/tlaplus/Examples/blob/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications/ewd998/AsyncTerminationDetection.tla (tlaplus/Examples @ `59fd4c8af`, 2026-12-14).
- **Imported:** 2026-12-21 (re-import replacing the earlier copy from tlaplus/tlaplus `test-model` / `general/performance`).
- **License:** tlaplus/Examples: MIT. Vendored CommunityModules: MIT. Vendored tlaplus/tlapm library modules: see the tlapm `LICENSE`.

## Files

| module | source |
|---|---|
| `AsyncTerminationDetection.tla` | tlaplus/Examples@59fd4c8 specifications/ewd998/AsyncTerminationDetection.tla |

All files are byte-identical to the source unless listed under Modifications.

## Modifications

Root module `AsyncTerminationDetection.tla`:
- None.

Corpus config `input/external/AsyncTerminationDetection/AsyncTerminationDetection.cfg` (and `input/external/AsyncTerminationDetection/AsyncTerminationDetection_large.cfg`): written for the corpus (invariant-only oracle, model bounds); unchanged by the re-import.

Baseline (TLC, corpus config): pass, 4097 distinct states; large config: pass, 32769 distinct states.
