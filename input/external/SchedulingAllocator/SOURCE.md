# SchedulingAllocator: source

- **Upstream:** https://github.com/tlaplus/Examples/blob/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications/allocator/SchedulingAllocator.tla (tlaplus/Examples @ `59fd4c8af`, 2026-12-14).
- **Imported:** 2026-12-21 (re-import replacing the earlier copy from tlaplus/tlaplus `test-model` / `general/performance`).
- **License:** tlaplus/Examples: MIT. Vendored CommunityModules: MIT. Vendored tlaplus/tlapm library modules: see the tlapm `LICENSE`.

## Files

| module | source |
|---|---|
| `SchedulingAllocator.tla` | tlaplus/Examples@59fd4c8 specifications/allocator/SchedulingAllocator.tla |

All files are byte-identical to the source unless listed under Modifications.

## Modifications

Root module `SchedulingAllocator.tla`:
- None.

Corpus config `input/external/SchedulingAllocator/SchedulingAllocator.cfg` (and `input/external/SchedulingAllocator/SchedulingAllocator_large.cfg`): written for the corpus (invariant-only oracle, model bounds); removed `c1 = c1`-style lines (as above).

Baseline (TLC, corpus config): pass, 1690 distinct states; large config: pass, 31052 distinct states.
