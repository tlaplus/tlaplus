# SpanTree: source

- **Upstream:** https://github.com/tlaplus/Examples/blob/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications/SpanningTree/SpanTree.tla (tlaplus/Examples @ `59fd4c8af`, 2026-12-14).
- **Imported:** 2026-12-21 (re-import replacing the earlier copy from tlaplus/tlaplus `test-model` / `general/performance`).
- **License:** tlaplus/Examples: MIT. Vendored CommunityModules: MIT. Vendored tlaplus/tlapm library modules: see the tlapm `LICENSE`.

## Files

| module | source |
|---|---|
| `SpanTree.tla` | tlaplus/Examples@59fd4c8 specifications/SpanningTree/SpanTree.tla |

All files are byte-identical to the source unless listed under Modifications.

## Modifications

Root module `SpanTree.tla`:
- None.

Corpus config `input/external/SpanTree/SpanTree.cfg` (and `input/external/SpanTree/SpanTree_large.cfg`): written for the corpus (invariant-only oracle, model bounds); unchanged by the re-import.

Baseline (TLC, corpus config): pass, 1236 distinct states; large config: pass, 10503 distinct states.
