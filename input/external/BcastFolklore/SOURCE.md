# BcastFolklore: source

- **Upstream:** https://github.com/tlaplus/Examples/blob/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications/bcastFolklore/bcastFolklore.tla (tlaplus/Examples @ `59fd4c8af`, 2026-12-14).
- **Imported:** 2026-12-21 (re-import replacing the earlier copy from tlaplus/tlaplus `test-model` / `general/performance`).
- **License:** tlaplus/Examples: MIT. Vendored CommunityModules: MIT. Vendored tlaplus/tlapm library modules: see the tlapm `LICENSE`.

## Files

| module | source |
|---|---|
| `bcastFolklore.tla` | tlaplus/Examples@59fd4c8 specifications/bcastFolklore/bcastFolklore.tla |

All files are byte-identical to the source unless listed under Modifications.

## Modifications

Root module `bcastFolklore.tla`:
- Added `TLC` to `EXTENDS` (needed by the appended state constraint).
- Appended before the closing `====`:

```tla
\* State constraint bounding the search depth (mutation corpus).
StateConstraint == TLCGet("level") < 5
```

Corpus config `input/external/BcastFolklore/bcastFolklore.cfg` (and `input/external/BcastFolklore/bcastFolklore_large.cfg`): written for the corpus (invariant-only oracle, model bounds); unchanged by the re-import.

Baseline (TLC, corpus config): pass, 2632 distinct states; large config: pass, 10632 distinct states.
