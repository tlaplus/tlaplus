# Cf1sFolklore: source

- **Upstream:** https://github.com/tlaplus/Examples/blob/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications/cf1s-folklore/cf1s_folklore.tla (tlaplus/Examples @ `59fd4c8af`, 2026-12-14).
- **Imported:** 2026-12-21 (re-import replacing the earlier copy from tlaplus/tlaplus `test-model` / `general/performance`).
- **License:** tlaplus/Examples: MIT. Vendored CommunityModules: MIT. Vendored tlaplus/tlapm library modules: see the tlapm `LICENSE`.

## Files

| module | source |
|---|---|
| `cf1s_folklore.tla` | tlaplus/Examples@59fd4c8 specifications/cf1s-folklore/cf1s_folklore.tla |

All files are byte-identical to the source unless listed under Modifications.

## Modifications

Root module `cf1s_folklore.tla`:
- Added `TLC` to `EXTENDS` (needed by the appended state constraint).
- Appended before the closing `====`:

```tla
\* State constraint bounding the search depth (mutation corpus).
StateConstraint == TLCGet("level") < 6
```

Corpus config `input/external/Cf1sFolklore/cf1s_folklore.cfg` (and `input/external/Cf1sFolklore/cf1s_folklore_large.cfg`): written for the corpus (invariant-only oracle, model bounds); unchanged by the re-import.

Baseline (TLC, corpus config): pass, 10016 distinct states; large config: pass, 48152 distinct states.
