# TCommit: source

- **Upstream:** https://github.com/tlaplus/Examples/blob/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications/transaction_commit/TCommit.tla (tlaplus/Examples @ `59fd4c8af`, 2026-12-14).
- **Imported:** 2026-12-21 (re-import replacing the earlier copy from tlaplus/tlaplus `test-model` / `general/performance`).
- **License:** tlaplus/Examples: MIT. Vendored CommunityModules: MIT. Vendored tlaplus/tlapm library modules: see the tlapm `LICENSE`.

## Files

| module | source |
|---|---|
| `TCommit.tla` | tlaplus/Examples@59fd4c8 specifications/transaction_commit/TCommit.tla |

All files are byte-identical to the source unless listed under Modifications.

## Modifications

Root module `TCommit.tla`:
- None.

Corpus config `input/TCommit.cfg` (and `input/TCommit_large.cfg`): written for the corpus (invariant-only oracle, model bounds); unchanged by the re-import.

Baseline (TLC, corpus config): pass, 34 distinct states; large config: pass, 96 distinct states.
