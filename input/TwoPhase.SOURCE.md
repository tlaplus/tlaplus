# TwoPhase: source

- **Upstream:** https://github.com/tlaplus/Examples/blob/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications/transaction_commit/TwoPhase.tla (tlaplus/Examples @ `59fd4c8af`, 2026-12-14).
- **Imported:** 2026-12-21 (re-import replacing the earlier copy from tlaplus/tlaplus `test-model` / `general/performance`).
- **License:** tlaplus/Examples: MIT. Vendored CommunityModules: MIT. Vendored tlaplus/tlapm library modules: see the tlapm `LICENSE`.

## Files

| module | source |
|---|---|
| `TCommit.tla` | tlaplus/Examples@59fd4c8 specifications/transaction_commit/TCommit.tla |
| `TwoPhase.tla` | tlaplus/Examples@59fd4c8 specifications/transaction_commit/TwoPhase.tla |

All files are byte-identical to the source unless listed under Modifications.

## Modifications

Root module `TwoPhase.tla`:
- Appended before the closing `====`:

```tla
\* Local aliases so a TLC .cfg can name the instance-qualified refinement properties
\* (TLC config files cannot reference TC!Name directly). Used by configs/e1_monotonicity/.
TCConsistentInv == TC!TCConsistent
TCSpecProp == TC!TCSpec
```

Corpus config `input/TwoPhase.cfg` (and `input/TwoPhase_large.cfg`): written for the corpus (invariant-only oracle, model bounds); unchanged by the re-import.

Baseline (TLC, corpus config): pass, 288 distinct states; large config: pass, 1568 distinct states.

`TCommit.tla` (also a corpus spec in `input/`) is the instantiated abstract specification.
