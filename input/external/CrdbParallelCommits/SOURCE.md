# CrdbParallelCommits (CockroachDB Parallel Commits)

## Origin

- Spec: https://github.com/cockroachdb/cockroach/blob/d30c905fff79ef825adc96bcc647f1872a90f2ff/docs/tla-plus/ParallelCommits/ParallelCommits.tla
- Config: https://github.com/cockroachdb/cockroach/blob/d30c905fff79ef825adc96bcc647f1872a90f2ff/docs/tla-plus/ParallelCommits/ParallelCommits.cfg
- Repository: `cockroachdb/cockroach`, branch `master`, pinned commit
  `d30c905fff79ef825adc96bcc647f1872a90f2ff`.

## License

CockroachDB Software License (repository-level `LICENSE` at the pinned
commit; the `.tla` file carries no separate license header). Copyright
Cockroach Labs, Inc. Imported for research use only.

## Vendored modules

None (only standard modules: TLC, Integers, FiniteSets, Sequences).

## Modifications

- `ParallelCommits.tla` (PlusCal source comment left untouched; not
  re-translated):
  - Removed from the TLA+ translation the unused temporal/action property
    definitions `TemporalTxnRecordProperties`, `TemporalIntentProperties`,
    `TemporalTSCacheProperties`, `ImplicitCommitLeadsToExplicitCommit`,
    `AckLeadsToExplicitCommit` and the PlusCal-generated `Termination`
    (none is checked by the invariant-only oracle; a comment marks the spot).
  - Added `PreventerSymmetry == Permutations(PREVENTERS)` after
    `END TRANSLATION` (preventer processes are interchangeable).
- `ParallelCommits.cfg` (based on upstream cfg):
  - `MAX_ATTEMPTS = 2` (upstream `3`); `KEYS = {k1, k2}` and
    `PREVENTERS = {p1, p2}` unchanged; added `SYMMETRY PreventerSymmetry` and
    `CHECK_DEADLOCK FALSE`.
  - Kept `INVARIANTS TypeInvariants AckImpliesCommit`; dropped all
    `PROPERTIES` (`TemporalTxnRecordProperties`, `TemporalIntentProperties`,
    `TemporalTSCacheProperties`, `ImplicitCommitLeadsToExplicitCommit`,
    `AckLeadsToExplicitCommit`): they are liveness (`<>[]`, `~>`), action
    (`[][A]_v`) or nested-temporal (`[](P => []P)`) formulas, none a plain
    `[]StatePredicate` convertible to an invariant.
  - Bound rationale: upstream bounds (no symmetry) exceed 5.8M distinct
    states and did not finish in 200 s single-worker; this model has 645,391
    distinct states (~9 s). Smaller alternatives (1 key, 1 preventer, or
    MAX_ATTEMPTS = 1) each lost ROR kills that this model retains.
  - Added header comment describing oracle and bounds.
