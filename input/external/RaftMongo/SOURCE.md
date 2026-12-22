# RaftMongo: source

- **Upstream:** https://github.com/visualzhou/mongo-repl-tla/blob/7ea53f733112267522f7a72290bdc709fed09b35/RaftMongo.tla
  (repository HEAD `7ea53f7`, 2019-11-23; the file was last changed in `5fd666d`, 2019-03-04).
  Author: Siyuan Zhou (MongoDB). The repository has no LICENSE file; imported for research use, attributed.
- **Imported:** 2026-12-21, replacing the earlier corpus copy pinned at `f40449b` (2019-02-26, "Add
  LearnCommitPointWithTermCheck", the SERVER-39367 fix). Changes from that pin to HEAD: the `Value`
  constant and the log-entry payload were removed, `LearnCommitPointFromSyncSource` (and a new
  `...NeverBeyondLastApplied` variant) are written with `ENABLED AppendOplog(i, j)`, per-action wrappers
  were added, and a liveness section (`CommitPointEventuallyPropagates`, `Liveness`) was added to `Spec`.
  The checked safety properties (`NeverRollbackCommitted`, `NeverRollbackBeforeCommitPoint`) are unchanged.
- **Related corpus spec:** `input/external/Raft/` is an older, simplified copy of the same model (see its
  `SOURCE.md`).

## Modifications

- `RaftMongo.tla`: appended, before the closing `====`,
  `StateConstraint == globalCurrentTerm <= 3 /\ \A i \in Server : Len(log[i]) <= 3`
  (README model: 3 nodes, terms <= 3, logs <= 10; log length tightened to 3). Everything else is verbatim.
- `RaftMongo.cfg` (corpus config): `Server = {s1, s2, s3}`, model values for Follower/Candidate/Leader/Nil;
  `INVARIANT NeverRollbackCommitted`, `INVARIANT NeverRollbackBeforeCommitPoint`; `CONSTRAINT StateConstraint`;
  `CHECK_DEADLOCK FALSE`. `Value` was removed (no longer a constant upstream). The liveness conjunct of
  `Spec` is not checked (invariant-only oracle).

Baseline (TLC, corpus config): pass, 42,034 distinct states (the `f40449b` copy: 38,107).

## Seeded bug

The SERVER-39367 bug (`RaftMongo-39367`) was seeded into the `f40449b` version; its record and diff are in
`input/SEEDED_BUGS.md`. It is re-seeded into this version where applicable.
