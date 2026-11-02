# RaftMongo — provenance

NOT a corpus spec (new fixed spec created as the base of the SERVER-39367 seeded pair,
because the corpus `input/external/Raft/Raft.tla` — the 2016 RaftMongo without
commit points — contains no commit-point learning).

- Original spec: https://github.com/visualzhou/mongo-repl-tla/blob/f40449bb2838c989e5836c45b2b7db95bf4d9599/RaftMongo.tla
- Pinned commit: `f40449bb2838c989e5836c45b2b7db95bf4d9599` ("Add LearnCommitPointWithTermCheck",
  2019-02-26) — the fix for SERVER-39367.
- Buggy commit: `1b2f2b03e79ff01d4756da91e24ab95ec50bbdcf` ("Add NeverRollbackBeforeCommitPoint
  (SERVER-39367)"), whose `Next` contains `LearnCommitPoint(i, j)` (no term check).
- Author: Siyuan Zhou (visualzhou). License: no LICENSE file in the repository (GitHub API
  reports none); included for research use with attribution.
- Vendored modules: none (EXTENDS Naturals, FiniteSets, Sequences, TLC only).

## Modifications

- Module name unchanged (`RaftMongo`; the corpus copy of the older version is named `Raft`).
- Added a header comment and, at the bottom, `StateConstraint ==
  globalCurrentTerm <= 3 /\ \A i \in Server : Len(log[i]) <= 3` (README model: 3 nodes,
  term <= 3, logs <= 10; log length tightened to 3: 38,107 distinct states, ~5 s with
  `-workers 1`; with <= 4 it is 177,334 states / ~30 s).
- Everything else, including the commented-out alternative actions in `Next`, is verbatim.
- Config `RaftMongo.cfg`: `Server = {s1, s2, s3}`, `Value = {v1}`, model values for
  Follower/Candidate/Leader/Nil; `INVARIANT NeverRollbackCommitted`,
  `INVARIANT NeverRollbackBeforeCommitPoint`; `CONSTRAINT StateConstraint`;
  `CHECK_DEADLOCK FALSE`.

## Seeded variant

- `RaftMongo_seeded_39367.tla` / `.cfg`: in `Next`, `LearnCommitPoint(i, j)` is
  re-enabled and `LearnCommitPointWithTermCheck(i, j)` commented out (the inverse of the
  1b2f2b03 -> f40449bb change to `Next`).
