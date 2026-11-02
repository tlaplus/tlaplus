# KRaft — provenance

- Original spec: https://github.com/Vanlightly/raft-tlaplus/blob/69ad9d6092f1ff32536726e4dd945e306bc1b73d/specifications/pull-raft/KRaft.tla
- Original config: https://github.com/Vanlightly/raft-tlaplus/blob/69ad9d6092f1ff32536726e4dd945e306bc1b73d/specifications/pull-raft/KRaft.cfg
- Pinned commit: `69ad9d6092f1ff32536726e4dd945e306bc1b73d` (branch `main`)
- Author: Jack Vanlightly (reverse-engineered from Apache Kafka's KRaft implementation;
  based on Diego Ongaro's raft.tla)
- License: MIT (Copyright (c) 2022 Jack Vanlightly), see https://github.com/Vanlightly/raft-tlaplus/blob/main/LICENSE
- Vendored modules: none (EXTENDS only Integers, Naturals, FiniteSets, Sequences, TLC)

## Modifications

- Module name unchanged (`KRaft`; no clash in the corpus).
- Removed liveness-only definitions that are never checked by the invariant-only oracle:
  `NoStuttering`, `LivenessSpec`, `ValueInServerLog`, `ValueAllOrNothing`, `ValuesNotStuck`.
- Removed the debugging-only invariant `TestInv == TRUE`.
- Added a "MODEL-CHECKING BOUNDS" section at the bottom of the module: new constant
  `MaxMessages` and `StateConstraint == Cardinality(DOMAIN messages) <= MaxMessages`
  (bounds the number of distinct messages sent per behaviour). Sweep (3 servers,
  2 values, MaxElections = 2): K=8: 429, K=10: 3,215, K=12: 21,743, K=13: 49,535,
  K=14: 103,185, K=15: 205,915 distinct states. K=13 is the smallest bound at which a
  Diverging FetchResponse (follower log truncation path) is reachable.
- All protocol actions and invariants are otherwise unchanged.
- Config (`KRaft.cfg`): `SPECIFICATION Spec` instead of `INIT Init`/`NEXT Next`;
  `Value = {v1, v2}` (original `{v1}`); `MaxElections = 2`, `MaxRestarts = 0`
  (as original); `MaxMessages = 13`; invariants `NeverTwoLeadersInSameEpoch`,
  `LeaderHasAllAckedValues`, `NoLogDivergence`, `NoIllegalState` (original) plus
  `CommittedEntriesReachMajority` (defined in the spec, genuine safety, holds);
  `CONSTRAINT StateConstraint`; `SYMMETRY symmServers` kept; original `VIEW view`
  dropped (identical distinct-state count with/without it); `CHECK_DEADLOCK FALSE`;
  removed the unused per-model-value constant assignments `n1 = n1`, ... .
