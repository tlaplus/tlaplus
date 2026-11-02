# StandardRaft — provenance

- Original spec: https://github.com/Vanlightly/raft-tlaplus/blob/69ad9d6092f1ff32536726e4dd945e306bc1b73d/specifications/standard-raft/Raft.tla
- Original config: https://github.com/Vanlightly/raft-tlaplus/blob/69ad9d6092f1ff32536726e4dd945e306bc1b73d/specifications/standard-raft/Raft.cfg
- Pinned commit: `69ad9d6092f1ff32536726e4dd945e306bc1b73d` (branch `main`)
- Author: Jack Vanlightly (based on Diego Ongaro's raft.tla)
- License: MIT (Copyright (c) 2022 Jack Vanlightly), see https://github.com/Vanlightly/raft-tlaplus/blob/main/LICENSE
- Vendored modules: none (EXTENDS only Naturals, FiniteSets, Sequences, TLC)

## Modifications

- Module and file renamed `Raft` -> `StandardRaft` (an unrelated `Raft` module already exists in the corpus).
- Removed liveness-only definitions that are never checked by the invariant-only oracle:
  `NoStuttering`, `LivenessSpec`, `ValueInServerLog`, `ValueAllOrNothing`, `ValuesNotStuck`.
- Removed the debugging-only invariant `TestInv == TRUE`.
- Added a "MODEL-CHECKING BOUNDS" section at the bottom of the module: new constant
  `MaxMessages` and `StateConstraint == Cardinality(DOMAIN messages) <= MaxMessages`
  (bounds the number of distinct messages sent per behaviour; the original model is
  only bounded by MaxElections/MaxRestarts and is far beyond the 30 s budget:
  >1.37M distinct states after 4 minutes with 6 workers and still growing).
- All protocol actions and invariants are otherwise unchanged.
- Config (`StandardRaft.cfg`): `SPECIFICATION Spec` instead of `INIT Init`/`NEXT Next`;
  `Value = {v1, v2}` (original `{v1}`; with a single value no log divergence is reachable);
  `MaxElections = 2`, `MaxRestarts = 0` (as original); `MaxMessages = 9`;
  invariants `LeaderHasAllAckedValues`, `NoLogDivergence` (original) plus
  `CommittedEntriesReachMajority` (defined in the spec, genuine safety, holds);
  `CONSTRAINT StateConstraint`; `SYMMETRY symmServers` kept (needed: without it >350k
  states in 90 s and still growing); original `VIEW view` dropped (86,637 vs 86,237
  distinct states with/without it, so not needed); `CHECK_DEADLOCK FALSE`; removed the
  unused per-model-value constant assignments `n1 = n1`, ... .
