# MongoStaticRaft — provenance

- Original spec: https://github.com/will62794/logless-reconfig/blob/05178a700a05e3a3e7f1808c39a5f61f2e6cece0/MongoStaticRaft.tla
- MC wrapper: https://github.com/will62794/logless-reconfig/blob/05178a700a05e3a3e7f1808c39a5f61f2e6cece0/MCMongoStaticRaft.tla
- MC config: https://github.com/will62794/logless-reconfig/blob/05178a700a05e3a3e7f1808c39a5f61f2e6cece0/models/MCMongoStaticRaft.cfg
- Helper module: https://github.com/will62794/logless-reconfig/blob/05178a700a05e3a3e7f1808c39a5f61f2e6cece0/Defs.tla
- Pinned commit: `05178a700a05e3a3e7f1808c39a5f61f2e6cece0` (branch `master`)
- Author: William Schultz (MongoDB logless reconfiguration work, Schultz et al.)
- License: no LICENSE file in the repository (none found at the pinned commit; GitHub
  API reports no license). Included here for research/evaluation use with attribution.
- Vendored modules: none (`Defs.tla` helpers inlined).

## Modifications

- Removed `Defs` from EXTENDS; inlined the two helpers actually used from `Defs.tla`:
  `Quorums(S)` and `Empty(s)` (unused `QuorumsOverlap`, `Min`, `Max` not copied).
- Moved from `MCMongoStaticRaft.tla` into the root: constants `MaxTerm`, `MaxLogLen`
  and `StateConstraint` (term <= MaxTerm, log length <= MaxLogLen).
- Not moved: `ServerSymmetry` / `stateView` (not needed for tractability: 31,084 distinct
  states, ~4 s without them; `stateView` was the full variable tuple anyway) and `Alias`
  (debug only).
- Dropped the action property `LeaderAppendOnly` (not an invariant).
- Protocol actions and the remaining correctness properties are unchanged.
- Config (`MongoStaticRaft.cfg`): constants as in `models/MCMongoStaticRaft.cfg`
  (3 servers, MaxTerm = 3, MaxLogLen = 2); invariants `OnePrimaryPerTerm`,
  `LogMatching`, `LeaderCompleteness`, `StateMachineSafety` (original checked all but
  `LogMatching`, which is defined in the spec); no SYMMETRY/VIEW/ALIAS;
  `CHECK_DEADLOCK FALSE`.
