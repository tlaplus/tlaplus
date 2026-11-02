# MongoDynamicRaft — provenance

- Original spec: https://github.com/will62794/logless-reconfig/blob/05178a700a05e3a3e7f1808c39a5f61f2e6cece0/MongoLoglessDynamicRaft.tla
- MC wrapper: https://github.com/will62794/logless-reconfig/blob/05178a700a05e3a3e7f1808c39a5f61f2e6cece0/MCMongoLoglessDynamicRaft.tla
- MC config: https://github.com/will62794/logless-reconfig/blob/05178a700a05e3a3e7f1808c39a5f61f2e6cece0/models/MCMongoLoglessDynamicRaft.cfg
- Helper module: https://github.com/will62794/logless-reconfig/blob/05178a700a05e3a3e7f1808c39a5f61f2e6cece0/Defs.tla
- Pinned commit: `05178a700a05e3a3e7f1808c39a5f61f2e6cece0` (branch `master`)
- Author: William Schultz (MongoDB logless reconfiguration work, Schultz et al.)
- License: no LICENSE file in the repository (none found at the pinned commit; GitHub
  API reports no license). Included here for research/evaluation use with attribution.
- Vendored modules: none (`Defs.tla` helpers inlined).

## Modifications

- Module and file renamed `MongoLoglessDynamicRaft` -> `MongoDynamicRaft` (requested corpus name).
- Removed `Defs` from EXTENDS; inlined the two helpers actually used from `Defs.tla`:
  `Quorums(S)` and `QuorumsOverlap(x, y)` (unused `Min`, `Max`, `Empty` not copied).
- Moved from `MCMongoLoglessDynamicRaft.tla` into the root: constants `MaxTerm`,
  `MaxConfigVersion`, `StateConstraint` (term <= MaxTerm, configVersion <=
  MaxConfigVersion) and the safety invariant `OnePrimaryPerTerm` (the only correctness
  property defined by the spec / MC wrapper).
- Not moved: `ServerSymmetry` (not needed: 66,259 distinct states, ~6 s without it).
- Protocol actions are unchanged.
- Config (`MongoDynamicRaft.cfg`): constants as in `models/MCMongoLoglessDynamicRaft.cfg`
  (3 servers, MaxTerm = 3, MaxConfigVersion = 3); `INVARIANT OnePrimaryPerTerm`;
  no SYMMETRY; `CHECK_DEADLOCK FALSE`.
