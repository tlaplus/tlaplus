# MultiPaxos (MultiPaxos-SMR)

## Origin
- Repository: https://github.com/tlaplus/Examples
- Pinned commit: `0e32a039a4286cc3e1b0f70c00eaff3178d49f85`
- Files used:
  - https://github.com/tlaplus/Examples/blob/0e32a039a4286cc3e1b0f70c00eaff3178d49f85/specifications/MultiPaxos-SMR/MultiPaxos.tla
  - https://github.com/tlaplus/Examples/blob/0e32a039a4286cc3e1b0f70c00eaff3178d49f85/specifications/MultiPaxos-SMR/MultiPaxos_MC.tla
  - https://github.com/tlaplus/Examples/blob/0e32a039a4286cc3e1b0f70c00eaff3178d49f85/specifications/MultiPaxos-SMR/MultiPaxos_MC_small.cfg

## License
MIT License (tlaplus/Examples). Copyright (c) 2016 The TLA+ project and other
contributors. See https://github.com/tlaplus/Examples/blob/0e32a039a4286cc3e1b0f70c00eaff3178d49f85/LICENSE.md

## Modifications
- `MultiPaxos.tla` (PlusCal; the existing TLA+ translation is checked and
  mutated, not re-translated): upstream text unchanged except for a block
  appended after `\* END TRANSLATION` (marked "[Corpus addition]") that moves
  in, verbatim, the definitions of the thin wrapper `MultiPaxos_MC.tla`:
  `ConditionalPerm`, `SymmetricPerms`, `TypeOK`, and the Linearizability
  machinery (`ReqPosOfCmd`, `AckPosOfCmd`, `ResultOfCmd`, `OrderIdxOfCmd`,
  `LastWriteBefore`, `IsLinearOrder`, `ObeysRealTime`, `Linearizability`).
  The two `THEOREM` lines were dropped. `ConstMaxBallot == 2` was dropped:
  the constant `MaxBallot = 2` is set directly in the cfg.
- `MultiPaxos.cfg` (from `MultiPaxos_MC_small.cfg`): checks the root module
  directly; `MaxBallot <- ConstMaxBallot` replaced by `MaxBallot = 2`;
  invariants `Linearizability` and `TypeOK`; `SYMMETRY SymmetricPerms` kept.
- Bounds tightened: `Replicas = {s1, s2}`, `Writes = {w1, w2}`, `Reads = {r1}`
  (upstream small model: 3 replicas, 1 write, 1 read = 343,796 distinct
  states, ~1-2 min single-worker, over the 30 s budget). Reducing to 3
  replicas with 1 write / 0 reads would fit but makes Linearizability almost
  vacuous, so replicas were reduced to 2 (majority = both) and a second write
  was added to keep a meaningful read/write linearizability check.
- `CHECK_DEADLOCK TRUE` -> `CHECK_DEADLOCK FALSE`: upstream uses deadlock
  checking as a liveness proxy; the corpus oracle is invariant-only.
- Added a header comment to the cfg.
