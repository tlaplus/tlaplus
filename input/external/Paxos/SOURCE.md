# Paxos (SimplifiedFastPaxos/Paxos)

## Origin
- Repository: https://github.com/tlaplus/Examples
- Pinned commit: `0e32a039a4286cc3e1b0f70c00eaff3178d49f85`
- Files used:
  - https://github.com/tlaplus/Examples/blob/0e32a039a4286cc3e1b0f70c00eaff3178d49f85/specifications/SimplifiedFastPaxos/Paxos.tla
  - https://github.com/tlaplus/Examples/blob/0e32a039a4286cc3e1b0f70c00eaff3178d49f85/specifications/SimplifiedFastPaxos/Paxos.cfg

## License
MIT License (tlaplus/Examples). Copyright (c) 2016 The TLA+ project and other
contributors. See https://github.com/tlaplus/Examples/blob/0e32a039a4286cc3e1b0f70c00eaff3178d49f85/LICENSE.md

## Modifications
- `Paxos.tla`: upstream text unchanged except for an appended block (after
  `PaxosConsistency`, marked "[Corpus addition]") defining
  `PaxosDecidable(v)` and `PaxosConsistencyInv`.
  Reason: upstream `PaxosConsistency == [][decision = none]_<<decision>>` is an
  action property, not `[]P` for a state predicate P, so it cannot simply be
  turned into an INVARIANT. `PaxosConsistencyInv` is its state-predicate
  equivalent: `PaxosDecidable(v)` holds iff `PaxosDecide` is enabled with
  `decision' = v`; since `messages` only grows, the action property is
  violated iff some reachable state has two distinct decidable values. A second
  conjunct (`decision = none \/ PaxosDecidable(decision)`) ties `decision` to
  the messages.
- `Paxos.cfg`: `PROPERTY PaxosConsistency` replaced by
  `INVARIANT PaxosConsistencyInv`; kept `PaxosNontriviality` and `PaxosTypeOK`
  as invariants; constants and `SYMMETRY PaxosSymmetry` unchanged from
  upstream (symmetry kept for tractability: ~30 s without it).
- Added `CHECK_DEADLOCK FALSE` and a header comment to the cfg.
