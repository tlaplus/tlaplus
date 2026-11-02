# FastPaxos (SimplifiedFastPaxos/FastPaxos)

## Origin
- Repository: https://github.com/tlaplus/Examples
- Pinned commit: `0e32a039a4286cc3e1b0f70c00eaff3178d49f85`
- Files used:
  - https://github.com/tlaplus/Examples/blob/0e32a039a4286cc3e1b0f70c00eaff3178d49f85/specifications/SimplifiedFastPaxos/FastPaxos.tla
  - https://github.com/tlaplus/Examples/blob/0e32a039a4286cc3e1b0f70c00eaff3178d49f85/specifications/SimplifiedFastPaxos/FastPaxos.cfg
  - https://github.com/tlaplus/Examples/blob/0e32a039a4286cc3e1b0f70c00eaff3178d49f85/specifications/SimplifiedFastPaxos/Paxos.tla (vendored)
- Authors (per FastPaxos.tla header): Lim Ngian Xin Terry & Gaurav Gandhi.

## License
MIT License (tlaplus/Examples). Copyright (c) 2016 The TLA+ project and other
contributors. See https://github.com/tlaplus/Examples/blob/0e32a039a4286cc3e1b0f70c00eaff3178d49f85/LICENSE.md

## Vendored modules
- `Paxos.tla`: byte-identical upstream copy, needed because `FastPaxos`
  EXTENDS `Paxos`. **Only the `FastPaxos` root module is mutated**; the
  vendored `Paxos.tla` (which supplies messages, `PaxosAccepted`, types,
  `PaxosSymmetry`, ...) is not a mutation target. (The corpus spec
  `input/external/Paxos/` has its own, separately modified copy.)

## Modifications
- `FastPaxos.tla`: upstream text unchanged except for an appended block (after
  `FastNontriviality`, marked "[Corpus addition]") defining
  `FastDecidable(v)` and `FastConsistencyInv`.
  Reason: upstream checks `PROPERTY PaxosConsistency` where
  `PaxosConsistency == [][decision = none]_<<decision>>` is an action
  property, not `[]P` for a state predicate. `FastConsistencyInv` is its
  state-predicate equivalent: `FastDecidable(v)` holds iff `FastDecide` or
  `ClassicDecide` is enabled with `decision' = v`; since `messages` only
  grows, the action property is violated iff some reachable state has two
  distinct decidable values. A second conjunct ties `decision` to messages.
- `FastPaxos.cfg`: `PROPERTY PaxosConsistency` replaced by
  `INVARIANT FastConsistencyInv`; kept `FastNontriviality` and `FastTypeOK`.
- Bounds: `Ballots = {0, 1, 2, 3}` (upstream 0..4, which takes ~90 s
  single-worker), `FastBallots = {1, 3}` unchanged; replicas, values, quorums
  and `SYMMETRY PaxosSymmetry` unchanged from upstream.
- Added `CHECK_DEADLOCK FALSE` and a header comment to the cfg.
