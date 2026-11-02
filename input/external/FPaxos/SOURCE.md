# FPaxos (Flexible Paxos)

## Origin
- Repository: https://github.com/fpaxos/fpaxos-tlaplus
- Pinned commit: `ca5e524b7942c8d5db2cb713e8c9b68ddd049e47`
- Files used:
  - https://github.com/fpaxos/fpaxos-tlaplus/blob/ca5e524b7942c8d5db2cb713e8c9b68ddd049e47/FPaxos.tla
  - https://github.com/fpaxos/fpaxos-tlaplus/blob/ca5e524b7942c8d5db2cb713e8c9b68ddd049e47/MCFPaxos.cfg
  - https://github.com/fpaxos/fpaxos-tlaplus/blob/ca5e524b7942c8d5db2cb713e8c9b68ddd049e47/MCFPaxosFourAcc.tla
    (constants; also inspected MCFPaxosTwoAcc/ThreeAcc/FourAccLarge.tla)

## License
MIT License. Copyright (c) 2016 Heidi Howard; derived from tlaplus/Examples
(Copyright (c) 2016 The TLA+ project and other contributors). See
https://github.com/fpaxos/fpaxos-tlaplus/blob/ca5e524b7942c8d5db2cb713e8c9b68ddd049e47/LICENSE.md

## Modifications
- `FPaxos.tla` is upstream (root module; no MC wrapper used) with ONE
  correction to the oracle:
  `Decided(v) == \A b \in Ballot: Agreed(v,b)` (upstream) is replaced by
  `Decided(v) == \E b \in Ballot: Agreed(v,b)`. The upstream `\A` form only
  counts a value as decided if a phase-2 quorum agreed on it in EVERY ballot,
  which makes `Safety` (at most one decided value) nearly vacuous; a value is
  decided once it is agreed in SOME ballot. This is our own finding (never
  reported or fixed upstream; still `\A` on upstream `main`). Apart from this
  line the file is byte-identical to upstream at the pinned commit.
  - The upstream (`\A`) form is kept as the seeded oracle fault
    `FPaxos_seeded.tla` / `FPaxos_seeded.cfg` (checks `Safety`, `TypeOK`).
  - Demonstration: the model mutation in `Phase2a`
    `~ \E m \in 2aMsgs : m.bal = b` -> `~ \E m \in 2aMsgs : m.bal # b`
    (allows two different proposals in the same ballot) violates `Safety`
    under the corrected oracle (10-state counterexample) but passes all
    invariants (`Safety`, `SafeValue`, `TypeOK`) under the upstream `\A` oracle.
  - Baseline is unaffected: with the corpus `FPaxos.cfg` both forms pass with
    39,937 distinct states.
- The thin MC wrappers (`MCFPaxos*Acc.tla`) are not imported; their constant
  definitions are written as explicit sets in `FPaxos.cfg` instead
  (`Acceptor <- MCAcceptor` etc. replaced by `Acceptor = {...}`).
- Acceptors are model values `a1..a4` instead of strings `"a1".."a4"`.
- Model: four acceptors with the non-majority flexible quorums of upstream
  `MCFPaxosFourAcc.tla` (Q1 = {{a1,a2},{a3,a4}}, Q2 = {{a1,a3},{a2,a4}}),
  `Value = {0, 1}` (upstream 0..2), `Ballot = {0, 1}` (upstream 0..2; three
  ballots with four acceptors exceeds the 30 s single-worker budget).
- Invariants: `Safety`, `SafeValue`, `TypeOK` (upstream checks `SafeValue TypeOK`).
- Dropped the unused upstream cfg constant `None = None` (not declared by FPaxos).
- Added `CHECK_DEADLOCK FALSE` (the bounded model legitimately terminates).
- Added a header comment to the cfg.
