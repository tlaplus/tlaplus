# Finding: MultiPaxos-SMR (tlaplus/Examples) violates replica agreement on committed slots

**Status:** reproduced on the unmodified upstream files.
**Spec:** `specifications/MultiPaxos-SMR/MultiPaxos.tla` in tlaplus/Examples @ `0e32a039a4286cc3e1b0f70c00eaff3178d49f85`
(also our corpus copy `input/external/MultiPaxos/MultiPaxos.tla`).
**Model:** the spec's own `MultiPaxos_MC_small.cfg` (3 replicas, 1 write, 1 read, MaxBallot 2, symmetry).
**How found:** mutation-testing campaign `results/2026-11-02_eval` → survivor case study (MultiPaxos L560
`CommitNotice` mutant) → candidate property `CommittedAgreement` → violated by the *original* spec at the
3-replica bound. Our corpus model uses 2 replicas (where every majority is both replicas), which hides it.

## Property

```tla
CommittedAgreement ==
    \A r1, r2 \in Replicas, s \in Slots :
        (/\ node[r1].insts[s].status = "Committed"
         /\ node[r2].insts[s].status = "Committed")
            => node[r1].insts[s].cmd = node[r2].insts[s].cmd
```

(State-machine-replication safety: two replicas never commit different commands to the same slot.)

## Result

`TLC -config agree.cfg MultiPaxos_MC` (files in this directory; `agree.cfg` = upstream
`MultiPaxos_MC_small.cfg` + `CommittedAgreement`):

```
Error: Invariant CommittedAgreement is violated.
19933 states generated, 10339 distinct states found
```

Counterexample: 14 states (`tlc_output.txt`). Final state, slot 1:

| replica | slot 1 status | cmd | voted |
|---|---|---|---|
| s1 | Committed | r1 | ballot 1 |
| s2 | Committed | w1 | ballot 2 |
| s3 | Accepting | w1 | ballot 2 |

`msgs` contains `[type |-> "CommitNotice", upto |-> 1]` (sent by the ballot-2 leader s2 after w1 was chosen).

## Cause

A replica that receives a `CommitNotice` commits every local slot up to `upto`, whatever command and ballot
that slot holds locally. `CommitNotice` carries neither the ballot nor the command, so the stale ex-leader s1
commits its own never-chosen ballot-1 entry `r1`, while the rest of the system chose `w1` in ballot 2.

The spec's own oracle, `Linearizability`, checks only the client-observed history (`observed`), which comes
from the leader s2's acknowledgments, so it does not notice that s1's state machine diverged.

## Possible fixes (not applied)

- Carry the ballot (or the command) in `CommitNotice` and commit a local slot only if its `voted.bal`/`cmd`
  matches; or
- let a follower commit only slots whose value it learned from the current leader's `Accept` in the same
  ballot; and
- add `CommittedAgreement` (and a "committed ⇒ chosen" invariant) to the model's invariants.
