# Discussion note: a safe relaxation (Paxos phase 1b)

Written 2026-12-17 for the paper's discussion (§4.4 survivors / §5). Use it as the counterpart to
the MongoDB motivating example (`MOTIVATING_EXAMPLE.md`): both mutants are a one-symbol change in a
guard, both survive and reach new states, but one is a real gap and the other is harmless.

## The point it makes

A surviving mutant that reaches new states (an *expanding* survivor) can be:

| severity | category | what is wrong | example from our runs |
|---|---|---|---|
| 1 (worst) | bug in the spec | the original itself violates an intended property | MultiPaxos-SMR: two replicas commit different values |
| 2 | missing invariant | the spec is correct, its checks are too weak | MongoDB RaftMongo: no Log Matching |
| 2–3 | liveness-only gap | caught by temporal properties our invariant-only configs dropped | DijkstraMutex, SwarmKit, NbacgGuer01 |
| 3 | bound too small | existing invariants catch it in a bigger model | StandardRaft, KRaft; Paxos quorum check weakened to 2 of 4 |
| – | **safe relaxation** | nothing: the new behaviour is still correct | **this example** |

A safe relaxation is not a finding; it is the noise that makes survivor triage expensive. The model
checker's output (new states, no violation) is identical for the MongoDB mutant and for this one. Only
the meaning of the new states differs.

## The mutant

Spec: `input/external/Paxos/Paxos.tla`. This is single-decree Paxos from tlaplus/Examples
(SimplifiedFastPaxos), with 4 replicas, majority quorums, 3 values and ballots {0, 1, 2}.

```tla
PaxosPromise ==
    /\ UNCHANGED<<decision, maxVBallot, maxValue>>
    /\ \E a \in Replicas, m \in p1aMessages :
        /\ maxBallot[a] < m.ballot          \* line 95; mutant ROR(<→\leq): maxBallot[a] <= m.ballot
        /\ maxBallot' = [maxBallot EXCEPT ![a] = m.ballot]
        /\ SendMessage([type |-> "P1b", ballot |-> m.ballot, acceptor |-> a,
                        maxVBallot |-> maxVBallot[a], maxValue |-> maxValue[a]])
```

With `<=`, an acceptor may answer a prepare request for the ballot it has already promised. In other
words, it can send a second promise for the same ballot.

## Why it is safe for every bound (argument)

1. The mutant adds only the case `maxBallot[a] = m.ballot = b`.
2. **Identical promise.** If the acceptor's state is unchanged since its first promise for `b`, the
   second promise is identical to the first. `messages` is a set, so the state does not change.
3. **Promise that reports an accepted value.** The promise can differ only if the acceptor accepted a
   value in the meantime:
   - It cannot have accepted a higher ballot. That would raise `maxBallot` above `b` and disable the
     mutated guard.
   - So it accepted in ballot `b` itself (`PaxosAccepted` also sets `maxBallot` to the accepted
     ballot). Hence a phase 2a proposal for `b` already exists.
4. **Nobody can use it.** Phase 2a allows one proposal per ballot (`PaxosAccept`, line 121:
   `\A m \in p2aMessages : ~(m.ballot = b)`), so the late promise for `b` is never read to choose a
   value. Proposals for other ballots read only promises for their own ballot.

The extra states therefore contain inert promise messages, and no larger model can turn them into a
violation. This also matches practice: re-sending a promise after a lost message is normal in Paxos
implementations.

## Evidence (TLC)

| check | original | mutant |
|---|---|---|
| campaign (corpus config, invariants `PaxosConsistencyInv`, `PaxosNontriviality`, `PaxosTypeOK`) | pass | survived, classified *expanding* |
| case study, 5 replicas | — | no violation (~113k states) |
| case study, ballots 0..3 | — | no violation (~400k states) |
| corpus config + `CHECK_DEADLOCK TRUE` (2026-12-17) | no error, 1,207 distinct states | no error, 18,414 distinct states |

The corpus config has `CHECK_DEADLOCK FALSE`, so the campaign itself did not check deadlock. The
deadlock re-run shows the mutant does not deadlock. More generally, this kind of mutant cannot
deadlock:
- **A weaker guard only adds moves.** Everything the original can do, the mutant can also do.
- **Nothing in this spec can get stuck.** `PaxosPrepare` has no guard, so some action is always enabled.
- **Progress is preserved.** Every run of the original is still a run of the mutant.

Deadlocks and lost progress come from the opposite kind of mutant: a stronger guard, or a deleted
message send. Those appear in our data as *liveness-only* survivors (e.g. Paxos mutants that never send
1b or 2b messages), flagged by the progress goals.

Reproduce the deadlock check (from the repository root):

```bash
D=tlatools/org.lamport.tlatools/dist; T=$(mktemp -d)
for v in orig mut; do mkdir $T/$v; cp input/external/Paxos/*.tla $T/$v/
  sed 's/^CHECK_DEADLOCK FALSE/CHECK_DEADLOCK TRUE/' input/external/Paxos/Paxos.cfg > $T/$v/Paxos.cfg; done
sed -i '' '95s/maxBallot\[a\] < m.ballot/maxBallot[a] <= m.ballot/' $T/mut/Paxos.tla
for v in orig mut; do (cd $T/$v && java -cp $OLDPWD/$D/mutation-tools.jar:$OLDPWD/$D/tla2tools.jar \
  tlc2.TLC -workers 1 -config Paxos.cfg Paxos.tla | grep -E 'Error|distinct states'); done
```

Do not pass `-deadlock` to TLC: that flag *disables* deadlock checking.

## Lessons for the paper

- **Same symptom, opposite meaning.** Compare this mutant with the MongoDB line-87 mutant. Both are
  one-token guard changes, both survive and both reach new states. One lets replicas commit conflicting
  data; the other re-sends a truthful message. Telling them apart needs the intended property, which is
  exactly what a gap lacks: this is the specification version of the test-oracle problem.
- **"No violation at a larger bound" cannot separate safe relaxations from small-bound artefacts.**
  - A small-bound artefact is confirmed by a violation at a bigger bound.
  - A safe relaxation needs an argument (as above) or a refinement proof.
  - Larger-bound checks on their own give only partial evidence for either.
- **A safe relaxation can carry a mild insight.** It shows that the guard is stricter than safety needs.
  The spec may be over-constrained, but it is not wrong.
- **Automatic triage would recognise this case.** The extra states differ only in a message that no
  enabled action can ever read. An automatic filter could detect "new states contain only unread
  messages", or project the states onto the variables clients can observe (`decision`). The argument above
  predicts that projection shows no change; it has not been checked. See `writing/literature-survivor-triage.md`.

## Status

The case study (`evaluation/2026-11-02/case-studies/paxos-transactions-other.md`, row for Paxos L95)
labels this mutant SAFE-RELAXATION with "partial" evidence. With the argument above it could be
upgraded to "argued safe for all bounds". That file has not been edited.
