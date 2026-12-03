--------------------------- MODULE ModularLeaseLog ---------------------------
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Nodes, Quorums, Keys, Values, MaxEpoch, MaxLogLen, Nil,
          Follower, Candidate, Leader

VARIABLES epoch, role, votedFor, leasedTo, leasedEpoch, leaseEpoch,
          log, commitIdx, applied, kv, msgs

vars == <<epoch, role, votedFor, leasedTo, leasedEpoch, leaseEpoch,
          log, commitIdx, applied, kv, msgs>>

Q == INSTANCE QuorumOps
Bus == INSTANCE MessageBus
Log == INSTANCE ReplicatedLog
Lease == INSTANCE LeaseState
Store == INSTANCE StateMachine
Safety == INSTANCE SafetyProps

TypeOK ==
    /\ Lease!LeaseTypeOK
    /\ Log!LogTypeOK
    /\ Store!StoreTypeOK
    /\ Bus!BusTypeOK

Init ==
    /\ Lease!LeaseInit
    /\ Log!LogInit
    /\ Store!StoreInit
    /\ Bus!BusInit

\* Candidate n starts a new election in epoch[n] + 1.
StartElection(n) ==
    /\ epoch[n] < MaxEpoch
    /\ LET nextEp == epoch[n] + 1
       IN /\ epoch' = [epoch EXCEPT ![n] = nextEp]
          /\ role' = [role EXCEPT ![n] = Candidate]
          /\ votedFor' = [votedFor EXCEPT ![n] = n]
          /\ leaseEpoch' = [leaseEpoch EXCEPT ![n] = 0]
          /\ Bus!SendMany({
                [type |-> "voteReq", src |-> n, epoch |-> nextEp,
                 lastIdx |-> Log!LastIdx(n), lastEpoch |-> Log!LastEpoch(n)],
                [type |-> "voteResp", src |-> n, dst |-> n, epoch |-> nextEp]
             })
          /\ UNCHANGED <<leasedTo, leasedEpoch, log, commitIdx, applied, kv>>

\* Follower f processes a vote request if candidate's log is at least as up-to-date.
GrantVote(f) ==
    \E m \in msgs :
        /\ Bus!IsVoteReqFor(m, f)
        /\ Lease!CanGrantVote(f, m.src, m.epoch)
        /\ Log!CandLogUpToDate(m.lastEpoch, m.lastIdx, f)
        /\ LET resp == [type |-> "voteResp", src |-> f, dst |-> m.src, epoch |-> m.epoch]
           IN /\ ~Bus!HasMsg(resp)
              /\ epoch' = [epoch EXCEPT ![f] = m.epoch]
              /\ role' = [role EXCEPT ![f] = Follower]
              /\ votedFor' = [votedFor EXCEPT ![f] = m.src]
              /\ leaseEpoch' = [leaseEpoch EXCEPT ![f] = 0]
              /\ Bus!Send(resp)
        /\ UNCHANGED <<leasedTo, leasedEpoch, log, commitIdx, applied, kv>>

\* Candidate n becomes leader upon collecting a quorum of votes for its current epoch.
BecomeLeader(n) ==
    /\ Lease!IsCandidate(n)
    /\ \E q \in Quorums : \A f \in q : Bus!HasVoteResp(f, n, epoch[n])
    /\ role' = [role EXCEPT ![n] = Leader]
    /\ Bus!Send([type |-> "leaseReq", src |-> n, epoch |-> epoch[n]])
    /\ UNCHANGED <<epoch, votedFor, leasedTo, leasedEpoch, leaseEpoch,
                   log, commitIdx, applied, kv>>

\* Leader n requests lease renewal from followers in its current epoch.
RequestLease(n) ==
    /\ Lease!IsLeader(n)
    /\ epoch[n] > 0
    /\ leaseEpoch[n] < epoch[n]
    /\ LET req == [type |-> "leaseReq", src |-> n, epoch |-> epoch[n]]
       IN /\ ~Bus!HasMsg(req)
          /\ Bus!Send(req)
    /\ UNCHANGED <<epoch, role, votedFor, leasedTo, leasedEpoch, leaseEpoch,
                   log, commitIdx, applied, kv>>

\* Follower f grants a lease acknowledgment to leader m.src in m.epoch.
GrantLease(f) ==
    \E m \in msgs :
        /\ Bus!IsLeaseReq(m)
        /\ Lease!CanGrantLease(f, m.src, m.epoch)
        /\ LET ack == [type |-> "leaseAck", src |-> f, dst |-> m.src, epoch |-> m.epoch]
           IN /\ ~Bus!HasMsg(ack)
              /\ leasedTo' = [leasedTo EXCEPT ![f] = m.src]
              /\ leasedEpoch' = [leasedEpoch EXCEPT ![f] = m.epoch]
              /\ Bus!Send(ack)
        /\ UNCHANGED <<epoch, role, votedFor, leaseEpoch, log, commitIdx, applied, kv>>

\* Leader n activates its lease once a quorum of leaseAcks exists in epoch[n].
AcquireLease(n) ==
    /\ Lease!IsLeader(n)
    /\ epoch[n] > 0
    /\ leaseEpoch[n] < epoch[n]
    /\ \E q \in Quorums : \A f \in q : Bus!HasLeaseAck(f, n, epoch[n])
    /\ leaseEpoch' = [leaseEpoch EXCEPT ![n] = epoch[n]]
    /\ UNCHANGED <<epoch, role, votedFor, leasedTo, leasedEpoch,
                   log, commitIdx, applied, kv, msgs>>

\* Leader n appends a client write (only when holding an active lease).
ClientWrite(n, k, v) ==
    /\ Lease!HasLocalLease(n)
    /\ Log!LastIdx(n) < MaxLogLen
    /\ LET entry == [epoch |-> epoch[n], key |-> k, val |-> v]
       IN log' = [log EXCEPT ![n] = Append(@, entry)]
    /\ UNCHANGED <<epoch, role, votedFor, leasedTo, leasedEpoch, leaseEpoch,
                   commitIdx, applied, kv, msgs>>

\* Leader n sends an appendReq for log[n][idx] to follower f.
ReplicateEntry(n, f) ==
    /\ Lease!IsLeader(n)
    /\ f # n
    /\ Log!LastIdx(n) > 0
    /\ \E idx \in 1..Log!LastIdx(n) :
         LET req == [
                 type |-> "appendReq",
                 src |-> n,
                 dst |-> f,
                 epoch |-> epoch[n],
                 idx |-> idx,
                 prevEpoch |-> Log!EpochAt(n, idx - 1),
                 entry |-> Log!EntryAt(n, idx),
                 leaderCommit |-> commitIdx[n]
             ]
         IN /\ ~Bus!HasMsg(req)
            /\ Bus!Send(req)
    /\ UNCHANGED <<epoch, role, votedFor, leasedTo, leasedEpoch, leaseEpoch,
                   log, commitIdx, applied, kv>>

\* Follower f handles an appendReq message from a leader.
HandleAppend(f) ==
    \E m \in msgs :
        /\ Bus!IsAppendReqFor(m, f)
        /\ m.epoch >= epoch[f]
        /\ Log!CanAppendAt(f, m.idx, m.prevEpoch)
        /\ LET newLog == IF Log!AlreadyHasEntry(f, m.idx, m.entry)
                         THEN log[f]
                         ELSE Log!TruncateAndAppend(log[f], m.idx, m.entry)
               newCommit == IF m.leaderCommit > commitIdx[f]
                            THEN Log!MinNat(Len(newLog), m.leaderCommit)
                            ELSE commitIdx[f]
               ack == [type |-> "appendAck", src |-> f, dst |-> m.src,
                       epoch |-> m.epoch, idx |-> m.idx]
           IN /\ (newLog # log[f] \/ newCommit # commitIdx[f] \/ m.epoch > epoch[f] \/ ~Bus!HasMsg(ack))
              /\ epoch' = [epoch EXCEPT ![f] = m.epoch]
              /\ role' = [role EXCEPT ![f] = Follower]
              /\ votedFor' = IF m.epoch > epoch[f]
                             THEN [votedFor EXCEPT ![f] = Nil]
                             ELSE votedFor
              /\ leaseEpoch' = [leaseEpoch EXCEPT ![f] = 0]
              /\ log' = [log EXCEPT ![f] = newLog]
              /\ commitIdx' = [commitIdx EXCEPT ![f] = newCommit]
              /\ Bus!Send(ack)
              /\ UNCHANGED <<leasedTo, leasedEpoch, applied, kv>>

\* Leader n advances commitIdx[n] when a quorum has acknowledged idx in epoch[n].
AdvanceCommit(n) ==
    /\ Lease!IsLeader(n)
    /\ commitIdx[n] < Log!LastIdx(n)
    /\ \E idx \in (commitIdx[n] + 1)..Log!LastIdx(n) :
         /\ Log!EpochAt(n, idx) = epoch[n]
         /\ \E q \in Quorums : \A f \in q : (f = n \/ Bus!HasAppendAck(f, n, epoch[n], idx))
         /\ commitIdx' = [commitIdx EXCEPT ![n] = idx]
    /\ UNCHANGED <<epoch, role, votedFor, leasedTo, leasedEpoch, leaseEpoch,
                   log, applied, kv, msgs>>

\* Node n applies the next committed log entry to its local key-value state machine.
ApplyCommitted(n) ==
    /\ Store!HasUnapplied(n)
    /\ Store!ApplyNext(n)
    /\ UNCHANGED <<epoch, role, votedFor, leasedTo, leasedEpoch, leaseEpoch,
                   log, commitIdx, msgs>>

Next ==
    \E n \in Nodes :
        \/ StartElection(n)
        \/ GrantVote(n)
        \/ BecomeLeader(n)
        \/ RequestLease(n)
        \/ GrantLease(n)
        \/ AcquireLease(n)
        \/ \E k \in Keys, v \in Values : ClientWrite(n, k, v)
        \/ \E f \in Nodes \ {n} : ReplicateEntry(n, f)
        \/ HandleAppend(n)
        \/ AdvanceCommit(n)
        \/ ApplyCommitted(n)

Spec == Init /\ [][Next]_vars

Inv ==
    /\ TypeOK
    /\ \A n \in Nodes : Safety!NodeSafety(n)
    /\ \A n1, n2 \in Nodes :
         /\ Safety!PairSafety(n1, n2)
         /\ \A i \in 1..MaxLogLen :
              /\ Safety!LogMatchAt(n1, n2, i)
              /\ Safety!CommittedConsistentAt(n1, n2, i)
              /\ Safety!LeaderCompletenessAt(n1, n2, i)
         /\ \A k \in Keys : Store!ConsistentAtApplied(n1, n2, k)

=============================================================================
