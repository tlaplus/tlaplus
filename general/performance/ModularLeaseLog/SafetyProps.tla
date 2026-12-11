----------------------------- MODULE SafetyProps -----------------------------
EXTENDS QuorumOps, MessageBus, ReplicatedLog, LeaseState, StateMachine

LeaderPairDistinctEpoch(n1, n2) ==
    (IsLeader(n1) /\ IsLeader(n2) /\ epoch[n1] = epoch[n2]) => n1 = n2

LeasePairExclusive(n1, n2) ==
    (HoldsQuorumLease(n1) /\ HoldsQuorumLease(n2)) => n1 = n2

LogMatchAt(n1, n2, i) ==
    ( /\ i <= LastIdx(n1)
      /\ i <= LastIdx(n2)
      /\ EpochAt(n1, i) = EpochAt(n2, i) )
    => PrefixMatches(n1, n2, i)

CommittedConsistentAt(n1, n2, i) ==
    (i <= MinNat(commitIdx[n1], commitIdx[n2])) => (EntryAt(n1, i) = EntryAt(n2, i))

LeaderCompletenessAt(ldr, holder, i) ==
    (IsLeader(ldr) /\ i <= commitIdx[holder] /\ epoch[ldr] >= EpochAt(holder, i))
    => (i <= LastIdx(ldr) /\ EntryAt(ldr, i) = EntryAt(holder, i))

LeaseImpliesValidEpoch(n) ==
    leaseEpoch[n] > 0 => (IsLeader(n) /\ leaseEpoch[n] <= epoch[n])

LeaseImpliesLocal(n) ==
    HoldsQuorumLease(n) => HasLocalLease(n)

LeaderHasVoteQuorum(n) ==
    IsLeader(n) => \E q \in Quorums : \A f \in q : HasVoteResp(f, n, epoch[n])

LeaseHasAckQuorum(n) ==
    HasLocalLease(n) => \E q \in Quorums : \A f \in q : HasLeaseAck(f, n, epoch[n])

NodeSafety(n) ==
    /\ LeaseImpliesValidEpoch(n)
    /\ AppliedBoundOK(n)
    /\ LeaseImpliesLocal(n)
    /\ LeaderHasVoteQuorum(n)
    /\ LeaseHasAckQuorum(n)

PairSafety(n1, n2) ==
    /\ LeaderPairDistinctEpoch(n1, n2)
    /\ LeasePairExclusive(n1, n2)

=============================================================================
