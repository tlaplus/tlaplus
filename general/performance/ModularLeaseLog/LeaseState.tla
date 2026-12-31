----------------------------- MODULE LeaseState -----------------------------
EXTENDS ClusterDecls

Roles == {Follower, Candidate, Leader}

LeaseTypeOK ==
    /\ epoch \in [Nodes -> 0..MaxEpoch]
    /\ role \in [Nodes -> Roles]
    /\ votedFor \in [Nodes -> Nodes \cup {Nil}]
    /\ leasedTo \in [Nodes -> Nodes \cup {Nil}]
    /\ leasedEpoch \in [Nodes -> 0..MaxEpoch]
    /\ leaseEpoch \in [Nodes -> 0..MaxEpoch]

LeaseInit ==
    /\ epoch = [n \in Nodes |-> 0]
    /\ role = [n \in Nodes |-> Follower]
    /\ votedFor = [n \in Nodes |-> Nil]
    /\ leasedTo = [n \in Nodes |-> Nil]
    /\ leasedEpoch = [n \in Nodes |-> 0]
    /\ leaseEpoch = [n \in Nodes |-> 0]

IsLeader(n) == role[n] = Leader

IsCandidate(n) == role[n] = Candidate

IsFollower(n) == role[n] = Follower

HasLocalLease(n) ==
    /\ IsLeader(n)
    /\ epoch[n] > 0
    /\ leaseEpoch[n] = epoch[n]

QuorumValidFor(q, n, ep) ==
    \A f \in q :
      /\ epoch[f] = ep
      /\ leasedEpoch[f] = ep
      /\ leasedTo[f] = n

HoldsQuorumLease(n) ==
    /\ HasLocalLease(n)
    /\ \E q \in Quorums : QuorumValidFor(q, n, epoch[n])

CanGrantVote(f, cand, ep) ==
    \/ ep > epoch[f]
    \/ /\ ep = epoch[f]
       /\ votedFor[f] \in {Nil, cand}

CanGrantLease(f, ldr, ep) ==
    /\ epoch[f] = ep
    /\ ep > 0
    /\ \/ leasedEpoch[f] < ep
       \/ (leasedEpoch[f] = ep /\ leasedTo[f] = ldr)

=============================================================================
