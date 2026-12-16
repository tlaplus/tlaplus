----------------------------- MODULE QuorumOps -----------------------------
EXTENDS ClusterDecls

IsQuorum(S) == S \in Quorums

HasQuorum(S) == \E q \in Quorums : q \subseteq S

QuorumsOverlap(q1, q2) == q1 \cap q2 # {}

AllQuorumMembers(q, P(_)) == \A n \in q : P(n)

ExistsQuorumFor(P(_)) == \E q \in Quorums : AllQuorumMembers(q, P)

=============================================================================
