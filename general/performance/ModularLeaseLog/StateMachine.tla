---------------------------- MODULE StateMachine ----------------------------
EXTENDS ClusterDecls

IsValOrNil(v) == v \in (Values \cup {Nil})

StoreTypeOK ==
    /\ applied \in [Nodes -> 0..MaxLogLen]
    /\ \A n \in Nodes : applied[n] <= commitIdx[n]
    /\ DOMAIN kv = Nodes
    /\ \A n \in Nodes :
         /\ DOMAIN kv[n] = Keys
         /\ \A k \in Keys : IsValOrNil(kv[n][k])

StoreInit ==
    /\ applied = [n \in Nodes |-> 0]
    /\ kv = [n \in Nodes |-> [k \in Keys |-> Nil]]

HasUnapplied(n) == applied[n] < commitIdx[n]

NextApplyIdx(n) == applied[n] + 1

EntryToApply(n) == log[n][NextApplyIdx(n)]

ReadKey(n, k) == kv[n][k]

ApplyNext(n) ==
    LET e == EntryToApply(n)
    IN /\ applied' = [applied EXCEPT ![n] = NextApplyIdx(n)]
       /\ kv' = [kv EXCEPT ![n][e.key] = e.val]

ConsistentAtApplied(n1, n2, k) ==
    (applied[n1] = applied[n2]) => (ReadKey(n1, k) = ReadKey(n2, k))

AppliedBoundOK(n) == applied[n] <= commitIdx[n]

=============================================================================
