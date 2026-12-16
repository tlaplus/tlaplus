--------------------------------- MODULE MC ---------------------------------
EXTENDS ModularLeaseLog, TLC

StateConstraint ==
    /\ Cardinality(msgs) <= 11
    /\ Cardinality({ m \in msgs : m.type = "appendReq" }) <= 2

PostCondition ==
    /\ TLCGet("generated") = 294874
    /\ TLCGet("distinct") = 42485

=============================================================================
