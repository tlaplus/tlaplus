---------------------------- MODULE Github1393 ----------------------------
EXTENDS Naturals

VARIABLE x

vars == <<x>>
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_vars

TypeOK == x \in 0..2
BoxedTypeOK == []TypeOK

=============================================================================
