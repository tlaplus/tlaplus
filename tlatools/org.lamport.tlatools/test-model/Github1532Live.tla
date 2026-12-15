-------------------------- MODULE Github1532Live --------------------------
\* https://github.com/tlaplus/tlaplus/issues/1532
EXTENDS Naturals
VARIABLE x

F == [i \in UNION {1..2} |-> i = x]
Init == x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
\* F[1] is 1 = x, which is false, so the leads-to holds.
Prop == F[1] ~> FALSE
=============================================================================
