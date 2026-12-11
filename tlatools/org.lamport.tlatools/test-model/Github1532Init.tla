-------------------------- MODULE Github1532Init --------------------------
\* https://github.com/tlaplus/tlaplus/issues/1532
EXTENDS Naturals
VARIABLES x, f, y

Init ==
    /\ x = 1
    /\ f = [i \in UNION {1..2} |-> i = x]
    /\ f[1]
    /\ y = 1

Next == UNCHANGED <<x, f, y>>
Inv == y = 0
=============================================================================
