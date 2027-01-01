------------------------ MODULE Github1550ActionBodyMissed ------------------------
\* https://github.com/tlaplus/tlaplus/issues/1550
\* Complementary direction: x' # x is TRUE on Build (x = 0 -> x = 1), so f[1]
\* is TRUE in state x = 1 and Inv MUST be violated.
EXTENDS Naturals
VARIABLES x, f, y

Init ==
    /\ x = 0
    /\ y = 0
    /\ f = [i \in UNION {1..2} |-> FALSE]

Build ==
    /\ x = 0
    /\ x' = 1
    /\ f' = [i \in UNION {1..2} |-> x' # x]
    /\ UNCHANGED y

Next ==
    \/ Build
    \/ /\ x = 1
       /\ UNCHANGED x
       /\ f[1]
       /\ y' = 1
       /\ UNCHANGED f
    \/ UNCHANGED <<x, f, y>>

Inv == y = 0
View == <<x, y>>
=============================================================================
