------------------------ MODULE Github1550SameStepLazyFcn ------------------------
\* Verifies that a lazy function with an action-level body constructed and
\* applied on the same step still binds primed variables in the successor.
EXTENDS Naturals
VARIABLES x, y

Init ==
    /\ x = 0
    /\ y = 0

Next ==
    \/ [i \in UNION {1..2} |-> x' = 1][1] /\ UNCHANGED y
    \/ (x = 1 /\ ENABLED ([i \in UNION {1..2} |-> x' = 2][1]) /\ [i \in UNION {1..2} |-> y' = 1][1] /\ UNCHANGED x)

Inv == y = 0
=============================================================================
