------------------------ MODULE Github1527TableauRecovery ------------------------
\* https://github.com/tlaplus/tlaplus/issues/1527
\* A leads-to property checked via a tableau whose lasso lies in states
\* explored after a mid-run checkpoint.
EXTENDS Naturals
VARIABLES x, y

Init == x = 0 /\ y = 0

Next ==
    \/ (x < 10 /\ x' = x + 1 /\ y' = 0)
    \/ (x = 10 /\ x' = 11 /\ y' = 0)
    \/ (x = 11 /\ x' = 10 /\ y' = 0)
    \/ (x = 0 /\ x' = 1 /\ y' = 1)
    \/ (x = 1 /\ y = 1 /\ x' = 2 /\ y' = 1)

Prop == (x = 10) ~> (x = 99)
=============================================================================
