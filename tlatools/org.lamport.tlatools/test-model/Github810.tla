---- MODULE Github810 ----
EXTENDS Integers

VARIABLE x

Init == x = 0

Next == TRUE /\ (x' = 1 \/ x' = CHOOSE y \in {} : TRUE)

Inv == x = 0
====
