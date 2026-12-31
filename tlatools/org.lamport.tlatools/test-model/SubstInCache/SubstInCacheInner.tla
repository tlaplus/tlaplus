---- MODULE SubstInCacheInner ----
EXTENDS Naturals
CONSTANTS C, Flag, Op(_)
VARIABLE x

Compute(a) == IF Flag THEN Op(x + C + a) ELSE 0

Step == x < 3 /\ x' = x + 1

EnabledStep == ENABLED Step
====
