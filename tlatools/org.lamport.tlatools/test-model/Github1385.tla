---- MODULE Github1385 ----
EXTENDS Naturals

VARIABLE x

Spec == x = 0 /\ [][x < 3 /\ x' = x + 1]_x

\* Violated in a reachable state, which -continue reports and then continues.
Inv == x # 2

\* Violated by stuttering, which liveness checking reports after the safety violation.
Live == <>(x = 3)
====
