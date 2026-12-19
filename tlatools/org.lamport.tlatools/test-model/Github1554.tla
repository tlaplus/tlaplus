---- MODULE Github1554 ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
Next == x < N /\ x' = x + 1
Spec == x = 0 /\ [][Next]_x /\ WF_x(Next)
Done == <>(x = N)
====
