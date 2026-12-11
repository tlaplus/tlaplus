------------------------ MODULE Github1532ActionArg ------------------------
\* https://github.com/tlaplus/tlaplus/issues/1532
VARIABLE x

Init == x = 0

\* The body has action level only after P is bound to the actual argument.
Fcn(P) == [i \in {1} |-> P]

Next == Fcn(x' = 1)[1]

\* P is bound before TLC branches the context for ENABLED.
CanApply(P) == ENABLED Fcn(P)[1]
NextEnabled == CanApply(x' = 1) /\ x' = 1

Inv == x = 0
=============================================================================
