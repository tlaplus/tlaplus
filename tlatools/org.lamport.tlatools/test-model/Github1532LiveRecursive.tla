---------------------- MODULE Github1532LiveRecursive ----------------------
EXTENDS Naturals

VARIABLE x

Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)

\* Starting at zero, the recursion reaches n = x in every reachable state.
f[n \in Nat] == IF x = n THEN TRUE ELSE f[n + 1]
fDisjunction[n \in Nat] == (x = n) \/ fDisjunction[n + 1]
fFiniteDomain[n \in 0..5] == IF x = n THEN TRUE ELSE fFiniteDomain[n + 1]
fConstantGuard[n \in Nat] == IF n = 2 THEN x \in 0..2 ELSE fConstantGuard[n + 1]
fStateDependentArg[n \in Nat] == IF x = n THEN TRUE ELSE fStateDependentArg[n + 1 + (x - x)]

StateDependentGuard == []<>f[0]
Violated == <>[]~f[0]
Disjunction == []<>fDisjunction[0]
FiniteDomain == []<>fFiniteDomain[0]
ConstantGuard == []<>fConstantGuard[0]
Equality == []<>(f[0] = TRUE)
StateDependentArg == []<>fStateDependentArg[0]

\* RECURSIVE operators.  Each gets its own RECURSIVE declaration because SANY
\* assigns all operators of one declaration the same level, and opTemporal is
\* temporal.

\* Each call builds a new function value that is not a recursive function
\* definition, so the recursion goes through the operator.
RECURSIVE opFcn(_)
opFcn(S) == [i \in Nat |-> IF x = i THEN TRUE ELSE opFcn(S)[i + 1]]
RECURSIVE opFcnConstantGuard(_)
opFcnConstantGuard(S) == [i \in Nat |-> IF i = 2 THEN x \in 0..2 ELSE opFcnConstantGuard(S)[i + 1]]
\* A state-level RECURSIVE operator applied directly.
RECURSIVE opState(_)
opState(n) == IF x = n THEN TRUE ELSE opState(n + 1)
\* A function and a RECURSIVE operator that call each other.
RECURSIVE opViaFcn(_)
fViaOp[n \in Nat] == IF x = n THEN TRUE ELSE opViaFcn(n + 1)
opViaFcn(n) == fViaOp[n]
\* A temporal-level RECURSIVE operator that applies a recursive function.
RECURSIVE opTemporal(_)
opTemporal(n) == IF n = 0 THEN []<>f[0] ELSE opTemporal(n - 1)

OpFcn == []<>opFcn(0)[0]
OpFcnViolated == <>[]~opFcn(0)[0]
OpFcnConstantGuard == []<>opFcnConstantGuard(0)[0]
OpState == []<>opState(0)
OpMutual == []<>fViaOp[0]
OpTemporal == opTemporal(3)
OpTemporalViolated == ~opTemporal(3)
=============================================================================
