------------------------ MODULE Github1515DoubleEval -----------------------
\* https://github.com/tlaplus/tlaplus/issues/1515
\*
\* The argument of the function application in the liveness property below
\* is side-effecting (TLC!PrintT).  Liveness translation must evaluate the
\* argument exactly once when it converts the property into the tableau,
\* i.e. "ARG-EVALUATED" must be printed exactly once.  It used to be
\* printed twice: once by Liveness itself and once more when it called
\* ITool#getFcnContext, which evaluates the argument again.
EXTENDS Naturals, TLC

VARIABLE pc

F == [i \in Nat |-> FALSE]

Init == pc = 0
Next == UNCHANGED pc
Spec == Init /\ [][Next]_pc

Prop == F[IF PrintT("ARG-EVALUATED") THEN 2 ELSE 3] ~> FALSE
============================================================================
