---- MODULE SubstInCacheLiveness ----
EXTENDS Naturals, TLC
CONSTANT C
VARIABLES x, y, m, m2

vars == <<x, y, m, m2>>

\* Identity-elided variables with C = 1.
I == INSTANCE SubstInCacheLivenessInner
\* Remapped variables (x <- y, m <- m2) with C = 10.
Remapped == INSTANCE SubstInCacheLivenessInner WITH C <- 10, x <- y, m <- m2
\* Identity-variable-only instantiation (empty BuiltTable).
NoConst == INSTANCE SubstInCacheNoConstInner

Init ==
  /\ x = 0
  /\ y = 0
  /\ m = [i \in {1} |-> 0]
  /\ m2 = [i \in {1} |-> 0]

StepX == I!Advance /\ Remapped!StutterSelf
StepY == Remapped!Advance /\ I!StutterSelf
Reset ==
  /\ x = 2 /\ y = 2
  /\ x' = 0 /\ y' = 0
  /\ m' = [m EXCEPT ![1] = 0]
  /\ m2' = [m2 EXCEPT ![1] = 0]

Next == StepX \/ StepY \/ Reset

Spec ==
  /\ Init
  /\ [][Next]_vars
  /\ WF_vars(StepX)
  /\ WF_vars(StepY)
  /\ WF_vars(Reset)

Inv ==
  /\ m[1] = x
  /\ m2[1] = y
  /\ I!EvalC = 11
  /\ Remapped!EvalC = 20
  /\ NoConst!EvalNoConst = 3
  /\ NoConst!ReadX = x

Liveness ==
  /\ <>(x = 2 /\ y = 2)
  /\ []<>(x = 0 /\ y = 0)
  /\ []<>(m[1] = 2 /\ m2[1] = 2)
====
