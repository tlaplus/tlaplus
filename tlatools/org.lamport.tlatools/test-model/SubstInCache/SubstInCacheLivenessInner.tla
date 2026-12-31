---- MODULE SubstInCacheLivenessInner ----
EXTENDS Naturals, TLC
CONSTANT C
VARIABLES x, m

EvalC == TLCEval(C + 10)

Advance ==
  /\ x < 2
  /\ x' = x + 1
  /\ m' = [m EXCEPT ![1] = x']

StutterSelf == UNCHANGED <<x, m>>
====
