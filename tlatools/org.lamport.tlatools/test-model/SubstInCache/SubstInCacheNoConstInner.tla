---- MODULE SubstInCacheNoConstInner ----
EXTENDS Naturals, TLC
VARIABLE x

\* All substitutions are identity variables when instantiated with root x,
\* producing an empty BuiltTable.
EvalNoConst == TLCEval(1 + 2)
ReadX == x
====
