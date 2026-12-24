---- MODULE SubstInCacheKindsInner ----
EXTENDS Naturals
CONSTANTS Num, Str, Flag, BoolSet, BinOp(_, _), UnaryOp(_)
VARIABLE x

Result ==
  IF Flag /\ (Flag \in BoolSet) /\ Str = "ok"
  THEN UnaryOp(BinOp(x, Num))
  ELSE 0

KeepX == UNCHANGED x
InitOne == x = 1
StepOne == x' = 1
====
