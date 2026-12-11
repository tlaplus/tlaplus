---- MODULE SubstInCacheSimu ----
EXTENDS Naturals, TLC
CONSTANT C
VARIABLES x, y

Flag == TRUE
Op(n) == n + 1

I == INSTANCE SubstInCacheInner
Mid == INSTANCE SubstInCacheMid WITH x <- y, C <- 10

Init == x = 0 /\ y = 10

StepX(k) ==
  /\ x + k <= 3
  /\ x' = x + k
  /\ UNCHANGED y

StepY ==
  /\ y < 12
  /\ y' = y + 1
  /\ UNCHANGED x

Reset ==
  /\ x = 3
  /\ x' = 0
  /\ y' = 10

Next ==
  \/ (\E k \in {1, 2} : StepX(k))
  \/ StepY
  \/ Reset

StateConstraint == I!Compute(0) <= 10 /\ Mid!MidCompute(0) <= 30

ActionConstraint ==
  /\ I!Compute(0) = x + C + 1
  /\ TLCGet("action").name \in {"StepX", "StepY", "Reset"}
  /\ (TLCGet("action").name = "StepX") => (TLCGet("action").context.k \in {1, 2})

Inv ==
  /\ I!Compute(0) = x + C + 1
  /\ Mid!MidCompute(0) = y + 10 + 1
  /\ (ENABLED (I!Step)) <=> (x < 3)
====
