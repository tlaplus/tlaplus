---- MODULE SubstInCacheViolation ----
EXTENDS Naturals, TLC
CONSTANTS C, DynC
VARIABLE x

Flag == TRUE
Op(n) == n + 1
GetLevel == TLCGet("level")

I == INSTANCE SubstInCacheInner
DynMod == INSTANCE SubstInCacheInner WITH C <- DynC

Init == x = 0
Next == I!Step

\* Holds on every state; would fail at level >= 2 if DynC were statically cached.
DynConstFresh == DynMod!Compute(0) = x + TLCGet("level") + 1

\* Violated at x = 3 (I!Compute(0) = 6), triggering FastTool -> CallStackTool replay.
BoundInv == I!Compute(0) < 6

TraceAlias ==
  [ x |-> x,
    computed |-> I!Compute(0),
    action |-> TLCGet("action").name ]
====
