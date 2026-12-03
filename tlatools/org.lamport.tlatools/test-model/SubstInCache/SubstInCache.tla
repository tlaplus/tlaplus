---- MODULE SubstInCache ----
EXTENDS Naturals, TLC
CONSTANTS C
VARIABLES x, y

Flag == TRUE
Op(n) == n + 1

\* 1. Static instantiation with identity variable x <- x, constant C, OpDef Flag, and OpArg Op.
I == INSTANCE SubstInCacheInner

\* 2. Nested instantiation that remaps x <- y and C <- 10 through an outer frame.
Mid == INSTANCE SubstInCacheMid WITH x <- y, C <- 10

\* 2b. Exercises forbiddenOuterKinds on a cached empty BuiltTable: NoConst
\* uses identity elision (reads root x), while MidNoConst remaps x <- y so
\* the inner SubstInNode must reject its cached table and read y.
NoConst == INSTANCE SubstInCacheNoConstInner
MidNoConst == INSTANCE SubstInCacheNoConstMid WITH x <- y

\* 3. Parameterized instantiation whose substitution depends on a formal parameter.
P(k) == INSTANCE SubstInCacheInner WITH C <- k

\* 4. Dynamic substitution whose expression depends on TLCGet("level").
Dyn == INSTANCE SubstInCacheInner WITH C <- TLCGet("level")

Init == x = 0 /\ y = 10

Next ==
  \/ (I!Step /\ UNCHANGED y)
  \/ (y < 12 /\ y' = y + 1 /\ UNCHANGED x)

\* Deep formal-parameter nesting over a cached BuiltTable frame.
Wrap3(a, b, d) == I!Compute(a + b + d)
Wrap2(a, b) == Wrap3(a, b, 1)
Wrap1(a) == Wrap2(a, 2)

\* 5. OpArg referencing a LET-defined operator that captures an outer formal param.
LetOpArg(a) ==
  LET H(n) == n + a
      L == INSTANCE SubstInCacheInner WITH Op <- H
  IN L!Compute(0)

\* 6. LET-bound 0-arg operator depending on a formal parameter passed via WITH.
LetShadow(b) ==
  LET LocalFlag == b
      S == INSTANCE SubstInCacheInner WITH Flag <- LocalFlag
  IN S!Compute(0)

Inv ==
  /\ I!Compute(0) = x + C + 1
  /\ Wrap1(3) = x + C + 7
  /\ Mid!MidCompute(0) = y + 10 + 1
  /\ NoConst!ReadX = x
  /\ MidNoConst!ReadMidX = y
  /\ P(5)!Compute(0) = x + 5 + 1
  /\ P(7)!Compute(0) = x + 7 + 1
  /\ Dyn!Compute(0) = x + TLCGet("level") + 1
  /\ LetOpArg(10) = x + C + 10
  /\ LetOpArg(20) = x + C + 20
  /\ LetShadow(TRUE) = x + C + 1
  /\ LetShadow(FALSE) = 0
  /\ (ENABLED (I!Step)) <=> (x < 3)
  /\ (ENABLED (I!Step /\ x' = x + 1)) <=> (x < 3)
  /\ ~(ENABLED (I!Step /\ x' = x))
  /\ ~(ENABLED (Mid!Inner!Step))
  /\ I!EnabledStep <=> (x < 3)
====
