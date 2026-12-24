---- MODULE SubstInCacheMid ----
EXTENDS Naturals
CONSTANTS C, Flag, Op(_)
VARIABLE x

\* Implicitly instantiates SubstInCacheInner with x <- x and C <- C.
\* When SubstInCacheMid itself is instantiated with x <- y and C <- 10,
\* Inner's cached static table must not elide x or read root C.
Inner == INSTANCE SubstInCacheInner

MidCompute(a) == Inner!Compute(a)
====
