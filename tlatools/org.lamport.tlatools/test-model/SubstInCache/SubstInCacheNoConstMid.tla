---- MODULE SubstInCacheNoConstMid ----
VARIABLE x

\* Instantiates a variable-only module with x <- x, building a cached empty
\* BuiltTable whose forbiddenOuterKinds includes VariableDeclKind.
Inner == INSTANCE SubstInCacheNoConstInner

ReadMidX == Inner!ReadX
====
