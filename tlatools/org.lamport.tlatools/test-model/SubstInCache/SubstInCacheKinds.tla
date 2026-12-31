---- MODULE SubstInCacheKinds ----
EXTENDS Naturals
VARIABLE x

Inc(n) == n + 1
Dec(n) == n - 1

\* Exercises every static branch in Tool.tryBuildStaticSubstTable:
\* NumeralKind (5), StringKind ("ok"), BuiltInKind (TRUE, BOOLEAN),
\* infix OpArgNode (+), user-defined OpArgNode (Inc), and identity var (x <- x).
StaticInst ==
  INSTANCE SubstInCacheKindsInner
    WITH Num <- 5,
         Str <- "ok",
         Flag <- TRUE,
         BoolSet <- BOOLEAN,
         BinOp <- +,
         UnaryOp <- Inc

\* Exercises non-cacheable compound expression fallback (Num <- 2 + 4).
ExprInst ==
  INSTANCE SubstInCacheKindsInner
    WITH Num <- 2 + 4,
         Str <- "ok",
         Flag <- TRUE,
         BoolSet <- BOOLEAN,
         BinOp <- +,
         UnaryOp <- Inc

\* Exercises OpArgNode referencing a FormalParamKind (must not be statically cached).
HigherOrder(F(_)) ==
  INSTANCE SubstInCacheKindsInner
    WITH Num <- 5,
         Str <- "ok",
         Flag <- TRUE,
         BoolSet <- BOOLEAN,
         BinOp <- +,
         UnaryOp <- F

\* Exercises substituting an instance VARIABLE with a constant/operator (Github #702)
\* even when the root module ALSO declares a same-named VARIABLE x:
\* must NOT bind a bare Value to a VariableDeclKind in BuiltTable, because getVar,
\* getPrimedVar, UNCHANGED, Init, Next, and ENABLED rely on LazyValue to distinguish
\* non-variable substitutions from state variables.
ConstVal == 0
ConstVarInst ==
  INSTANCE SubstInCacheKindsInner
    WITH x <- ConstVal,
         Num <- 5,
         Str <- "ok",
         Flag <- TRUE,
         BoolSet <- BOOLEAN,
         BinOp <- +,
         UnaryOp <- Inc

ConstLitVarInst ==
  INSTANCE SubstInCacheKindsInner
    WITH x <- 0,
         Num <- 5,
         Str <- "ok",
         Flag <- TRUE,
         BoolSet <- BOOLEAN,
         BinOp <- +,
         UnaryOp <- Inc

Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ ConstVarInst!KeepX /\ ConstLitVarInst!KeepX

Inv ==
  /\ StaticInst!Result = x + 5 + 1
  /\ ExprInst!Result = x + 6 + 1
  /\ HigherOrder(Inc)!Result = x + 5 + 1
  /\ HigherOrder(Dec)!Result = x + 5 - 1
  /\ ConstVarInst!Result = 0 + 5 + 1
  /\ ConstLitVarInst!Result = 0 + 5 + 1
  /\ ~ConstVarInst!InitOne
  /\ ~ConstLitVarInst!InitOne
  /\ ~(ENABLED ConstVarInst!StepOne)
  /\ ~(ENABLED ConstLitVarInst!StepOne)
====
