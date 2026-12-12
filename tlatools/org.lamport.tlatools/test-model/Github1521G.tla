----------------------------- MODULE Github1521G -----------------------------
EXTENDS Github1521Controls

\* The inner path uses an outer @.
NestedPath == Step(
    [<<1>> EXCEPT ![1] = [<<x>> EXCEPT ![@] = @']] = <<<<x'>>>>
)

=============================================================================
