----------------------------- MODULE Github1521F -----------------------------
EXTENDS Github1521Controls

\* The inner EXCEPT uses an outer @ as its base.
NestedBase == Step(
    [<<<<x>>>> EXCEPT ![1] = [@ EXCEPT ![1] = @']] = <<<<x'>>>>
)

=============================================================================
