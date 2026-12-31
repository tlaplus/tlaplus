----------------------------- MODULE Github1521I -----------------------------
EXTENDS Github1521Controls

WithArg(v) == [<<v>> EXCEPT ![1] = @']

OperatorArgument == Step(
    WithArg(x) = <<x'>>
)

=============================================================================
