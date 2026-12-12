----------------------------- MODULE Github1521E -----------------------------
EXTENDS Github1521Controls

\* The second @ refers to the result of the preceding update.
PriorUpdate == Step(
    [<<x>> EXCEPT ![1] = ~@, ![1] = @'] = <<~x'>>
)

=============================================================================
