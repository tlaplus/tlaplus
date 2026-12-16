----------------------------- MODULE Github1521C -----------------------------
EXTENDS Github1521Controls

Unchanged == Step(
    [<<x>> EXCEPT ![1] = UNCHANGED @] = <<UNCHANGED x>>
)

=============================================================================
