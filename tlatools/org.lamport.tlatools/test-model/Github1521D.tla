----------------------------- MODULE Github1521D -----------------------------
EXTENDS Github1521Controls

Index(b) == IF b THEN 2 ELSE 1

PrimedPath == Step(
    [<<FALSE, TRUE>> EXCEPT ![Index(x)] = @'] =
       [<<FALSE, TRUE>> EXCEPT ![Index(x)] = x']
)

=============================================================================
