------------------------ MODULE Github1521Controls -------------------------
VARIABLES x, checks

Init == /\ x = FALSE
        /\ checks = TRUE

Step(check) == /\ x' = ~x
               /\ checks' = check
AllCorrect == checks

\* Control: prime encloses the whole EXCEPT.
WholePrime == Step(
    [<<x>> EXCEPT ![1] = @]' = <<x'>>
)

\* Control: repeated unprimed @.
Unprimed == Step(
    [<<x>> EXCEPT ![1] = @ /\ @] = <<x>>
)

=============================================================================
