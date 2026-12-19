----------------------------- MODULE Github1555 -----------------------------
\* Reproducer for https://github.com/tlaplus/tlaplus/issues/1555
\* The right-hand side of x := TRUE /\ FALSE spans two lines. Without
\* parentheses it is translated to x' = TRUE /\ FALSE, which disables the
\* first branch of the either.

(* --algorithm Github1555
variables x = TRUE;
begin
  Choose:
    either
      x := TRUE
         /\ FALSE;
    or
      skip;
    end either;
end algorithm; *)
\* BEGIN TRANSLATION
VARIABLES pc, x

vars == << pc, x >>

Init == (* Global variables *)
        /\ x = TRUE
        /\ pc = "Choose"

Choose == /\ pc = "Choose"
          /\ \/ /\ x' = (  TRUE
                         /\ FALSE)
             \/ /\ TRUE
                /\ x' = x
          /\ pc' = "Done"

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == Choose
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION

Inv == x = TRUE
=============================================================================
