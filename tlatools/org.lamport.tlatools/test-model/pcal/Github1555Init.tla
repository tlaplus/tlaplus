--------------------------- MODULE Github1555Init ---------------------------
\* https://github.com/tlaplus/tlaplus/issues/1555 for a variable declaration.
\* The initial value TRUE /\ FALSE spans two lines. Without parentheses it is
\* translated to x = TRUE /\ FALSE, which leaves Init without initial states.

(* --algorithm Github1555Init
variables x = TRUE
             /\ FALSE;
begin
  Lbl:
    skip;
end algorithm; *)
\* BEGIN TRANSLATION
VARIABLES pc, x

vars == << pc, x >>

Init == (* Global variables *)
        /\ x = ( TRUE
                /\ FALSE)
        /\ pc = "Lbl"

Lbl == /\ pc = "Lbl"
       /\ TRUE
       /\ pc' = "Done"
       /\ x' = x

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == Lbl
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION

Inv == x = TRUE
=============================================================================
