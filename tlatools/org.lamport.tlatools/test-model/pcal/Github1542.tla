----------------------------- MODULE Github1542 -----------------------------
\* Regression test for https://github.com/tlaplus/tlaplus/issues/1542

---- MODULE Lib ----
x == [p |-> [x |-> TRUE], x |-> TRUE]
Pair(a) == <<a, a>>
====

Q == INSTANCE Lib

(* --algorithm QualifiedOperator {
variables result = <<>>;

macro Update(op) {
    x := [Q!op EXCEPT !.x = <<x, Q!x>>];
}

\* Both processes declare x. In R, the argument and the EXCEPT index
\* must use the new value of the renamed variable.
process (R \in {"r"})
variables x = 1;
{
Check:
    x := 2;
    result := [Q!Pair(x) EXCEPT ![x] = 1];
}

process (P \in {"p"})
variables x = FALSE;
{
Start:
    await result # <<>>;
    Update(x);
}
} *)
\* BEGIN TRANSLATION (chksum(pcal) = "c1e7a6a6" /\ chksum(tla) = "61e38f0d")
\* Process variable x of process R at line 21 col 11 changed to x_
VARIABLES pc, result, x_, x

vars == << pc, result, x_, x >>

ProcSet == ({"r"}) \cup ({"p"})

Init == (* Global variables *)
        /\ result = <<>>
        (* Process R *)
        /\ x_ = [self \in {"r"} |-> 1]
        (* Process P *)
        /\ x = [self \in {"p"} |-> FALSE]
        /\ pc = [self \in ProcSet |-> CASE self \in {"r"} -> "Check"
                                        [] self \in {"p"} -> "Start"]

Check(self) == /\ pc[self] = "Check"
               /\ x_' = [x_ EXCEPT ![self] = 2]
               /\ result' = [Q!Pair(x_'[self]) EXCEPT ![x_'[self]] = 1]
               /\ pc' = [pc EXCEPT ![self] = "Done"]
               /\ x' = x

R(self) == Check(self)

Start(self) == /\ pc[self] = "Start"
               /\ result # <<>>
               /\ x' = [x EXCEPT ![self] = [Q!x EXCEPT !.x = <<x[self], Q!x>>]]
               /\ pc' = [pc EXCEPT ![self] = "Done"]
               /\ UNCHANGED << result, x_ >>

P(self) == Start(self)

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == /\ \A self \in ProcSet: pc[self] = "Done"
               /\ UNCHANGED vars

Next == (\E self \in {"r"}: R(self))
           \/ (\E self \in {"p"}: P(self))
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION

IndexCorrect == pc["r"] = "Done" => result = <<2, 1>>
Inv == pc["p"] = "Done" => x["p"] # [Q!x EXCEPT !.x = <<FALSE, Q!x>>]
=============================================================================
