------------------------------ MODULE Github431 ------------------------------
\* Reproducer for https://github.com/tlaplus/tlaplus/issues/431
\* A procedure that a fair process calls through a macro must get the same
\* fairness condition as a procedure that the process calls directly.

EXTENDS Integers, Sequences

(* --algorithm FairMacroCall {
variables called = [i \in 1..4 |-> FALSE];

macro CallMark() { call Mark(); }

macro Nested() { CallMark(); }

macro CallMarkGoto() { call Mark(); goto Done; }

procedure Mark() {
Body:
    called[self] := TRUE;
    return;
}

procedure Indirect() {
Forward:
    CallMark();
Back:
    return;
}

fair process (First = 1) {
A:  Nested();
}

fair process (Second = 2) {
B:  call Indirect();
}

fair+ process (Third = 3) {
C:  CallMarkGoto();
}

process (Unfair = 4) {
D:  CallMark();
}
} *)
\* BEGIN TRANSLATION
VARIABLES pc, called, stack

vars == << pc, called, stack >>

ProcSet == {1} \cup {2} \cup {3} \cup {4}

Init == (* Global variables *)
        /\ called = [i \in 1..4 |-> FALSE]
        /\ stack = [self \in ProcSet |-> << >>]
        /\ pc = [self \in ProcSet |-> CASE self = 1 -> "A"
                                        [] self = 2 -> "B"
                                        [] self = 3 -> "C"
                                        [] self = 4 -> "D"]

Body(self) == /\ pc[self] = "Body"
              /\ called' = [called EXCEPT ![self] = TRUE]
              /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
              /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]

Mark(self) == Body(self)

Forward(self) == /\ pc[self] = "Forward"
                 /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Mark",
                                                          pc        |->  "Back" ] >>
                                                      \o stack[self]]
                 /\ pc' = [pc EXCEPT ![self] = "Body"]
                 /\ UNCHANGED called

Back(self) == /\ pc[self] = "Back"
              /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
              /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
              /\ UNCHANGED called

Indirect(self) == Forward(self) \/ Back(self)

A == /\ pc[1] = "A"
     /\ stack' = [stack EXCEPT ![1] = << [ procedure |->  "Mark",
                                           pc        |->  "Done" ] >>
                                       \o stack[1]]
     /\ pc' = [pc EXCEPT ![1] = "Body"]
     /\ UNCHANGED called

First == A

B == /\ pc[2] = "B"
     /\ stack' = [stack EXCEPT ![2] = << [ procedure |->  "Indirect",
                                           pc        |->  "Done" ] >>
                                       \o stack[2]]
     /\ pc' = [pc EXCEPT ![2] = "Forward"]
     /\ UNCHANGED called

Second == B

C == /\ pc[3] = "C"
     /\ stack' = [stack EXCEPT ![3] = << [ procedure |->  "Mark",
                                           pc        |->  "Done" ] >>
                                       \o stack[3]]
     /\ pc' = [pc EXCEPT ![3] = "Body"]
     /\ UNCHANGED called

Third == C

D == /\ pc[4] = "D"
     /\ stack' = [stack EXCEPT ![4] = << [ procedure |->  "Mark",
                                           pc        |->  "Done" ] >>
                                       \o stack[4]]
     /\ pc' = [pc EXCEPT ![4] = "Body"]
     /\ UNCHANGED called

Unfair == D

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == /\ \A self \in ProcSet: pc[self] = "Done"
               /\ UNCHANGED vars

Next == First \/ Second \/ Third \/ Unfair
           \/ (\E self \in ProcSet: Mark(self) \/ Indirect(self))
           \/ Terminating

Spec == /\ Init /\ [][Next]_vars
        /\ WF_vars(First) /\ WF_vars(Mark(1))
        /\ WF_vars(Second) /\ WF_vars(Indirect(2)) /\ WF_vars(Mark(2))
        /\ SF_vars(Third) /\ SF_vars(Mark(3))

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION

Fair == \A i \in 1..3 : <>(called[i] /\ pc[i] = "Done")
=============================================================================
