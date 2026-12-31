------------------------------ MODULE Github606 ------------------------------
\* The example of https://github.com/tlaplus/tlaplus/issues/606, reduced to the
\* procedure that ends with `call fun0(); return;`. The return has to restore
\* the parameter fun1_arg of the calling process.

EXTENDS Naturals, Sequences, TLC

(* --algorithm Github606 {

procedure fun0() {
fun00:
    return;
}

procedure fun1(fun1_arg = 0) {
fun10:
    if (fun1_arg = 1) {
        call fun0();
        return;
    };
fun11:
    call fun1(1);
fun12:
    assert fun1_arg = 0;
    return;
}

process (proc \in 1..2) {
main0:
    call fun1(0);
}

} *)
\* BEGIN TRANSLATION (chksum(pcal) = "148a4721" /\ chksum(tla) = "c6968dc8")
VARIABLES pc, stack, fun1_arg

vars == << pc, stack, fun1_arg >>

ProcSet == (1..2)

Init == (* Procedure fun1 *)
        /\ fun1_arg = [ self \in ProcSet |-> 0]
        /\ stack = [self \in ProcSet |-> << >>]
        /\ pc = [self \in ProcSet |-> "main0"]

fun00(self) == /\ pc[self] = "fun00"
               /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
               /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
               /\ UNCHANGED fun1_arg

fun0(self) == fun00(self)

fun10(self) == /\ pc[self] = "fun10"
               /\ IF fun1_arg[self] = 1
                     THEN /\ /\ fun1_arg' = [fun1_arg EXCEPT ![self] = Head(stack[self]).fun1_arg]
                             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "fun0",
                                                                      pc        |->  Head(stack[self]).pc ] >>
                                                                  \o Tail(stack[self])]
                          /\ pc' = [pc EXCEPT ![self] = "fun00"]
                     ELSE /\ pc' = [pc EXCEPT ![self] = "fun11"]
                          /\ UNCHANGED << stack, fun1_arg >>

fun11(self) == /\ pc[self] = "fun11"
               /\ /\ fun1_arg' = [fun1_arg EXCEPT ![self] = 1]
                  /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "fun1",
                                                           pc        |->  "fun12",
                                                           fun1_arg  |->  fun1_arg[self] ] >>
                                                       \o stack[self]]
               /\ pc' = [pc EXCEPT ![self] = "fun10"]

fun12(self) == /\ pc[self] = "fun12"
               /\ Assert(fun1_arg[self] = 0, 
                         "Failure of assertion at line 24, column 5.")
               /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
               /\ fun1_arg' = [fun1_arg EXCEPT ![self] = Head(stack[self]).fun1_arg]
               /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]

fun1(self) == fun10(self) \/ fun11(self) \/ fun12(self)

main0(self) == /\ pc[self] = "main0"
               /\ /\ fun1_arg' = [fun1_arg EXCEPT ![self] = 0]
                  /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "fun1",
                                                           pc        |->  "Done",
                                                           fun1_arg  |->  fun1_arg[self] ] >>
                                                       \o stack[self]]
               /\ pc' = [pc EXCEPT ![self] = "fun10"]

proc(self) == main0(self)

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == /\ \A self \in ProcSet: pc[self] = "Done"
               /\ UNCHANGED vars

Next == (\E self \in ProcSet: fun0(self) \/ fun1(self))
           \/ (\E self \in 1..2: proc(self))
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION 
=============================================================================
