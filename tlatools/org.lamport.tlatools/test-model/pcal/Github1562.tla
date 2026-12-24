----------------------------- MODULE Github1562 -----------------------------
\* Reproducer for https://github.com/tlaplus/tlaplus/issues/1562
\* The `call P(); return;` in the inner call of Q has to restore the parameter b
\* of the outer call. Otherwise, Q2 assigns 2 instead of 1 to x.

EXTENDS Integers, Sequences, TLC

(* --algorithm Github1562
variables x = 0;

procedure P()
begin
  P1: return;
end procedure;

procedure Q(b = 0)
begin
  Q1: if b = 1 then
        call Q(2);
      else
        call P();
        return;
      end if;
  Q2: x := b;
  Q3: return;
end procedure;

begin
  M1: call Q(1);
  M2: assert x = 1;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "f657ad84" /\ chksum(tla) = "c126c985")
VARIABLES pc, x, stack, b

vars == << pc, x, stack, b >>

Init == (* Global variables *)
        /\ x = 0
        (* Procedure Q *)
        /\ b = 0
        /\ stack = << >>
        /\ pc = "M1"

P1 == /\ pc = "P1"
      /\ pc' = Head(stack).pc
      /\ stack' = Tail(stack)
      /\ UNCHANGED << x, b >>

P == P1

Q1 == /\ pc = "Q1"
      /\ IF b = 1
            THEN /\ /\ b' = 2
                    /\ stack' = << [ procedure |->  "Q",
                                     pc        |->  "Q2",
                                     b         |->  b ] >>
                                 \o stack
                 /\ pc' = "Q1"
            ELSE /\ /\ b' = Head(stack).b
                    /\ stack' = << [ procedure |->  "P",
                                     pc        |->  Head(stack).pc ] >>
                                 \o Tail(stack)
                 /\ pc' = "P1"
      /\ x' = x

Q2 == /\ pc = "Q2"
      /\ x' = b
      /\ pc' = "Q3"
      /\ UNCHANGED << stack, b >>

Q3 == /\ pc = "Q3"
      /\ pc' = Head(stack).pc
      /\ b' = Head(stack).b
      /\ stack' = Tail(stack)
      /\ x' = x

Q == Q1 \/ Q2 \/ Q3

M1 == /\ pc = "M1"
      /\ /\ b' = 1
         /\ stack' = << [ procedure |->  "Q",
                          pc        |->  "M2",
                          b         |->  b ] >>
                      \o stack
      /\ pc' = "Q1"
      /\ x' = x

M2 == /\ pc = "M2"
      /\ Assert(x = 1, "Failure of assertion at line 30, column 7.")
      /\ pc' = "Done"
      /\ UNCHANGED << x, stack, b >>

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == P \/ Q \/ M1 \/ M2
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 
=============================================================================
