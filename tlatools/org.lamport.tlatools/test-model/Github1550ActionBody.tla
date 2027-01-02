------------------------ MODULE Github1550ActionBody ------------------------
\* https://github.com/tlaplus/tlaplus/issues/1550
\* A lazy function with an action-level body is built on one step and applied
\* on a later step.
EXTENDS Naturals
VARIABLES x, f, y

Init ==
    /\ x = 0
    /\ y = 0
    /\ f = [i \in UNION {1..2} |-> FALSE]

\* On x = 0 -> x = 1, x' = x is FALSE, so f[1] is FALSE in all later states.
Build ==
    /\ x = 0
    /\ x' = 1
    /\ f' = [i \in UNION {1..2} |-> x' = x]
    /\ UNCHANGED y

Next ==
    \/ Build
    \/ /\ x = 1
       /\ UNCHANGED x
       /\ f[1]
       /\ y' = 1
       /\ UNCHANGED f
    \/ UNCHANGED <<x, f, y>>

NextEn ==
    \/ Build
    \/ /\ x = 1
       /\ ENABLED (UNCHANGED x /\ f[1])
       /\ y' = 1
       /\ UNCHANGED <<x, f>>
    \/ UNCHANGED <<x, f, y>>

\* Self-loop build step (x = 0 -> x = 0) where x' = x is TRUE, followed by a
\* later step (x = 0 -> x = 1) where f[1] must still evaluate to TRUE.
BuildLoop ==
    /\ x = 0
    /\ y = 0
    /\ x' = 0
    /\ y' = 1
    /\ f' = [i \in UNION {1..2} |-> x' = x]

NextLoop ==
    \/ BuildLoop
    \/ /\ x = 0
       /\ y = 1
       /\ x' = 1
       /\ UNCHANGED y
       /\ f[1]
       /\ UNCHANGED f
    \/ UNCHANGED <<x, f, y>>

Inv == y = 0
InvLoop == ~(x = 1 /\ y = 1)
View == <<x, y>>
=============================================================================
