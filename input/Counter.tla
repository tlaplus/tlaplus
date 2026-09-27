-------------------------------- MODULE Counter --------------------------------
(***************************************************************************)
(* Minimal spec for the E2 vacuity-detection experiment.                   *)
(*                                                                         *)
(* A bounded counter that increments from 0 up to N and then resets.       *)
(* Two candidate invariants are provided:                                  *)
(*   - Bounds  : a genuine safety property (0 <= x <= N).                   *)
(*   - Vacuous : a tautology (TRUE) that constrains nothing.               *)
(*                                                                         *)
(* Mutation testing should kill mutants under Bounds but kill (almost)     *)
(* none under Vacuous, so the mutation score collapses -- flagging the     *)
(* vacuous invariant as providing no real coverage.                        *)
(***************************************************************************)
EXTENDS Naturals

CONSTANT N

VARIABLE x

Init == x = 0

Inc == /\ x < N
       /\ x' = x + 1

Reset == /\ x = N
         /\ x' = 0

Next == Inc \/ Reset

Spec == Init /\ [][Next]_x

Bounds == /\ x >= 0
          /\ x <= N

Vacuous == TRUE
================================================================================
