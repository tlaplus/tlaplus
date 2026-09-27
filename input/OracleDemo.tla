------------------------------- MODULE OracleDemo -------------------------------
(***************************************************************************)
(* Demonstration subject for the E7 invariant-strengthening experiment.    *)
(*                                                                         *)
(* A bounded counter identical in behaviour to Counter, but exposing two   *)
(* candidate invariants of different quality:                              *)
(*                                                                         *)
(*   - Tight : the strongest bound the reachable states actually satisfy   *)
(*             (0 <= x <= N). Every strengthening mutation of Tight is a    *)
(*             genuine violation, so an oracle-scoped strengthening         *)
(*             campaign KILLS every site: the invariant cannot be made      *)
(*             stronger while remaining true.                              *)
(*                                                                         *)
(*   - Weak  : a true but slack bound (0 <= x <= N + 1). Tightening the     *)
(*             upper bound (<= to <) yields x < N + 1, i.e. x <= N, which   *)
(*             the spec still satisfies, so that strengthening mutation     *)
(*             SURVIVES -- flagging that Weak is stronger-than-necessary    *)
(*             and pointing at the tighter invariant the spec really obeys. *)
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

Tight == /\ x >= 0
         /\ x <= N

Weak == /\ x >= 0
        /\ x <= N + 1
================================================================================
