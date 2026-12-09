---- MODULE PostComments ----
---- MODULE Inner ----
P == TRUE (*{ by (prover:"zenon") }*)
====
Pragma == TRUE (*{ by (prover:"zenon") }*)
NextLine(x) == x
  (*{ by (prover:"smt3"; timeout:@) }*)
Several == TRUE (* first *) \* second
(* third *)
Nested == TRUE (* a (* b (* c *) *) d *)
f[x \in {}] == x (* function *)
Plain == TRUE
I == INSTANCE Inner (* instance *)
Let == LET L == TRUE (* in LET *) IN L
Last == FALSE (* last *)
====
