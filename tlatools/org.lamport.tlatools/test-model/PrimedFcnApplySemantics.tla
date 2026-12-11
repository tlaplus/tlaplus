---------------------- MODULE PrimedFcnApplySemantics ----------------------
VARIABLES x, y

F == [i \in {1} |-> i = x]

NextFN == (x' = 1 /\ F'[1] /\ y' = 1) \/ UNCHANGED <<x, y>>
DesugaredFN == (x' = 1 /\ y' = 1) \/ UNCHANGED <<x, y>>

NextEn == (ENABLED (x' = 1 /\ F'[1]) /\ x' = 1) \/ UNCHANGED x
DesugaredEn == (x' = 1) \/ UNCHANGED x

=============================================================================
