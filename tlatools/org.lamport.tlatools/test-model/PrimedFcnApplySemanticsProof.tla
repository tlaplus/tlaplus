------------------- MODULE PrimedFcnApplySemanticsProof -------------------
EXTENDS PrimedFcnApplySemantics, TLAPS

LEMMA NextFNEquiv ==
  NextFN <=> DesugaredFN
  BY Isa DEF NextFN, DesugaredFN, F

LEMMA NextEnEquiv ==
  NextEn <=> DesugaredEn
  BY ExpandENABLED, Isa DEF NextEn, DesugaredEn, F

=============================================================================
