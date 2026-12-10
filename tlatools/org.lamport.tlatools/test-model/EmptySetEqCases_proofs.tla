----------------------- MODULE EmptySetEqCases_proofs -----------------------
\* The proof of every comparison that EmptySetEqCases.tla defines and
\* EmptySetEqAssume.tla assumes, from the rules of EmptySetEqTheorems.tla. A
\* proof names the rules it instantiates, and supplies the witness or the
\* nested emptiness that the rule asks for.
\*
\* TLC does not parse this module. Check it from tlatools/org.lamport.tlatools
\* with:
\*   tlapm -I test-model test-model/EmptySetEqCases_proofs.tla
\*
\* See https://github.com/tlaplus/tlaplus/issues/1407
EXTENDS EmptySetEqCases, EmptySetEqTheorems

\* The reduced forms that the comparisons below compare an input with, and
\* the nested set that recurs in them.
LEMMA RefUnit == [{} -> {"ref"}] = { <<>> }
  BY ESE_UnitDomain

LEMMA RefEmpty == [{"ref"} -> {}] = {}
  <1>1. "ref" \in {"ref"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange

LEMMA RefRcdEmpty == [ref : {}] = {}
  <1>1. ASSUME NEW r \in [ref : {}]
        PROVE  FALSE
    <2>1. r.ref \in {}
      OBVIOUS
    <2>2. QED BY <2>1
  <1>2. QED BY <1>1

LEMMA RefTupEmpty == {"ref"} \X {} = {}
  BY ESE_TupleSetEmpty

LEMMA NatToEmpty == [Nat -> {}] = {}
  <1>1. 0 \in Nat
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange

-----------------------------------------------------------------------------
\* Sets of functions that denote {<<>>}, i.e. the empty domain decides.

THEOREM UnitEmptyRangeEnum
  BY ESE_UnitDomain DEF UnitEmptyRangeEnum

THEOREM UnitEmptyRangeSym
  BY RefUnit, ESE_UnitDomain DEF UnitEmptyRangeSym

THEOREM UnitSingletonRangeEnum
  BY ESE_UnitDomain DEF UnitSingletonRangeEnum

THEOREM UnitSingletonRangeSym
  BY RefUnit, ESE_UnitDomain DEF UnitSingletonRangeSym

THEOREM UnitTripleRangeEnum
  BY ESE_UnitDomain DEF UnitTripleRangeEnum

THEOREM UnitTripleRangeSym
  BY RefUnit, ESE_UnitDomain DEF UnitTripleRangeSym

THEOREM UnitNatRangeEnum
  BY ESE_UnitDomain DEF UnitNatRangeEnum

THEOREM UnitNatRangeSym
  BY RefUnit, ESE_UnitDomain DEF UnitNatRangeSym

THEOREM UnitIntervalEnum
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitDomain DEF UnitIntervalEnum

THEOREM UnitIntervalSym
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. QED BY <1>1, RefUnit, ESE_UnitDomain DEF UnitIntervalSym

THEOREM UnitIntervalNatEnum
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitDomain DEF UnitIntervalNatEnum

THEOREM UnitIntervalNatSym
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. QED BY <1>1, RefUnit, ESE_UnitDomain DEF UnitIntervalNatSym

THEOREM UnitCapEnum
  <1>1. {"d1"} \cap {"d2"} = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitDomain DEF UnitCapEnum

THEOREM UnitCapSym
  <1>1. {"d1"} \cap {"d2"} = {}
    OBVIOUS
  <1>2. QED BY <1>1, RefUnit, ESE_UnitDomain DEF UnitCapSym

THEOREM UnitCupEnum
  <1>1. {} \cup {} = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitDomain DEF UnitCupEnum

THEOREM UnitCupSym
  <1>1. {} \cup {} = {}
    OBVIOUS
  <1>2. QED BY <1>1, RefUnit, ESE_UnitDomain DEF UnitCupSym

THEOREM UnitDiffEnum
  <1>1. {"d1"} \ {"d1"} = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitDomain DEF UnitDiffEnum

THEOREM UnitDiffSym
  <1>1. {"d1"} \ {"d1"} = {}
    OBVIOUS
  <1>2. QED BY <1>1, RefUnit, ESE_UnitDomain DEF UnitDiffSym

THEOREM UnitUnionEmptyEnum
  <1>1. UNION {} = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitDomain DEF UnitUnionEmptyEnum

THEOREM UnitUnionEmptySym
  <1>1. UNION {} = {}
    OBVIOUS
  <1>2. QED BY <1>1, RefUnit, ESE_UnitDomain DEF UnitUnionEmptySym

THEOREM UnitUnionOfEmptyEnum
  <1>1. UNION {{}} = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitDomain DEF UnitUnionOfEmptyEnum

THEOREM UnitUnionOfEmptySym
  <1>1. UNION {{}} = {}
    OBVIOUS
  <1>2. QED BY <1>1, RefUnit, ESE_UnitDomain DEF UnitUnionOfEmptySym

THEOREM UnitFilterEnum
  <1>1. {d \in {"d1"} : FALSE} = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitDomain DEF UnitFilterEnum

THEOREM UnitFilterSym
  <1>1. {d \in {"d1"} : FALSE} = {}
    OBVIOUS
  <1>2. QED BY <1>1, RefUnit, ESE_UnitDomain DEF UnitFilterSym

\* The domain is a set of records.

THEOREM UnitRcdFieldEnum
  BY ESE_UnitDomainRcd1 DEF UnitRcdFieldEnum

THEOREM UnitRcdFieldSym
  BY RefUnit, ESE_UnitDomainRcd1 DEF UnitRcdFieldSym

THEOREM UnitRcdNatFieldEnum
  BY ESE_UnitDomainRcd DEF UnitRcdNatFieldEnum

THEOREM UnitRcdNatFieldSym
  BY RefUnit, ESE_UnitDomainRcd DEF UnitRcdNatFieldSym

THEOREM UnitRcdFieldNatSym
  BY RefUnit, ESE_UnitDomainRcd DEF UnitRcdFieldNatSym

\* The domain is a Cartesian product.

THEOREM UnitTupleEnum
  BY ESE_UnitDomainTuple DEF UnitTupleEnum

THEOREM UnitTupleSym
  BY RefUnit, ESE_UnitDomainTuple DEF UnitTupleSym

THEOREM UnitTupleNatFirstEnum
  BY ESE_UnitDomainTuple DEF UnitTupleNatFirstEnum

THEOREM UnitTupleNatFirstSym
  BY RefUnit, ESE_UnitDomainTuple DEF UnitTupleNatFirstSym

THEOREM UnitTupleNatSecondSym
  BY RefUnit, ESE_UnitDomainTuple DEF UnitTupleNatSecondSym

THEOREM UnitTupleStrFirstSym
  BY RefUnit, ESE_UnitDomainTuple DEF UnitTupleStrFirstSym

\* The domain is a set of functions that is itself empty.

THEOREM UnitFcnSetEnum
  <1>1. 0 \in Nat
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitDomainFcnSet DEF UnitFcnSetEnum

THEOREM UnitFcnSetSym
  <1>1. 0 \in Nat
    OBVIOUS
  <1>2. QED BY <1>1, RefUnit, ESE_UnitDomainFcnSet DEF UnitFcnSetSym

THEOREM UnitFcnSetNestedSym
  <1>1. [n \in Nat |-> "d1"] \in [Nat -> {"d1"}]
    OBVIOUS
  <1>2. QED BY <1>1, RefUnit, ESE_UnitDomainFcnSet DEF UnitFcnSetNestedSym

THEOREM UnitFcnSetNatRangeEnum
  <1>1. 0 \in Nat
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitDomainFcnSet DEF UnitFcnSetNatRangeEnum

\* The domain is a set of functions that denotes { <<>> }, i.e. the domains of
\* the two sets are { <<>> } and {}, which ESE_DomainDecides tells apart.

THEOREM UnitDiffNestedUnitEnum
  <1>1. [{} -> {}] = { <<>> }
    BY ESE_UnitDomain
  <1>2. "d2" \in {"d2"}
    OBVIOUS
  <1>3. { <<>> } # {}
    OBVIOUS
  <1>4. [{ <<>> } -> {"d2"}] # [{} -> {"d2"}]
    BY <1>2, <1>3, ESE_DomainDecides
  <1>5. QED BY <1>1, <1>4, ESE_UnitDomain DEF UnitDiffNestedUnitEnum

THEOREM UnitDiffNestedUnitSym
  <1>1. [{} -> {}] = { <<>> }
    BY ESE_UnitDomain
  <1>2. "d2" \in {"d2"}
    OBVIOUS
  <1>3. { <<>> } # {}
    OBVIOUS
  <1>4. [{ <<>> } -> {"d2"}] # [{} -> {"d2"}]
    BY <1>2, <1>3, ESE_DomainDecides
  <1>5. QED BY <1>1, <1>4, RefUnit, ESE_UnitDomain DEF UnitDiffNestedUnitSym

\* The domain is a set of records or of tuples whose field or component is
\* itself an empty set.

THEOREM UnitRcdFcnSetSym
  BY NatToEmpty, RefUnit, ESE_UnitDomainRcd1 DEF UnitRcdFcnSetSym

THEOREM UnitRcdRcdSym
  <1>1. [n2 : {}] = {}
    OBVIOUS
  <1>2. QED BY <1>1, RefUnit, ESE_UnitDomainRcd1 DEF UnitRcdRcdSym

THEOREM UnitRcdTupleSym
  <1>1. {"d1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, RefUnit, ESE_UnitDomainRcd1 DEF UnitRcdTupleSym

THEOREM UnitTupleFcnSetSym
  BY NatToEmpty, RefUnit, ESE_UnitDomainTuple DEF UnitTupleFcnSetSym

THEOREM UnitTupleRcdSym
  <1>1. [n1 : {}] = {}
    BY ESE_RcdSetEmpty1
  <1>2. QED BY <1>1, RefUnit, ESE_UnitDomainTuple DEF UnitTupleRcdSym

THEOREM UnitTupleTupleSym
  <1>1. {"d2"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, RefUnit, ESE_UnitDomainTuple DEF UnitTupleTupleSym

-----------------------------------------------------------------------------
\* Sets of functions that are empty, i.e. the empty co-domain decides.

THEOREM EmptySingletonEnum
  <1>1. "r1" \in {"r1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange DEF EmptySingletonEnum

THEOREM EmptySingletonSym
  <1>1. "r1" \in {"r1"}
    OBVIOUS
  <1>2. QED BY <1>1, RefEmpty, ESE_EmptyRange DEF EmptySingletonSym

THEOREM EmptyIntervalEnum
  <1>1. 1 \in 1..2
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange DEF EmptyIntervalEnum

THEOREM EmptyIntervalSym
  <1>1. 1 \in 1..2
    OBVIOUS
  <1>2. QED BY <1>1, RefEmpty, ESE_EmptyRange DEF EmptyIntervalSym

THEOREM EmptyCapEnum
  <1>1. "d1" \in {"d1"} \cap {"d1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange DEF EmptyCapEnum

THEOREM EmptyCapSym
  <1>1. "d1" \in {"d1"} \cap {"d1"}
    OBVIOUS
  <1>2. QED BY <1>1, RefEmpty, ESE_EmptyRange DEF EmptyCapSym

THEOREM EmptyCupEnum
  <1>1. "d1" \in {} \cup {"d1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange DEF EmptyCupEnum

THEOREM EmptyCupSym
  <1>1. "d1" \in {} \cup {"d1"}
    OBVIOUS
  <1>2. QED BY <1>1, RefEmpty, ESE_EmptyRange DEF EmptyCupSym

THEOREM EmptyDiffEnum
  <1>1. "d1" \in {"d1"} \ {"d2"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange DEF EmptyDiffEnum

THEOREM EmptyDiffSym
  <1>1. "d1" \in {"d1"} \ {"d2"}
    OBVIOUS
  <1>2. QED BY <1>1, RefEmpty, ESE_EmptyRange DEF EmptyDiffSym

THEOREM EmptyUnionEnum
  <1>1. "d1" \in UNION {{"d1"}}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange DEF EmptyUnionEnum

THEOREM EmptyUnionSym
  <1>1. "d1" \in UNION {{"d1"}}
    OBVIOUS
  <1>2. QED BY <1>1, RefEmpty, ESE_EmptyRange DEF EmptyUnionSym

THEOREM EmptyFilterEnum
  <1>1. "d1" \in {d \in {"d1"} : TRUE}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange DEF EmptyFilterEnum

THEOREM EmptyFilterSym
  <1>1. "d1" \in {d \in {"d1"} : TRUE}
    OBVIOUS
  <1>2. QED BY <1>1, RefEmpty, ESE_EmptyRange DEF EmptyFilterSym

\* SUBSET S contains {} for every S, i.e. it is never empty.

THEOREM EmptySubsetEmptyEnum
  <1>1. {} \in SUBSET {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange DEF EmptySubsetEmptyEnum

THEOREM EmptySubsetEmptySym
  <1>1. {} \in SUBSET {}
    OBVIOUS
  <1>2. QED BY <1>1, RefEmpty, ESE_EmptyRange DEF EmptySubsetEmptySym

THEOREM EmptySubsetNatEnum
  <1>1. {} \in SUBSET Nat
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange DEF EmptySubsetNatEnum

THEOREM EmptySubsetNatSym
  <1>1. {} \in SUBSET Nat
    OBVIOUS
  <1>2. QED BY <1>1, RefEmpty, ESE_EmptyRange DEF EmptySubsetNatSym

THEOREM EmptyRcdEnum
  <1>1. [n1 |-> "d1"] \in [n1 : {"d1"}]
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange DEF EmptyRcdEnum

THEOREM EmptyRcdSym
  <1>1. [n1 |-> "d1"] \in [n1 : {"d1"}]
    OBVIOUS
  <1>2. QED BY <1>1, RefEmpty, ESE_EmptyRange DEF EmptyRcdSym

THEOREM EmptyRcdNatEnum
  <1>1. [n1 |-> 0] \in [n1 : Nat]
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange DEF EmptyRcdNatEnum

THEOREM EmptyRcdNatSym
  <1>1. [n1 |-> 0] \in [n1 : Nat]
    OBVIOUS
  <1>2. QED BY <1>1, RefEmpty, ESE_EmptyRange DEF EmptyRcdNatSym

THEOREM EmptyTupleEnum
  <1>1. <<"d1", "d1">> \in {"d1"} \X {"d1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange DEF EmptyTupleEnum

THEOREM EmptyTupleSym
  <1>1. <<"d1", "d1">> \in {"d1"} \X {"d1"}
    OBVIOUS
  <1>2. QED BY <1>1, RefEmpty, ESE_EmptyRange DEF EmptyTupleSym

THEOREM EmptyTupleNatEnum
  <1>1. <<0, "d1">> \in Nat \X {"d1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange DEF EmptyTupleNatEnum

THEOREM EmptyTupleNatSym
  <1>1. <<0, "d1">> \in Nat \X {"d1"}
    OBVIOUS
  <1>2. QED BY <1>1, RefEmpty, ESE_EmptyRange DEF EmptyTupleNatSym

THEOREM EmptyNatEnum
  BY NatToEmpty DEF EmptyNatEnum

THEOREM EmptyNatSym
  BY NatToEmpty, RefEmpty DEF EmptyNatSym

THEOREM EmptyIntEnum
  <1>1. 0 \in Int
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange DEF EmptyIntEnum

THEOREM EmptyIntSym
  <1>1. 0 \in Int
    OBVIOUS
  <1>2. QED BY <1>1, RefEmpty, ESE_EmptyRange DEF EmptyIntSym

THEOREM EmptySeqEnum
  <1>1. <<>> \in Seq({"d1"})
    <2>1. <<>> \in [1..0 -> {"d1"}]
      OBVIOUS
    <2>2. QED BY <2>1
  <1>2. QED BY <1>1, ESE_EmptyRange DEF EmptySeqEnum

THEOREM EmptySeqSym
  <1>1. <<>> \in Seq({"d1"})
    <2>1. <<>> \in [1..0 -> {"d1"}]
      OBVIOUS
    <2>2. QED BY <2>1
  <1>2. QED BY <1>1, RefEmpty, ESE_EmptyRange DEF EmptySeqSym

THEOREM EmptyStrSym
  <1>1. "" \in STRING
    OBVIOUS
  <1>2. QED BY <1>1, RefEmpty, ESE_EmptyRange DEF EmptyStrSym

\* The co-domain is empty, instead of the domain.

THEOREM EmptyRcdRangeSym
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. [n1 : Nat, n2 : {}] = {}
    BY ESE_RcdSetEmpty
  <1>3. QED BY <1>1, <1>2, RefEmpty, ESE_EmptyRange DEF EmptyRcdRangeSym

THEOREM EmptyTupleRangeSym
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. Nat \X {} = {}
    BY ESE_TupleSetEmpty
  <1>3. QED BY <1>1, <1>2, RefEmpty, ESE_EmptyRange DEF EmptyTupleRangeSym

THEOREM EmptyRcdFcnSetRangeSym
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. [n1 : [Nat -> {}]] = {}
    BY NatToEmpty, ESE_RcdSetEmpty1
  <1>3. QED BY <1>1, <1>2, RefEmpty, ESE_EmptyRange DEF EmptyRcdFcnSetRangeSym

THEOREM EmptyTupleFcnSetRangeSym
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. {"d1"} \X [Nat -> {}] = {}
    BY NatToEmpty, ESE_TupleSetEmpty
  <1>3. QED BY <1>1, <1>2, RefEmpty, ESE_EmptyRange
        DEF EmptyTupleFcnSetRangeSym

THEOREM EmptyFcnSetRangeSym
  <1>1. "y" \in {"y"}
    OBVIOUS
  <1>2. "x1" \in {"x1"}
    OBVIOUS
  <1>3. [{"y"} -> [Nat -> {}]] = {}
    BY <1>1, NatToEmpty, ESE_EmptyRange
  <1>4. QED BY <1>2, <1>3, RefEmpty, ESE_EmptyRange DEF EmptyFcnSetRangeSym

\* The domain is a set of functions that is non-empty.

THEOREM EmptyFcnSetEnum
  <1>1. [n \in Nat |-> "d1"] \in [Nat -> {"d1"}]
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange DEF EmptyFcnSetEnum

THEOREM EmptyFcnSetSym
  <1>1. [n \in Nat |-> "d1"] \in [Nat -> {"d1"}]
    OBVIOUS
  <1>2. QED BY <1>1, RefEmpty, ESE_EmptyRange DEF EmptyFcnSetSym

-----------------------------------------------------------------------------
\* Sets of records that are empty, i.e. a single empty field decides.

THEOREM RcdEmptyFieldEnum
  BY ESE_RcdSetEmpty1 DEF RcdEmptyFieldEnum

THEOREM RcdEmptyFieldSym
  BY RefRcdEmpty, ESE_RcdSetEmpty1 DEF RcdEmptyFieldSym

THEOREM RcdEmptyNameSym
  <1>1. [n2 : {}] = {}
    OBVIOUS
  <1>2. QED BY <1>1, RefRcdEmpty DEF RcdEmptyNameSym

THEOREM RcdEmptyArityEnum
  BY ESE_RcdSetEmpty DEF RcdEmptyArityEnum

THEOREM RcdEmptyAritySym
  BY RefRcdEmpty, ESE_RcdSetEmpty DEF RcdEmptyAritySym

THEOREM RcdEmptyIntervalEnum
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_RcdSetEmpty DEF RcdEmptyIntervalEnum

THEOREM RcdEmptyIntervalSym
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. QED BY <1>1, RefRcdEmpty, ESE_RcdSetEmpty DEF RcdEmptyIntervalSym

THEOREM RcdEmptyNatFieldEnum
  BY ESE_RcdSetEmpty DEF RcdEmptyNatFieldEnum

THEOREM RcdEmptyNatFieldSym
  BY RefRcdEmpty, ESE_RcdSetEmpty DEF RcdEmptyNatFieldSym

THEOREM RcdEmptyFieldNatSym
  BY RefRcdEmpty, ESE_RcdSetEmpty DEF RcdEmptyFieldNatSym

THEOREM RcdEmptySeqFieldSym
  BY RefRcdEmpty, ESE_RcdSetEmpty DEF RcdEmptySeqFieldSym

THEOREM RcdEmptyStrFieldSym
  BY RefRcdEmpty, ESE_RcdSetEmpty DEF RcdEmptyStrFieldSym

\* The field is a set of functions, of records, or of tuples that is itself
\* empty.

THEOREM RcdEmptyFcnSetSym
  BY NatToEmpty, RefRcdEmpty, ESE_RcdSetEmpty1 DEF RcdEmptyFcnSetSym

THEOREM RcdEmptyRcdSym
  <1>1. [n2 : {}] = {}
    OBVIOUS
  <1>2. QED BY <1>1, RefRcdEmpty, ESE_RcdSetEmpty1 DEF RcdEmptyRcdSym

THEOREM RcdEmptyTupleSym
  <1>1. {"d1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, RefRcdEmpty, ESE_RcdSetEmpty1 DEF RcdEmptyTupleSym

THEOREM RcdEmptyThenDiffSym
  BY RefRcdEmpty, ESE_RcdSetEmpty DEF RcdEmptyThenDiffSym

-----------------------------------------------------------------------------
\* Cartesian products that are empty, i.e. a single empty component decides.

THEOREM TupEmptyComponentEnum
  BY ESE_TupleSetEmpty DEF TupEmptyComponentEnum

THEOREM TupEmptyComponentSym
  BY RefTupEmpty, ESE_TupleSetEmpty DEF TupEmptyComponentSym

THEOREM TupEmptyPositionSym
  BY RefTupEmpty, ESE_TupleSetEmpty DEF TupEmptyPositionSym

THEOREM TupEmptyArityEnum
  BY ESE_TupleSetEmpty3 DEF TupEmptyArityEnum

THEOREM TupEmptyAritySym
  BY RefTupEmpty, ESE_TupleSetEmpty3 DEF TupEmptyAritySym

THEOREM TupEmptyIntervalEnum
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_TupleSetEmpty DEF TupEmptyIntervalEnum

THEOREM TupEmptyIntervalSym
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. QED BY <1>1, RefTupEmpty, ESE_TupleSetEmpty DEF TupEmptyIntervalSym

THEOREM TupEmptyNatFirstEnum
  BY ESE_TupleSetEmpty DEF TupEmptyNatFirstEnum

THEOREM TupEmptyNatFirstSym
  BY RefTupEmpty, ESE_TupleSetEmpty DEF TupEmptyNatFirstSym

THEOREM TupEmptyNatSecondSym
  BY RefTupEmpty, ESE_TupleSetEmpty DEF TupEmptyNatSecondSym

THEOREM TupEmptySeqFirstSym
  BY RefTupEmpty, ESE_TupleSetEmpty DEF TupEmptySeqFirstSym

THEOREM TupEmptyStrFirstSym
  BY RefTupEmpty, ESE_TupleSetEmpty DEF TupEmptyStrFirstSym

\* The component is a set of functions, of records, or of tuples that is
\* itself empty.

THEOREM TupEmptyFcnSetSym
  BY NatToEmpty, RefTupEmpty, ESE_TupleSetEmpty DEF TupEmptyFcnSetSym

THEOREM TupEmptyRcdSym
  <1>1. [n1 : {}] = {}
    BY ESE_RcdSetEmpty1
  <1>2. QED BY <1>1, RefTupEmpty, ESE_TupleSetEmpty DEF TupEmptyRcdSym

THEOREM TupEmptyTupleSym
  <1>1. {"d1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, RefTupEmpty, ESE_TupleSetEmpty DEF TupEmptyTupleSym

THEOREM TupEmptyThenDiffSym
  BY RefTupEmpty, ESE_TupleSetEmpty DEF TupEmptyThenDiffSym

-----------------------------------------------------------------------------
\* Two sets of different constructors.

THEOREM FcnSetEqRcdSetEmpty
  BY RefEmpty, ESE_RcdSetEmpty1 DEF FcnSetEqRcdSetEmpty

THEOREM FcnSetEqRcdSetNat
  BY NatToEmpty, ESE_RcdSetEmpty1 DEF FcnSetEqRcdSetNat

THEOREM FcnSetEqTupleSetEmpty
  BY RefEmpty, ESE_TupleSetEmpty DEF FcnSetEqTupleSetEmpty

THEOREM FcnSetEqTupleSetNat
  BY NatToEmpty, ESE_TupleSetEmpty DEF FcnSetEqTupleSetNat

THEOREM RcdSetEqTupleSetEmpty
  BY RefRcdEmpty, ESE_TupleSetEmpty DEF RcdSetEqTupleSetEmpty

THEOREM UnitDiffRcdSetEmpty
  <1>1. [n1 : {}] = {}
    BY ESE_RcdSetEmpty1
  <1>2. <<>> \in { <<>> }
    OBVIOUS
  <1>3. QED BY <1>1, <1>2, RefUnit DEF UnitDiffRcdSetEmpty

THEOREM UnitDiffTupleSetEmpty
  <1>1. {} \X {"r1"} = {}
    BY ESE_TupleSetEmpty
  <1>2. <<>> \in { <<>> }
    OBVIOUS
  <1>3. QED BY <1>1, <1>2, RefUnit DEF UnitDiffTupleSetEmpty

THEOREM RcdSetIsFcnSet
  BY ESE_RcdSetIsFcnSet DEF RcdSetIsFcnSet

THEOREM TupleSetIsFcnSet
  BY ESE_TupleSetIsFcnSet DEF TupleSetIsFcnSet

THEOREM TupleSetIsFcnSet3
  BY ESE_TupleSetIsFcnSet3 DEF TupleSetIsFcnSet3

THEOREM RcdSetDiffTupleSet
  <1>1. "a" \in {"a"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_RcdSetDiffTupleSet DEF RcdSetDiffTupleSet

-----------------------------------------------------------------------------
\* The comparisons above with their operands swapped. Equality is symmetric,
\* so each of these is its counterpart above and needs the same rules.

THEOREM UnitEmptyRangeRev
  BY ESE_UnitDomain DEF UnitEmptyRangeRev

THEOREM UnitSingletonRangeRev
  BY ESE_UnitDomain DEF UnitSingletonRangeRev

THEOREM EmptySingletonRev
  <1>1. "r1" \in {"r1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange DEF EmptySingletonRev

THEOREM EmptyNatRev
  BY NatToEmpty DEF EmptyNatRev

THEOREM RcdEmptyFieldRev
  BY ESE_RcdSetEmpty1 DEF RcdEmptyFieldRev

THEOREM RcdEmptyArityRev
  BY ESE_RcdSetEmpty DEF RcdEmptyArityRev

THEOREM TupEmptyComponentRev
  BY ESE_TupleSetEmpty DEF TupEmptyComponentRev

THEOREM TupEmptyArityRev
  BY ESE_TupleSetEmpty3 DEF TupEmptyArityRev

THEOREM RcdSetEqFcnSetEmptyRev
  BY RefEmpty, ESE_RcdSetEmpty1 DEF RcdSetEqFcnSetEmptyRev

THEOREM RcdSetEqFcnSetNatRev
  BY NatToEmpty, ESE_RcdSetEmpty1 DEF RcdSetEqFcnSetNatRev

THEOREM TupleSetEqFcnSetEmptyRev
  BY RefEmpty, ESE_TupleSetEmpty DEF TupleSetEqFcnSetEmptyRev

THEOREM TupleSetEqRcdSetEmptyRev
  BY RefRcdEmpty, ESE_TupleSetEmpty DEF TupleSetEqRcdSetEmptyRev

THEOREM TupleSetEqRcdSetNatRev
  BY ESE_RcdSetEmpty, ESE_TupleSetEmpty DEF TupleSetEqRcdSetNatRev

THEOREM RcdSetIsFcnSetRev
  BY ESE_RcdSetIsFcnSet DEF RcdSetIsFcnSetRev

THEOREM TupleSetIsFcnSetRev
  BY ESE_TupleSetIsFcnSet DEF TupleSetIsFcnSetRev

THEOREM TupleSetDiffRcdSet
  <1>1. "a" \in {"a"}
    OBVIOUS
  <1>2. [n1 : {"a"}] # {"a"} \X {"a"}
    BY <1>1, ESE_RcdSetDiffTupleSet
  <1>3. QED BY <1>2 DEF TupleSetDiffRcdSet

-----------------------------------------------------------------------------
\* Fingerprint is an arbitrary function in EmptySetEqCases. Each result follows
\* by congruence from the corresponding extensional equality above.

THEOREM FPUnitNatRange
  BY ESE_UnitDomain DEF FPUnitNatRange

THEOREM FPUnitIntervalNatRange
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitDomain DEF FPUnitIntervalNatRange

THEOREM FPUnitFcnSetNatRange
  <1>1. 0 \in Nat
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitDomainFcnSet DEF FPUnitFcnSetNatRange

THEOREM FPUnitRcdDomain
  <1>1. [n1 : {}] = {}
    BY ESE_RcdSetEmpty1
  <1>2. QED BY <1>1, ESE_UnitDomain DEF FPUnitRcdDomain

THEOREM FPEmptyNatDomain
  BY NatToEmpty DEF FPEmptyNatDomain

THEOREM FPEmptyFiniteDomain
  <1>1. "r1" \in {"r1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyRange DEF FPEmptyFiniteDomain

THEOREM FPRcdEmptyNatField
  BY RcdEmptyNatFieldEnum DEF FPRcdEmptyNatField

THEOREM FPRcdEmptyFieldNat
  BY ESE_RcdSetEmpty DEF FPRcdEmptyFieldNat

THEOREM FPTupEmptyNatFirst
  BY TupEmptyNatFirstEnum DEF FPTupEmptyNatFirst

THEOREM FPTupEmptyNatSecond
  BY ESE_TupleSetEmpty DEF FPTupEmptyNatSecond

THEOREM FPRcdEmptyFcnSet
  BY RcdEmptyFcnSetSym, RefRcdEmpty DEF FPRcdEmptyFcnSet

THEOREM FPTupEmptyFcnSet
  BY TupEmptyFcnSetSym, RefTupEmpty DEF FPTupEmptyFcnSet

THEOREM FPEmptyRcdRange
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. [n1 : {}] = {}
    BY ESE_RcdSetEmpty1
  <1>3. QED BY <1>1, <1>2, ESE_EmptyRange DEF FPEmptyRcdRange

THEOREM FPEmptyRcdFcnSetRange
  BY EmptyRcdFcnSetRangeSym, RefEmpty DEF FPEmptyRcdFcnSetRange

THEOREM FPRcdSetIsFcnSet
  BY RcdSetIsFcnSet DEF FPRcdSetIsFcnSet

THEOREM FPTupleSetIsFcnSet
  BY ESE_TupleSetIsFcnSet DEF FPTupleSetIsFcnSet

THEOREM FPMixedEmptyConstructors
  BY NatToEmpty, ESE_RcdSetEmpty1, ESE_TupleSetEmpty
  DEF FPMixedEmptyConstructors

THEOREM FPMixedUnitEmptyConstructors
  BY NatToEmpty, ESE_UnitDomain DEF FPMixedUnitEmptyConstructors

THEOREM FPMixedNonEmptyConstructors
  BY ESE_RcdSetIsFcnSet, ESE_TupleSetIsFcnSet
  DEF FPMixedNonEmptyConstructors

-----------------------------------------------------------------------------
\* The cardinality of each set above. A cardinality of 1 instantiates the
\* rule for an empty domain and a cardinality of 0 the rule for an empty
\* co-domain, field set, or component, i.e. the rules and the witnesses of
\* the comparisons above.

\* Sets of functions that denote { <<>> }.

THEOREM CardUnitEmptyRange
  BY ESE_UnitCardinality DEF CardUnitEmptyRange

THEOREM CardUnitTripleRange
  BY ESE_UnitCardinality DEF CardUnitTripleRange

THEOREM CardUnitInterval
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitCardinality DEF CardUnitInterval

THEOREM CardUnitCap
  <1>1. {"d1"} \cap {"d2"} = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitCardinality DEF CardUnitCap

THEOREM CardUnitFilter
  <1>1. {d \in {"d1"} : FALSE} = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitCardinality DEF CardUnitFilter

\* The empty domain is a set of records, a Cartesian product, or a set of
\* functions. In CardUnitFcnSetRange the co-domain is empty too, and the
\* empty domain still decides.

THEOREM CardUnitRcdField
  <1>1. [n1 : {}] = {}
    BY ESE_RcdSetEmpty1
  <1>2. QED BY <1>1, ESE_UnitCardinality DEF CardUnitRcdField

THEOREM CardUnitTuple
  <1>1. {"d1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_UnitCardinality DEF CardUnitTuple

THEOREM CardUnitFcnSet
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. [{"d1"} -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_UnitCardinality DEF CardUnitFcnSet

THEOREM CardUnitFcnSetRange
  BY ESE_UnitCardinality DEF CardUnitFcnSetRange

\* Sets of functions that are empty.

THEOREM CardEmptySingleton
  <1>1. "r1" \in {"r1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyCardinality DEF CardEmptySingleton

THEOREM CardEmptyInterval
  <1>1. 1 \in 1..2
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyCardinality DEF CardEmptyInterval

THEOREM CardEmptySubsetEmpty
  <1>1. {} \in SUBSET {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyCardinality DEF CardEmptySubsetEmpty

THEOREM CardEmptyRcdDomain
  <1>1. [n1 |-> "d1"] \in [n1 : {"d1"}]
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyCardinality DEF CardEmptyRcdDomain

\* The empty co-domain is a set of records, a Cartesian product, or a set of
\* functions.

THEOREM CardEmptyRcdRange
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. [n1 : {}] = {}
    BY ESE_RcdSetEmpty1
  <1>3. QED BY <1>1, <1>2, ESE_EmptyCardinality DEF CardEmptyRcdRange

THEOREM CardEmptyTupleRange
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. {"d1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>3. QED BY <1>1, <1>2, ESE_EmptyCardinality DEF CardEmptyTupleRange

THEOREM CardEmptyFcnSetRange
  <1>1. "e1" \in {"e1"}
    OBVIOUS
  <1>2. [{"e1"} -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. "d1" \in {"d1"}
    OBVIOUS
  <1>4. QED BY <1>2, <1>3, ESE_EmptyCardinality DEF CardEmptyFcnSetRange

\* Sets of records that are empty.

THEOREM CardRcdEmptyField
  BY ESE_RcdSetEmptyCardinality1 DEF CardRcdEmptyField

THEOREM CardRcdEmptyArity
  BY ESE_RcdSetEmptyCardinality DEF CardRcdEmptyArity

THEOREM CardRcdEmptyPosition
  BY ESE_RcdSetEmptyCardinality DEF CardRcdEmptyPosition

THEOREM CardRcdEmptyInterval
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_RcdSetEmptyCardinality DEF CardRcdEmptyInterval

THEOREM CardRcdEmptyFcnSet
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. [{"d1"} -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_RcdSetEmptyCardinality1 DEF CardRcdEmptyFcnSet

THEOREM CardRcdEmptyRcd
  <1>1. [n2 : {}] = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_RcdSetEmptyCardinality1 DEF CardRcdEmptyRcd

THEOREM CardRcdEmptyTuple
  <1>1. {"d1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_RcdSetEmptyCardinality1 DEF CardRcdEmptyTuple

\* Cartesian products that are empty.

THEOREM CardTupEmptyComponent
  BY ESE_TupleSetEmptyCardinality DEF CardTupEmptyComponent

THEOREM CardTupEmptyPosition
  BY ESE_TupleSetEmptyCardinality DEF CardTupEmptyPosition

THEOREM CardTupEmptyArity
  BY ESE_TupleSetEmptyCardinality3 DEF CardTupEmptyArity

THEOREM CardTupEmptyInterval
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_TupleSetEmptyCardinality DEF CardTupEmptyInterval

THEOREM CardTupEmptyFcnSet
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. [{"d1"} -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_TupleSetEmptyCardinality DEF CardTupEmptyFcnSet

THEOREM CardTupEmptyRcd
  <1>1. [n1 : {}] = {}
    BY ESE_RcdSetEmpty1
  <1>2. QED BY <1>1, ESE_TupleSetEmptyCardinality DEF CardTupEmptyRcd

THEOREM CardTupEmptyTuple
  <1>1. {"d1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_TupleSetEmptyCardinality DEF CardTupEmptyTuple

\* An empty field set or component behind constituents whose cardinalities
\* multiply beyond what TLC counts. No rule reads the cardinality of a
\* constituent, i.e. these are the rules of the two groups above with
\* 1..50000 in place of a singleton.

THEOREM CardRcdLargeThenEmpty
  BY ESE_RcdSetEmptyCardinality3 DEF CardRcdLargeThenEmpty

THEOREM CardRcdEmptyThenLarge
  BY ESE_RcdSetEmptyCardinality3 DEF CardRcdEmptyThenLarge

THEOREM CardTupLargeThenEmpty
  BY ESE_TupleSetEmptyCardinality3 DEF CardTupLargeThenEmpty

THEOREM CardTupEmptyThenLarge
  BY ESE_TupleSetEmptyCardinality3 DEF CardTupEmptyThenLarge

THEOREM CardUnitTupleLarge
  <1>1. (1..50000) \X (1..50000) \X {} = {}
    BY ESE_TupleSetEmpty3
  <1>2. QED BY <1>1, ESE_UnitCardinality DEF CardUnitTupleLarge

\* An empty field set or component before one whose cardinality TLC cannot
\* compute. The rules ask only for the emptiness of one constituent, i.e. the
\* other never enters these proofs, in either position.

THEOREM CardRcdEmptyFieldNat
  BY ESE_RcdSetEmptyCardinality DEF CardRcdEmptyFieldNat

THEOREM CardRcdEmptyThenDiff
  BY ESE_RcdSetEmptyCardinality DEF CardRcdEmptyThenDiff

THEOREM CardTupEmptyNatSecond
  BY ESE_TupleSetEmptyCardinality DEF CardTupEmptyNatSecond

THEOREM CardRcdEmptyNatField
  BY ESE_RcdSetEmptyCardinality DEF CardRcdEmptyNatField

THEOREM CardRcdDiffThenEmpty
  BY ESE_RcdSetEmptyCardinality DEF CardRcdDiffThenEmpty

THEOREM CardTupEmptyNatFirst
  BY ESE_TupleSetEmptyCardinality DEF CardTupEmptyNatFirst

THEOREM CardRcdEmptyFcnSetNat
  BY NatToEmpty, ESE_RcdSetEmptyCardinality1 DEF CardRcdEmptyFcnSetNat

THEOREM CardTupEmptyFcnSetNat
  BY NatToEmpty, ESE_TupleSetEmptyCardinality DEF CardTupEmptyFcnSetNat

THEOREM CardUnitNatRange
  BY ESE_UnitCardinality DEF CardUnitNatRange

THEOREM CardEmptyNatDomain
  <1>1. 0 \in Nat
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyCardinality DEF CardEmptyNatDomain

THEOREM CardUnitFcnSetNat
  BY NatToEmpty, ESE_UnitCardinality DEF CardUnitFcnSetNat

THEOREM CardEmptyFcnSetNat
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. QED BY <1>1, NatToEmpty, ESE_EmptyCardinality DEF CardEmptyFcnSetNat

THEOREM CardUnitSubsetRange
  BY ESE_UnitCardinality DEF CardUnitSubsetRange

THEOREM CardEmptySubsetDomain
  <1>1. {} \in SUBSET (1..40)
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyCardinality DEF CardEmptySubsetDomain

THEOREM CardSingletonNatDomain
  BY ESE_SingletonRangeCardinality DEF CardSingletonNatDomain

THEOREM CardSingletonSubset
  <1>1. SUBSET {} = {{}}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_SingletonRangeCardinality DEF CardSingletonSubset

THEOREM CardSingletonAsDomain
  <1>1. [Nat -> {"d1"}] = { [x \in Nat |-> "d1"] }
    BY ESE_SingletonRange
  <1>2. IsFiniteSet({"d2", "d3"}) /\ Cardinality({"d2", "d3"}) = 2
    BY ESE_PairFinite
  <1>3. QED BY <1>1, <1>2, ESE_SingletonDomainCardinality
        DEF CardSingletonAsDomain

THEOREM CardUnitLargeRange
  BY ESE_UnitCardinality DEF CardUnitLargeRange

THEOREM CardEmptyLargeDomain
  <1>1. <<1, 1>> \in (1..50000) \X (1..50000)
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyCardinality DEF CardEmptyLargeDomain

THEOREM CardSingletonSubsetDomain
  BY ESE_SingletonRangeCardinality DEF CardSingletonSubsetDomain

THEOREM CardSingletonLargeDomain
  <1>1. ASSUME NEW S
        PROVE  Cardinality([S -> {"d1"}]) = 1
    BY ESE_SingletonRangeCardinality
  <1>2. QED BY <1>1 DEF CardSingletonLargeDomain

THEOREM CardSingletonSeqEmptyDomain
  <1>1. ASSUME NEW S
        PROVE  Cardinality([S -> {"d1"}]) = 1
    BY ESE_SingletonRangeCardinality
  <1>2. QED BY <1>1 DEF CardSingletonSeqEmptyDomain

THEOREM CardSingletonUnionDomain
  <1>1. ASSUME NEW S
        PROVE  Cardinality([S -> {"d1"}]) = 1
    BY ESE_SingletonRangeCardinality
  <1>2. QED BY <1>1 DEF CardSingletonUnionDomain

THEOREM CardSubsetSingletonFcnSet
  <1>1. [(SUBSET (1..40)) -> {"d1"}] = { [x \in SUBSET (1..40) |-> "d1"] }
    BY ESE_SingletonRange
  <1>2. ASSUME NEW a
        PROVE  SUBSET {a} = { {}, {a} }
    <2>1. ASSUME NEW s \in SUBSET {a}, s # {}
          PROVE  s = {a}
      <3>1. PICK y \in s : TRUE
        BY <2>1
      <3>2. y = a
        BY <3>1
      <3>3. QED BY <3>1, <3>2
    <2>2. QED BY <2>1
  <1>3. {} # { [x \in SUBSET (1..40) |-> "d1"] }
    OBVIOUS
  <1>4. QED BY <1>1, <1>2, <1>3, ESE_PairFinite
        DEF CardSubsetSingletonFcnSet

THEOREM CardTupSingletonFcnSet
  <1>1. [(SUBSET (1..40)) -> {"d1"}] \X [(SUBSET (1..40)) -> {"d1"}]
          = [1..2 -> [(SUBSET (1..40)) -> {"d1"}]]
    BY ESE_TupleSetIsFcnSet
  <1>2. [(SUBSET (1..40)) -> {"d1"}] = { [x \in SUBSET (1..40) |-> "d1"] }
    BY ESE_SingletonRange
  <1>3. QED BY <1>1, <1>2, ESE_SingletonRangeCardinality
        DEF CardTupSingletonFcnSet

THEOREM CardRcdSingletonFcnSet
  <1>1. [n1 : [(SUBSET (1..40)) -> {"d1"}]]
          = [{"n1"} -> [(SUBSET (1..40)) -> {"d1"}]]
    BY ESE_RcdSetIsFcnSet
  <1>2. [(SUBSET (1..40)) -> {"d1"}] = { [x \in SUBSET (1..40) |-> "d1"] }
    BY ESE_SingletonRange
  <1>3. QED BY <1>1, <1>2, ESE_SingletonRangeCardinality
        DEF CardRcdSingletonFcnSet

THEOREM CardSingletonSubsetAsDomain
  <1>1. [(SUBSET (1..40)) -> {"d1"}] = { [x \in SUBSET (1..40) |-> "d1"] }
    BY ESE_SingletonRange
  <1>2. IsFiniteSet({"d2", "d3"}) /\ Cardinality({"d2", "d3"}) = 2
    BY ESE_PairFinite
  <1>3. QED BY <1>1, <1>2, ESE_SingletonDomainCardinality
        DEF CardSingletonSubsetAsDomain

THEOREM CardSingletonSubsetAsRange
  <1>1. [(SUBSET (1..40)) -> {"d1"}] = { [x \in SUBSET (1..40) |-> "d1"] }
    BY ESE_SingletonRange
  <1>2. QED BY <1>1, ESE_SingletonRangeCardinality
        DEF CardSingletonSubsetAsRange

THEOREM CardTupleThenRcd
  <1>1. [a |-> 1] # <<1, 2>>
    BY ESE_RcdDiffTuple
  <1>2. <<1, 2>> # [a |-> 1]
    BY <1>1
  <1>3. IsFiniteSet({<<1, 2>>, [a |-> 1]}) /\
          Cardinality({<<1, 2>>, [a |-> 1]}) = 2
    BY <1>2, ESE_PairFinite
  <1>4. QED BY <1>3 DEF CardTupleThenRcd

THEOREM CardRcdThenTuple
  <1>1. [a |-> 1] # <<1, 2>>
    BY ESE_RcdDiffTuple
  <1>2. IsFiniteSet({[a |-> 1], <<1, 2>>}) /\
          Cardinality({[a |-> 1], <<1, 2>>}) = 2
    BY <1>1, ESE_PairFinite
  <1>3. QED BY <1>2 DEF CardRcdThenTuple

-----------------------------------------------------------------------------
\* The finiteness of the same sets. A finiteness rule needs one empty
\* argument and no witness, so these proofs supply only an emptiness.

\* Sets of functions that denote { <<>> }.

THEOREM FinUnitEmptyRange
  BY ESE_UnitFinite DEF FinUnitEmptyRange

THEOREM FinUnitInterval
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitFinite DEF FinUnitInterval

THEOREM FinUnitRcdField
  <1>1. [n1 : {}] = {}
    BY ESE_RcdSetEmpty1
  <1>2. QED BY <1>1, ESE_UnitFinite DEF FinUnitRcdField

THEOREM FinUnitTuple
  <1>1. {"d1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_UnitFinite DEF FinUnitTuple

THEOREM FinUnitFcnSet
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. [{"d1"} -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_UnitFinite DEF FinUnitFcnSet

THEOREM FinUnitFcnSetRange
  BY ESE_UnitFinite DEF FinUnitFcnSetRange

\* An infinite co-domain beside or inside the empty domain.

THEOREM FinUnitNatRange
  BY ESE_UnitFinite DEF FinUnitNatRange

THEOREM FinUnitStrRange
  BY ESE_UnitFinite DEF FinUnitStrRange

THEOREM FinUnitFcnSetNat
  BY NatToEmpty, ESE_UnitFinite DEF FinUnitFcnSetNat

\* Sets of functions that are empty, where ESE_EmptyRangeFinite needs no
\* witness in the domain.

THEOREM FinEmptySingleton
  BY ESE_EmptyRangeFinite DEF FinEmptySingleton

THEOREM FinEmptyInterval
  BY ESE_EmptyRangeFinite DEF FinEmptyInterval

THEOREM FinEmptySubsetEmpty
  BY ESE_EmptyRangeFinite DEF FinEmptySubsetEmpty

THEOREM FinEmptyRcdRange
  <1>1. [n1 : {}] = {}
    BY ESE_RcdSetEmpty1
  <1>2. QED BY <1>1, ESE_EmptyRangeFinite DEF FinEmptyRcdRange

THEOREM FinEmptyTupleRange
  <1>1. {"d1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyRangeFinite DEF FinEmptyTupleRange

THEOREM FinEmptyFcnSetRange
  <1>1. "e1" \in {"e1"}
    OBVIOUS
  <1>2. [{"e1"} -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_EmptyRangeFinite DEF FinEmptyFcnSetRange

\* An infinite domain beside or inside the empty co-domain.

THEOREM FinEmptyNatDomain
  BY ESE_EmptyRangeFinite DEF FinEmptyNatDomain

THEOREM FinEmptySeqDomain
  BY ESE_EmptyRangeFinite DEF FinEmptySeqDomain

THEOREM FinEmptyDiffDomain
  BY ESE_EmptyRangeFinite DEF FinEmptyDiffDomain

THEOREM FinEmptyFcnSetNat
  BY NatToEmpty, ESE_EmptyRangeFinite DEF FinEmptyFcnSetNat

\* Sets of records that are empty.

THEOREM FinRcdEmptyField
  BY ESE_RcdSetEmptyFinite1 DEF FinRcdEmptyField

THEOREM FinRcdEmptyArity
  BY ESE_RcdSetEmptyFinite DEF FinRcdEmptyArity

THEOREM FinRcdEmptyPosition
  BY ESE_RcdSetEmptyFinite DEF FinRcdEmptyPosition

THEOREM FinRcdEmptyFcnSet
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. [{"d1"} -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_RcdSetEmptyFinite1 DEF FinRcdEmptyFcnSet

THEOREM FinRcdEmptyRcd
  <1>1. [n2 : {}] = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_RcdSetEmptyFinite1 DEF FinRcdEmptyRcd

THEOREM FinRcdEmptyTuple
  <1>1. {"d1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_RcdSetEmptyFinite1 DEF FinRcdEmptyTuple

\* An infinite field beside or inside the empty one, in either position.

THEOREM FinRcdEmptyFieldNat
  BY ESE_RcdSetEmptyFinite DEF FinRcdEmptyFieldNat

THEOREM FinRcdEmptyNatField
  BY ESE_RcdSetEmptyFinite DEF FinRcdEmptyNatField

THEOREM FinRcdEmptyThenDiff
  BY ESE_RcdSetEmptyFinite DEF FinRcdEmptyThenDiff

THEOREM FinRcdDiffThenEmpty
  BY ESE_RcdSetEmptyFinite DEF FinRcdDiffThenEmpty

THEOREM FinRcdEmptyFcnSetNat
  BY NatToEmpty, ESE_RcdSetEmptyFinite1 DEF FinRcdEmptyFcnSetNat

\* Cartesian products that are empty.

THEOREM FinTupEmptyComponent
  BY ESE_TupleSetEmptyFinite DEF FinTupEmptyComponent

THEOREM FinTupEmptyPosition
  BY ESE_TupleSetEmptyFinite DEF FinTupEmptyPosition

THEOREM FinTupEmptyArity
  BY ESE_TupleSetEmptyFinite3 DEF FinTupEmptyArity

THEOREM FinTupEmptyFcnSet
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. [{"d1"} -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_TupleSetEmptyFinite DEF FinTupEmptyFcnSet

THEOREM FinTupEmptyRcd
  <1>1. [n1 : {}] = {}
    BY ESE_RcdSetEmpty1
  <1>2. QED BY <1>1, ESE_TupleSetEmptyFinite DEF FinTupEmptyRcd

THEOREM FinTupEmptyTuple
  <1>1. {"d1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_TupleSetEmptyFinite DEF FinTupEmptyTuple

\* An infinite component beside or inside the empty one, in either position.

THEOREM FinTupEmptyNatSecond
  BY ESE_TupleSetEmptyFinite DEF FinTupEmptyNatSecond

THEOREM FinTupEmptyNatFirst
  BY ESE_TupleSetEmptyFinite DEF FinTupEmptyNatFirst

THEOREM FinTupDiffThenEmpty
  BY ESE_TupleSetEmptyFinite DEF FinTupDiffThenEmpty

THEOREM FinTupEmptyFcnSetNat
  BY NatToEmpty, ESE_TupleSetEmptyFinite DEF FinTupEmptyFcnSetNat

THEOREM FinSingletonNatDomain
  BY ESE_SingletonRangeFinite DEF FinSingletonNatDomain

THEOREM FinSingletonIntDomain
  BY ESE_SingletonRangeFinite DEF FinSingletonIntDomain

THEOREM FinSingletonStrDomain
  BY ESE_SingletonRangeFinite DEF FinSingletonStrDomain

THEOREM FinSingletonDiffDomain
  BY ESE_SingletonRangeFinite DEF FinSingletonDiffDomain

THEOREM FinSingletonSeqDomain
  BY ESE_SingletonRangeFinite DEF FinSingletonSeqDomain

THEOREM FinSingletonInterval
  <1>1. 1..1 = {1}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_SingletonRangeFinite DEF FinSingletonInterval

THEOREM FinSingletonRcdRange
  <1>1. [n1 : {"d1"}] = { [n1 |-> "d1"] }
    <2>1. ASSUME NEW r \in [n1 : {"d1"}]
          PROVE  r = [n1 |-> "d1"]
      OBVIOUS
    <2>2. [n1 |-> "d1"] \in [n1 : {"d1"}]
      OBVIOUS
    <2>3. QED BY <2>1, <2>2
  <1>2. QED BY <1>1, ESE_SingletonRangeFinite DEF FinSingletonRcdRange

THEOREM FinSingletonTupleRange
  <1>1. {"d1"} \X {"d2"} = { <<"d1", "d2">> }
    <2>1. ASSUME NEW t \in ({"d1"} \X {"d2"})
          PROVE  t = <<"d1", "d2">>
      OBVIOUS
    <2>2. <<"d1", "d2">> \in ({"d1"} \X {"d2"})
      OBVIOUS
    <2>3. QED BY <2>1, <2>2
  <1>2. QED BY <1>1, ESE_SingletonRangeFinite DEF FinSingletonTupleRange

THEOREM FinSingletonSubset
  <1>1. SUBSET {} = {{}}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_SingletonRangeFinite DEF FinSingletonSubset

THEOREM FinSingletonFcnSet
  <1>1. [{"d1"} -> {"d2"}] = { [x \in {"d1"} |-> "d2"] }
    BY ESE_SingletonRange
  <1>2. QED BY <1>1, ESE_SingletonRangeFinite DEF FinSingletonFcnSet

THEOREM FinSingletonNestedNat
  <1>1. [Nat -> {"d1"}] = { [x \in Nat |-> "d1"] }
    BY ESE_SingletonRange
  <1>2. QED BY <1>1, ESE_SingletonRangeFinite DEF FinSingletonNestedNat

THEOREM FinSingletonAsDomain
  <1>1. [Nat -> {"d1"}] = { [x \in Nat |-> "d1"] }
    BY ESE_SingletonRange
  <1>2. IsFiniteSet({"d2", "d3"})
    BY ESE_PairFinite
  <1>3. QED BY <1>1, <1>2, ESE_SingletonDomainFinite DEF FinSingletonAsDomain

THEOREM FinSeqEmpty
  BY ESE_SeqEmptyFinite DEF FinSeqEmpty

THEOREM FinSeqEmptyInterval
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_SeqEmptyFinite DEF FinSeqEmptyInterval

THEOREM FinSeqEmptyRcd
  <1>1. [n1 : {}] = {}
    BY ESE_RcdSetEmpty1
  <1>2. QED BY <1>1, ESE_SeqEmptyFinite DEF FinSeqEmptyRcd

THEOREM FinSeqEmptyTuple
  <1>1. {"d1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_SeqEmptyFinite DEF FinSeqEmptyTuple

THEOREM FinSeqEmptyFcnSet
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. [{"d1"} -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_SeqEmptyFinite DEF FinSeqEmptyFcnSet

-----------------------------------------------------------------------------
\* Sets of functions that are neither empty nor {<<>>}, i.e. comparing the
\* domains and the co-domains is the only means left to decide these.

THEOREM DomainNatReflexive
  BY DEF DomainNatReflexive

THEOREM DomainNatIntDiffer
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_DomainDecides, ESE_NatIntDiffer
        DEF DomainNatIntDiffer

THEOREM DomainSubsetNatReflexive
  BY DEF DomainSubsetNatReflexive

THEOREM RangeNatReflexive
  BY DEF RangeNatReflexive

THEOREM RangeNatIntDiffer
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_RangeDecides, ESE_NatIntDiffer DEF RangeNatIntDiffer

THEOREM DomainFcnSetReflexive
  BY DEF DomainFcnSetReflexive

THEOREM RangeNestedUnitDomainDiffer
  <1>1. <<>> \in [[Nat -> {}] -> {"d1"}]
    BY NatToEmpty, ESE_UnitMember
  <1>2. QED BY <1>1, ESE_RangeDecides DEF RangeNestedUnitDomainDiffer

THEOREM RcdNatReflexive
  BY DEF RcdNatReflexive

THEOREM RcdNatIntDiffer
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_RcdFieldDecides, ESE_NatIntDiffer DEF RcdNatIntDiffer

THEOREM RcdStrReflexive
  BY DEF RcdStrReflexive

THEOREM TupNatReflexive
  BY DEF TupNatReflexive

THEOREM TupNatIntDiffer
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_TupleComponentDecides, ESE_NatIntDiffer
        DEF TupNatIntDiffer

THEOREM TupStrReflexive
  BY DEF TupStrReflexive

\* ESE_FcnSetEmpty makes [S -> T] empty only for an empty T, so a witness in
\* the co-domain settles both of these without a look at the domain.

THEOREM EmptyDiffNatRangeEnum
  <1>1. 0 \in Nat
    OBVIOUS
  <1>2. QED BY <1>1, ESE_FcnSetEmpty DEF EmptyDiffNatRangeEnum

THEOREM EmptyDiffIntervalNatEnum
  <1>1. 0 \in Nat
    OBVIOUS
  <1>2. QED BY <1>1, ESE_FcnSetEmpty DEF EmptyDiffIntervalNatEnum

-----------------------------------------------------------------------------
\* Sets built from a value whose emptiness TLA+ leaves open, where the
\* congruence rules are all that is left. No witness w \in 1 exists to
\* instantiate a rule about a non-empty domain, field, or component with.

THEOREM FcnIntReflexive
  BY ESE_FcnSetCongruence DEF FcnIntReflexive

THEOREM FcnStrLitReflexive
  BY ESE_FcnSetCongruence DEF FcnStrLitReflexive

THEOREM FcnTupleReflexive
  BY ESE_FcnSetCongruence DEF FcnTupleReflexive

THEOREM RcdIntReflexive
  BY ESE_RcdSetCongruence DEF RcdIntReflexive

THEOREM TupIntReflexive
  BY ESE_TupleSetCongruence DEF TupIntReflexive

-----------------------------------------------------------------------------
\* Sets of functions that denote { <<>> }.

THEOREM InUnitEmptyRange
  BY ESE_UnitMember DEF InUnitEmptyRange

THEOREM InUnitSingletonRange
  BY ESE_UnitMember DEF InUnitSingletonRange

THEOREM InUnitTripleRange
  BY ESE_UnitMember DEF InUnitTripleRange

THEOREM InUnitNatRange
  BY ESE_UnitMember DEF InUnitNatRange

THEOREM InUnitInterval
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitMember DEF InUnitInterval

THEOREM InUnitIntervalNat
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitMember DEF InUnitIntervalNat

THEOREM InUnitCap
  <1>1. {"d1"} \cap {"d2"} = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitMember DEF InUnitCap

THEOREM InUnitCup
  <1>1. {} \cup {} = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitMember DEF InUnitCup

THEOREM InUnitDiff
  <1>1. {"d1"} \ {"d1"} = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitMember DEF InUnitDiff

THEOREM InUnitUnionEmpty
  <1>1. UNION {} = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitMember DEF InUnitUnionEmpty

THEOREM InUnitUnionOfEmpty
  <1>1. UNION {{}} = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitMember DEF InUnitUnionOfEmpty

THEOREM InUnitFilter
  <1>1. {d \in {"d1"} : FALSE} = {}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitMember DEF InUnitFilter

\* The empty domain is a set of records, a Cartesian product, or a set of
\* functions.

THEOREM InUnitRcdField
  <1>1. [n1 : {}] = {}
    BY ESE_RcdSetEmpty1
  <1>2. QED BY <1>1, ESE_UnitMember DEF InUnitRcdField

THEOREM InUnitRcdFieldNat
  <1>1. [n1 : {}, n2 : Nat] = {}
    BY ESE_RcdSetEmpty
  <1>2. QED BY <1>1, ESE_UnitMember DEF InUnitRcdFieldNat

THEOREM InUnitRcdNatField
  <1>1. [n1 : Nat, n2 : {}] = {}
    BY ESE_RcdSetEmpty
  <1>2. QED BY <1>1, ESE_UnitMember DEF InUnitRcdNatField

THEOREM InUnitTuple
  <1>1. {"d1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_UnitMember DEF InUnitTuple

THEOREM InUnitTupleNatSecond
  <1>1. {} \X Nat = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_UnitMember DEF InUnitTupleNatSecond

THEOREM InUnitTupleNatFirst
  <1>1. Nat \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_UnitMember DEF InUnitTupleNatFirst

THEOREM InUnitTupleStrFirst
  <1>1. STRING \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_UnitMember DEF InUnitTupleStrFirst

THEOREM InUnitFcnSet
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. [{"d1"} -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_UnitMember DEF InUnitFcnSet

THEOREM InUnitFcnSetNat
  BY NatToEmpty, ESE_UnitMember DEF InUnitFcnSetNat

THEOREM InUnitFcnSetNested
  <1>1. [n \in Nat |-> "d1"] \in [Nat -> {"d1"}]
    OBVIOUS
  <1>2. [[Nat -> {"d1"}] -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_UnitMember DEF InUnitFcnSetNested

\* The empty domain is a set of records or of tuples whose field or component
\* is itself an empty set.

THEOREM InUnitRcdFcnSet
  <1>1. [n1 : [Nat -> {}]] = {}
    BY NatToEmpty, ESE_RcdSetEmpty1
  <1>2. QED BY <1>1, ESE_UnitMember DEF InUnitRcdFcnSet

THEOREM InUnitRcdRcd
  <1>1. [n2 : {}] = {}
    OBVIOUS
  <1>2. [n1 : [n2 : {}]] = {}
    BY <1>1, ESE_RcdSetEmpty1
  <1>3. QED BY <1>2, ESE_UnitMember DEF InUnitRcdRcd

THEOREM InUnitRcdTuple
  <1>1. {"d1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. [n1 : ({"d1"} \X {})] = {}
    BY <1>1, ESE_RcdSetEmpty1
  <1>3. QED BY <1>2, ESE_UnitMember DEF InUnitRcdTuple

THEOREM InUnitTupleFcnSet
  <1>1. {"d1"} \X [Nat -> {}] = {}
    BY NatToEmpty, ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_UnitMember DEF InUnitTupleFcnSet

THEOREM InUnitTupleRcd
  <1>1. [n1 : {}] = {}
    BY ESE_RcdSetEmpty1
  <1>2. {"d1"} \X [n1 : {}] = {}
    BY <1>1, ESE_TupleSetEmpty
  <1>3. QED BY <1>2, ESE_UnitMember DEF InUnitTupleRcd

THEOREM InUnitTupleTuple
  <1>1. {"d2"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. {"d1"} \X ({"d2"} \X {}) = {}
    BY <1>1, ESE_TupleSetEmpty
  <1>3. QED BY <1>2, ESE_UnitMember DEF InUnitTupleTuple

\* A value other than <<>>, i.e. a one-element tuple and a record.

THEOREM NotInUnitTuple
  <1>1. <<"d1">> # <<>>
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitNonMember DEF NotInUnitTuple

THEOREM NotInUnitRcd
  <1>1. [n1 |-> "d1"] # <<>>
    OBVIOUS
  <1>2. QED BY <1>1, ESE_UnitNonMember DEF NotInUnitRcd

-----------------------------------------------------------------------------
\* Sets of functions that are empty.

THEOREM NotInEmpty
  <1>1. "r1" \in {"r1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptyNonMember DEF NotInEmpty

THEOREM NotInEmptyInterval
  <1>1. 1 \in 1..2
    OBVIOUS
  <1>2. [1..2 -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInEmptyInterval

THEOREM NotInEmptySubsetEmpty
  <1>1. {} \in SUBSET {}
    OBVIOUS
  <1>2. [(SUBSET {}) -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInEmptySubsetEmpty

THEOREM NotInEmptySubsetNat
  <1>1. {} \in SUBSET Nat
    OBVIOUS
  <1>2. [(SUBSET Nat) -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInEmptySubsetNat

THEOREM NotInEmptyNatDomain
  BY NatToEmpty, ESE_EmptyNoMember DEF NotInEmptyNatDomain

THEOREM NotInEmptyIntDomain
  <1>1. 0 \in Int
    OBVIOUS
  <1>2. [Int -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInEmptyIntDomain

THEOREM NotInEmptySeqDomain
  <1>1. <<>> \in Seq({"d1"})
    <2>1. <<>> \in [1..0 -> {"d1"}]
      OBVIOUS
    <2>2. QED BY <2>1
  <1>2. [Seq({"d1"}) -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInEmptySeqDomain

THEOREM NotInEmptyStrDomain
  <1>1. "" \in STRING
    OBVIOUS
  <1>2. [STRING -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInEmptyStrDomain

THEOREM NotInEmptyDiffDomain
  <1>1. 1 \in Nat \ {0}
    OBVIOUS
  <1>2. [(Nat \ {0}) -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInEmptyDiffDomain

\* The domain is a set of records, a Cartesian product, or a set of
\* functions.

THEOREM NotInEmptyRcdNatDomain
  <1>1. [n1 |-> 0] \in [n1 : Nat]
    OBVIOUS
  <1>2. [[n1 : Nat] -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInEmptyRcdNatDomain

THEOREM NotInEmptyTupleNatDomain
  <1>1. <<0, "d1">> \in Nat \X {"d1"}
    OBVIOUS
  <1>2. [(Nat \X {"d1"}) -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInEmptyTupleNatDomain

THEOREM NotInEmptyFcnSetDomain
  <1>1. [n \in Nat |-> "d1"] \in [Nat -> {"d1"}]
    OBVIOUS
  <1>2. [[Nat -> {"d1"}] -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInEmptyFcnSetDomain

\* The value is a function on the domain of the set.

THEOREM NotInEmptyFcn
  <1>1. "r1" \in {"r1"}
    OBVIOUS
  <1>2. [{"r1"} -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInEmptyFcn

THEOREM NotInEmptyRcdDomain
  <1>1. [n1 |-> "d1"] \in [n1 : {"d1"}]
    OBVIOUS
  <1>2. [[n1 : {"d1"}] -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInEmptyRcdDomain

THEOREM NotInEmptyRcdRange
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. [n1 : {}] = {}
    BY ESE_RcdSetEmpty1
  <1>3. [{"d1"} -> [n1 : {}]] = {}
    BY <1>1, <1>2, ESE_EmptyRange
  <1>4. QED BY <1>3, ESE_EmptyNoMember DEF NotInEmptyRcdRange

THEOREM NotInEmptyTupleRange
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. {"d1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>3. [{"d1"} -> ({"d1"} \X {})] = {}
    BY <1>1, <1>2, ESE_EmptyRange
  <1>4. QED BY <1>3, ESE_EmptyNoMember DEF NotInEmptyTupleRange

THEOREM NotInEmptyFcnSetRange
  <1>1. "e1" \in {"e1"}
    OBVIOUS
  <1>2. [{"e1"} -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. "d1" \in {"d1"}
    OBVIOUS
  <1>4. [{"d1"} -> [{"e1"} -> {}]] = {}
    BY <1>2, <1>3, ESE_EmptyRange
  <1>5. QED BY <1>4, ESE_EmptyNoMember DEF NotInEmptyFcnSetRange

-----------------------------------------------------------------------------
\* Sets of records that are empty.

THEOREM NotInRcdEmptyField
  <1>1. [n1 : {}] = {}
    BY ESE_RcdSetEmpty1
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInRcdEmptyField

THEOREM NotInRcdEmptyArity
  <1>1. [n1 : {}, n2 : {"r1"}] = {}
    BY ESE_RcdSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInRcdEmptyArity

THEOREM NotInRcdEmptyPosition
  <1>1. [n1 : {"r1"}, n2 : {}] = {}
    BY ESE_RcdSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInRcdEmptyPosition

THEOREM NotInRcdEmptyInterval
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. [n1 : 1..0, n2 : {"r1"}] = {}
    BY <1>1, ESE_RcdSetEmpty
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInRcdEmptyInterval

\* The field is a set of functions, of records, or of tuples that is itself
\* empty.

THEOREM NotInRcdEmptyFcnSet
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. [{"d1"} -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. [n1 : [{"d1"} -> {}]] = {}
    BY <1>2, ESE_RcdSetEmpty1
  <1>4. QED BY <1>3, ESE_EmptyNoMember DEF NotInRcdEmptyFcnSet

THEOREM NotInRcdEmptyRcd
  <1>1. [n2 : {}] = {}
    OBVIOUS
  <1>2. [n1 : [n2 : {}]] = {}
    BY <1>1, ESE_RcdSetEmpty1
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInRcdEmptyRcd

THEOREM NotInRcdEmptyTuple
  <1>1. {"d1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. [n1 : ({"d1"} \X {})] = {}
    BY <1>1, ESE_RcdSetEmpty1
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInRcdEmptyTuple

THEOREM NotInRcdEmptyFieldNat
  <1>1. [n1 : {}, n2 : Nat] = {}
    BY ESE_RcdSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInRcdEmptyFieldNat

THEOREM NotInRcdEmptyNatField
  <1>1. [n1 : Nat, n2 : {}] = {}
    BY ESE_RcdSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInRcdEmptyNatField

THEOREM NotInRcdEmptyStrField
  <1>1. [n1 : STRING, n2 : {}] = {}
    BY ESE_RcdSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInRcdEmptyStrField

THEOREM NotInRcdEmptyNatFieldStr
  <1>1. [n1 : Nat, n2 : {}] = {}
    BY ESE_RcdSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInRcdEmptyNatFieldStr

THEOREM NotInRcdEmptyThenDiff
  <1>1. [n1 : {}, n2 : (Nat \ {0})] = {}
    BY ESE_RcdSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInRcdEmptyThenDiff

THEOREM NotInRcdDiffThenEmpty
  <1>1. [n1 : (Nat \ {0}), n2 : {}] = {}
    BY ESE_RcdSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInRcdDiffThenEmpty

-----------------------------------------------------------------------------
\* Cartesian products that are empty.

THEOREM NotInTupEmptyComponent
  <1>1. {} \X {"r1"} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInTupEmptyComponent

THEOREM NotInTupEmptyPosition
  <1>1. {"r1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInTupEmptyPosition

THEOREM NotInTupEmptyArity
  <1>1. {} \X {"r1"} \X {"r2"} = {}
    BY ESE_TupleSetEmpty3
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInTupEmptyArity

THEOREM NotInTupEmptyInterval
  <1>1. 1..0 = {}
    OBVIOUS
  <1>2. (1..0) \X {"r1"} = {}
    BY <1>1, ESE_TupleSetEmpty
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInTupEmptyInterval

\* The component is a set of functions, of records, or of tuples that is
\* itself empty.

THEOREM NotInTupEmptyFcnSet
  <1>1. "d1" \in {"d1"}
    OBVIOUS
  <1>2. [{"d1"} -> {}] = {}
    BY <1>1, ESE_EmptyRange
  <1>3. [{"d1"} -> {}] \X {"d1"} = {}
    BY <1>2, ESE_TupleSetEmpty
  <1>4. QED BY <1>3, ESE_EmptyNoMember DEF NotInTupEmptyFcnSet

THEOREM NotInTupEmptyRcd
  <1>1. [n1 : {}] = {}
    BY ESE_RcdSetEmpty1
  <1>2. [n1 : {}] \X {"d1"} = {}
    BY <1>1, ESE_TupleSetEmpty
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInTupEmptyRcd

THEOREM NotInTupEmptyTuple
  <1>1. {"d1"} \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. ({"d1"} \X {}) \X {"d1"} = {}
    BY <1>1, ESE_TupleSetEmpty
  <1>3. QED BY <1>2, ESE_EmptyNoMember DEF NotInTupEmptyTuple

THEOREM NotInTupEmptyNatFirst
  <1>1. Nat \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInTupEmptyNatFirst

THEOREM NotInTupEmptyNatSecond
  <1>1. {} \X Nat = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInTupEmptyNatSecond

THEOREM NotInTupEmptySeqFirst
  <1>1. Seq({"d1"}) \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInTupEmptySeqFirst

THEOREM NotInTupEmptyStrFirst
  <1>1. STRING \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInTupEmptyStrFirst

THEOREM NotInTupEmptyNatFirstStr
  <1>1. Nat \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInTupEmptyNatFirstStr

THEOREM NotInTupDiffThenEmpty
  <1>1. (Nat \ {0}) \X {} = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInTupDiffThenEmpty

THEOREM NotInTupEmptyThenDiff
  <1>1. {} \X (Nat \ {0}) = {}
    BY ESE_TupleSetEmpty
  <1>2. QED BY <1>1, ESE_EmptyNoMember DEF NotInTupEmptyThenDiff

-----------------------------------------------------------------------------

THEOREM InRcdSetIsFcnSet
  <1>1. [n1 : {"a"}] = [{"n1"} -> {"a"}]
    BY ESE_RcdSetIsFcnSet
  <1>2. [n1 |-> "a"] \in [n1 : {"a"}]
    OBVIOUS
  <1>3. QED BY <1>1, <1>2 DEF InRcdSetIsFcnSet

THEOREM InFcnSetIsRcdSet
  <1>1. [n1 : {"a"}] = [{"n1"} -> {"a"}]
    BY ESE_RcdSetIsFcnSet
  <1>2. [x \in {"n1"} |-> "a"] \in [{"n1"} -> {"a"}]
    OBVIOUS
  <1>3. QED BY <1>1, <1>2 DEF InFcnSetIsRcdSet

THEOREM InTupleSetIsFcnSet
  BY ESE_FcnSetMember DEF InTupleSetIsFcnSet

THEOREM InFcnSetIsTupleSet
  <1>1. {"a"} \X {"a"} = [1..2 -> {"a"}]
    BY ESE_TupleSetIsFcnSet
  <1>2. [x \in 1..2 |-> "a"] \in [1..2 -> {"a"}]
    OBVIOUS
  <1>3. QED BY <1>1, <1>2 DEF InFcnSetIsTupleSet

THEOREM NotInFcnSetDomain
  <1>1. DOMAIN [x \in {"n1", "n2"} |-> "a"] # {"n1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_FcnSetMember DEF NotInFcnSetDomain

THEOREM NotInRcdSetName
  <1>1. DOMAIN [n2 |-> "a"] # {"n1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_RcdSetMember1 DEF NotInRcdSetName

THEOREM NotInRcdSetArity
  <1>1. DOMAIN [n1 |-> "a", n2 |-> "b"] # {"n1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_RcdSetMember1 DEF NotInRcdSetArity

THEOREM NotInTupleSetArity
  <1>1. DOMAIN <<"a", "a", "a">> # 1..2
    OBVIOUS
  <1>2. QED BY <1>1, ESE_TupleSetMember DEF NotInTupleSetArity

THEOREM NotInTupleSetOffset
  <1>1. DOMAIN [x \in 2..3 |-> "a"] # 1..2
    OBVIOUS
  <1>2. QED BY <1>1, ESE_TupleSetMember DEF NotInTupleSetOffset

THEOREM NotInRcdSetTuple
  <1>1. DOMAIN <<"a", "a">> = 1..2
    OBVIOUS
  <1>2. QED BY <1>1, ESE_TupleDomainDiffRcdDomain, ESE_RcdSetMember1
        DEF NotInRcdSetTuple

THEOREM NotInTupleSetRcd
  <1>1. DOMAIN [n1 |-> "a"] = {"n1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_TupleDomainDiffRcdDomain, ESE_TupleSetMember
        DEF NotInTupleSetRcd

THEOREM NotInTuplesRcd
  <1>1. [a |-> 1] # <<1, 2>>
    BY ESE_RcdDiffTuple
  <1>2. [a |-> 1] # <<3, 4>>
    BY ESE_RcdDiffTuple
  <1>3. QED BY <1>1, <1>2 DEF NotInTuplesRcd

THEOREM NotInRcdsTuple
  <1>1. [a |-> 1] # <<1, 2>>
    BY ESE_RcdDiffTuple
  <1>2. <<1, 2>> # [a |-> 1]
    BY <1>1
  <1>3. [a |-> 2] # <<1, 2>>
    BY ESE_RcdDiffTuple
  <1>4. <<1, 2>> # [a |-> 2]
    BY <1>3
  <1>5. QED BY <1>2, <1>4 DEF NotInRcdsTuple

THEOREM InRcdSetNat
  <1>1. 0 \in Nat
    OBVIOUS
  <1>2. QED BY <1>1, ESE_RcdSetMember1 DEF InRcdSetNat

THEOREM InTupleSetNat
  <1>1. 0 \in Nat
    OBVIOUS
  <1>2. QED BY <1>1, ESE_TupleSetMember DEF InTupleSetNat

THEOREM InFcnSetNatRange
  <1>1. 0 \in Nat
    OBVIOUS
  <1>2. QED BY <1>1, ESE_FcnSetMember DEF InFcnSetNatRange

-----------------------------------------------------------------------------

THEOREM SubsetUnitRanges
  BY ESE_UnitSubset DEF SubsetUnitRanges

THEOREM SubsetUnitNatRange
  BY ESE_UnitSubset DEF SubsetUnitNatRange

THEOREM SubsetEmptyDomain
  <1>1. "r1" \in {"r1"}
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptySubset DEF SubsetEmptyDomain

THEOREM SubsetEmptyNatDomain
  <1>1. 0 \in Nat
    OBVIOUS
  <1>2. QED BY <1>1, ESE_EmptySubset DEF SubsetEmptyNatDomain
=============================================================================
