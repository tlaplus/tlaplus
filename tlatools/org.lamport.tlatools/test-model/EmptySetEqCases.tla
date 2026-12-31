-------------------------- MODULE EmptySetEqCases ---------------------------
\* One definition per comparison that TLC has to get right when it compares
\* two sets that it represents without enumerating them: a set of functions,
\* a set of records, or a Cartesian product. EmptySetEqAssume.tla assumes
\* them, which is what puts them in front of TLC's evaluator, and
\* EmptySetEqCases_proofs.tla proves them from the rules in
\* EmptySetEqTheorems.tla. The definitions live in a module of their own,
\* because a module's assumptions are hypotheses for every proof in it and in
\* the modules extending it.
\*
\* The left-hand side of a comparison is the reduced form and the right-hand
\* side the input being tested. The Enum suffix names the form that compares
\* the input with { <<>> } or { }, which puts TLC on its enumeration path, and
\* the Sym suffix the form that compares it with the most reduced form of the
\* input's own constructor: [{} -> {"ref"}] and [{"ref"} -> {}] for a set of
\* functions, [ref : {}] for a set of records, and {"ref"} \X {} for a
\* Cartesian product. An input whose constructor makes it { } or { <<>> } has
\* both forms even where TLC cannot enumerate the arguments of that
\* constructor, because the enumeration is then the reduced form itself.
\* The Rev suffix names the form whose operands are swapped, i.e. the
\* exception to the order above, for the reason given in the section carrying
\* it.
\*
\* See https://github.com/tlaplus/tlaplus/issues/1407
EXTENDS FiniteSets, Integers, Sequences

\* EmptySetEqAssume.cfg substitutes TLCExt!TLCFP; the proof module treats
\* Fingerprint as an arbitrary function, so equal arguments have equal results.
CONSTANT Fingerprint(_)

-----------------------------------------------------------------------------
\* Sets of functions that denote {<<>>}, the set whose only element is the
\* empty function, i.e. the empty domain decides.

UnitEmptyRangeEnum     == { <<>> }        = [{} -> {}]
UnitEmptyRangeSym      == [{} -> {"ref"}] = [{} -> {}]
UnitSingletonRangeEnum == { <<>> }        = [{} -> {"d1"}]
UnitSingletonRangeSym  == [{} -> {"ref"}] = [{} -> {"d1"}]
UnitTripleRangeEnum    == { <<>> }        = [{} -> {"a", "b", "c"}]
UnitTripleRangeSym     == [{} -> {"ref"}] = [{} -> {"a", "b", "c"}]
UnitNatRangeEnum       == { <<>> }        = [{} -> Nat]
UnitNatRangeSym        == [{} -> {"ref"}] = [{} -> Nat]

UnitIntervalEnum       == { <<>> }        = [1..0 -> {"d1"}]
UnitIntervalSym        == [{} -> {"ref"}] = [1..0 -> {"d1"}]
UnitIntervalNatEnum    == { <<>> }        = [1..0 -> Nat]
UnitIntervalNatSym     == [{} -> {"ref"}] = [1..0 -> Nat]

UnitCapEnum            == { <<>> }        = [({"d1"} \cap {"d2"}) -> {"e1"}]
UnitCapSym             == [{} -> {"ref"}] = [({"d1"} \cap {"d2"}) -> {"e1"}]
UnitCupEnum            == { <<>> }        = [({} \cup {}) -> {"e1"}]
UnitCupSym             == [{} -> {"ref"}] = [({} \cup {}) -> {"e1"}]
UnitDiffEnum           == { <<>> }        = [({"d1"} \ {"d1"}) -> {"e1"}]
UnitDiffSym            == [{} -> {"ref"}] = [({"d1"} \ {"d1"}) -> {"e1"}]
UnitUnionEmptyEnum     == { <<>> }        = [(UNION {}) -> {"e1"}]
UnitUnionEmptySym      == [{} -> {"ref"}] = [(UNION {}) -> {"e1"}]
UnitUnionOfEmptyEnum   == { <<>> }        = [(UNION {{}}) -> {"e1"}]
UnitUnionOfEmptySym    == [{} -> {"ref"}] = [(UNION {{}}) -> {"e1"}]
UnitFilterEnum         == { <<>> }        = [{d \in {"d1"} : FALSE} -> {"e1"}]
UnitFilterSym          == [{} -> {"ref"}] = [{d \in {"d1"} : FALSE} -> {"e1"}]

\* The domain is a set of records.
UnitRcdFieldEnum       == { <<>> }        = [[n1 : {}] -> {"e1"}]
UnitRcdFieldSym        == [{} -> {"ref"}] = [[n1 : {}] -> {"e1"}]
UnitRcdNatFieldEnum    == { <<>> }        = [[n1 : Nat, n2 : {}] -> {"d1"}]
UnitRcdNatFieldSym     == [{} -> {"ref"}] = [[n1 : Nat, n2 : {}] -> {"d1"}]
UnitRcdFieldNatSym     == [{} -> {"ref"}] = [[n1 : {}, n2 : Nat] -> {"d1"}]

\* The domain is a Cartesian product.
UnitTupleEnum          == { <<>> }        = [({"d1"} \X {}) -> {"e1"}]
UnitTupleSym           == [{} -> {"ref"}] = [({"d1"} \X {}) -> {"e1"}]
UnitTupleNatFirstEnum  == { <<>> }        = [(Nat \X {}) -> {"d1"}]
UnitTupleNatFirstSym   == [{} -> {"ref"}] = [(Nat \X {}) -> {"d1"}]
UnitTupleNatSecondSym  == [{} -> {"ref"}] = [({} \X Nat) -> {"d1"}]
UnitTupleStrFirstSym   == [{} -> {"ref"}] = [(STRING \X {}) -> {"d1"}]

\* The domain is a set of functions that is itself empty.
UnitFcnSetEnum         == { <<>> }        = [[Nat -> {}] -> {"d2"}]
UnitFcnSetSym          == [{} -> {"ref"}] = [[Nat -> {}] -> {"d2"}]
UnitFcnSetNestedSym    == [{} -> {"ref"}] = [[[Nat -> {"d1"}] -> {}] -> {"d2"}]

UnitFcnSetNatRangeEnum == { <<>> }        = [[Nat -> {}] -> Nat]

\* The domain is a set of functions that denotes { <<>> } instead of {}, i.e.
\* it is a singleton, which is what makes these sets differ.
UnitDiffNestedUnitEnum == { <<>> }        # [[{} -> {}] -> {"d2"}]
UnitDiffNestedUnitSym  == [{} -> {"ref"}] # [[{} -> {}] -> {"d2"}]

\* The domain is a set of records or of tuples whose field or component is
\* itself an empty set.
UnitRcdFcnSetSym       == [{} -> {"ref"}] = [[n1 : [Nat -> {}]] -> {"d1"}]
UnitRcdRcdSym          == [{} -> {"ref"}] = [[n1 : [n2 : {}]] -> {"d1"}]
UnitRcdTupleSym        == [{} -> {"ref"}] = [[n1 : ({"d1"} \X {})] -> {"d1"}]
UnitTupleFcnSetSym     == [{} -> {"ref"}] = [({"d1"} \X [Nat -> {}]) -> {"e1"}]
UnitTupleRcdSym        == [{} -> {"ref"}] = [({"d1"} \X [n1 : {}]) -> {"e1"}]
UnitTupleTupleSym      == [{} -> {"ref"}] = [({"d1"} \X ({"d2"} \X {})) -> {"e1"}]

-----------------------------------------------------------------------------
\* Sets of functions that are empty, i.e. the empty co-domain decides. All
\* domains are non-empty, which is what separates these from the group above.

EmptySingletonEnum       == { }             = [{"r1"} -> {}]
EmptySingletonSym        == [{"ref"} -> {}] = [{"r1"} -> {}]
EmptyIntervalEnum        == { }             = [1..2 -> {}]
EmptyIntervalSym         == [{"ref"} -> {}] = [1..2 -> {}]

EmptyCapEnum             == { }             = [({"d1"} \cap {"d1"}) -> {}]
EmptyCapSym              == [{"ref"} -> {}] = [({"d1"} \cap {"d1"}) -> {}]
EmptyCupEnum             == { }             = [({} \cup {"d1"}) -> {}]
EmptyCupSym              == [{"ref"} -> {}] = [({} \cup {"d1"}) -> {}]
EmptyDiffEnum            == { }             = [({"d1"} \ {"d2"}) -> {}]
EmptyDiffSym             == [{"ref"} -> {}] = [({"d1"} \ {"d2"}) -> {}]
EmptyUnionEnum           == { }             = [(UNION {{"d1"}}) -> {}]
EmptyUnionSym            == [{"ref"} -> {}] = [(UNION {{"d1"}}) -> {}]
EmptyFilterEnum          == { }             = [{d \in {"d1"} : TRUE} -> {}]
EmptyFilterSym           == [{"ref"} -> {}] = [{d \in {"d1"} : TRUE} -> {}]

\* SUBSET S contains {} for every S, i.e. it is never empty.
EmptySubsetEmptyEnum     == { }             = [(SUBSET {}) -> {}]
EmptySubsetEmptySym      == [{"ref"} -> {}] = [(SUBSET {}) -> {}]
EmptySubsetNatEnum       == { }             = [(SUBSET Nat) -> {}]
EmptySubsetNatSym        == [{"ref"} -> {}] = [(SUBSET Nat) -> {}]

EmptyRcdEnum             == { }             = [[n1 : {"d1"}] -> {}]
EmptyRcdSym              == [{"ref"} -> {}] = [[n1 : {"d1"}] -> {}]
EmptyRcdNatEnum          == { }             = [[n1 : Nat] -> {}]
EmptyRcdNatSym           == [{"ref"} -> {}] = [[n1 : Nat] -> {}]

EmptyTupleEnum           == { }             = [({"d1"} \X {"d1"}) -> {}]
EmptyTupleSym            == [{"ref"} -> {}] = [({"d1"} \X {"d1"}) -> {}]
EmptyTupleNatEnum        == { }             = [(Nat \X {"d1"}) -> {}]
EmptyTupleNatSym         == [{"ref"} -> {}] = [(Nat \X {"d1"}) -> {}]

EmptyNatEnum             == { }             = [Nat -> {}]
EmptyNatSym              == [{"ref"} -> {}] = [Nat -> {}]
EmptyIntEnum             == { }             = [Int -> {}]
EmptyIntSym              == [{"ref"} -> {}] = [Int -> {}]
EmptySeqEnum             == { }             = [Seq({"d1"}) -> {}]
EmptySeqSym              == [{"ref"} -> {}] = [Seq({"d1"}) -> {}]
EmptyStrSym              == [{"ref"} -> {}] = [STRING -> {}]

\* The co-domain is empty, instead of the domain.
EmptyRcdRangeSym         == [{"ref"} -> {}] = [{"d1"} -> [n1 : Nat, n2 : {}]]
EmptyTupleRangeSym       == [{"ref"} -> {}] = [{"d1"} -> (Nat \X {})]
EmptyRcdFcnSetRangeSym   == [{"ref"} -> {}] = [{"d1"} -> [n1 : [Nat -> {}]]]
EmptyTupleFcnSetRangeSym == [{"ref"} -> {}] = [{"d1"} -> ({"d1"} \X [Nat -> {}])]
EmptyFcnSetRangeSym      == [{"ref"} -> {}] = [{"x1"} -> [{"y"} -> [Nat -> {}]]]

\* The domain is a set of functions that is non-empty.
EmptyFcnSetEnum          == { }             = [[Nat -> {"d1"}] -> {}]
EmptyFcnSetSym           == [{"ref"} -> {}] = [[Nat -> {"d1"}] -> {}]

-----------------------------------------------------------------------------
\* Sets of records that are empty, i.e. a single empty field decides. Neither
\* the names nor the number of the fields decides once both sets are empty.

RcdEmptyFieldEnum    == { }        = [n1 : {}]
RcdEmptyFieldSym     == [ref : {}] = [n1 : {}]
RcdEmptyNameSym      == [ref : {}] = [n2 : {}]
RcdEmptyArityEnum    == { }        = [n1 : {}, n2 : {"r1"}]
RcdEmptyAritySym     == [ref : {}] = [n1 : {}, n2 : {"r1"}]
RcdEmptyIntervalEnum == { }        = [n1 : 1..0, n2 : {"r1"}]
RcdEmptyIntervalSym  == [ref : {}] = [n1 : 1..0, n2 : {"r1"}]
RcdEmptyNatFieldEnum == { }        = [n1 : Nat, n2 : {}]
RcdEmptyNatFieldSym  == [ref : {}] = [n1 : Nat, n2 : {}]
RcdEmptyFieldNatSym  == [ref : {}] = [n1 : {}, n2 : Nat]
RcdEmptySeqFieldSym  == [ref : {}] = [n1 : Seq({"d1"}), n2 : {}]
RcdEmptyStrFieldSym  == [ref : {}] = [n1 : STRING, n2 : {}]

\* The field is a set of functions, of records, or of tuples that is itself
\* empty.
RcdEmptyFcnSetSym    == [ref : {}] = [n1 : [Nat -> {}]]
RcdEmptyRcdSym       == [ref : {}] = [n1 : [n2 : {}]]
RcdEmptyTupleSym     == [ref : {}] = [n1 : ({"d1"} \X {})]

\* The empty field comes before the field whose emptiness TLC cannot decide,
\* which is why TLC decides this comparison. The reverse order is one of the
\* AssertError assumptions of EmptySetEqAssume.tla.
RcdEmptyThenDiffSym  == [ref : {}] = [n1 : {}, n2 : (Nat \ {0})]

-----------------------------------------------------------------------------
\* Cartesian products that are empty, i.e. a single empty component decides.
\* Neither the position of the empty component nor the number of components
\* decides once both products are empty.

TupEmptyComponentEnum == { }             = ({} \X {"r1"})
TupEmptyComponentSym  == ({"ref"} \X {}) = ({} \X {"r1"})
TupEmptyPositionSym   == ({"ref"} \X {}) = ({"r1"} \X {})
TupEmptyArityEnum     == { }             = ({} \X {"r1"} \X {"r2"})
TupEmptyAritySym      == ({"ref"} \X {}) = ({} \X {"r1"} \X {"r2"})
TupEmptyIntervalEnum  == { }             = ((1..0) \X {"r1"})
TupEmptyIntervalSym   == ({"ref"} \X {}) = ((1..0) \X {"r1"})
TupEmptyNatFirstEnum  == { }             = (Nat \X {})
TupEmptyNatFirstSym   == ({"ref"} \X {}) = (Nat \X {})
TupEmptyNatSecondSym  == ({"ref"} \X {}) = ({} \X Nat)
TupEmptySeqFirstSym   == ({"ref"} \X {}) = (Seq({"d1"}) \X {})
TupEmptyStrFirstSym   == ({"ref"} \X {}) = (STRING \X {})

\* The component is a set of functions, of records, or of tuples that is
\* itself empty.
TupEmptyFcnSetSym     == ({"ref"} \X {}) = ([Nat -> {}] \X {"d1"})
TupEmptyRcdSym        == ({"ref"} \X {}) = ([n1 : {}] \X {"d1"})
TupEmptyTupleSym      == ({"ref"} \X {}) = (({"d1"} \X {}) \X {"d1"})

\* The empty component comes before the component whose emptiness TLC cannot
\* decide, which is why TLC decides this comparison.
TupEmptyThenDiffSym   == ({"ref"} \X {}) = ({} \X (Nat \ {0}))

-----------------------------------------------------------------------------
\* Two sets of different constructors, which TLC decides by enumerating both
\* instead of taking the emptiness rules. An empty argument makes that
\* enumeration empty, so an argument that TLC cannot enumerate is no obstacle.

FcnSetEqRcdSetEmpty   == [{"ref"} -> {}] = [n1 : {}]
FcnSetEqRcdSetNat     == [Nat -> {}]     = [n1 : {}]
FcnSetEqTupleSetEmpty == [{"ref"} -> {}] = ({} \X {"r1"})
FcnSetEqTupleSetNat   == [Nat -> {}]     = ({} \X {"r1"})
RcdSetEqTupleSetEmpty == [ref : {}]      = ({} \X {"r1"})
UnitDiffRcdSetEmpty   == [{} -> {"ref"}] # [n1 : {}]
UnitDiffTupleSetEmpty == [{} -> {"ref"}] # ({} \X {"r1"})

RcdSetDiffTupleSet == [n1 : {"a"}] # ({"a"} \X {"a"})

\* A record is a function on a set of strings and a tuple is a function on
\* 1..n, i.e. these sets are equal however TLC represents them.
RcdSetIsFcnSet    == [{"n1"} -> {"a"}]    = [n1 : {"a"}]
TupleSetIsFcnSet  == [1..2 -> {"a", "b"}] = ({"a", "b"} \X {"a", "b"})
TupleSetIsFcnSet3 == [1..3 -> {"a"}]      = ({"a"} \X {"a"} \X {"a"})

-----------------------------------------------------------------------------
\* The comparisons above with their operands swapped. TLC evaluates a = b as
\* a.equals(b) (Tool, OPCODE_eq), i.e. the left-hand side decides whose equals
\* runs, and every section above puts the reduced form there. The equals of a
\* set of functions, of records, and of a Cartesian product therefore never
\* receives an argument of another kind, which is the one case it answers by
\* enumerating itself rather than by the emptiness of a domain, a field, or a
\* component. Only the swapped form reaches that case.

UnitEmptyRangeRev     == [{} -> {}]               = { <<>> }
UnitSingletonRangeRev == [{} -> {"d1"}]           = { <<>> }
EmptySingletonRev     == [{"r1"} -> {}]           = { }
EmptyNatRev           == [Nat -> {}]              = { }
RcdEmptyFieldRev      == [n1 : {}]                = { }
RcdEmptyArityRev      == [n1 : {}, n2 : {"r1"}]   = { }
TupEmptyComponentRev  == ({} \X {"r1"})           = { }
TupEmptyArityRev      == ({} \X {"r1"} \X {"r2"}) = { }

\* Two sets of different constructors, with the one that the section above
\* keeps on the right on the left instead.
RcdSetEqFcnSetEmptyRev   == [n1 : {}]      = [{"ref"} -> {}]
RcdSetEqFcnSetNatRev     == [n1 : {}]      = [Nat -> {}]
TupleSetEqFcnSetEmptyRev == ({} \X {"r1"}) = [{"ref"} -> {}]
TupleSetEqRcdSetEmptyRev == ({} \X {"r1"}) = [ref : {}]
TupleSetEqRcdSetNatRev   == ({} \X {"r1"}) = [n1 : Nat, n2 : {}]
RcdSetIsFcnSetRev        == [n1 : {"a"}]   = [{"n1"} -> {"a"}]
TupleSetIsFcnSetRev      == ({"a", "b"} \X {"a", "b"}) = [1..2 -> {"a", "b"}]
TupleSetDiffRcdSet       == ({"a"} \X {"a"}) # [n1 : {"a"}]

-----------------------------------------------------------------------------
\* Fingerprinting enumerates and normalizes these lazy set representations.
\* Extensionally equal values must have equal fingerprints, including inside
\* an enclosing set whose equal elements normalization has to coalesce.

FPUnitNatRange               == Fingerprint([{} -> Nat]) = Fingerprint({<<>>})
FPUnitIntervalNatRange       == Fingerprint([1..0 -> Nat]) = Fingerprint({<<>>})
FPUnitFcnSetNatRange         == Fingerprint([[Nat -> {}] -> Nat]) = Fingerprint({<<>>})
FPUnitRcdDomain              == Fingerprint([[n1 : {}] -> {"e1"}]) = Fingerprint({<<>>})
FPEmptyNatDomain             == Fingerprint([Nat -> {}]) = Fingerprint({})
FPEmptyFiniteDomain          == Fingerprint([{"r1"} -> {}]) = Fingerprint({})
FPRcdEmptyNatField           == Fingerprint([n1 : Nat, n2 : {}]) = Fingerprint({})
FPRcdEmptyFieldNat           == Fingerprint([n1 : {}, n2 : Nat]) = Fingerprint({})
FPTupEmptyNatFirst           == Fingerprint(Nat \X {}) = Fingerprint({})
FPTupEmptyNatSecond          == Fingerprint({} \X Nat) = Fingerprint({})
FPRcdEmptyFcnSet             == Fingerprint([n1 : [Nat -> {}]]) = Fingerprint({})
FPTupEmptyFcnSet             == Fingerprint([Nat -> {}] \X {"d1"}) = Fingerprint({})
FPEmptyRcdRange              == Fingerprint([{"d1"} -> [n1 : {}]]) = Fingerprint({})
FPEmptyRcdFcnSetRange        == Fingerprint([{"d1"} -> [n1 : [Nat -> {}]]]) = Fingerprint({})
FPRcdSetIsFcnSet             == Fingerprint([n1 : {"a"}]) = Fingerprint([{"n1"} -> {"a"}])
FPTupleSetIsFcnSet           == Fingerprint({"a", "b"} \X {"a", "b"}) = Fingerprint([1..2 -> {"a", "b"}])
FPMixedEmptyConstructors     == Fingerprint({[Nat -> {}], [n1 : {}], Nat \X {}}) = Fingerprint({{}})
FPMixedUnitEmptyConstructors == Fingerprint({[{} -> {}], {<<>>}, [Nat -> {}], {}}) = Fingerprint({{<<>>}, {}})
FPMixedNonEmptyConstructors  == Fingerprint({[n1 : {"a"}], [{"n1"} -> {"a"}], {"a", "b"} \X {"a", "b"}, [1..2 -> {"a", "b"}]}) = Fingerprint({[n1 : {"a"}], {"a", "b"} \X {"a", "b"}})

-----------------------------------------------------------------------------
\* The cardinality of each set above. TLC computes Cardinality(S) from the
\* cardinalities of the arguments of the constructor of S, without
\* enumerating S, so it has to agree with the comparisons above: 1 where a
\* set of functions denotes { <<>> } and 0 where a set is empty. The Card
\* prefix names a cardinality and the rest of a name its argument, following
\* the sections above.

\* Sets of functions that denote { <<>> }, i.e. the empty domain decides.
CardUnitEmptyRange     == 1 = Cardinality([{} -> {}])
CardUnitTripleRange    == 1 = Cardinality([{} -> {"a", "b", "c"}])
CardUnitInterval       == 1 = Cardinality([1..0 -> {"d1"}])
CardUnitCap            == 1 = Cardinality([({"d1"} \cap {"d2"}) -> {"e1"}])
CardUnitFilter         == 1 = Cardinality([{d \in {"d1"} : FALSE} -> {"e1"}])

\* The empty domain is a set of records, a Cartesian product, or a set of
\* functions. In CardUnitFcnSetRange the co-domain is empty too, and the
\* empty domain still decides.
CardUnitRcdField       == 1 = Cardinality([[n1 : {}] -> {"e1"}])
CardUnitTuple          == 1 = Cardinality([({"d1"} \X {}) -> {"e1"}])
CardUnitFcnSet         == 1 = Cardinality([[{"d1"} -> {}] -> {"e1"}])
CardUnitFcnSetRange    == 1 = Cardinality([{} -> [{"d1"} -> {}]])

\* Sets of functions that are empty, i.e. the empty co-domain decides.
CardEmptySingleton     == 0 = Cardinality([{"r1"} -> {}])
CardEmptyInterval      == 0 = Cardinality([1..2 -> {}])
CardEmptySubsetEmpty   == 0 = Cardinality([(SUBSET {}) -> {}])
CardEmptyRcdDomain     == 0 = Cardinality([[n1 : {"d1"}] -> {}])

\* The empty co-domain is a set of records, a Cartesian product, or a set of
\* functions.
CardEmptyRcdRange      == 0 = Cardinality([{"d1"} -> [n1 : {}]])
CardEmptyTupleRange    == 0 = Cardinality([{"d1"} -> ({"d1"} \X {})])
CardEmptyFcnSetRange   == 0 = Cardinality([{"d1"} -> [{"e1"} -> {}]])

\* Sets of records that are empty, i.e. a single empty field decides.
CardRcdEmptyField      == 0 = Cardinality([n1 : {}])
CardRcdEmptyArity      == 0 = Cardinality([n1 : {}, n2 : {"r1"}])
CardRcdEmptyPosition   == 0 = Cardinality([n1 : {"r1"}, n2 : {}])
CardRcdEmptyInterval   == 0 = Cardinality([n1 : 1..0, n2 : {"r1"}])
CardRcdEmptyFcnSet     == 0 = Cardinality([n1 : [{"d1"} -> {}]])
CardRcdEmptyRcd        == 0 = Cardinality([n1 : [n2 : {}]])
CardRcdEmptyTuple      == 0 = Cardinality([n1 : ({"d1"} \X {})])

\* Cartesian products that are empty, i.e. a single empty component decides.
CardTupEmptyComponent  == 0 = Cardinality({} \X {"r1"})
CardTupEmptyPosition   == 0 = Cardinality({"r1"} \X {})
CardTupEmptyArity      == 0 = Cardinality({} \X {"r1"} \X {"r2"})
CardTupEmptyInterval   == 0 = Cardinality((1..0) \X {"r1"})
CardTupEmptyFcnSet     == 0 = Cardinality([{"d1"} -> {}] \X {"d1"})
CardTupEmptyRcd        == 0 = Cardinality([n1 : {}] \X {"d1"})
CardTupEmptyTuple      == 0 = Cardinality(({"d1"} \X {}) \X {"d1"})

\* An empty field set or component behind constituents whose cardinalities
\* multiply beyond 2147483647, the largest integer TLC represents: 1..50000
\* twice gives 2500000000. The set is empty either way, i.e. the position of
\* the empty constituent does not decide the cardinality.
CardRcdLargeThenEmpty ==
    0 = Cardinality([n1 : 1..50000, n2 : 1..50000, n3 : {}])
CardRcdEmptyThenLarge ==
    0 = Cardinality([n1 : {}, n2 : 1..50000, n3 : 1..50000])
CardTupLargeThenEmpty ==
    0 = Cardinality((1..50000) \X (1..50000) \X {})
CardTupEmptyThenLarge ==
    0 = Cardinality({} \X (1..50000) \X (1..50000))

\* The same product as the domain of a set of functions, which therefore
\* denotes { <<>> }.
CardUnitTupleLarge ==
    1 = Cardinality([((1..50000) \X (1..50000) \X {}) -> {"e1"}])

\* An empty field set or component before one whose cardinality TLC cannot
\* compute, so TLC stops at the empty one. RcdEmptyFieldNatSym and
\* TupEmptyNatSecondSym are the comparisons that this order decides.
CardRcdEmptyFieldNat   == 0 = Cardinality([n1 : {}, n2 : Nat])
CardRcdEmptyThenDiff   == 0 = Cardinality([n1 : {}, n2 : (Nat \ {0})])
CardTupEmptyNatSecond  == 0 = Cardinality({} \X Nat)

CardRcdEmptyNatField   == 0 = Cardinality([n1 : Nat, n2 : {}])
CardRcdDiffThenEmpty   == 0 = Cardinality([n1 : (Nat \ {0}), n2 : {}])
CardTupEmptyNatFirst   == 0 = Cardinality(Nat \X {})

\* A field set or component that is an empty set of functions, i.e. the next
\* group counts the constituent and the empty constituent counts the whole.
CardRcdEmptyFcnSetNat  == 0 = Cardinality([n1 : [Nat -> {}]])
CardTupEmptyFcnSetNat  == 0 = Cardinality([Nat -> {}] \X {"d1"})

\* Sets of functions, where an empty domain or an empty co-domain decides the
\* count whatever the other argument is, so no order of the two refuses one.
CardUnitNatRange       == 1 = Cardinality([{} -> Nat])
CardEmptyNatDomain     == 0 = Cardinality([Nat -> {}])
CardUnitFcnSetNat      == 1 = Cardinality([[Nat -> {}] -> {"d2"}])
CardEmptyFcnSetNat     == 0 = Cardinality([{"d1"} -> [Nat -> {}]])
CardUnitSubsetRange    == 1 = Cardinality([{} -> (SUBSET (1..40))])
CardEmptySubsetDomain  == 0 = Cardinality([(SUBSET (1..40)) -> {}])
CardUnitLargeRange     == 1 = Cardinality([{} -> ((1..50000) \X (1..50000))])
CardEmptyLargeDomain   == 0 = Cardinality([((1..50000) \X (1..50000)) -> {}])

CardSingletonNatDomain == 1 = Cardinality([Nat -> {"d1"}])
CardSingletonSubset    == 1 = Cardinality([Nat -> SUBSET {}])
CardSingletonAsDomain  == 2 = Cardinality([[Nat -> {"d1"}] -> {"d2", "d3"}])

CardSingletonSubsetDomain ==
    1 = Cardinality([(SUBSET (1..40)) -> {"d1"}])
CardSingletonLargeDomain ==
    1 = Cardinality([((1..50000) \X (1..50000)) -> {"d1"}])

CardSingletonSeqEmptyDomain ==
    1 = Cardinality([Seq({}) -> {"d1"}])
CardSingletonUnionDomain ==
    1 = Cardinality([(UNION {1..2000000, {"a"}}) -> {"d1"}])

CardSubsetSingletonFcnSet ==
    2 = Cardinality(SUBSET [(SUBSET (1..40)) -> {"d1"}])
CardTupSingletonFcnSet ==
    1 = Cardinality([(SUBSET (1..40)) -> {"d1"}]
                      \X [(SUBSET (1..40)) -> {"d1"}])
CardRcdSingletonFcnSet ==
    1 = Cardinality([n1 : [(SUBSET (1..40)) -> {"d1"}]])
CardSingletonSubsetAsDomain ==
    2 = Cardinality([[(SUBSET (1..40)) -> {"d1"}] -> {"d2", "d3"}])
CardSingletonSubsetAsRange ==
    1 = Cardinality([{"a", "b"} -> [(SUBSET (1..40)) -> {"d1"}]])

CardTupleThenRcd == Cardinality({<<1, 2>>, [a |-> 1]}) = 2
CardRcdThenTuple == Cardinality({[a |-> 1], <<1, 2>>}) = 2

-----------------------------------------------------------------------------
\* The finiteness of the same sets. Every one of them is { <<>> } or {}, so
\* one empty argument decides a finiteness whatever the other arguments are.
\* The Fin prefix names a finiteness and the rest of a name its argument.

\* Sets of functions that denote { <<>> }, i.e. the empty domain decides.
FinUnitEmptyRange      == IsFiniteSet([{} -> {}])
FinUnitInterval        == IsFiniteSet([1..0 -> {"d1"}])
FinUnitRcdField        == IsFiniteSet([[n1 : {}] -> {"e1"}])
FinUnitTuple           == IsFiniteSet([({"d1"} \X {}) -> {"e1"}])
FinUnitFcnSet          == IsFiniteSet([[{"d1"} -> {}] -> {"e1"}])
FinUnitFcnSetRange     == IsFiniteSet([{} -> [{"d1"} -> {}]])

\* An infinite co-domain beside or inside the empty domain.
FinUnitNatRange        == IsFiniteSet([{} -> Nat])
FinUnitStrRange        == IsFiniteSet([{} -> STRING])
FinUnitFcnSetNat       == IsFiniteSet([[Nat -> {}] -> {"d2"}])

\* Sets of functions that are empty, i.e. the empty co-domain decides.
FinEmptySingleton      == IsFiniteSet([{"r1"} -> {}])
FinEmptyInterval       == IsFiniteSet([1..2 -> {}])
FinEmptySubsetEmpty    == IsFiniteSet([(SUBSET {}) -> {}])
FinEmptyRcdRange       == IsFiniteSet([{"d1"} -> [n1 : {}]])
FinEmptyTupleRange     == IsFiniteSet([{"d1"} -> ({"d1"} \X {})])
FinEmptyFcnSetRange    == IsFiniteSet([{"d1"} -> [{"e1"} -> {}]])

\* An infinite domain beside or inside the empty co-domain.
FinEmptyNatDomain      == IsFiniteSet([Nat -> {}])
FinEmptySeqDomain      == IsFiniteSet([Seq({"d1"}) -> {}])
FinEmptyDiffDomain     == IsFiniteSet([(Nat \ {0}) -> {}])
FinEmptyFcnSetNat      == IsFiniteSet([{"d1"} -> [Nat -> {}]])

\* Sets of records that are empty, i.e. a single empty field decides.
FinRcdEmptyField       == IsFiniteSet([n1 : {}])
FinRcdEmptyArity       == IsFiniteSet([n1 : {}, n2 : {"r1"}])
FinRcdEmptyPosition    == IsFiniteSet([n1 : {"r1"}, n2 : {}])
FinRcdEmptyFcnSet      == IsFiniteSet([n1 : [{"d1"} -> {}]])
FinRcdEmptyRcd         == IsFiniteSet([n1 : [n2 : {}]])
FinRcdEmptyTuple       == IsFiniteSet([n1 : ({"d1"} \X {})])

\* An infinite field beside or inside the empty one, in either position.
FinRcdEmptyFieldNat    == IsFiniteSet([n1 : {}, n2 : Nat])
FinRcdEmptyNatField    == IsFiniteSet([n1 : Nat, n2 : {}])
FinRcdEmptyThenDiff    == IsFiniteSet([n1 : {}, n2 : (Nat \ {0})])
FinRcdDiffThenEmpty    == IsFiniteSet([n1 : (Nat \ {0}), n2 : {}])
FinRcdEmptyFcnSetNat   == IsFiniteSet([n1 : [Nat -> {}]])

\* Cartesian products that are empty, i.e. a single empty component decides.
FinTupEmptyComponent   == IsFiniteSet({} \X {"r1"})
FinTupEmptyPosition    == IsFiniteSet({"r1"} \X {})
FinTupEmptyArity       == IsFiniteSet({} \X {"r1"} \X {"r2"})
FinTupEmptyFcnSet      == IsFiniteSet([{"d1"} -> {}] \X {"d1"})
FinTupEmptyRcd         == IsFiniteSet([n1 : {}] \X {"d1"})
FinTupEmptyTuple       == IsFiniteSet(({"d1"} \X {}) \X {"d1"})

\* An infinite component beside or inside the empty one, in either position.
FinTupEmptyNatSecond   == IsFiniteSet({} \X Nat)
FinTupEmptyNatFirst    == IsFiniteSet(Nat \X {})
FinTupDiffThenEmpty    == IsFiniteSet((Nat \ {0}) \X {})
FinTupEmptyFcnSetNat   == IsFiniteSet([Nat -> {}] \X {"d1"})
FinSingletonNatDomain  == IsFiniteSet([Nat -> {"d1"}])
FinSingletonIntDomain  == IsFiniteSet([Int -> {"d1"}])
FinSingletonStrDomain  == IsFiniteSet([STRING -> {"d1"}])
FinSingletonDiffDomain == IsFiniteSet([(Nat \ {0}) -> {"d1"}])
FinSingletonSeqDomain  == IsFiniteSet([Seq({"d1"}) -> {"d1"}])

FinSingletonInterval   == IsFiniteSet([Nat -> 1..1])
FinSingletonRcdRange   == IsFiniteSet([Nat -> [n1 : {"d1"}]])
FinSingletonTupleRange == IsFiniteSet([Nat -> ({"d1"} \X {"d2"})])
FinSingletonSubset     == IsFiniteSet([Nat -> SUBSET {}])
FinSingletonFcnSet     == IsFiniteSet([Nat -> [{"d1"} -> {"d2"}]])
FinSingletonNestedNat  == IsFiniteSet([Nat -> [Nat -> {"d1"}]])
FinSingletonAsDomain   == IsFiniteSet([[Nat -> {"d1"}] -> {"d2", "d3"}])

FinSeqEmpty            == IsFiniteSet(Seq({}))
FinSeqEmptyInterval    == IsFiniteSet(Seq(1..0))
FinSeqEmptyRcd         == IsFiniteSet(Seq([n1 : {}]))
FinSeqEmptyTuple       == IsFiniteSet(Seq({"d1"} \X {}))
FinSeqEmptyFcnSet      == IsFiniteSet(Seq([{"d1"} -> {}]))

-----------------------------------------------------------------------------
\* Sets that are neither empty nor {<<>>}, i.e. comparing the domains and the
\* co-domains, the field sets, or the components is the only means left to
\* decide these. They have no reduced form that TLC could compare them with.

DomainNatReflexive       == [Nat -> {"d1"}] = [Nat -> {"d1"}]
DomainNatIntDiffer       == [Nat -> {"d1"}] # [Int -> {"d1"}]
DomainSubsetNatReflexive == [SUBSET Nat -> {"d1"}] = [SUBSET Nat -> {"d1"}]

RangeNatReflexive        == [{"d1"} -> Nat] = [{"d1"} -> Nat]
RangeNatIntDiffer        == [{"d1"} -> Nat] # [{"d1"} -> Int]

DomainFcnSetReflexive ==
    [[Nat -> {"d1"}] -> {"d2"}] = [[Nat -> {"d1"}] -> {"d2"}]

\* [[Nat -> {}] -> {"d1"}] denotes {<<>>} and not {}, which is why the two
\* sets have one element each and are distinct.
RangeNestedUnitDomainDiffer ==
    [[[Nat -> {}] -> {"d1"}] -> {"d2"}] # [[[Nat -> {}] -> {"d1"}] -> {"d3"}]

RcdNatReflexive == [n1 : Nat, n2 : {"d1"}] = [n1 : Nat, n2 : {"d1"}]
RcdNatIntDiffer == [n1 : Nat, n2 : {"d1"}] # [n1 : Int, n2 : {"d1"}]
RcdStrReflexive == [n1 : STRING, n2 : {"d1"}] = [n1 : STRING, n2 : {"d1"}]

TupNatReflexive == (Nat \X {"d1"}) = (Nat \X {"d1"})
TupNatIntDiffer == (Nat \X {"d1"}) # (Int \X {"d1"})
TupStrReflexive == (STRING \X {"d1"}) = (STRING \X {"d1"})

\* The same sets against { }, which the co-domain alone decides: a set of
\* functions is empty only for an empty co-domain, and 0 \in Nat rules that
\* out whatever the domain is.
EmptyDiffNatRangeEnum    == { } # [{"d1"} -> Nat]
EmptyDiffIntervalNatEnum == { } # [1..2 -> Nat]

-----------------------------------------------------------------------------
\* Sets built from a value whose emptiness TLA+ leaves open, i.e. congruence
\* is the only means left to decide these. Every TLA+ value is a set, but
\* TLA+ does not say what the elements of 1, "s", or <<1>> are, so neither
\* 1 = {} nor 1 # {} is provable and no rule about an empty domain, field, or
\* component applies. The three constructors are functions of their arguments
\* all the same, which settles a comparison of a set with itself whatever the
\* arguments contain.
\*
\* Only the reflexive form belongs here. [1 -> 2] # [1 -> 3] is out of reach
\* for the same reason 1 # {} is, because both sets are { <<>> } when 1 = {}.

FcnIntReflexive    == [1 -> 2] = [1 -> 2]
FcnStrLitReflexive == [{"d1"} -> "s"] = [{"d1"} -> "s"]
FcnTupleReflexive  == [<<1>> -> {"d1"}] = [<<1>> -> {"d1"}]

RcdIntReflexive    == [n1 : 1, n2 : {"d1"}] = [n1 : 1, n2 : {"d1"}]
TupIntReflexive    == (1 \X {"d1"}) = (1 \X {"d1"})

-----------------------------------------------------------------------------
\* Sets of functions that denote {<<>>}, i.e. the empty domain decides.
InUnitEmptyRange     == <<>> \in [{} -> {}]
InUnitSingletonRange == <<>> \in [{} -> {"d1"}]
InUnitTripleRange    == <<>> \in [{} -> {"a", "b", "c"}]
InUnitNatRange       == <<>> \in [{} -> Nat]
InUnitInterval       == <<>> \in [1..0 -> {"d1"}]
InUnitIntervalNat    == <<>> \in [1..0 -> Nat]
InUnitCap            == <<>> \in [({"d1"} \cap {"d2"}) -> {"e1"}]
InUnitCup            == <<>> \in [({} \cup {}) -> {"e1"}]
InUnitDiff           == <<>> \in [({"d1"} \ {"d1"}) -> {"e1"}]
InUnitUnionEmpty     == <<>> \in [(UNION {}) -> {"e1"}]
InUnitUnionOfEmpty   == <<>> \in [(UNION {{}}) -> {"e1"}]
InUnitFilter         == <<>> \in [{d \in {"d1"} : FALSE} -> {"e1"}]

\* The empty domain is a set of records, a Cartesian product, or a set of
\* functions.
InUnitRcdField       == <<>> \in [[n1 : {}] -> {"e1"}]
InUnitRcdFieldNat    == <<>> \in [[n1 : {}, n2 : Nat] -> {"d1"}]
InUnitRcdNatField    == <<>> \in [[n1 : Nat, n2 : {}] -> {"d1"}]
InUnitTuple          == <<>> \in [({"d1"} \X {}) -> {"e1"}]
InUnitTupleNatSecond == <<>> \in [({} \X Nat) -> {"d1"}]
InUnitTupleNatFirst  == <<>> \in [(Nat \X {}) -> {"d1"}]
InUnitTupleStrFirst  == <<>> \in [(STRING \X {}) -> {"d1"}]
InUnitFcnSet         == <<>> \in [[{"d1"} -> {}] -> {"e1"}]
InUnitFcnSetNat      == <<>> \in [[Nat -> {}] -> {"d2"}]
InUnitFcnSetNested   == <<>> \in [[[Nat -> {"d1"}] -> {}] -> {"d2"}]

\* The empty domain is a set of records or of tuples whose field or component
\* is itself an empty set.
InUnitRcdFcnSet      == <<>> \in [[n1 : [Nat -> {}]] -> {"d1"}]
InUnitRcdRcd         == <<>> \in [[n1 : [n2 : {}]] -> {"d1"}]
InUnitRcdTuple       == <<>> \in [[n1 : ({"d1"} \X {})] -> {"d1"}]
InUnitTupleFcnSet    == <<>> \in [({"d1"} \X [Nat -> {}]) -> {"e1"}]
InUnitTupleRcd       == <<>> \in [({"d1"} \X [n1 : {}]) -> {"e1"}]
InUnitTupleTuple     == <<>> \in [({"d1"} \X ({"d2"} \X {})) -> {"e1"}]

\* A value other than <<>>, i.e. a one-element tuple and a record, both of
\* which are functions whose domain is not {}.
NotInUnitTuple       == <<"d1">> \notin [{} -> {"d1"}]
NotInUnitRcd         == [n1 |-> "d1"] \notin [{} -> {"d1"}]

-----------------------------------------------------------------------------
\* Sets of functions that are empty, i.e. the empty co-domain decides.

NotInEmpty               == <<>> \notin [{"r1"} -> {}]
NotInEmptyInterval       == <<"v", "v">> \notin [1..2 -> {}]
NotInEmptySubsetEmpty    == <<>> \notin [(SUBSET {}) -> {}]
NotInEmptySubsetNat      == <<>> \notin [(SUBSET Nat) -> {}]
NotInEmptyNatDomain      == <<>> \notin [Nat -> {}]
NotInEmptyIntDomain      == <<>> \notin [Int -> {}]
NotInEmptySeqDomain      == <<>> \notin [Seq({"d1"}) -> {}]
NotInEmptyStrDomain      == <<>> \notin [STRING -> {}]
NotInEmptyDiffDomain     == <<>> \notin [(Nat \ {0}) -> {}]

\* The domain is a set of records, a Cartesian product, or a set of
\* functions.
NotInEmptyRcdNatDomain   == <<>> \notin [[n1 : Nat] -> {}]
NotInEmptyTupleNatDomain == <<>> \notin [(Nat \X {"d1"}) -> {}]
NotInEmptyFcnSetDomain   == <<>> \notin [[Nat -> {"d1"}] -> {}]

\* The value is a function on the domain of the set, i.e. the empty
\* co-domain is all that decides these.
NotInEmptyFcn ==
    [d \in {"r1"} |-> "v"] \notin [{"r1"} -> {}]
NotInEmptyRcdDomain ==
    [d \in [n1 : {"d1"}] |-> "v"] \notin [[n1 : {"d1"}] -> {}]
NotInEmptyRcdRange ==
    [d \in {"d1"} |-> [n1 |-> "v"]] \notin [{"d1"} -> [n1 : {}]]
NotInEmptyTupleRange ==
    [d \in {"d1"} |-> <<"v", "w">>] \notin [{"d1"} -> ({"d1"} \X {})]
NotInEmptyFcnSetRange ==
    [d \in {"d1"} |-> <<>>] \notin [{"d1"} -> [{"e1"} -> {}]]

-----------------------------------------------------------------------------
\* Sets of records that are empty, i.e. a single empty field decides.

NotInRcdEmptyField    == [n1 |-> "d1"] \notin [n1 : {}]
NotInRcdEmptyArity    == [n1 |-> "d1", n2 |-> "r1"] \notin [n1 : {}, n2 : {"r1"}]
NotInRcdEmptyPosition == [n1 |-> "r1", n2 |-> "d1"] \notin [n1 : {"r1"}, n2 : {}]
NotInRcdEmptyInterval == [n1 |-> 1, n2 |-> "r1"] \notin [n1 : 1..0, n2 : {"r1"}]

\* The field is a set of functions, of records, or of tuples that is itself
\* empty.
NotInRcdEmptyFcnSet   == [n1 |-> <<>>] \notin [n1 : [{"d1"} -> {}]]
NotInRcdEmptyRcd      == [n1 |-> [n2 |-> "d1"]] \notin [n1 : [n2 : {}]]
NotInRcdEmptyTuple    == [n1 |-> <<"d1", "d2">>] \notin [n1 : ({"d1"} \X {})]

\* An infinite field beside the empty one, in either position, with a value
\* that is in that field.
NotInRcdEmptyFieldNat == [n1 |-> "d1", n2 |-> 0] \notin [n1 : {}, n2 : Nat]
NotInRcdEmptyNatField == [n1 |-> 0, n2 |-> "d1"] \notin [n1 : Nat, n2 : {}]
NotInRcdEmptyStrField == [n1 |-> "s", n2 |-> "d1"] \notin [n1 : STRING, n2 : {}]

\* The same field with a value that is not in it.
NotInRcdEmptyNatFieldStr ==
    [n1 |-> "s", n2 |-> "d1"] \notin [n1 : Nat, n2 : {}]

\* A field that is a set difference, in either position.
NotInRcdEmptyThenDiff ==
    [n1 |-> "d1", n2 |-> 1] \notin [n1 : {}, n2 : (Nat \ {0})]
NotInRcdDiffThenEmpty ==
    [n1 |-> 1, n2 |-> "d1"] \notin [n1 : (Nat \ {0}), n2 : {}]

-----------------------------------------------------------------------------
\* Cartesian products that are empty, i.e. a single empty component decides.

NotInTupEmptyComponent == <<"d1", "r1">> \notin ({} \X {"r1"})
NotInTupEmptyPosition  == <<"r1", "d1">> \notin ({"r1"} \X {})
NotInTupEmptyArity     == <<"d1", "r1", "r2">> \notin ({} \X {"r1"} \X {"r2"})
NotInTupEmptyInterval  == <<1, "r1">> \notin ((1..0) \X {"r1"})

\* The component is a set of functions, of records, or of tuples that is
\* itself empty.
NotInTupEmptyFcnSet    == <<<<>>, "d1">> \notin ([{"d1"} -> {}] \X {"d1"})
NotInTupEmptyRcd       == <<[n1 |-> "d1"], "d1">> \notin ([n1 : {}] \X {"d1"})
NotInTupEmptyTuple     == <<<<>>, "d1">> \notin (({"d1"} \X {}) \X {"d1"})

\* An infinite component beside the empty one, in either position, with a
\* value that is in that component.
NotInTupEmptyNatFirst  == <<0, "d1">> \notin (Nat \X {})
NotInTupEmptyNatSecond == <<"d1", 0>> \notin ({} \X Nat)
NotInTupEmptySeqFirst  == <<<<>>, "d1">> \notin (Seq({"d1"}) \X {})
NotInTupEmptyStrFirst  == <<"s", "d1">> \notin (STRING \X {})

\* The same component with a value that is not in it.
NotInTupEmptyNatFirstStr == <<"s", "d1">> \notin (Nat \X {})

\* A component that is a set difference, in either position.
NotInTupDiffThenEmpty  == <<1, "d1">> \notin ((Nat \ {0}) \X {})
NotInTupEmptyThenDiff  == <<"d1", 1>> \notin ({} \X (Nat \ {0}))

-----------------------------------------------------------------------------
\* Sets that are neither empty nor {<<>>}, i.e. the domains and the
\* co-domains, the fields, or the components are the only means left to
\* decide these. A record is a function on a set of strings and a tuple one
\* on 1..n, so a domain decides which of the three sets a value is in.

InRcdSetIsFcnSet    == [n1 |-> "a"] \in [{"n1"} -> {"a"}]
InFcnSetIsRcdSet    == [x \in {"n1"} |-> "a"] \in [n1 : {"a"}]
InTupleSetIsFcnSet  == <<"a", "b">> \in [1..2 -> {"a", "b"}]
InFcnSetIsTupleSet  == [x \in 1..2 |-> "a"] \in ({"a"} \X {"a"})

NotInFcnSetDomain   == [x \in {"n1", "n2"} |-> "a"] \notin [{"n1"} -> {"a"}]
NotInRcdSetName     == [n2 |-> "a"] \notin [n1 : {"a"}]
NotInRcdSetArity    == [n1 |-> "a", n2 |-> "b"] \notin [n1 : {"a"}]
NotInTupleSetArity  == <<"a", "a", "a">> \notin ({"a"} \X {"a"})
NotInTupleSetOffset == [x \in 2..3 |-> "a"] \notin ({"a"} \X {"a"})
NotInRcdSetTuple    == <<"a", "a">> \notin [n1 : {"a"}]
NotInTupleSetRcd    == [n1 |-> "a"] \notin ({"a"} \X {"a"})

NotInTuplesRcd == [a |-> 1] \notin {<<1, 2>>, <<3, 4>>}
NotInRcdsTuple == <<1, 2>> \notin {[a |-> 1], [a |-> 2]}

\* An infinite field, component, or co-domain.
InRcdSetNat      == [n1 |-> 0] \in [n1 : Nat]
InTupleSetNat    == <<0, "d1">> \in (Nat \X {"d1"})
InFcnSetNatRange == [d \in {"d1"} |-> 0] \in [{"d1"} -> Nat]

-----------------------------------------------------------------------------
\* The same sets read through \subseteq, which has to agree as well.

SubsetUnitRanges     == [{} -> {"d1"}] \subseteq [{} -> Nat]
SubsetUnitNatRange   == [{} -> Nat]    \subseteq [{} -> {"d1"}]
SubsetEmptyDomain    == [{"r1"} -> {}] \subseteq [Nat -> {}]
SubsetEmptyNatDomain == [Nat -> {}]    \subseteq [{"r1"} -> {}]
=============================================================================
