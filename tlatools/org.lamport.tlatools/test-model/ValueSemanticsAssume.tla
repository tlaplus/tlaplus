------------------------ MODULE ValueSemanticsAssume ------------------------
\* TLC checks each shared proposition as a startup assumption. A false result
\* is a semantic disagreement with ValueSemanticsTheorems.tla.
EXTENDS FiniteSets, Integers, Sequences, TLC, TLCExt

CONSTANT Model

INSTANCE ValueSemanticsCases WITH Fingerprint <- TLCFP,
                                  Combine <- LAMBDA f, g : f @@ g

ASSUME IntReflexive
ASSUME IntNestedDuplicate
ASSUME StringReflexive
ASSUME StringNestedDuplicate
ASSUME BoolReflexive
ASSUME BoolNestedDuplicate
ASSUME ModelReflexive
ASSUME ModelNestedDuplicate

ASSUME EnumPermutation
ASSUME EnumDuplicates
ASSUME EnumMember
ASSUME EnumNotMember
ASSUME CardEnum
ASSUME FiniteEnum
ASSUME FPEnumPermutation

ASSUME IntervalEqEnum
ASSUME EnumEqInterval
ASSUME IntervalNested
ASSUME IntervalDuplicate
ASSUME IntervalMember
ASSUME IntervalNotMember
ASSUME CardInterval
ASSUME FiniteInterval
ASSUME FPIntervalEnum

ASSUME SubsetEqEnum
ASSUME EnumEqSubset
ASSUME SubsetNested
ASSUME SubsetBaseDuplicate
ASSUME SubsetBaseDuplicateNested
ASSUME SubsetMember
ASSUME SubsetNotMember
ASSUME CardSubset
ASSUME FiniteSubset
ASSUME FPSubsetEnum

ASSUME CapEqEnum
ASSUME EnumEqCap
ASSUME CapNested
ASSUME CapSym
ASSUME CapSymNested
ASSUME CapMember
ASSUME CapNotMember
ASSUME CardCap
ASSUME FiniteCap
ASSUME FPCapEnum

ASSUME DiffEqEnum
ASSUME EnumEqDiff
ASSUME DiffNested
ASSUME DiffSameEmpty
ASSUME DiffSameNested
ASSUME LazyDiffEqEnum
ASSUME LazyDiffMember
ASSUME LazyDiffNotMember
ASSUME CardLazyDiff
ASSUME FiniteLazyDiff
ASSUME FPLazyDiffEnum

ASSUME CupEqEnum
ASSUME EnumEqCup
ASSUME CupNested
ASSUME CupSym
ASSUME CupSymNested
ASSUME LazyCupEqEnum
ASSUME LazyCupMember
ASSUME LazyCupNotMember
ASSUME CardLazyCup
ASSUME FiniteLazyCup
ASSUME FPLazyCupEnum

ASSUME UnionPower
ASSUME UnionPowerRev
ASSUME UnionPowerNested
ASSUME UnionDuplicate
ASSUME UnionMember
ASSUME UnionNotMember
ASSUME CardUnion
ASSUME FiniteUnion
ASSUME FPUnionEnum

ASSUME PredEqEnum
ASSUME EnumEqPred
ASSUME PredNested
ASSUME PredAll
ASSUME PredAllNested
ASSUME PredMember
ASSUME PredNotMember
ASSUME CardPred
ASSUME FinitePred
ASSUME FPPredEnum

ASSUME PredTupleArity
ASSUME EnumEqPredTupleArity
ASSUME PredTupleArityNested
ASSUME PredTupleArityNotMember
ASSUME CardPredTupleArity
ASSUME FPPredTupleArity
ASSUME PredTupleArityPrefixFalse
ASSUME PredTupleArityMixedOk
ASSUME PredTupleArityUnary
ASSUME PredTupleArityMixed
ASSUME PredTupleArityTwoLong
ASSUME PredTupleArityShort
ASSUME ChooseTuplePair
ASSUME ChooseTupleLater
ASSUME ChooseTupleLong
ASSUME ChooseTupleUnary
ASSUME ChooseTupleUnaryLong
ASSUME PredTupleArityEmptyTuple
ASSUME PredTupleArityEmptySet
ASSUME PredTupleArityMixedShort
ASSUME PredTupleArityMixedAll
ASSUME PredTupleArityAllWrong
ASSUME PredTupleArityMixedFalse
ASSUME PredTupleArityPositiveMember
ASSUME PredTupleArityShortNotMember
ASSUME PredTupleArityUnaryEmpty
ASSUME PredTupleArityTernary
ASSUME PredTupleArityFinite
ASSUME CardPredTupleArityMixed
ASSUME FPPredTupleArityMixed
ASSUME PredTupleFcnInterval
ASSUME PredTupleFcnEnum
ASSUME PredTupleFcnLong
ASSUME PredTupleFcnShort
ASSUME PredTupleFcnEmpty
ASSUME PredTupleFcnMixed
ASSUME PredTupleFcnDuplicate
ASSUME FPPredTupleFcn
ASSUME PredTupleAritySkipDivZero
ASSUME PredTupleAritySkipShortDivZero
ASSUME PredTupleAritySkipMixedDivZero
ASSUME LazyPredTupleMember
ASSUME LazyPredTupleNotMember
ASSUME LazyPredTupleSeqMember
ASSUME LazyPredTupleFcnPair
ASSUME ChooseTupleFcnInterval
ASSUME ChooseTupleFcnEnum
ASSUME MapTuplePair
ASSUME MapTupleConstantEmptySet
ASSUME ExistsMultiTupleEmptySecond
ASSUME FcnTuplePair
ASSUME FcnTupleFcnDomainElement

ASSUME FcnEqRecord
ASSUME RecordEqFcn
ASSUME FcnRecordNested
ASSUME FcnEqTuple
ASSUME TupleEqFcn
ASSUME FcnTupleNested
ASSUME RecordEqTupleFunction
ASSUME FcnDomain
ASSUME FcnApply
ASSUME RecordDomain
ASSUME RecordApply
ASSUME TupleDomain
ASSUME TupleApply
ASSUME FPFcnRecord
ASSUME FPFcnTuple
ASSUME LazySetEquality
ASSUME LazySetNested
ASSUME LazyFcnApplication

ASSUME FcnExceptSame
ASSUME FcnExceptUpdate
ASSUME TupleExceptSame
ASSUME TupleExceptUpdate
ASSUME RecordExceptSame
ASSUME RecordExceptUpdate
ASSUME FPFcnExceptSame
ASSUME FPTupleExceptSame
ASSUME FPRecordExceptSame
ASSUME FcnExceptMissing
ASSUME TupleExceptMissing
ASSUME RecordExceptMissing
ASSUME NestedFcnExcept
ASSUME NestedTupleExcept
ASSUME NestedRecordExcept
ASSUME FcnExceptAt
ASSUME TupleExceptAt
ASSUME RecordExceptAt
ASSUME NestedExceptMissing
ASSUME FcnExceptLastWins
ASSUME FcnExceptAtNested
ASSUME TupleExceptLastWins
ASSUME FcnCombineDisjoint
ASSUME FcnCombineLeftWins
ASSUME IntervalFcnCombine
ASSUME IntervalEmptySubsetEmpty
ASSUME IntervalEmptySubsetEnum
ASSUME IntervalEmptySubsetNat
ASSUME IntervalNotSubsetEmpty
ASSUME EmptyIntervalsNested
ASSUME FPEmptyIntervals
ASSUME EmptyIntervalFcnEqTuple
ASSUME EmptyEnumFcnEqTuple
ASSUME EmptyTupleEqIntervalFcn
ASSUME EmptyIntervalFcnsEq
ASSUME EmptyIntervalFcnsNested
ASSUME EmptyIntervalFcnsSetEq
ASSUME NegativeEmptyIntervalFcnEqTuple
ASSUME EmptyTupleEqNegativeIntervalFcn(0)
ASSUME EmptyIntervalFcnNested
ASSUME EmptyEnumFcnNested
ASSUME EmptyFcnDomainsNested
ASSUME EmptyFcnNested
ASSUME EmptyFcnSetEqSingleton
ASSUME EmptyFcnSetPermutation
ASSUME ChooseEmptyFcnSet
ASSUME FPEmptyFcnTuple
ASSUME FPMixedEmptyFcnSet
ASSUME CardSubsetMixedEmptyFcn
ASSUME SubsetMixedEmptyFcnEq
ASSUME CardCupMixedEmptyFcn
ASSUME CardUnionMixedEmptyFcn
ASSUME CardFcnSetMixedEmptyFcn
ASSUME CardRcdSetMixedEmptyFcn
ASSUME CardTupleSetMixedEmptyFcn
ASSUME EmptyIntervalBodiesEq
ASSUME EmptyZeroIntervalFcnEqTuple
ASSUME EmptyCanonicalVsOtherInterval
ASSUME EmptyIntervalBodiesNested
ASSUME EmptyCanonicalVsOtherNested
ASSUME EmptyFcnSingletonEq
ASSUME EmptyFcnDomainEq
ASSUME EmptyFcnExceptNoop
ASSUME NestedEmptyFcnEq
ASSUME NestedEmptyFcnNested
ASSUME NestedEmptyRecordEq
ASSUME NestedEmptyRecordNested
ASSUME NestedEmptyTupleEq
ASSUME NestedEmptyTupleNested
ASSUME FPEmptyIntervalFcns
ASSUME LenEmptyEnumFcn
ASSUME LenCanonicalEmptyFcn
ASSUME AppendCanonicalEmptyFcn
ASSUME EmptyEnumFcnInSeqEmpty
ASSUME LenEmptyIntervalFcn(0)
ASSUME AppendEmptyIntervalFcn(0)
ASSUME ConcatEmptyIntervalFcn(0)
ASSUME EmptyIntervalFcnInSeqEmpty(0)

ASSUME FcnSetEqEnum
ASSUME FcnSetEqEnumRev
ASSUME FcnSetNested
ASSUME FcnSetMember
ASSUME FcnSetNotMember
ASSUME CardFcnSet
ASSUME FiniteFcnSet
ASSUME FPFcnSetEnum
ASSUME EmptyDomainFcnSetEq
ASSUME EmptyDomainFcnSetSingleton
ASSUME EmptyIntervalDomainFcnSetEq
ASSUME CardSingletonRangeNat
ASSUME FiniteSingletonRangeNat
ASSUME EmptyFcnInEmptyDomainSet
ASSUME EmptyRangeNatEqEmpty
ASSUME CardEmptyRangeNat
ASSUME FiniteEmptyRangeNat
ASSUME EmptyRangeFcnSetSingleton
ASSUME EmptyFcnInEmptyRangeSet
ASSUME NatZeroFcnApply
ASSUME NatZeroFcnDomain
ASSUME NatExceptApply
ASSUME NatExceptOrig
ASSUME NatExceptAt
ASSUME NatExceptDomain
ASSUME BoolZeroFcnMember
ASSUME BoolZeroFcnForall
ASSUME FcnSetBoolSingleton
ASSUME ChooseBoolFcn
ASSUME CardBoolFcnSet
ASSUME StringZeroApply
ASSUME FcnSetNatCupEmpty
ASSUME FcnSetRangeCupEmpty
ASSUME EmptyRangeSTRING
ASSUME CardEmptyRangeSTRING
ASSUME FiniteEmptyRangeSTRING
ASSUME CardSingletonRangeSeqEmpty
ASSUME FiniteSeqEmptyFcnSet

ASSUME RcdSetEqEnum
ASSUME RcdSetEqEnumRev
ASSUME RcdSetNested
ASSUME RcdSetMember
ASSUME RcdSetNotMember
ASSUME CardRcdSet
ASSUME FiniteRcdSet
ASSUME FPRcdSetEnum
ASSUME EmptyRcdFieldEqEmpty
ASSUME EmptyRcdFieldNatEqEmpty
ASSUME FiniteEmptyRcdFieldNat
ASSUME RcdSetNatCupEmpty
ASSUME FiniteSeqEmptyRcdSet
ASSUME RcdNatMember
ASSUME RcdSetBoolEq
ASSUME RcdSetBoolMember
ASSUME CardRcdSetBool
ASSUME FiniteRcdSetBool
ASSUME RcdSetBoolFieldEq

ASSUME TupleSetEqEnum
ASSUME TupleSetEqEnumRev
ASSUME TupleSetNested
ASSUME TupleSetMember
ASSUME TupleSetNotMember
ASSUME CardTupleSet
ASSUME FiniteTupleSet
ASSUME FPTupleSetEnum
ASSUME TupleSetEqFcnSet
ASSUME EmptyProductEq
ASSUME EmptyProductEmpty
ASSUME FiniteEmptyProduct
ASSUME CardEmptyProduct
ASSUME EmptyProductIn
ASSUME NestedProductNeqNary
ASSUME NaryProductMember
ASSUME NestedProductNotInNary
ASSUME NaryProductEqEnum
ASSUME FiniteSeqEmptyProduct
ASSUME TupleInSeq
ASSUME FcnInSeq

ASSUME IntCapEnum
ASSUME StringCapEnum
ASSUME SeqCapEnum
ASSUME FPIntCapEnum
ASSUME FPStringCapEnum
ASSUME FPSeqCapEnum
ASSUME EmptySeqInSeqEmpty
ASSUME FiniteSeqEmpty
ASSUME EnumSubsetSeqEmpty
ASSUME SeqCapEmptyEnum
ASSUME SeqCupEmpty
ASSUME EmptyInUnionSeq
ASSUME EmptyInSubsetSeq
ASSUME SingletonInSubsetSeq
ASSUME FiniteSubsetSeqEmpty
ASSUME EmptyStringInSTRING
ASSUME EnumSubsetNat
ASSUME EnumSubsetInt
ASSUME NatCupEmptyEqNat
ASSUME NatPairCupEmpty
ASSUME ZeroInNatCupZero
ASSUME EnumSubsetNatCupZero
ASSUME OneInNatDiffZero
ASSUME ZeroNotInNatDiffZero
ASSUME EnumSubsetNatDiff
ASSUME ZeroInPredNat
ASSUME BoolMember
ASSUME BoolEqEnum
ASSUME CardBool
ASSUME FiniteBool
ASSUME ChooseBool
ASSUME BoolSubsetEnum
ASSUME EnumSubsetBool
ASSUME BoolPredTrue
ASSUME CardBoolPredTrue
ASSUME SubsetBoolEq
ASSUME CardSubsetBool
ASSUME FPBoolEnum
ASSUME EmptyInSeqOne
ASSUME EnumSubsetSeqOne
ASSUME EmptyInSeqCap
ASSUME FiniteSeqCapEmptyOne
ASSUME ZeroInNatCapNat
ASSUME EmptyInStringCap
ASSUME PairInNatProduct
ASSUME EnumSubsetNatProduct
ASSUME CaseTrue
ASSUME CaseOther
ASSUME BoolPredFalse
ASSUME BoolIdApply
ASSUME RcdDomain
ASSUME RcdExcept
ASSUME TupleInSeqNat
ASSUME OneInIntCapNat
ASSUME EnumInSubsetNat
ASSUME LenTuple
ASSUME SubsetSingleton
ASSUME EmptyNeqString
ASSUME ChooseSingleton
ASSUME EmptyInSeqCapDisjoint
ASSUME BoolCupTrue
ASSUME TrueCupBool
ASSUME UnionBool
ASSUME BoolSubsetSelf
ASSUME FourInBoundedPred
ASSUME FiveNotInBoundedPred
ASSUME EnumSubsetBoundedPred
ASSUME ZeroNotInNatDiffNat
ASSUME FiniteEnumDiffNat
ASSUME EnumDiffNatEmpty
ASSUME ThreeInIntervalCapNat
ASSUME FiniteIntervalCapNat
ASSUME IntervalCapNatEq
ASSUME FinitePredOverEnum
ASSUME PredOverEnumEq
ASSUME CardStringSingletonRange
ASSUME FiniteStringSingletonRange
ASSUME FcnDomainOrder
ASSUME NestedRcdExcept
ASSUME ConcatEmptyRight
ASSUME DivPos
ASSUME DivZeroDividend
ASSUME DivExact
ASSUME DivSmallDividend
ASSUME AssertError("The second argument of \\div should be a positive number, but instead it is:\n-2",
                   DivNegDivisor)
ASSUME AssertError("The second argument of \\div should be a positive number, but instead it is:\n-2",
                   DivZeroDividendNegDivisor)
ASSUME AssertError("The second argument of \\div should be a positive number, but instead it is:\n-2",
                   DivNegDividendNegDivisor)
ASSUME AssertError("The second argument of \\div should be a positive number, but instead it is:\n-1",
                   DivMinIntNegDivisor)
ASSUME AssertError("The second argument of \\div is 0.", DivZeroDivisor)
ASSUME AssertError("The second argument of \\div is 0.", DivZeroOverZero)
ASSUME ModPos
ASSUME UnionIntervals
ASSUME CardNatIntPair
ASSUME NatIntSetPerm
ASSUME HeadTuple
ASSUME TailSingleton
ASSUME AppendEmpty
ASSUME ConcatTuples
ASSUME SubSeqEmpty
ASSUME LenEmptyTuple
ASSUME NegEmptyInterval
ASSUME CardNegEmptyInterval
ASSUME LambdaExcept
ASSUME DivNegDividend
ASSUME DivNegExact
ASSUME DivSmallNegDividend
ASSUME DivNegOneByTwo
ASSUME DivNegTwoByThree
ASSUME DivNegThreeByThree
ASSUME DivNegFourByThree
ASSUME DivNegOneByMaxInt
ASSUME ModNegDividend
ASSUME FiniteNatCapEmpty
ASSUME FiniteEmptyDiffNat
ASSUME OneInUnionNat
ASSUME VacuousForall
ASSUME EmptyExists

ASSUME RecordPermutation
ASSUME TupleReflexive
ASSUME TupleDomainDiffer
ASSUME IntervalReflexive
ASSUME IntervalDiffer
ASSUME SubsetIntervalEq
ASSUME SubsetIntervalEqRev
ASSUME CapLazyEqEnum
ASSUME CupLazyEqEnum
ASSUME DiffLazyEqEnum
ASSUME UnionLazyEqEnum
ASSUME PredEquivalent
ASSUME FcnSetStructuralEq
ASSUME FcnSetStructuralDiff
ASSUME RcdSetPermutation
ASSUME TupleSetStructuralEq
ASSUME NatDiffInt
ASSUME IntDiffNat
ASSUME StringInStringSet

ASSUME EnumQuantifiers
ASSUME IntervalQuantifiers
ASSUME SubsetQuantifiers
ASSUME CapQuantifiers
ASSUME DiffQuantifiers
ASSUME CupQuantifiers
ASSUME UnionQuantifiers
ASSUME PredQuantifiers
ASSUME FcnSetQuantifiers
ASSUME RcdSetQuantifiers
ASSUME TupleSetQuantifiers
ASSUME ChooseIntervalEnum
ASSUME ChooseSubsetEnum
ASSUME ChooseCapEnum
ASSUME ChooseDiffEnum
ASSUME ChooseCupEnum
ASSUME ChooseUnionEnum
ASSUME ChoosePredEnum
ASSUME ChooseFcnSetEnum
ASSUME ChooseRcdSetEnum
ASSUME ChooseTupleSetEnum
ASSUME MaxIntervalExists
ASSUME MaxIntervalForall
ASSUME MaxIntervalChoose
ASSUME MaxIntervalEqEnum
ASSUME MaxEnumSubsetInterval
ASSUME MaxIntervalReflexiveSubset
ASSUME CardMaxIntervalPair
ASSUME CardSubsetMaxInterval
ASSUME MaxIntervalFcnApply
ASSUME CardMaxInterval
ASSUME MaxIntInMaxInterval
ASSUME MinIntNotInMaxInterval
ASSUME EmptyInSubsetMax
ASSUME MaxSingletonInSubsetMax
ASSUME MinSingletonNotInSubsetMax
ASSUME MinIntInSingleton
ASSUME CardMinInterval
ASSUME MinIntervalEq
ASSUME MixedEmptyFcnApplyTuple
ASSUME MixedEmptyFcnApplyInterval

ASSUME BoundaryIntervalFcnSetPermutation
ASSUME BoundaryMixedFcnSetPermutation
ASSUME BoundaryFcnDomainNormalize
ASSUME BoundaryFcnSelect
ASSUME BoundaryFcnExcept
ASSUME BoundaryFcnBinarySelect
ASSUME FPBoundaryFcns

ASSUME IssueIntSetPermutation
ASSUME IssueIntSetNested
ASSUME BoundaryIntSetPermutation
ASSUME BoundaryIntSetNested
ASSUME CardBoundaryIntSet
ASSUME EmptyIntervalsEq
ASSUME EmptyIntervalsPair
ASSUME BoundaryEmptyIntervalsEq
ASSUME BoundaryEmptyIntervals
ASSUME FullIntervalMinMember
ASSUME FullIntervalMaxMember
ASSUME FullIntervalZeroMember
ASSUME CardLargestInterval
ASSUME TupleParamFcnApply
ASSUME TupleParamFcnDomain
ASSUME TupleParamFcnEq
ASSUME TupleParamFcnOneForall
ASSUME TupleParamFcnOneRange

-----------------------------------------------------------------------------
\* TLAPS proves every proposition below in ValueSemanticsTheorems.  Runaway
\* evaluations stay commented so one case does not hide the others.  The
\* refusals that follow are AssertError assumptions: giving up is acceptable,
\* whereas a wrong answer is not.

ASSUME MaxIntervalSubset(0)
ASSUME MaxIntervalDiff(0)
ASSUME MaxIntervalCap(0)
ASSUME MaxIntervalCup(0)
ASSUME MaxIntervalPred(0)
ASSUME FPMaxInterval(0)

\* Infinite empty results that TLC attempts to enumerate indefinitely.
\* ASSUME InfiniteCapEmpty(0)
\* ASSUME InfiniteDiffEmpty(0)
\* ASSUME InfinitePredEmpty(0)

ASSUME MaxIntervalFcnEq(0)
ASSUME MaxIntervalFcnMember(0)
ASSUME MaxIntervalFcnCombine(0)
ASSUME MaxIntervalFcnCombineRev(0)
ASSUME MaxPredExists(0)
ASSUME MaxPredForall(0)
ASSUME MaxCapExists(0)
ASSUME MaxCupExists(0)
ASSUME MaxDiffExists(0)
ASSUME MaxUnionExists(0)
ASSUME MaxTupleSetExists(0)
ASSUME MaxRcdSetExists(0)
ASSUME MaxFcnSetExists(0)
ASSUME MixedEmptyFcnEq(0)
ASSUME MixedEmptyFcnDomainEq(0)
ASSUME MixedEmptyFcnDomainCard(0)

-----------------------------------------------------------------------------
\* Mathematically finite empty results that TLC refuses to classify as finite.
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.IBoolValue tlc2.module.FiniteSets.IsFiniteSet(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to check if expression of form {x \\in S : p(x)} is a finite set, but cannot check if S:\nNat\nis finite.",
                   FiniteInfinitePredEmpty(0))
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.IBoolValue tlc2.module.FiniteSets.IsFiniteSet(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to check if expression of form {x \\in S : p(x)} is a finite set, but cannot check if S:\nNat\nis finite.",
                   FiniteCupInfinitePredEmpty(0))
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.IBoolValue tlc2.module.FiniteSets.IsFiniteSet(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to check if expression of form {x \\in S : p(x)} is a finite set, but cannot check if S:\nNat\nis finite.",
                   FiniteUnionInfinitePredEmpty(0))

\* Seq({}) is finite and equal to {<<>>}, but UserValue comparison and size
\* refuse the explicit singleton.
ASSUME AssertError("Attempted to compare overridden value Seq({}) with non-overridden value:\n{<<>>}",
                   SeqEmptyEq(0))
ASSUME AssertError("Attempted to compute cardinality of the value\nSeq({})",
                   CardSeqEmpty(0))
\* The same UserValue is not Enumerable and has no size(), so subset,
\* quantification, UNION, and derived cardinalities fail.
ASSUME AssertError("Attempted to evaluate an expression of form S \\subseteq T, but S was not enumerable.\nline 793, col 33 to line 793, col 57 of module ValueSemanticsCases",
                   SeqEmptySubsetSelf(0))
ASSUME AssertError("Attempted to evaluate an expression of form S \\subseteq T, but S was not enumerable.\nline 794, col 33 to line 794, col 56 of module ValueSemanticsCases",
                   SeqEmptySubsetEnum(0))
ASSUME AssertError("TLC encountered the non-enumerable quantifier bound\nSeq({})\nline 795, col 42 to line 795, col 48 of module ValueSemanticsCases\nIn TLA+, Seq(S) represents the set of all finite sequences whose elements come from the set S. Even when S\nis a finite set, the number of possible sequences in Seq(S) is unbounded because sequences can have any\nfinite length (e.g., length 0, 1, 2, and so on). As a result, TLC cannot evaluate expressions that\nuniversally (\\A) or existentially (\\E) quantify over Seq({}), because this would require checking an\ninfinite number of cases. Note that for a finite set of sequences s, TLC handles s \\subseteq Seq(S).\nSee https://explain.tlapl.us/seq-unenumerable for additional details.",
                   SeqEmptyExists(0))
ASSUME AssertError("Attempted to enumerate UNION(s), but some element of s is nonenumerable.",
                   UnionSeqEmpty(0))
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.IntValue tlc2.module.FiniteSets.Cardinality(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to compute the number of elements in the overridden value Seq({}).",
                   CardSeqEmptyProduct(0))
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.IntValue tlc2.module.FiniteSets.Cardinality(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to compute the number of elements in the overridden value Seq({}).",
                   CardSeqEmptyFcnSet(0))
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.IntValue tlc2.module.FiniteSets.Cardinality(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to compute the number of elements in the overridden value Seq({}).",
                   CardSeqEmptyRcdSet(0))
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.IntValue tlc2.module.FiniteSets.Cardinality(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to compute the number of elements in the overridden value Seq({}).",
                   CardSubsetSeqEmpty(0))
\* SetCupValue / SetPredValue equality enumerates, and UserValue is not
\* Enumerable, so extensional identities over Nat are refused.
ASSUME AssertError("Attempted to enumerate S \\cup T when S:\n{0}\nand T:\nNat\nare not both enumerable",
                   NatCupZeroEqNat(0))
\* Reflexive equality of a lazy infinite union, difference, or UNION
\* also enumerates instead of succeeding.
ASSUME AssertError("Attempted to enumerate S \\cup T when S:\n{0}\nand T:\nNat\nare not both enumerable",
                   NatCupZeroRefl(0))
ASSUME AssertError("Attempted to enumerate { x \\in S : p(x) } when S:\nNat\nis not enumerable",
                   PredNatEqNat(0))
ASSUME AssertError("Attempted to evaluate an expression of form S \\subseteq T, but S was not enumerable.\nline 805, col 29 to line 805, col 45 of module ValueSemanticsCases",
                   NatSubsetNat(0))
ASSUME AssertError("Attempted to enumerate S \\ T when S:\nNat\nis not enumerable.",
                   NatDiffZeroRefl(0))
ASSUME AssertError("Attempted to enumerate UNION(s), but some element of s is nonenumerable.",
                   UnionNatEqNat(0))
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.IntValue tlc2.module.FiniteSets.Cardinality(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to enumerate S \\cup T when S:\n{0}\nand T:\nNat\nare not both enumerable",
                   NatPairCupZero(0))
\* [Nat -> {0}] is a singleton, but membership and quantification convert
\* or enumerate the infinite domain.
ASSUME AssertError("Attempted to compute the number of elements in the overridden value Nat.",
                   NatZeroFcnMember(0))
ASSUME AssertError("Attempted to enumerate a set of the form [D -> R],but the domain D:\nNat\ncannot be enumerated.",
                   NatZeroFcnForall(0))
ASSUME AssertError("Attempted to enumerate S \\cup T when S:\n{0}\nand T:\nNat\nare not both enumerable",
                   FcnSetNatCupZero(0))
\* Application and DOMAIN of EXCEPT on Nat succeed; extensional equality
\* converts the function and enumerates the infinite domain.
ASSUME AssertError("Attempted to compute the number of elements in the overridden value Nat.",
                   NatExceptExt(0))
\* UserValue.compareTo refuses a finite set, so inequality with {1} or
\* {} errors even though a membership witness is immediate.
ASSUME AssertError("Attempted to compare overridden value Nat with non-overridden value:\n{1}",
                   NatNeqSingleton(0))
ASSUME AssertError("Attempted to check equality of the set {} with the value:\nNat",
                   EmptyNeqNat(0))
\* Intersection of two UserValues is refused even when the result is
\* {<<>>} or Nat.
ASSUME AssertError("Attempted to enumerate S \\cap T when neither S:\nSeq({})\nnor T:\nSeq({1})\nis enumerable",
                   SeqCapEmptyOneEq(0))
ASSUME AssertError("Attempted to enumerate S \\cap T when neither S:\nNat\nnor T:\nNat\nis enumerable",
                   NatCapNatEq(0))
\* Seq({1}) is a subset of Seq({1,2}), but UserValue is not Enumerable.
ASSUME AssertError("Attempted to evaluate an expression of form S \\subseteq T, but S was not enumerable.\nline 821, col 32 to line 821, col 61 of module ValueSemanticsCases",
                   SeqOneSubsetSeqTwo(0))
\* Seq({1}) \cap Seq({2}) is {<<>>}; membership succeeds, but IsFiniteSet
\* and equality refuse a cap of two non-enumerable sequence sets.
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.IBoolValue tlc2.module.FiniteSets.IsFiniteSet(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to check if the set Seq({1}) \\cap Seq({2})is finite.",
                   FiniteSeqCapDisjoint(0))
ASSUME AssertError("Attempted to enumerate S \\cap T when neither S:\nSeq({1})\nnor T:\nSeq({2})\nis enumerable",
                   SeqCapDisjointEq(0))
\* Nat \subseteq Int and Int \cap Nat = Nat are true, but UserValue is
\* not Enumerable and SetCapValue will not intersect two infinite sets.
ASSUME AssertError("Attempted to evaluate an expression of form S \\subseteq T, but S was not enumerable.\nline 826, col 26 to line 826, col 42 of module ValueSemanticsCases",
                   NatSubsetInt(0))
ASSUME AssertError("Attempted to enumerate S \\cap T when neither S:\nInt\nnor T:\nNat\nis enumerable",
                   IntCapNatEq(0))
\* UserValue.compareTo refuses a finite set, so STRING # {""} errors.
ASSUME AssertError("Attempted to compare overridden value STRING with non-overridden value:\n{\"\"}",
                   StringNeqEmpty(0))
\* {x \in Nat : x < 5} is 0..4.  Membership and a finite left-hand subset
\* succeed; IsFiniteSet, Cardinality, quantification, and equality refuse
\* the non-enumerable carrier.
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.IBoolValue tlc2.module.FiniteSets.IsFiniteSet(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to check if expression of form {x \\in S : p(x)} is a finite set, but cannot check if S:\nNat\nis finite.",
                   FiniteBoundedPred(0))
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.IntValue tlc2.module.FiniteSets.Cardinality(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to enumerate { x \\in S : p(x) } when S:\nNat\nis not enumerable",
                   CardBoundedPred(0))
ASSUME AssertError("Attempted to enumerate { x \\in S : p(x) } when S:\nNat\nis not enumerable",
                   ExistsBoundedPred(0))
ASSUME AssertError("Attempted to enumerate { x \\in S : p(x) } when S:\nNat\nis not enumerable",
                   BoundedPredEq(0))
\* Nat \ Nat is empty, but both-infinite SetDiffValue.isFinite errors.
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.IBoolValue tlc2.module.FiniteSets.IsFiniteSet(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to check if the set Nat \\ Natis finite.",
                   FiniteNatDiffNat(0))
\* [STRING -> {0}] is a singleton, but membership converts the function.
ASSUME AssertError("Attempted to compute the number of elements in the overridden value STRING.",
                   StringZeroFcnMember(0))
\* Intervals with more than 2^31 - 1 elements have no 32-bit size, so
\* cardinality and enumeration refuse them rather than wrap around.
ASSUME AssertError("Size of interval value exceeds the maximum representable size (32bits): -2147483648..2147483647.",
                   FullIntervalExists)
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.IntValue tlc2.module.FiniteSets.Cardinality(tlc2.value.impl.Value),\nbut it produced the following error:\nSize of interval value exceeds the maximum representable size (32bits): -2147483648..2147483647.",
                   CardFullInterval)
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.IntValue tlc2.module.FiniteSets.Cardinality(tlc2.value.impl.Value),\nbut it produced the following error:\nSize of interval value exceeds the maximum representable size (32bits): 0..2147483647.",
                   CardNatInterval)
\* 1 is not required to be distinct from a pair, so TLC refuses the filter
\* instead of claiming that it is empty.
ASSUME AssertError("Attempted to check if the value:\n1\nis an element of a set of 2-tuples.\nline 138, col 30 to line 138, col 54 of module ValueSemanticsCases",
                   PredTupleArityNonTuple)
\* <<1>> is enumerated before <<1, 2>>, so TLC rejects the set instead
\* of choosing the pair.
ASSUME AssertError("Attempted to compute the value of an expression of form\nCHOOSE <<x1, ... , xN>> \\in S: P, but S was not a set\nof N-tuples.\nline 144, col 26 to line 144, col 74 of module ValueSemanticsCases",
                   ChooseTupleShort)
\* SetPredValue refuses a tuple of the wrong length instead of skipping it
\* when S is not enumerable or not reduced to a SetEnumValue.
ASSUME AssertError("Attempted to check if the value:\n<<1, 2, 3>>\nis an element of a set of 2-tuples.",
                   LazyPredTupleLong)
ASSUME AssertError("Attempted to check if the value:\n<<1, 2, 3>>\nis an element of a set of 2-tuples.",
                   EnumEqLazyPredTupleLong)
ASSUME AssertError("Attempted to check if the value:\n<<1, 2>>\nis an element of a set of 3-tuples.",
                   LazyPredTupleShort)
ASSUME AssertError("Attempted to check if the value:\n<<1, 2, 3>>\nis an element of a set of 2-tuples.",
                   LazyPredTupleLongNotMember)
ASSUME AssertError("Attempted to check if the value:\n<<1, 2>>\nis an element of a set of 3-tuples.",
                   LazyPredTupleShortNotMember)
ASSUME AssertError("Attempted to check if the value:\n<<1, 2, 3>>\nis an element of a set of 2-tuples.",
                   LazyPredTupleSeqLong)
ASSUME AssertError("Attempted to check if the value:\n<<1>>\nis an element of a set of 2-tuples.",
                   LazyPredTupleSeqShort)
ASSUME AssertError("Attempted to check if the value:\n<<>>\nis an element of a set of 2-tuples.",
                   LazyPredTupleSeqEmpty)
ASSUME AssertError("Attempted to check if the value:\n<<1, 1, 3>>\nis an element of a set of 2-tuples.",
                   LazyPredTupleSeqSkipPredicate)
ASSUME AssertError("Attempted to check if the value:\n<<1, 1, 1>>\nis an element of a set of 2-tuples.",
                   LazyPredTupleFcnLong)
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.IntValue tlc2.module.FiniteSets.Cardinality(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to check if the value:\n<<1, 2, 3>>\nis an element of a set of 2-tuples.",
                   CardLazyPredTupleArity)
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static synchronized tlc2.value.impl.IntValue tlc2.module.TLCExt.tlcFingerprint(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to check if the value:\n<<1, 2, 3>>\nis an element of a set of 2-tuples.",
                   FPLazyPredTupleArity)
ASSUME AssertError("Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.IntValue tlc2.module.FiniteSets.Cardinality(tlc2.value.impl.Value),\nbut it produced the following error:\nAttempted to check if the value:\n<<1, 2, 3>>\nis an element of a set of 2-tuples.",
                   LazyPredTupleNested)
\* Bounded tuple CHOOSE refuses a tuple of the wrong length instead of
\* skipping it.
ASSUME AssertError("Attempted to compute the value of an expression of form\nCHOOSE <<x1, ... , xN>> \\in S: P, but S was not a set\nof N-tuples.\nline 200, col 32 to line 200, col 74 of module ValueSemanticsCases",
                   ChooseTupleEmptyBeforePair)
ASSUME AssertError("Attempted to compute the value of an expression of form\nCHOOSE <<x1, ... , xN>> \\in S: P, but S was not a set\nof N-tuples.\nline 201, col 34 to line 201, col 86 of module ValueSemanticsCases",
                   ChooseTupleShortBeforeTriple)
ASSUME AssertError("Attempted to compute the value of an expression of form\nCHOOSE <<x1, ... , xN>> \\in S: P, but S was not a set\nof N-tuples.\nline 202, col 40 to line 202, col 88 of module ValueSemanticsCases",
                   ChooseTupleWrongArityBeforeWitness)
ASSUME AssertError("Attempted to compute the value of an expression of form\nCHOOSE <<x1, ... , xN>> \\in S: P, but S was not a set\nof N-tuples.\nline 203, col 25 to line 203, col 87 of module ValueSemanticsCases",
                   ChooseTupleMixedAll)
ASSUME AssertError("Attempted to compute the value of an expression of form\nCHOOSE <<x1, ... , xN>> \\in S: P, but S was not a set\nof N-tuples.\nline 204, col 27 to line 204, col 63 of module ValueSemanticsCases",
                   ChooseTupleUnaryEmpty)
ASSUME AssertError("Attempted to compute the value of an expression of form\nCHOOSE <<x1, ... , xN>> \\in S: P, but S was not a set\nof N-tuples.\nline 207, col 30 to line 207, col 87 of module ValueSemanticsCases",
                   ChooseTupleSkipPredicate)
ASSUME AssertError("Attempted to compute the value of an expression of form\nCHOOSE <<x1, ... , xN>> \\in S: P, but S was not a set\nof N-tuples.\nline 208, col 28 to line 208, col 84 of module ValueSemanticsCases",
                   ChooseTupleExtensional)
ASSUME AssertError("Attempted to compute the value of an expression of form\nCHOOSE <<x1, ... , xN>> \\in S: P, but S was not a set\nof N-tuples.\nline 209, col 28 to line 209, col 67 of module ValueSemanticsCases",
                   ChooseTupleNoWitnessEq)
\* ContextEnumerator refuses a tuple of the wrong length, or a tuple that is
\* not a TupleValue, for \E, \A, and {e : <<a, b>> \in S}.
ASSUME AssertError("Argument mismatch in operator application.\nline 212, col 27 to line 212, col 27 of module ValueSemanticsCases",
                   ExistsTupleLong)
ASSUME AssertError("Argument mismatch in operator application.\nline 213, col 28 to line 213, col 28 of module ValueSemanticsCases",
                   ExistsTupleShort)
ASSUME AssertError("Argument mismatch in operator application.\nline 214, col 28 to line 214, col 28 of module ValueSemanticsCases",
                   ExistsTupleEmpty)
ASSUME AssertError("Argument mismatch in operator application.\nline 215, col 26 to line 215, col 26 of module ValueSemanticsCases",
                   ExistsTupleMixed)
ASSUME AssertError("Argument mismatch in operator application.\nline 216, col 25 to line 216, col 25 of module ValueSemanticsCases",
                   ForallTupleLong)
ASSUME AssertError("Argument mismatch in operator application.\nline 217, col 26 to line 217, col 26 of module ValueSemanticsCases",
                   ForallTupleShort)
ASSUME AssertError("Argument mismatch in operator application.\nline 218, col 26 to line 218, col 26 of module ValueSemanticsCases",
                   ForallTupleMixed)
ASSUME AssertError("Argument mismatch in operator application.\nline 219, col 24 to line 219, col 24 of module ValueSemanticsCases",
                   ExistsTupleFcn)
ASSUME AssertError("Argument mismatch in operator application.\nline 220, col 24 to line 220, col 24 of module ValueSemanticsCases",
                   ForallTupleFcn)
ASSUME AssertError("Argument mismatch in operator application.\nline 221, col 36 to line 221, col 36 of module ValueSemanticsCases",
                   ExistsTupleSkipPredicate)
ASSUME AssertError("Argument mismatch in operator application.\nline 222, col 34 to line 222, col 34 of module ValueSemanticsCases",
                   ForallTupleSkipPredicate)
ASSUME AssertError("Argument mismatch in operator application.\nline 223, col 33 to line 223, col 33 of module ValueSemanticsCases",
                   ExistsTupleFilterEquiv)
ASSUME AssertError("Argument mismatch in operator application.\nline 224, col 33 to line 224, col 33 of module ValueSemanticsCases",
                   ForallTupleFilterEquiv)
ASSUME AssertError("Argument mismatch in operator application.\nline 254, col 27 to line 254, col 27 of module ValueSemanticsCases",
                   MapTupleFcn)
ASSUME AssertError("Argument mismatch in operator application.\nline 255, col 33 to line 255, col 33 of module ValueSemanticsCases",
                   MapTupleConstantLong)
ASSUME AssertError("Argument mismatch in operator application.\nline 256, col 34 to line 256, col 34 of module ValueSemanticsCases",
                   MapTupleConstantShort)
ASSUME AssertError("Argument mismatch in operator application.\nline 257, col 39 to line 257, col 39 of module ValueSemanticsCases",
                   MapTupleConstantEmptyTuple)
ASSUME AssertError("Argument mismatch in operator application.\nline 259, col 34 to line 259, col 34 of module ValueSemanticsCases",
                   MapTupleConstantMixed)
ASSUME AssertError("Argument mismatch in operator application.\nline 260, col 52 to line 260, col 52 of module ValueSemanticsCases",
                   MapTupleWrongArityEqualImage)
\* The same refusal in any bound of a multi-bound \E or \A.
ASSUME AssertError("Argument mismatch in operator application.\nline 227, col 37 to line 227, col 37 of module ValueSemanticsCases",
                   ExistsMultiTupleFirstLong)
ASSUME AssertError("Argument mismatch in operator application.\nline 228, col 38 to line 228, col 38 of module ValueSemanticsCases",
                   ExistsMultiTupleFirstShort)
ASSUME AssertError("Argument mismatch in operator application.\nline 229, col 49 to line 229, col 49 of module ValueSemanticsCases",
                   ExistsMultiTupleSecondLong)
ASSUME AssertError("Argument mismatch in operator application.\nline 230, col 50 to line 230, col 50 of module ValueSemanticsCases",
                   ExistsMultiTupleSecondShort)
ASSUME AssertError("Argument mismatch in operator application.\nline 231, col 36 to line 231, col 36 of module ValueSemanticsCases",
                   ExistsMultiTupleBothLong)
ASSUME AssertError("Argument mismatch in operator application.\nline 232, col 68 to line 232, col 68 of module ValueSemanticsCases",
                   ExistsMultiTupleSecondOfTwoLong)
ASSUME AssertError("Argument mismatch in operator application.\nline 233, col 31 to line 233, col 31 of module ValueSemanticsCases",
                   ExistsMultiTupleMixed)
ASSUME AssertError("Argument mismatch in operator application.\nline 234, col 48 to line 234, col 48 of module ValueSemanticsCases",
                   ExistsMultiTupleSecondMixed)
ASSUME AssertError("Argument mismatch in operator application.\nline 235, col 35 to line 235, col 35 of module ValueSemanticsCases",
                   ExistsMultiTupleBothMixed)
ASSUME AssertError("Argument mismatch in operator application.\nline 236, col 29 to line 236, col 29 of module ValueSemanticsCases",
                   ExistsMultiTupleFcn)
ASSUME AssertError("Argument mismatch in operator application.\nline 237, col 46 to line 237, col 46 of module ValueSemanticsCases",
                   ExistsMultiTupleSecondFcn)
ASSUME AssertError("Argument mismatch in operator application.\nline 238, col 41 to line 238, col 41 of module ValueSemanticsCases",
                   ExistsMultiTupleSkipPredicate)
ASSUME AssertError("Argument mismatch in operator application.\nline 239, col 58 to line 239, col 58 of module ValueSemanticsCases",
                   ExistsMultiTupleSecondSkipPredicate)
ASSUME AssertError("Argument mismatch in operator application.\nline 241, col 35 to line 241, col 35 of module ValueSemanticsCases",
                   ForallMultiTupleFirstLong)
ASSUME AssertError("Argument mismatch in operator application.\nline 242, col 36 to line 242, col 36 of module ValueSemanticsCases",
                   ForallMultiTupleFirstShort)
ASSUME AssertError("Argument mismatch in operator application.\nline 243, col 47 to line 243, col 47 of module ValueSemanticsCases",
                   ForallMultiTupleSecondLong)
ASSUME AssertError("Argument mismatch in operator application.\nline 244, col 34 to line 244, col 34 of module ValueSemanticsCases",
                   ForallMultiTupleBothLong)
ASSUME AssertError("Argument mismatch in operator application.\nline 245, col 31 to line 245, col 31 of module ValueSemanticsCases",
                   ForallMultiTupleMixed)
ASSUME AssertError("Argument mismatch in operator application.\nline 246, col 48 to line 246, col 48 of module ValueSemanticsCases",
                   ForallMultiTupleSecondMixed)
ASSUME AssertError("Argument mismatch in operator application.\nline 247, col 29 to line 247, col 29 of module ValueSemanticsCases",
                   ForallMultiTupleFcn)
ASSUME AssertError("Argument mismatch in operator application.\nline 248, col 39 to line 248, col 39 of module ValueSemanticsCases",
                   ForallMultiTupleSkipPredicate)
ASSUME AssertError("Argument mismatch in operator application.\nline 249, col 38 to line 249, col 38 of module ValueSemanticsCases",
                   ExistsMultiTupleNestedEquiv)
ASSUME AssertError("Argument mismatch in operator application.\nline 250, col 52 to line 250, col 52 of module ValueSemanticsCases",
                   ForallMultiTupleNestedEquiv)
\* A function whose domain is not 1..2 is not a pair, but TLC refuses it.
ASSUME AssertError("Attempted to check if the value:\n(2 :> 2 @@ 3 :> 3)\nis an element of a set of 2-tuples.\nline 296, col 28 to line 296, col 69 of module ValueSemanticsCases",
                   PredTupleNonSequenceFcn)
ASSUME AssertError("Attempted to check if the value:\n(1 :> 1 @@ 3 :> 3)\nis an element of a set of 2-tuples.\nline 297, col 34 to line 297, col 77 of module ValueSemanticsCases",
                   PredTupleNonSequenceFcnSparse)
\* Whether these values equal a pair is unspecified, so TLC refuses them.
ASSUME AssertError("Attempted to check if the value:\n[x |-> 1, y |-> 2]\nis an element of a set of 2-tuples.\nline 298, col 28 to line 298, col 69 of module ValueSemanticsCases",
                   PredTupleNonTupleRecord)
ASSUME AssertError("Attempted to check if the value:\nTRUE\nis an element of a set of 2-tuples.\nline 299, col 29 to line 299, col 56 of module ValueSemanticsCases",
                   PredTupleNonTupleBoolean)
ASSUME AssertError("Attempted to check if the value:\n\"ab\"\nis an element of a set of 2-tuples.\nline 300, col 28 to line 300, col 55 of module ValueSemanticsCases",
                   PredTupleNonTupleString)
ASSUME AssertError("Attempted to check if the value:\nModel\nis an element of a set of 2-tuples.\nline 301, col 27 to line 301, col 55 of module ValueSemanticsCases",
                   PredTupleNonTupleModel)
ASSUME AssertError("Attempted to check if the value:\n1\nis an element of a set of 2-tuples.",
                   LazyPredTupleNonTuple)
\* FcnLambdaValue refuses a tuple of the wrong length in the domain of a
\* tuple-bound function constructor.  TLA+ binds the components to
\* unspecified values that TLC cannot represent, so TLC refuses even when
\* the body ignores them or only DOMAIN is used.
ASSUME AssertError("In applying the function\n[<<a, b>> \\in {<<1>>} |-> <expression 42>],\nthe first argument is:\n<<1>>\nwhich does not match its formal parameter.\n",
                   FcnTupleShortDomain)
ASSUME AssertError("In applying the function\n[<<a, b>> \\in {<<1>>, <<1, 2>>, <<1, 2, 3>>} |-> <expression 42>],\nthe first argument is:\n<<1>>\nwhich does not match its formal parameter.\n",
                   FcnTupleMixedDomain)
ASSUME AssertError("In applying the function\n[<<a, b>> \\in {<<1>>} |-> <expression 42>],\nthe first argument is:\n<<1>>\nwhich does not match its formal parameter.\n",
                   FcnTupleConstantShort)
ASSUME AssertError("In applying the function\n[<<a, b>> \\in {<<>>} |-> <expression 42>],\nthe first argument is:\n<<>>\nwhich does not match its formal parameter.\n",
                   FcnTupleConstantEmptyTuple)
ASSUME AssertError("In applying the function\n[<<a, b>> \\in {<<1>>, <<1, 2>>, <<1, 2, 3>>} |-> <expression 42>],\nthe first argument is:\n<<1>>\nwhich does not match its formal parameter.\n",
                   FcnTupleConstantMixed)
ASSUME AssertError("In applying the function\n[<<a, b>> \\in {<<1, 2, 3>>} |-> <expression 42>],\nthe first argument is:\n<<1, 2, 3>>\nwhich does not match its formal parameter.\n",
                   FcnTupleConstantApplyLong)
ASSUME AssertError("In applying the function\n[<<a, b>> \\in {<<1>>} |-> <expression 42>],\nthe first argument is:\n<<1>>\nwhich does not match its formal parameter.\n",
                   FcnTupleConstantApplyShort)
ASSUME AssertError("In applying the function\n[<<a, b>> \\in {<<1, 2, 3>>, <<4, 5, 6>>} |-> <expression line 278, col 81 to line 278, col 81 of module ValueSemanticsCases>],\nthe first argument is:\n<<1, 2, 3>>\nwhich does not match its formal parameter.\n",
                   FcnTupleLongEqualImage)
ASSUME AssertError("In applying the function\n[<<a, b>> \\in {<<1, 2, 3>>, <<4, 5, 6>>} |-> <expression line 279, col 87 to line 279, col 87 of module ValueSemanticsCases>],\nthe first argument is:\n<<1, 2, 3>>\nwhich does not match its formal parameter.\n",
                   FcnTupleLongEqualImageSecond)
ASSUME AssertError("In applying the function\n[<<a, b>> \\in {<<1, 2, 3>>, <<4, 5, 6>>} |-> <expression line 280, col 85 to line 280, col 85 of module ValueSemanticsCases>],\nthe first argument is:\n<<1, 2, 3>>\nwhich does not match its formal parameter.\n",
                   FcnTupleLongEqualImageCard)
ASSUME AssertError("In applying the function\n[<<a, b>> \\in {<<1, 2, 3>>, <<4, 5, 6>>} |-> <expression line 281, col 93 to line 281, col 93 of module ValueSemanticsCases>],\nthe first argument is:\n<<1, 2, 3>>\nwhich does not match its formal parameter.\n",
                   FcnTupleLongMaterializedEqualImage)
ASSUME AssertError("In applying the function\n[<<a, b>> \\in {<<1, 2, 3>>, <<4, 5, 6>>} |-> <expression line 283, col 57 to line 283, col 57 of module ValueSemanticsCases>],\nthe first argument is:\n<<1, 2, 3>>\nwhich does not match its formal parameter.\n",
                   FcnTupleLongConstantImage)
ASSUME AssertError("In applying the function\n[<<a, b>> \\in {<<1, 2, 3>>} |-> <expression 42>],\nthe first argument is:\n<<1, 2, 3>>\nwhich does not match its formal parameter.\n",
                   FcnTupleLongDomain)
ASSUME AssertError("In applying the function\n[<<a, b>> \\in {<<1, 2, 3>>} |-> <expression 42>],\nthe first argument is:\n<<1, 2, 3>>\nwhich does not match its formal parameter.\n",
                   FcnTupleConstantLong)
ASSUME AssertError("In applying the function\n[<<a, b>> \\in {<<1, 2, 3>>} |-> <expression 42>],\nthe first argument is:\n<<1, 2, 3>>\nwhich does not match its formal parameter.\n",
                   FPFcnTupleConstantLong)
ASSUME AssertError("In applying the function\n[<<a, b>> \\in {<<1, 2, 3>>} |-> <expression 42>],\nthe first argument is:\n<<1, 2, 3>>\nwhich does not match its formal parameter.\n",
                   FcnTupleConstantNested)
ASSUME AssertError("In applying the function\n[<<a, b>> \\in {<<1, 2, 3>>}, c \\in {4} |-> <expression 42>],\nthe argument number 1 is:\n<<1, 2, 3>>\nwhich does not match its formal parameter.\n",
                   FcnMultiTupleLongDomain)
\* The predicate of a pair of the right length is unspecified, so TLC
\* refuses the filter.
ASSUME AssertError("The second argument of \\div is 0.",
                   PredTupleArityValidDivZero)
ASSUME AssertError("Attempted to evaluate an expression of form {x \\in S : P(x)} when P was an integer.\nline 178, col 61 to line 178, col 65 of module ValueSemanticsCases",
                   PredTupleArityValidNonBoolean)
=============================================================================
