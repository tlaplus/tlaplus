------------------------- MODULE EmptySetEqTheorems -------------------------
(***************************************************************************)
(* The TLA+ facts that TLC has to agree with when it compares two sets     *)
(* that it represents without enumerating them, a set of functions, a set  *)
(* of records, or a Cartesian product, one of which may be empty, and the  *)
(* emptiness of the other kinds of set that such a comparison rests on.    *)
(* This module only lists theorem statements for reference. The proofs can *)
(* be found in module EmptySetEqTheorems_proofs.tla.                       *)
(*                                                                         *)
(* EmptySetEqCases_proofs.tla instantiates these statements to prove the   *)
(* individual comparisons that EmptySetEqAssume.tla has TLC check.         *)
(*                                                                         *)
(* A witness w \in S stands in for S # {} wherever TLC cannot decide       *)
(* S # {} itself, as it cannot for Nat, Int, and Seq(T). The field names   *)
(* n1 and n2 are arbitrary, because the emptiness of a set of records does *)
(* not depend on them, but TLA+ requires a record set to name its fields.  *)
(*                                                                         *)
(* See https://github.com/tlaplus/tlaplus/issues/1407                      *)
(***************************************************************************)
EXTENDS FiniteSets, Integers, Sequences

(***************************************************************************)
(* When each of the four set constructors that TLC represents without      *)
(* enumerating it is empty.                                                *)
(***************************************************************************)

THEOREM ESE_FcnSetEmpty ==
  ASSUME NEW S, NEW T
  PROVE  [S -> T] = {} <=> (S # {} /\ T = {})

THEOREM ESE_RcdSetEmpty1 ==
  ASSUME NEW S
  PROVE  [n1 : S] = {} <=> S = {}

THEOREM ESE_RcdSetEmpty ==
  ASSUME NEW S, NEW T
  PROVE  [n1 : S, n2 : T] = {} <=> (S = {} \/ T = {})

THEOREM ESE_RcdSetEmpty3 ==
  ASSUME NEW S, NEW T, NEW U
  PROVE  [n1 : S, n2 : T, n3 : U] = {} <=> (S = {} \/ T = {} \/ U = {})

THEOREM ESE_TupleSetEmpty ==
  ASSUME NEW S, NEW T
  PROVE  S \X T = {} <=> (S = {} \/ T = {})

THEOREM ESE_TupleSetEmpty3 ==
  ASSUME NEW S, NEW T, NEW U
  PROVE  S \X T \X U = {} <=> (S = {} \/ T = {} \/ U = {})

THEOREM ESE_SubsetNonEmpty ==
  ASSUME NEW S
  PROVE  SUBSET S # {}

(***************************************************************************)
(* When each of the remaining kinds of set is empty. TLC decides these per *)
(* kind as well (Value#isEmpty), and the comparisons above short-circuit   *)
(* on that decision.                                                      *)
(***************************************************************************)

THEOREM ESE_IntervalEmpty ==
  ASSUME NEW a \in Int, NEW b \in Int
  PROVE  a..b = {} <=> b < a

THEOREM ESE_CapEmpty ==
  ASSUME NEW S, NEW T
  PROVE  S \cap T = {} <=> \A e \in S : e \notin T

THEOREM ESE_CupEmpty ==
  ASSUME NEW S, NEW T
  PROVE  S \cup T = {} <=> (S = {} /\ T = {})

THEOREM ESE_DiffEmpty ==
  ASSUME NEW S, NEW T
  PROVE  S \ T = {} <=> S \subseteq T

THEOREM ESE_UnionEmpty ==
  ASSUME NEW S
  PROVE  UNION S = {} <=> \A e \in S : e = {}

(***************************************************************************)
(* The two rules that decide the equality of two sets of functions as soon *)
(* as one of them is empty or denotes {<<>>}.                              *)
(***************************************************************************)

THEOREM ESE_UnitDomain ==
  ASSUME NEW S, NEW T, S = {}
  PROVE  [S -> T] = { <<>> }

THEOREM ESE_EmptyRange ==
  ASSUME NEW S, NEW T, NEW w, w \in S, T = {}
  PROVE  [S -> T] = {}

(***************************************************************************)
(* The shapes in which a domain is empty: a set of records, a Cartesian    *)
(* product, and a set of functions. A domain that is empty because of a    *)
(* nested set instantiates one of these with the emptiness of the nested   *)
(* set.                                                                    *)
(***************************************************************************)

THEOREM ESE_UnitDomainRcd1 ==
  ASSUME NEW S, NEW R, S = {}
  PROVE  [[n1 : S] -> R] = { <<>> }

THEOREM ESE_UnitDomainRcd ==
  ASSUME NEW S, NEW T, NEW R, S = {} \/ T = {}
  PROVE  [[n1 : S, n2 : T] -> R] = { <<>> }

THEOREM ESE_UnitDomainTuple ==
  ASSUME NEW S, NEW T, NEW R, S = {} \/ T = {}
  PROVE  [(S \X T) -> R] = { <<>> }

THEOREM ESE_UnitDomainFcnSet ==
  ASSUME NEW S, NEW T, NEW R, NEW w, w \in S, T = {}
  PROVE  [[S -> T] -> R] = { <<>> }

(***************************************************************************)
(* Where neither set is empty nor {<<>>}, the domains and the co-domains,  *)
(* the field sets, and the components decide the equality.                 *)
(***************************************************************************)

THEOREM ESE_DomainDecides ==
  ASSUME NEW S, NEW T, NEW R, NEW w, w \in R
  PROVE  [S -> R] = [T -> R] <=> S = T

THEOREM ESE_RangeDecides ==
  ASSUME NEW S, NEW R, NEW Q, NEW w, w \in S
  PROVE  [S -> R] = [S -> Q] <=> R = Q

THEOREM ESE_RcdFieldDecides ==
  ASSUME NEW S, NEW T, NEW R, NEW w, w \in R
  PROVE  [n1 : S, n2 : R] = [n1 : T, n2 : R] <=> S = T

THEOREM ESE_TupleComponentDecides ==
  ASSUME NEW S, NEW T, NEW R, NEW w, w \in R
  PROVE  S \X R = T \X R <=> S = T

THEOREM ESE_NatIntDiffer == Nat # Int

(***************************************************************************)
(* Congruence, which decides a comparison that none of the rules above     *)
(* reaches. Every TLA+ value is a set, but TLA+ does not say what the      *)
(* elements of a value such as 1 are, so neither 1 = {} nor 1 # {} is      *)
(* provable and no witness w \in 1 can be supplied. Each of the three      *)
(* constructors is a function of its arguments all the same, so equal      *)
(* arguments denote the same set whatever the arguments contain.           *)
(***************************************************************************)

THEOREM ESE_FcnSetCongruence ==
  ASSUME NEW S, NEW T
  PROVE  [S -> T] = [S -> T]

THEOREM ESE_RcdSetCongruence ==
  ASSUME NEW S, NEW T
  PROVE  [n1 : S, n2 : T] = [n1 : S, n2 : T]

THEOREM ESE_TupleSetCongruence ==
  ASSUME NEW S, NEW T
  PROVE  S \X T = S \X T

(***************************************************************************)
(* Where the two sets are of different constructors. A record is a         *)
(* function on a set of strings and a tuple is a function on 1..n, so a    *)
(* set of records and a Cartesian product are sets of functions as well,   *)
(* and a set of records and a product meet only where both are empty.      *)
(***************************************************************************)

THEOREM ESE_RcdSetIsFcnSet ==
  ASSUME NEW S
  PROVE  [n1 : S] = [{"n1"} -> S]

THEOREM ESE_TupleSetIsFcnSet ==
  ASSUME NEW S
  PROVE  S \X S = [1..2 -> S]

THEOREM ESE_TupleSetIsFcnSet3 ==
  ASSUME NEW S
  PROVE  S \X S \X S = [1..3 -> S]

THEOREM ESE_RcdSetDiffTupleSet ==
  ASSUME NEW S, NEW T, NEW w, w \in S
  PROVE  [n1 : S] # S \X T

(***************************************************************************)
(* The domain of a one-field record beside the domain of a pair, i.e. the  *)
(* two domains that a membership has to tell apart.                        *)
(***************************************************************************)

THEOREM ESE_TupleDomainDiffRcdDomain == 1..2 # {"n1"}

THEOREM ESE_RcdDiffTuple ==
  ASSUME NEW v, NEW x, NEW y
  PROVE  [a |-> v] # <<x, y>>

(***************************************************************************)
(* The cardinality of a set of functions that denotes {<<>>} and of an     *)
(* empty set of each of the three constructors, i.e. the equalities above  *)
(* read through Cardinality.                                               *)
(***************************************************************************)

THEOREM ESE_UnitCardinality ==
  ASSUME NEW S, NEW T, S = {}
  PROVE  Cardinality([S -> T]) = 1

THEOREM ESE_EmptyCardinality ==
  ASSUME NEW S, NEW T, NEW w, w \in S, T = {}
  PROVE  Cardinality([S -> T]) = 0

THEOREM ESE_RcdSetEmptyCardinality1 ==
  ASSUME NEW S, S = {}
  PROVE  Cardinality([n1 : S]) = 0

THEOREM ESE_RcdSetEmptyCardinality ==
  ASSUME NEW S, NEW T, S = {} \/ T = {}
  PROVE  Cardinality([n1 : S, n2 : T]) = 0

THEOREM ESE_RcdSetEmptyCardinality3 ==
  ASSUME NEW S, NEW T, NEW U, S = {} \/ T = {} \/ U = {}
  PROVE  Cardinality([n1 : S, n2 : T, n3 : U]) = 0

THEOREM ESE_TupleSetEmptyCardinality ==
  ASSUME NEW S, NEW T, S = {} \/ T = {}
  PROVE  Cardinality(S \X T) = 0

THEOREM ESE_TupleSetEmptyCardinality3 ==
  ASSUME NEW S, NEW T, NEW U, S = {} \/ T = {} \/ U = {}
  PROVE  Cardinality(S \X T \X U) = 0

(***************************************************************************)
(* The same sets read through IsFiniteSet. Each is { <<>> } or {}, so one  *)
(* empty argument decides, and ESE_EmptyRangeFinite needs no witness in S: *)
(* [S -> {}] is {} where S is non-empty and { <<>> } where it is not.      *)
(***************************************************************************)

THEOREM ESE_UnitFinite ==
  ASSUME NEW S, NEW T, S = {}
  PROVE  IsFiniteSet([S -> T])

THEOREM ESE_EmptyRangeFinite ==
  ASSUME NEW S, NEW T, T = {}
  PROVE  IsFiniteSet([S -> T])

THEOREM ESE_RcdSetEmptyFinite1 ==
  ASSUME NEW S, S = {}
  PROVE  IsFiniteSet([n1 : S])

THEOREM ESE_RcdSetEmptyFinite ==
  ASSUME NEW S, NEW T, S = {} \/ T = {}
  PROVE  IsFiniteSet([n1 : S, n2 : T])

THEOREM ESE_RcdSetEmptyFinite3 ==
  ASSUME NEW S, NEW T, NEW U, S = {} \/ T = {} \/ U = {}
  PROVE  IsFiniteSet([n1 : S, n2 : T, n3 : U])

THEOREM ESE_TupleSetEmptyFinite ==
  ASSUME NEW S, NEW T, S = {} \/ T = {}
  PROVE  IsFiniteSet(S \X T)

THEOREM ESE_TupleSetEmptyFinite3 ==
  ASSUME NEW S, NEW T, NEW U, S = {} \/ T = {} \/ U = {}
  PROVE  IsFiniteSet(S \X T \X U)

THEOREM ESE_SingletonRange ==
  ASSUME NEW S, NEW T, NEW w, T = {w}
  PROVE  [S -> T] = { [x \in S |-> w] }

THEOREM ESE_SingletonRangeFinite ==
  ASSUME NEW S, NEW T, NEW w, T = {w}
  PROVE  IsFiniteSet([S -> T])

THEOREM ESE_SingletonRangeCardinality ==
  ASSUME NEW S, NEW T, NEW w, T = {w}
  PROVE  Cardinality([S -> T]) = 1

THEOREM ESE_SingletonDomainFinite ==
  ASSUME NEW S, NEW T, NEW w, S = {w}, IsFiniteSet(T)
  PROVE  IsFiniteSet([S -> T])

THEOREM ESE_SingletonDomainCardinality ==
  ASSUME NEW S, NEW T, NEW w, S = {w}, IsFiniteSet(T)
  PROVE  Cardinality([S -> T]) = Cardinality(T)

THEOREM ESE_PairFinite ==
  ASSUME NEW a, NEW b, a # b
  PROVE  /\ IsFiniteSet({a, b})
         /\ Cardinality({a, b}) = 2

THEOREM ESE_SeqEmpty ==
  ASSUME NEW S, S = {}
  PROVE  Seq(S) = { <<>> }

THEOREM ESE_SeqEmptyFinite ==
  ASSUME NEW S, S = {}
  PROVE  IsFiniteSet(Seq(S))

(***************************************************************************)
(* The operators that have to agree with the equalities above.             *)
(***************************************************************************)

THEOREM ESE_FcnSetMember ==
  ASSUME NEW S, NEW T, NEW f
  PROVE  f \in [S -> T] <=> /\ f = [x \in DOMAIN f |-> f[x]]
                            /\ DOMAIN f = S
                            /\ \A x \in S : f[x] \in T

THEOREM ESE_RcdSetMember1 ==
  ASSUME NEW S, NEW r
  PROVE  r \in [n1 : S] <=> /\ r = [x \in DOMAIN r |-> r[x]]
                            /\ DOMAIN r = {"n1"}
                            /\ r.n1 \in S

THEOREM ESE_RcdSetMember ==
  ASSUME NEW S, NEW T, NEW r
  PROVE  r \in [n1 : S, n2 : T] <=> /\ r = [x \in DOMAIN r |-> r[x]]
                                    /\ DOMAIN r = {"n1", "n2"}
                                    /\ r.n1 \in S
                                    /\ r.n2 \in T

THEOREM ESE_TupleSetMember ==
  ASSUME NEW S, NEW T, NEW t
  PROVE  t \in S \X T <=> /\ t = [x \in DOMAIN t |-> t[x]]
                          /\ DOMAIN t = 1..2
                          /\ t[1] \in S
                          /\ t[2] \in T

THEOREM ESE_EmptyNoMember ==
  ASSUME NEW S, NEW e, S = {}
  PROVE  e \notin S

THEOREM ESE_UnitMember ==
  ASSUME NEW S, NEW T, S = {}
  PROVE  <<>> \in [S -> T]

THEOREM ESE_UnitNonMember ==
  ASSUME NEW S, NEW T, NEW e, S = {}, e # <<>>
  PROVE  e \notin [S -> T]

THEOREM ESE_EmptyNonMember ==
  ASSUME NEW S, NEW T, NEW w, w \in S, T = {}
  PROVE  <<>> \notin [S -> T]

THEOREM ESE_UnitSubset ==
  ASSUME NEW S, NEW T, NEW U, NEW R, S = {}, U = {}
  PROVE  [S -> T] \subseteq [U -> R]

THEOREM ESE_EmptySubset ==
  ASSUME NEW S, NEW T, NEW U, NEW w, w \in S, T = {}
  PROVE  [S -> T] \subseteq U
=============================================================================
