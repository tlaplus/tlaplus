---- MODULE Github1253 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, TLCExt

VARIABLES x, y
vars == <<x, y>>

Init == x = 1 /\ y = 0

Step ==
    /\ x < 4
    /\ x' = x + 1
    /\ y' = y

BranchStep ==
    /\ x < 4
    /\ x' = x + 1
    /\ y' \in {0, 1, 2, 3}

NegStep ==
    \/ /\ x < 2
       /\ x' = x + 1
       /\ y' = y
    \/ /\ x = 2
       /\ x' = -1
       /\ y' = y

TwoStateNegStep ==
    /\ x = 1
    /\ x' = -1
    /\ y' = y

LassoNext ==
    \/ /\ x < 3
       /\ x' = x + 1
       /\ y' = y
    \/ /\ x = 3
       /\ x' = 2
       /\ y' = y

LassoSpec == Init /\ [][LassoNext]_vars /\ WF_vars(LassoNext)

SafetyPropSpec == Init /\ [][Step]_vars
SafetyProp == [](x >= 3 => [](x < 4))

LivenessProp == <>(x > 3)

InvInit == x > 1
InvStep == x < 4
InvNeg == x >= 0
ConstraintNeg == x >= 0
ActionConstraintNeg == x' >= 0

Alias ==
    [ xx |-> x,
      yy |-> y,
      nx |-> x',
      trc |-> Trace ]

StateAlias ==
    [ xx |-> x,
      yy |-> y,
      trc |-> Trace ]

ValidCounterExample ==
    /\ CounterExample.state # {}
    /\ \A s \in CounterExample.state :
        LET idx == s[1]
            rec == s[2]
        IN /\ ~("_ALIASEvalError" \in DOMAIN rec)
           /\ DOMAIN rec = {"xx", "yy", "nx", "trc"}
           /\ Len(rec.trc) = idx
           /\ rec.trc[1] = [x |-> 1, y |-> 0]
           /\ rec.trc[idx] = [x |-> rec.xx, y |-> rec.yy]
           /\ \A k \in 1..idx : DOMAIN rec.trc[k] = {"x", "y"}
    /\ LET maxIdx == Cardinality(CounterExample.state)
           finalStates == { s \in CounterExample.state : s[1] = maxIdx }
       IN /\ Cardinality(finalStates) = 1
          /\ \A s \in finalStates : s[2].trc[maxIdx] = [x |-> s[2].xx, y |-> s[2].yy]

PostConditionMultiWorker ==
    /\ ValidCounterExample
    /\ \A s \in CounterExample.state :
        \A k \in 1..(s[1] - 1) : s[2].trc[k + 1].x = s[2].trc[k].x + 1
    /\ \E s \in CounterExample.state : s[1] = 4 /\ s[2].xx = 4

PostConditionTwoState ==
    /\ ValidCounterExample
    /\ ToTrace(CounterExample) =
        << [xx |-> 1, yy |-> 0, nx |-> -1, trc |-> <<[x |-> 1, y |-> 0]>>],
           [xx |-> -1, yy |-> 0, nx |-> -1, trc |-> <<[x |-> 1, y |-> 0], [x |-> -1, y |-> 0]>>] >>

PostConditionThreeState ==
    /\ ValidCounterExample
    /\ ToTrace(CounterExample) =
        << [xx |-> 1, yy |-> 0, nx |-> 2, trc |-> <<[x |-> 1, y |-> 0]>>],
           [xx |-> 2, yy |-> 0, nx |-> -1, trc |-> <<[x |-> 1, y |-> 0], [x |-> 2, y |-> 0]>>],
           [xx |-> -1, yy |-> 0, nx |-> -1, trc |-> <<[x |-> 1, y |-> 0], [x |-> 2, y |-> 0], [x |-> -1, y |-> 0]>>] >>

PostConditionFourState ==
    /\ ValidCounterExample
    /\ ToTrace(CounterExample) =
        << [xx |-> 1, yy |-> 0, nx |-> 2, trc |-> <<[x |-> 1, y |-> 0]>>],
           [xx |-> 2, yy |-> 0, nx |-> 3, trc |-> <<[x |-> 1, y |-> 0], [x |-> 2, y |-> 0]>>],
           [xx |-> 3, yy |-> 0, nx |-> 4, trc |-> <<[x |-> 1, y |-> 0], [x |-> 2, y |-> 0], [x |-> 3, y |-> 0]>>],
           [xx |-> 4, yy |-> 0, nx |-> 4, trc |-> <<[x |-> 1, y |-> 0], [x |-> 2, y |-> 0], [x |-> 3, y |-> 0], [x |-> 4, y |-> 0]>>] >>

PostConditionDeadlock ==
    /\ ToTrace(CounterExample) =
        << [xx |-> 1, yy |-> 0, trc |-> <<[x |-> 1, y |-> 0]>>],
           [xx |-> 2, yy |-> 0, trc |-> <<[x |-> 1, y |-> 0], [x |-> 2, y |-> 0]>>],
           [xx |-> 3, yy |-> 0, trc |-> <<[x |-> 1, y |-> 0], [x |-> 2, y |-> 0], [x |-> 3, y |-> 0]>>],
           [xx |-> 4, yy |-> 0, trc |-> <<[x |-> 1, y |-> 0], [x |-> 2, y |-> 0], [x |-> 3, y |-> 0], [x |-> 4, y |-> 0]>>] >>
====
