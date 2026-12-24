---------------------- MODULE NaturalsSemanticsTheorems ----------------------
EXTENDS Integers, TLAPS

Cases == INSTANCE NaturalsSemanticsCases

THEOREM DivPos == Cases!DivPos
  BY SMT DEF Cases!DivPos

THEOREM DivZeroDividend == Cases!DivZeroDividend
  BY SMT DEF Cases!DivZeroDividend

THEOREM DivExact == Cases!DivExact
  BY SMT DEF Cases!DivExact

THEOREM DivSmallDividend == Cases!DivSmallDividend
  BY SMT DEF Cases!DivSmallDividend

THEOREM DivByOne == Cases!DivByOne
  BY SMT DEF Cases!DivByOne

THEOREM DivNegOneByTwo == Cases!DivNegOneByTwo
  BY SMT DEF Cases!DivNegOneByTwo

THEOREM DivNegTwoByThree == Cases!DivNegTwoByThree
  BY SMT DEF Cases!DivNegTwoByThree

THEOREM DivNegThreeByThree == Cases!DivNegThreeByThree
  BY SMT DEF Cases!DivNegThreeByThree

THEOREM DivNegFourByThree == Cases!DivNegFourByThree
  BY SMT DEF Cases!DivNegFourByThree

THEOREM DivNegOneByMaxInt == Cases!DivNegOneByMaxInt
  BY SMT DEF Cases!DivNegOneByMaxInt

THEOREM SmallNegativeDividend ==
  \A a, b \in Int : -b < a /\ a < 0 => a \div b = -1
  BY SMT

\* The standard remainder interval is empty for every negative divisor.
THEOREM NegativeDivisorNoQuotient ==
  \A a \in Nat, b \in Int :
    b < 0 =>
      ~(\E q \in Nat : \E r \in 0..(b - 1) : a = b * q + r)
  BY SMT

\* The remainder interval is empty, so 5 \div Cases!NegDivisor is unspecified.
THEOREM DivNegDivisorNoQuotient ==
  LET b == Cases!NegDivisor
  IN ~(\E q \in Nat : \E r \in 0..(b - 1) : 5 = b * q + r)
  BY SMT, NegativeDivisorNoQuotient DEF Cases!NegDivisor

=============================================================================
