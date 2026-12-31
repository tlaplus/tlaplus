----------------------- MODULE NaturalsSemanticsCases ------------------------
EXTENDS Naturals

\* Specifying Systems, Figure 18.6 (p. 348). For b > 0, the quotient
\* stays in SmallInt whenever a does, so we can bound R!Int by SmallInt.
SmallInt == (0 - 10)..10
DivSpec(a, b) ==
    CHOOSE n \in SmallInt : \E r \in 0..(b - 1) : a = b * n + r

DivMatchesSpec ==
    \A a, b \in SmallInt : b > 0 => a \div b = DivSpec(a, b)

DivPos           == 5 \div 2 = 2
DivZeroDividend  == 0 \div 3 = 0
DivExact         == 6 \div 3 = 2
DivSmallDividend == 2 \div 3 = 0
DivByOne         == 2147483647 \div 1 = 2147483647

DivNegOneByTwo == (0 - 1) \div 2 = 0 - 1
DivNegTwoByThree    == (0 - 2) \div 3 = (0 - 1)
DivNegThreeByThree  == (0 - 3) \div 3 = (0 - 1)
DivNegFourByThree   == (0 - 4) \div 3 = (0 - 2)
DivNegOneByMaxInt   == (0 - 1) \div 2147483647 = (0 - 1)

\* Specifying Systems defines a \div b only for b > 0.
NegDivisor                == 0 - 2
DivNegDivisor             == 5 \div NegDivisor \in Nat
DivZeroDividendNegDivisor == 0 \div NegDivisor \in Nat
DivNegDividendNegDivisor  == (0 - 5) \div NegDivisor \in Nat
DivZeroOverZero           == 0 \div 0 \in Nat

=============================================================================
