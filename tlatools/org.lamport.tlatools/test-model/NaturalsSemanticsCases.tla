----------------------- MODULE NaturalsSemanticsCases ------------------------
EXTENDS Naturals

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
