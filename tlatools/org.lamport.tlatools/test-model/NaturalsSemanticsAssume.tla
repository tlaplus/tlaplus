----------------------- MODULE NaturalsSemanticsAssume -----------------------
EXTENDS NaturalsSemanticsCases

\* TLCExt loads Integers, which also overrides Naturals' \div.
\* NaturalsSemanticsAssumeTest binds this local operator to the AssertError evaluator.
LOCAL AssertError(err, exp) == FALSE

\* ASSUME DivMatchesSpec
ASSUME DivPos
ASSUME DivZeroDividend
ASSUME DivExact
ASSUME DivSmallDividend
ASSUME DivByOne

ASSUME DivNegThreeByThree
ASSUME DivNegFourByThree
\* ASSUME DivNegOneByTwo
\* ASSUME DivNegTwoByThree
\* ASSUME DivNegOneByMaxInt

ASSUME AssertError("The second argument of \\div should be a positive number, but instead it is:\n-2",
                   DivNegDivisor)
ASSUME AssertError("The second argument of \\div should be a positive number, but instead it is:\n-2",
                   DivZeroDividendNegDivisor)
ASSUME AssertError("The second argument of \\div should be a positive number, but instead it is:\n-2",
                   DivNegDividendNegDivisor)
ASSUME AssertError("The second argument of \\div is 0.", DivZeroOverZero)

=============================================================================
