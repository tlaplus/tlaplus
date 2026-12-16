/*******************************************************************************
 * Copyright (c) 2025 Linux Foundation. All rights reserved.
 *
 * The MIT License (MIT)
 *
 * Permission is hereby granted, free of charge, to any person obtaining a copy
 * of this software and associated documentation files (the "Software"), to deal
 * in the Software without restriction, including without limitation the rights
 * to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies
 * of the Software, and to permit persons to whom the Software is furnished to do
 * so, subject to the following conditions:
 *
 * The above copyright notice and this permission notice shall be included in all
 * copies or substantial portions of the Software.
 *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS
 * FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR
 * COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN
 * AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION
 * WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
 ******************************************************************************/
package tla2sany.parser;

import java.nio.charset.StandardCharsets;

import org.junit.Assert;
import org.junit.Test;

import tla2sany.output.SilentSanyOutput;
import tla2sany.st.SyntaxTreeConstants;

/**
 * Tests for parsing TLA+ incrementally, at the expression or definition
 * level instead of the full module level. This only tests the syntax parser
 * and not the semantic or level-checking code.
 */
public class IncrementalSyntaxParseTests {

  public static TLAplusParser parser(String input) {
    final TLAplusParser parser = new TLAplusParser(new SilentSanyOutput(), input.getBytes(StandardCharsets.UTF_8));
    parser.token_source.SwitchTo(TLAplusParserConstants.SPEC);
    parser.belchDEF();
    return parser;
  }

  @Test
  public void testParseBasicOpDef() throws ParseException {
    final SyntaxTreeNode result = parser("op == 0").OperatorOrFunctionDefinition();
    Assert.assertNotNull(result);
    Assert.assertEquals(SyntaxTreeConstants.N_OperatorDefinition, result.getKind());
    Assert.assertEquals(SyntaxTreeConstants.N_IdentLHS, result.getHeirs()[0].getKind());
    Assert.assertEquals("op", result.getHeirs()[0].getHeirs()[0].getImage());
    Assert.assertEquals(TLAplusParserConstants.DEF, result.getHeirs()[1].getKind());
    Assert.assertEquals(SyntaxTreeConstants.N_Number, result.getHeirs()[2].getKind());
    Assert.assertEquals("0", result.getHeirs()[2].getHeirs()[0].getImage());
  }

  @Test
  public void testParseBasicExpression() throws ParseException {
    final SyntaxTreeNode result = parser("0").Expression();
    Assert.assertNotNull(result);
    Assert.assertEquals(SyntaxTreeConstants.N_Number, result.getKind());
    Assert.assertEquals("0", result.getHeirs()[0].getImage());
  }

  @Test
  public void testParseConjunctionList() throws ParseException {
    final SyntaxTreeNode result = parser("  /\\ TRUE\n  /\\ FALSE\n  /\\ TRUE").Expression();
    Assert.assertNotNull(result);
    Assert.assertEquals(SyntaxTreeConstants.N_ConjList, result.getKind());
    Assert.assertEquals(3, result.getHeirs().length);
  }

  /**
   * {x, y \in S} is the set enumeration of x and y \in S, not a subset
   * expression, which binds a single identifier or tuple.
   */
  @Test
  public void testParseSetEnumerationEndingInMembership() throws ParseException {
    final SyntaxTreeNode result = parser("{x, y \\in S}").Expression();
    Assert.assertEquals(SyntaxTreeConstants.N_SetEnumerate, result.getKind());
    final SyntaxTreeNode[] heirs = result.getHeirs();
    Assert.assertEquals(5, heirs.length);
    Assert.assertEquals(SyntaxTreeConstants.N_GeneralId, heirs[1].getKind());
    Assert.assertEquals(SyntaxTreeConstants.N_InfixExpr, heirs[3].getKind());
  }

  /**
   * {<<x, y>> \in S} is the set enumeration of <<x, y>> \in S, whose
   * left-hand side is a tuple of expressions.
   */
  @Test
  public void testParseSetEnumerationOfTupleMembership() throws ParseException {
    final SyntaxTreeNode result = parser("{<<x, y>> \\in S}").Expression();
    Assert.assertEquals(SyntaxTreeConstants.N_SetEnumerate, result.getKind());
    final SyntaxTreeNode membership = result.getHeirs()[1];
    Assert.assertEquals(SyntaxTreeConstants.N_InfixExpr, membership.getKind());
    final SyntaxTreeNode tuple = membership.getHeirs()[0];
    Assert.assertEquals(SyntaxTreeConstants.N_Tuple, tuple.getKind());
    Assert.assertEquals(SyntaxTreeConstants.N_GeneralId, tuple.getHeirs()[1].getKind());
    Assert.assertEquals(SyntaxTreeConstants.N_GeneralId, tuple.getHeirs()[3].getKind());
  }

  /**
   * The forms above still begin subset expressions when followed by ":".
   */
  @Test
  public void testParseSubsetOf() throws ParseException {
    Assert.assertEquals(SyntaxTreeConstants.N_SubsetOf,
        parser("{x \\in S : x > 0}").Expression().getKind());
    Assert.assertEquals(SyntaxTreeConstants.N_SubsetOf,
        parser("{<<x, y>> \\in S : x > y}").Expression().getKind());
  }
}
