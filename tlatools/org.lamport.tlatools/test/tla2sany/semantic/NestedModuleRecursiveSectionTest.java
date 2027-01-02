/*******************************************************************************
 * Copyright (c) 2026 Linux Foundation. All rights reserved.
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
package tla2sany.semantic;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;

import org.junit.Test;

import tla2sany.drivers.SANY;
import tla2sany.modanalyzer.SpecObj;
import tla2sany.output.LogLevel;
import tla2sany.output.RecordedSanyOutput;
import tla2sany.semantic.Errors.ErrorDetails;
import util.SimpleFilenameToStream;

/**
 * Regression tests for GitHub issue #1149: declaring a nested MODULE inside a
 * RECURSIVE section must report a clean semantic error rather than throwing
 * {@link util.WrongInvocationException} or corrupting recursive-section state.
 */
public class NestedModuleRecursiveSectionTest {

	private Errors parseSemantic(final String moduleName, final String content) throws Exception {
		final Path dir = Files.createTempDirectory("sany-issue1149-" + moduleName);
		final Path file = dir.resolve(moduleName + ".tla");
		Files.write(file, content.getBytes(StandardCharsets.UTF_8));
		final RecordedSanyOutput out = new RecordedSanyOutput(LogLevel.INFO);
		final SpecObj spec = new SpecObj(file.toString(), new SimpleFilenameToStream(dir.toString()));
		SANY.frontEndInitialize();
		try {
			SANY.frontEndParse(spec, out);
			assertFalse("Expected clean syntax parse for " + moduleName + ": " + spec.parseErrors.toString(),
					spec.parseErrors.isFailure());
			SANY.frontEndSemanticAnalysis(spec, out, true);
			return spec.semanticErrors;
		} finally {
			Files.deleteIfExists(file);
			Files.deleteIfExists(dir);
		}
	}

	private static boolean hasErrorCode(final Errors errors, final ErrorCode code) {
		for (final ErrorDetails detail : errors.getErrorDetails()) {
			if (detail.getCode() == code) {
				return true;
			}
		}
		return false;
	}

	private static boolean hasErrorCodeAtLine(final Errors errors, final ErrorCode code, final int line) {
		for (final ErrorDetails detail : errors.getErrorDetails()) {
			if (detail.getCode() == code && detail.getLocation() != null && detail.getLocation().beginLine() == line) {
				return true;
			}
		}
		return false;
	}

	@Test
	public void testNestedEmptyModuleInRecursiveSectionDoesNotThrow() throws Exception {
		final Errors errors = parseSemantic("Test1149Empty",
				"---- MODULE Test1149Empty ----\n" +
				"RECURSIVE op\n" +
				"---- MODULE Inner ----\n" +
				"====\n" +
				"op == 0\n" +
				"====\n");

		assertTrue("Expected RECURSIVE_SECTION_CONTAINS_ILLEGAL_DEFINITION, got:\n" + errors.toString(),
				hasErrorCode(errors, ErrorCode.RECURSIVE_SECTION_CONTAINS_ILLEGAL_DEFINITION));
		assertFalse("Outer operator op is defined and must not be reported undefined:\n" + errors.toString(),
				hasErrorCode(errors, ErrorCode.RECURSIVE_OPERATOR_DECLARED_BUT_NOT_DEFINED));
	}

	@Test
	public void testNestedModuleDefiningSameNameOperatorInOuterRecursiveSection() throws Exception {
		final Errors errors = parseSemantic("Test1149SameOp",
				"---- MODULE Test1149SameOp ----\n" +
				"EXTENDS Naturals\n" +
				"RECURSIVE op\n" +
				"---- MODULE Inner ----\n" +
				"op == 1\n" +
				"====\n" +
				"op == 0\n" +
				"====\n");

		assertTrue("Expected RECURSIVE_SECTION_CONTAINS_ILLEGAL_DEFINITION, got:\n" + errors.toString(),
				hasErrorCode(errors, ErrorCode.RECURSIVE_SECTION_CONTAINS_ILLEGAL_DEFINITION));
		assertTrue("Expected SYMBOL_REDEFINED when Inner redeclares outer pending recursive op, got:\n" + errors.toString(),
				hasErrorCodeAtLine(errors, ErrorCode.SYMBOL_REDEFINED, 5));
		assertFalse("Outer operator op must still be defined cleanly:\n" + errors.toString(),
				hasErrorCode(errors, ErrorCode.RECURSIVE_OPERATOR_DECLARED_BUT_NOT_DEFINED));
	}

	@Test
	public void testNestedModuleDefiningSameNameRecursiveFunctionInOuterRecursiveSection() throws Exception {
		final Errors errors = parseSemantic("Test1149SameFcn",
				"---- MODULE Test1149SameFcn ----\n" +
				"RECURSIVE f\n" +
				"---- MODULE Inner ----\n" +
				"f[x \\in {1, 2}] == x\n" +
				"====\n" +
				"f[x \\in {1, 2}] == x\n" +
				"====\n");

		assertTrue("Expected RECURSIVE_SECTION_CONTAINS_ILLEGAL_DEFINITION, got:\n" + errors.toString(),
				hasErrorCode(errors, ErrorCode.RECURSIVE_SECTION_CONTAINS_ILLEGAL_DEFINITION));
		assertTrue("Expected SYMBOL_REDEFINED at Inner's line when Inner redeclares outer pending recursive function, got:\n"
				+ errors.toString(),
				hasErrorCodeAtLine(errors, ErrorCode.SYMBOL_REDEFINED, 4));
		assertFalse("Outer recursive function f must still be defined cleanly:\n" + errors.toString(),
				hasErrorCode(errors, ErrorCode.RECURSIVE_OPERATOR_DECLARED_BUT_NOT_DEFINED));
	}

	@Test
	public void testNestedModuleWithOwnRecursiveSectionInsideOuterRecursiveSection() throws Exception {
		final Errors errors = parseSemantic("Test1149OwnRec",
				"---- MODULE Test1149OwnRec ----\n" +
				"EXTENDS Naturals\n" +
				"RECURSIVE op\n" +
				"---- MODULE Inner ----\n" +
				"RECURSIVE f(_)\n" +
				"f(x) == IF x = 0 THEN 0 ELSE f(x - 1)\n" +
				"====\n" +
				"op == 0\n" +
				"====\n");

		assertTrue("Expected RECURSIVE_SECTION_CONTAINS_ILLEGAL_DEFINITION, got:\n" + errors.toString(),
				hasErrorCode(errors, ErrorCode.RECURSIVE_SECTION_CONTAINS_ILLEGAL_DEFINITION));
		assertFalse("Both op and f are defined and must not be reported undefined:\n" + errors.toString(),
				hasErrorCode(errors, ErrorCode.RECURSIVE_OPERATOR_DECLARED_BUT_NOT_DEFINED));
	}

	@Test
	public void testNestedModuleUndefinedRecursiveOpDoesNotCorruptOuterState() throws Exception {
		final Errors errors = parseSemantic("Test1149UndefInner",
				"---- MODULE Test1149UndefInner ----\n" +
				"---- MODULE Inner ----\n" +
				"RECURSIVE undefInner\n" +
				"====\n" +
				"RECURSIVE op\n" +
				"op == 0\n" +
				"====\n");

		assertTrue("Expected RECURSIVE_OPERATOR_DECLARED_BUT_NOT_DEFINED for undefInner, got:\n" + errors.toString(),
				hasErrorCode(errors, ErrorCode.RECURSIVE_OPERATOR_DECLARED_BUT_NOT_DEFINED));
		assertFalse("Outer op must not inherit stale recursive-section state from Inner:\n" + errors.toString(),
				hasErrorCode(errors, ErrorCode.RECURSIVE_SECTION_CONTAINS_ILLEGAL_DEFINITION));
	}

	@Test
	public void testDeeplyNestedModulesInsideOuterRecursiveSection() throws Exception {
		final Errors errors = parseSemantic("Test1149Deep",
				"---- MODULE Test1149Deep ----\n" +
				"RECURSIVE op\n" +
				"---- MODULE Mid ----\n" +
				"RECURSIVE midOp\n" +
				"---- MODULE Inner ----\n" +
				"====\n" +
				"midOp == 1\n" +
				"====\n" +
				"op == 0\n" +
				"====\n");

		assertTrue("Expected RECURSIVE_SECTION_CONTAINS_ILLEGAL_DEFINITION, got:\n" + errors.toString(),
				hasErrorCode(errors, ErrorCode.RECURSIVE_SECTION_CONTAINS_ILLEGAL_DEFINITION));
		assertFalse("All declared recursive operators are defined:\n" + errors.toString(),
				hasErrorCode(errors, ErrorCode.RECURSIVE_OPERATOR_DECLARED_BUT_NOT_DEFINED));
	}

	@Test
	public void testNestedModuleUndefinedRecursiveOpInsideOuterRecursiveSection() throws Exception {
		final Errors errors = parseSemantic("Test1149OuterAndInnerUndef",
				"---- MODULE Test1149OuterAndInnerUndef ----\n" +
				"RECURSIVE op\n" +
				"---- MODULE Inner ----\n" +
				"RECURSIVE undefInner\n" +
				"====\n" +
				"op == 0\n" +
				"====\n");

		assertTrue("Expected RECURSIVE_SECTION_CONTAINS_ILLEGAL_DEFINITION, got:\n" + errors.toString(),
				hasErrorCode(errors, ErrorCode.RECURSIVE_SECTION_CONTAINS_ILLEGAL_DEFINITION));
		assertTrue("Expected RECURSIVE_OPERATOR_DECLARED_BUT_NOT_DEFINED for undefInner, got:\n" + errors.toString(),
				hasErrorCode(errors, ErrorCode.RECURSIVE_OPERATOR_DECLARED_BUT_NOT_DEFINED));
		final Errors.ErrorDetails[] details = errors.getErrorDetails().toArray(new Errors.ErrorDetails[0]);
		assertNotNull(details);
		boolean reportedUndefInner = false;
		for (final ErrorDetails detail : details) {
			if (detail.getCode() == ErrorCode.RECURSIVE_OPERATOR_DECLARED_BUT_NOT_DEFINED
					&& detail.getParameters().size() == 1
					&& "undefInner".equals(detail.getParameters().get(0))) {
				reportedUndefInner = true;
			}
		}
		assertTrue("Expected undefined-recursive error specifically for undefInner, got:\n" + errors.toString(),
				reportedUndefInner);
	}
}
