/*******************************************************************************
 * Copyright (c) 2026 Google LLC. All rights reserved.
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
package tlc2.tool;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import java.util.ArrayList;
import java.util.List;

import org.junit.Test;

import tlc2.output.EC;
import tlc2.output.EC.ExitStatus;
import tlc2.tool.liveness.ModelCheckerTestCase;

/**
 * Verifies {@code FastTool} to {@code CallStackTool} counterexample replay with
 * {@code ALIAS} when a safety invariant fails inside a cached
 * {@code SubstInNode}, and confirms that non-constant {@code CONSTANT <- Op}
 * overrides (GitHub #648) passed into an {@code INSTANCE} are not frozen.
 */
public class SubstInCacheViolationTest extends ModelCheckerTestCase {

	public SubstInCacheViolationTest() {
		super("SubstInCacheViolation", "SubstInCache",
				new String[] { "-workers", "1" }, ExitStatus.VIOLATION_SAFETY);
	}

	@Override
	protected boolean doCoverage() {
		return false;
	}

	@Override
	protected boolean doDump() {
		return false;
	}

	@Override
	protected boolean doDumpTrace() {
		return false;
	}

	@Override
	protected boolean noGenerateSpec() {
		return true;
	}

	@Test
	public void testSpec() {
		assertTrue(recorder.recorded(EC.TLC_FINISHED));
		assertFalse(recorder.recorded(EC.GENERAL));
		assertTrue(recorder.recordedWithStringValue(
				EC.TLC_INVARIANT_VIOLATED_BEHAVIOR, "BoundInv"));

		final List<String> expectedTrace = new ArrayList<String>(4);
		expectedTrace.add("/\\ x = 0\n/\\ computed = 3\n/\\ action = \"Init\"");
		expectedTrace.add("/\\ x = 1\n/\\ computed = 4\n/\\ action = \"I!Step\"");
		expectedTrace.add("/\\ x = 2\n/\\ computed = 5\n/\\ action = \"I!Step\"");
		expectedTrace.add("/\\ x = 3\n/\\ computed = 6\n/\\ action = \"I!Step\"");
		assertTraceWith(recorder.getRecords(EC.TLC_STATE_PRINT2), expectedTrace);
	}
}
