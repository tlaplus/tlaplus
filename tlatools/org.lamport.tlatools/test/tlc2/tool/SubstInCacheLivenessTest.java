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

import org.junit.Test;

import tlc2.output.EC;
import tlc2.tool.liveness.ModelCheckerTestCase;

/**
 * Verifies liveness checking, weak fairness ({@code WF_}), {@code UNCHANGED},
 * {@code EXCEPT}, and {@code TLCEval} isolation across identity-elided,
 * remapped, and all-elided {@code INSTANCE} substitutions with caching enabled.
 */
public class SubstInCacheLivenessTest extends ModelCheckerTestCase {

	public SubstInCacheLivenessTest() {
		super("SubstInCacheLiveness", "SubstInCache", new String[] { "-workers", "4" });
	}

	@Override
	protected boolean doCoverage() {
		return false;
	}

	@Test
	public void testSpec() {
		assertTrue(recorder.recorded(EC.TLC_FINISHED));
		assertFalse(recorder.recorded(EC.GENERAL));
		// 3 values of x (0..2) x 3 values of y (0..2) = 9 distinct states.
		assertTrue(recorder.recordedWithStringValues(EC.TLC_STATS, "14", "9", "0"));
	}
}
