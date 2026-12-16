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
 * Verifies static {@code SubstInNode} caching, identity variable elision,
 * outer-context shadowing guards, parameterized and dynamic instantiations,
 * and {@code ENABLED} branch cutoffs under multi-worker model checking.
 */
public class SubstInCacheTest extends ModelCheckerTestCase {

	public SubstInCacheTest() {
		super("SubstInCache", "SubstInCache", new String[] { "-workers", "4" });
	}

	@Override
	protected boolean doCoverage() {
		// Exercise FastTool's static SubstInNode cache (disabled under coverage).
		return false;
	}

	@Test
	public void testSpec() {
		assertTrue(recorder.recorded(EC.TLC_FINISHED));
		assertFalse(recorder.recorded(EC.GENERAL));
		// 4 values of x (0..3) x 3 values of y (10..12) = 12 distinct states.
		assertTrue(recorder.recordedWithStringValues(EC.TLC_STATS, "18", "12", "0"));
	}
}
