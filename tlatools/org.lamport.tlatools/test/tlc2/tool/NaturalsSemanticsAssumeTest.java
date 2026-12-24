/*******************************************************************************
 * Copyright (c) 2026 Oracle and/or its affiliates. All rights reserved.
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
 *
 * Contributors:
 *   Markus Alexander Kuppe - initial API and implementation
 ******************************************************************************/
package tlc2.tool;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import java.io.File;

import org.junit.Before;
import org.junit.Test;

import tla2sany.semantic.ExprOrOpArgNode;
import tlc2.module.TLCExt;
import tlc2.output.EC;
import tlc2.overrides.Evaluation;
import tlc2.overrides.ITLCOverrides;
import tlc2.tool.coverage.CostModel;
import tlc2.tool.impl.Tool;
import tlc2.tool.liveness.ModelCheckerTestCase;
import tlc2.util.Context;
import tlc2.value.impl.Value;

public class NaturalsSemanticsAssumeTest extends ModelCheckerTestCase {

	public NaturalsSemanticsAssumeTest() {
		super("NaturalsSemanticsAssume");
	}

	@Before
	@Override
	public void setUp() {
		final String overridesProperty = "tlc2.overrides.TLCOverrides";
		final String previousOverrides = System.getProperty(overridesProperty);
		final String overrides = System.getProperty(overridesProperty, overridesProperty);
		System.setProperty(overridesProperty, overrides + File.pathSeparator + AssertErrorOverride.class.getName());
		try {
			super.setUp();
		} finally {
			if (previousOverrides == null) {
				System.clearProperty(overridesProperty);
			} else {
				System.setProperty(overridesProperty, previousOverrides);
			}
		}
	}

	public static class AssertErrorOverride implements ITLCOverrides {
		@Override
		public Class<?>[] get() {
			return new Class<?>[] { AssertErrorOverride.class };
		}

		@Evaluation(definition = "AssertError", module = "NaturalsSemanticsAssume", warn = false, silent = true)
		public static Value assertError(final Tool tool, final ExprOrOpArgNode[] args, final Context c,
				final TLCState s0, final TLCState s1, final int control, final CostModel cm) {
			return TLCExt.assertError(tool, args, c, s0, s1, control, cm);
		}
	}

	@Test
	public void testSpec() {
		assertTrue(recorder.recorded(EC.TLC_FINISHED));
		assertFalse(recorder.recorded(EC.TLC_ASSUMPTION_FALSE));
		assertFalse(recorder.recorded(EC.TLC_ASSUMPTION_EVALUATION_ERROR));
		assertFalse(recorder.recorded(EC.GENERAL));
		assertTrue(recorder.recordedWithStringValues(EC.TLC_STATS, "0", "0", "0"));
	}

	@Override
	protected boolean runWithDebugger() {
		return false;
	}

	@Override
	protected boolean noGenerateSpec() {
		return true;
	}

	@Override
	protected boolean doDumpTrace() {
		// JSON trace export loads Integers, whose overrides also apply to Naturals.
		return false;
	}
}
