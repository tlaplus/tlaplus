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
 * COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
 * IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN
 * CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
 ******************************************************************************/
package tlc2.tool.liveness;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import java.io.PrintStream;

import org.junit.Test;

import tlc2.output.EC;
import tlc2.output.EC.ExitStatus;
import util.TestPrintStream;
import util.ToolIO;

/**
 * https://github.com/tlaplus/tlaplus/issues/1515
 * <p>
 * The argument of a function application in a liveness property used to be
 * evaluated twice while {@link Liveness} converted the property: once by
 * {@code Liveness} itself and once more inside
 * {@code ITool#getFcnContext}. A side-effecting argument, such as an
 * application of {@code TLC!PrintT}, therefore ran twice. This test asserts
 * that the argument is evaluated exactly once.
 */
public class Github1515DoubleEvalTest extends ModelCheckerTestCase {

	private PrintStream origOut;
	private int count;

	public Github1515DoubleEvalTest() {
		super("Github1515DoubleEval", ExitStatus.SUCCESS);
	}

	@Override
	public void beforeSetUp() {
		origOut = ToolIO.out;
		// Capture what TLC!PrintT prints while the liveness property is
		// converted, and count how often its side effect runs.
		ToolIO.out = new TestPrintStream() {
			@Override
			public void println(final String x) {
				if (x != null && x.contains("ARG-EVALUATED")) {
					count++;
				}
				super.println(x);
			}
		};
	}

	@Override
	protected void beforeTearDown() {
		ToolIO.out = origOut;
	}

	@Override
	protected boolean runWithDebugger() {
		return false;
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
		// TLC!PrintT in the function argument of Prop has run exactly once
		// while TLC converted the liveness property.
		assertEquals(1, count);
		assertTrue(recorder.recorded(EC.TLC_FINISHED));
		assertFalse(recorder.recorded(EC.GENERAL));
		assertFalse(recorder.recorded(EC.TLC_TEMPORAL_PROPERTY_VIOLATED));
	}
}
