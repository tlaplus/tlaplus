/*******************************************************************************
 * Copyright (c) 2026 Linux Foundation. All rights reserved.
 *
 * The MIT License (MIT)
 *
 * Permission is hereby granted, free of charge, to any person obtaining a copy
 * of this software and associated documentation files (the "Software"), to deal
 * in the Software without restriction, including without limitation the rights
 * to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
 * copies of the Software, and to permit persons to whom the Software is
 * furnished to do so, subject to the following conditions:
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
package tlc2.tool;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import java.util.Arrays;

import org.junit.Test;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized;
import org.junit.runners.Parameterized.Parameters;

import tlc2.output.EC;
import tlc2.output.EC.ExitStatus;
import tlc2.tool.liveness.ModelCheckerTestCase;

/**
 * https://github.com/tlaplus/tlaplus/issues/1550
 */
@RunWith(Parameterized.class)
public class Github1550Test extends ModelCheckerTestCase {

	@Parameters(name = "{1}")
	public static Object[][] configurations() {
		return new Object[][] {
			{ "Github1550ActionBody", "Github1550ActionBody.cfg", 0, null },
			{ "Github1550ActionBody", "Github1550ActionBodyEn.cfg", 0, null },
			{ "Github1550ActionBody", "Github1550ActionBodySelfLoop.cfg", ExitStatus.VIOLATION_SAFETY, "InvLoop" },
			{ "Github1550ActionBodyMissed", "Github1550ActionBodyMissed.cfg", ExitStatus.VIOLATION_SAFETY, "Inv" },
			{ "Github1550SameStepLazyFcn", "Github1550SameStepLazyFcn.cfg", ExitStatus.VIOLATION_SAFETY, "Inv" },
		};
	}

	private final int expectedStatus;
	private final String config;
	private final String expectedViolatedInvariant;

	public Github1550Test(String spec, String config, int expectedStatus, String expectedViolatedInvariant) {
		super(spec, new String[] { "-config", config }, expectedStatus);
		this.config = config;
		this.expectedStatus = expectedStatus;
		this.expectedViolatedInvariant = expectedViolatedInvariant;
	}

	@Test
	public void testSpec() {
		assertFalse(recorder.recorded(EC.GENERAL));
		if (expectedStatus == ExitStatus.VIOLATION_SAFETY) {
			assertTrue("Expected " + expectedViolatedInvariant + " to be violated",
					recorder.recordedWithStringValue(EC.TLC_INVARIANT_VIOLATED_BEHAVIOR, expectedViolatedInvariant));
			if ("Github1550SameStepLazyFcn.cfg".equals(config)) {
				assertTraceWith(recorder.getRecords(EC.TLC_STATE_PRINT2),
						Arrays.asList("/\\ x = 0\n/\\ y = 0", "/\\ x = 1\n/\\ y = 0", "/\\ x = 1\n/\\ y = 1"));
			} else if ("Github1550ActionBodyMissed.cfg".equals(config)) {
				assertTraceWith(recorder.getRecords(EC.TLC_STATE_PRINT2),
						Arrays.asList("/\\ f = <<FALSE, FALSE>>\n/\\ x = 0\n/\\ y = 0",
								"/\\ f = <<TRUE, TRUE>>\n/\\ x = 1\n/\\ y = 0",
								"/\\ f = <<TRUE, TRUE>>\n/\\ x = 1\n/\\ y = 1"));
			} else if ("Github1550ActionBodySelfLoop.cfg".equals(config)) {
				assertTraceWith(recorder.getRecords(EC.TLC_STATE_PRINT2),
						Arrays.asList("/\\ f = <<FALSE, FALSE>>\n/\\ x = 0\n/\\ y = 0",
								"/\\ f = <<TRUE, TRUE>>\n/\\ x = 0\n/\\ y = 1",
								"/\\ f = <<TRUE, TRUE>>\n/\\ x = 1\n/\\ y = 1"));
			}
		} else {
			assertTrue(recorder.recorded(EC.TLC_FINISHED));
		}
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
}
