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
 ******************************************************************************/
package tlc2.tool.liveness;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import java.util.ArrayList;
import java.util.List;

import org.junit.Ignore;
import org.junit.Test;

import tlc2.output.EC;
import tlc2.output.EC.ExitStatus;

/**
 * https://github.com/tlaplus/tlaplus/issues/1559
 */
@Ignore("https://github.com/tlaplus/tlaplus/issues/1559")
public class Github1559bTest extends ModelCheckerTestCase {

	public Github1559bTest() {
		super("Github1559", new String[] { "-config", "Github1559b.cfg" }, ExitStatus.VIOLATION_LIVENESS);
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
		assertTrue(recorder.recorded(EC.TLC_FINISHED));
		assertFalse(recorder.recorded(EC.GENERAL));
		assertTrue(recorder.recordedWithStringValue(EC.TLC_TEMPORAL_PROPERTY_VIOLATED, "Cycles"));
		assertTrue(recorder.recorded(EC.TLC_COUNTER_EXAMPLE));
		assertTrue(recorder.recordedWithStringValues(EC.TLC_STATS, "4", "3", "0"));
		assertTrue(recorder.recordedWithStringValue(EC.TLC_SEARCH_DEPTH, "3"));

		assertTrue(recorder.recorded(EC.TLC_STATE_PRINT2));
		final List<String> expectedTrace = new ArrayList<String>(9);
		expectedTrace.add("light = \"red\"");
		expectedTrace.add("light = \"green\"");
		expectedTrace.add("light = \"yellow\"");
		expectedTrace.add("light = \"red\"");
		expectedTrace.add("light = \"green\"");
		expectedTrace.add("light = \"yellow\"");
		expectedTrace.add("light = \"red\"");
		expectedTrace.add("light = \"green\"");
		expectedTrace.add("light = \"yellow\"");
		final List<String> expectedActions = new ArrayList<String>(9);
		expectedActions.add("<Initial predicate>");
		expectedActions.add("<RedToGreen line 8, col 15 to line 8, col 47 of module Github1559>");
		expectedActions.add("<GreenToYellow line 9, col 18 to line 9, col 53 of module Github1559>");
		expectedActions.add("<YellowToRed line 10, col 16 to line 10, col 49 of module Github1559>");
		expectedActions.add("<RedToGreen line 8, col 15 to line 8, col 47 of module Github1559>");
		expectedActions.add("<GreenToYellow line 9, col 18 to line 9, col 53 of module Github1559>");
		expectedActions.add("<YellowToRed line 10, col 16 to line 10, col 49 of module Github1559>");
		expectedActions.add("<RedToGreen line 8, col 15 to line 8, col 47 of module Github1559>");
		expectedActions.add("<GreenToYellow line 9, col 18 to line 9, col 53 of module Github1559>");
		assertTraceWith(recorder.getRecords(EC.TLC_STATE_PRINT2), expectedTrace, expectedActions);

		assertFalse(recorder.recorded(EC.TLC_STATE_PRINT3));
		assertBackToState(1, "<YellowToRed line 10, col 16 to line 10, col 49 of module Github1559>");
	}
}
