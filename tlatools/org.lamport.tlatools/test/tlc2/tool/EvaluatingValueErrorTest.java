package tlc2.tool;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import org.junit.Test;

import tlc2.output.EC;
import tlc2.output.EC.ExitStatus;
import tlc2.tool.liveness.ModelCheckerTestCase;

public class EvaluatingValueErrorTest extends ModelCheckerTestCase {

	public EvaluatingValueErrorTest() {
		super("EvaluatingValueTest", new String[] { "-config", "EvaluatingValueErrorTest.cfg" },
				ExitStatus.FAILURE_SPEC_EVAL);
	}

	@Test
	public void testMessageLessOverrideError() {
		assertTrue(recorder.recorded(EC.TLC_FINISHED));
		assertTrue(recorder.recordedWithSubStringValue(EC.GENERAL, StackOverflowError.class.getName()));
		assertFalse(recorder.recordedWithSubStringValue(EC.GENERAL, "%1%"));
		assertFalse(recorder.recordedWithSubStringValue(EC.GENERAL, "%2%"));
	}
}
