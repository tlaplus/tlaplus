package tlc2.tool;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import org.junit.Test;

import tlc2.output.EC;
import tlc2.output.EC.ExitStatus;
import tlc2.tool.liveness.ModelCheckerTestCase;

public class Github1253InitViolationTest extends ModelCheckerTestCase {

	public Github1253InitViolationTest() {
		super("Github1253", new String[] { "-config", "Github1253Init.cfg" }, ExitStatus.VIOLATION_SAFETY);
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
		assertTrue(recorder.recordedWithStringValues(EC.TLC_INVARIANT_VIOLATED_INITIAL, "InvInit",
				"/\\ xx = 1\n/\\ yy = 0\n/\\ nx = 1\n/\\ trc = <<[x |-> 1, y |-> 0]>>\n"));
	}
}
