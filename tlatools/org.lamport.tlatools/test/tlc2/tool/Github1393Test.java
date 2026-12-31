package tlc2.tool;

import static org.junit.Assert.assertTrue;

import org.junit.Test;

import tlc2.output.EC;
import tlc2.output.MP;
import tlc2.tool.liveness.ModelCheckerTestCase;

public class Github1393Test extends ModelCheckerTestCase {

	public Github1393Test() {
		super("Github1393", new String[] { "-config", "Github1393.cfg" }, EC.ExitStatus.FAILURE_SAFETY_EVAL);
	}

	@Override
	protected boolean noGenerateSpec() {
		return true;
	}

	@Override
	protected boolean doDumpTrace() {
		return false;
	}

	@Test
	public void testSpec() {
		assertTrue(recorder.recorded(EC.TLC_FINISHED));
		assertTrue(recorder.recordedWithStringValue(EC.TLC_INVARIANT_VIOLATED_LEVEL, "BoxedTypeOK"));
		assertTrue(MP.getMessage(EC.TLC_INVARIANT_VIOLATED_LEVEL, "BoxedTypeOK")
				.contains("To check a temporal formula, use PROPERTY BoxedTypeOK instead."));
	}
}
