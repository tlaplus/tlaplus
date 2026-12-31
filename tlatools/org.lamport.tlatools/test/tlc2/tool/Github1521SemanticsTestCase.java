package tlc2.tool;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import org.junit.Test;

import tlc2.output.EC;
import tlc2.output.EC.ExitStatus;
import tlc2.tool.liveness.ModelCheckerTestCase;

public abstract class Github1521SemanticsTestCase extends ModelCheckerTestCase {

	protected Github1521SemanticsTestCase(final String variant) {
		super("Github1521" + variant, ExitStatus.ERROR_SPEC_PARSE);
	}

	protected Github1521SemanticsTestCase(final String spec, final String variant) {
		super(spec, new String[] { "-config", "Github1521" + variant + ".cfg" });
	}

	@Override
	protected boolean noGenerateSpec() {
		return true;
	}

	@Test
	public void testSpec() {
		assertTrue(recorder.recorded(EC.TLC_FINISHED));
		assertFalse(recorder.recorded(EC.GENERAL));
		if (expectedExitStatus == ExitStatus.ERROR_SPEC_PARSE) {
			assertTrue(recorder.recordedWithSubStringValue(EC.TLC_UNSUPPORTED_PRIMED_EXCEPT_AT, "module " + spec));
			assertFalse(recorder.recorded(EC.TLC_COMPUTING_INIT));
		} else {
			assertTrue(recorder.recorded(EC.TLC_SUCCESS));
			assertTrue(recorder.recordedWithStringValues(EC.TLC_STATS, "3", "2", "0"));
		}
	}
}
