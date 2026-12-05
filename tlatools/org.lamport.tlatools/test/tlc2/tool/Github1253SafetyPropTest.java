package tlc2.tool;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import java.util.ArrayList;
import java.util.List;

import org.junit.Test;

import tlc2.output.EC;
import tlc2.output.EC.ExitStatus;
import tlc2.tool.liveness.ModelCheckerTestCase;

public class Github1253SafetyPropTest extends ModelCheckerTestCase {

	public Github1253SafetyPropTest() {
		super("Github1253", new String[] { "-config", "Github1253SafetyProp.cfg" }, ExitStatus.VIOLATION_SAFETY);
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
		assertTrue(recorder.recordedWithStringValue(EC.TLC_TEMPORAL_PROPERTY_VIOLATED, "SafetyProp"));
		assertTrue(recorder.recorded(EC.TLC_COUNTER_EXAMPLE));

		assertTrue(recorder.recorded(EC.TLC_STATE_PRINT2));
		final List<String> expectedTrace = new ArrayList<String>(4);
		expectedTrace.add("/\\ xx = 1\n/\\ yy = 0\n/\\ nx = 2\n/\\ trc = <<[x |-> 1, y |-> 0]>>");
		expectedTrace.add("/\\ xx = 2\n/\\ yy = 0\n/\\ nx = 3\n/\\ trc = <<[x |-> 1, y |-> 0], [x |-> 2, y |-> 0]>>");
		expectedTrace.add("/\\ xx = 3\n/\\ yy = 0\n/\\ nx = 4\n/\\ trc = <<[x |-> 1, y |-> 0], [x |-> 2, y |-> 0], [x |-> 3, y |-> 0]>>");
		expectedTrace.add("/\\ xx = 4\n/\\ yy = 0\n/\\ nx = 4\n/\\ trc = << [x |-> 1, y |-> 0],\n"
				+ "   [x |-> 2, y |-> 0],\n"
				+ "   [x |-> 3, y |-> 0],\n"
				+ "   [x |-> 4, y |-> 0] >>");
		assertTraceWith(recorder.getRecords(EC.TLC_STATE_PRINT2), expectedTrace);

		assertFalse(recorder.recorded(EC.TLC_POSTCONDITION_FALSE));
		assertFalse(recorder.recorded(EC.TLC_POSTCONDITION_EVALUATION_ERROR));
	}
}
