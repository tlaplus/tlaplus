package tlc2.tool;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import java.util.List;

import org.junit.Test;

import tlc2.output.EC;
import tlc2.output.EC.ExitStatus;
import tlc2.tool.liveness.ModelCheckerTestCase;

public class Github1253MultiWorkerTest extends ModelCheckerTestCase {

	public Github1253MultiWorkerTest() {
		super("Github1253", new String[] { "-config", "Github1253MultiWorker.cfg" }, ExitStatus.VIOLATION_SAFETY);
	}

	@Override
	protected int getNumberOfThreads() {
		return 4;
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
		assertTrue(recorder.recordedWithStringValue(EC.TLC_INVARIANT_VIOLATED_BEHAVIOR, "InvStep"));

		assertTrue(recorder.recorded(EC.TLC_STATE_PRINT2));
		final List<Object> trace = recorder.getRecords(EC.TLC_STATE_PRINT2);
		assertEquals(4, trace.size());
		for (final Object obj : trace) {
			final Object[] objs = (Object[]) obj;
			final String printed = objs[0].toString();
			assertTrue(printed.contains("trc ="));
			assertFalse(printed.contains("_ALIASEvalError"));
		}

		assertFalse(recorder.recorded(EC.TLC_POSTCONDITION_FALSE));
		assertFalse(recorder.recorded(EC.TLC_POSTCONDITION_EVALUATION_ERROR));
	}
}
