package tlc2.tool;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;

import org.junit.Test;

import tlc2.output.EC;
import tlc2.output.EC.ExitStatus;
import tlc2.tool.liveness.ModelCheckerTestCase;
import tlc2.util.IStateWriter;

public class Github1253DeadlockTest extends ModelCheckerTestCase {

	private String dotDumpFile;

	public Github1253DeadlockTest() {
		super("Github1253", new String[] { "-config", "Github1253Deadlock.cfg" }, ExitStatus.VIOLATION_DEADLOCK);
	}

	@Override
	protected boolean checkDeadLock() {
		return true;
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
		return true;
	}

	@Override
	protected boolean doDumpTrace() {
		return false;
	}

	@Override
	protected boolean noGenerateSpec() {
		return true;
	}

	@Override
	protected IStateWriter getStateWriter(final IStateWriter sw) {
		this.dotDumpFile = sw.getDumpFileName();
		return sw;
	}

	@Test
	public void testSpec() throws IOException {
		assertTrue(recorder.recorded(EC.TLC_FINISHED));
		assertFalse(recorder.recorded(EC.GENERAL));
		assertTrue(recorder.recorded(EC.TLC_DEADLOCK_REACHED));

		assertTrue(recorder.recorded(EC.TLC_STATE_PRINT2));
		final List<String> expectedTrace = new ArrayList<String>(4);
		expectedTrace.add("/\\ xx = 1\n/\\ yy = 0\n/\\ trc = <<[x |-> 1, y |-> 0]>>");
		expectedTrace.add("/\\ xx = 2\n/\\ yy = 0\n/\\ trc = <<[x |-> 1, y |-> 0], [x |-> 2, y |-> 0]>>");
		expectedTrace.add("/\\ xx = 3\n/\\ yy = 0\n/\\ trc = <<[x |-> 1, y |-> 0], [x |-> 2, y |-> 0], [x |-> 3, y |-> 0]>>");
		expectedTrace.add("/\\ xx = 4\n/\\ yy = 0\n/\\ trc = << [x |-> 1, y |-> 0],\n"
				+ "   [x |-> 2, y |-> 0],\n"
				+ "   [x |-> 3, y |-> 0],\n"
				+ "   [x |-> 4, y |-> 0] >>");
		assertTraceWith(recorder.getRecords(EC.TLC_STATE_PRINT2), expectedTrace);

		assertFalse(recorder.recorded(EC.TLC_POSTCONDITION_FALSE));
		assertFalse(recorder.recorded(EC.TLC_POSTCONDITION_EVALUATION_ERROR));

		// State-level ALIAS with Trace in -dump dot must also succeed for non-initial states.
		assertNotNull(dotDumpFile);
		final String dot = new String(Files.readAllBytes(Paths.get(dotDumpFile)), StandardCharsets.UTF_8);
		assertFalse(dot.contains("_ALIASEvalError"));
		assertTrue(dot.contains("trc = <<[x |-> 1, y |-> 0], [x |-> 2, y |-> 0]>>"));
		assertTrue(dot.contains("trc = <<[x |-> 1, y |-> 0], [x |-> 2, y |-> 0], [x |-> 3, y |-> 0]>>"));
	}
}
