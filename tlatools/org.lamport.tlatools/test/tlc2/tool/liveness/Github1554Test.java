package tlc2.tool.liveness;

import static org.junit.Assert.assertEquals;

import java.io.IOException;
import java.nio.file.Files;
import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.atomic.AtomicReference;

import org.junit.Test;

import tlc2.output.EC;
import tlc2.tool.CommonTestCase;
import tlc2.tool.ITool;
import tlc2.tool.StateVec;
import tlc2.tool.TLCState;
import tlc2.tool.impl.FastTool;
import tlc2.tool.impl.Tool.Mode;
import tlc2.util.FP64;
import tlc2.util.SetOfStates;
import tlc2.util.statistics.DummyBucketStatistics;
import util.SimpleFilenameToStream;
import util.ToolIO;

/**
 * Reproduces https://github.com/tlaplus/tlaplus/issues/1554.
 */
public class Github1554Test extends CommonTestCase {

	@Test
	public void testLongChainOfDoneStates() throws Throwable {
		FP64.Init();
		ToolIO.setUserDir(BASE_PATH);
		final ITool tool = new FastTool("", "Github1554", "Github1554", new SimpleFilenameToStream(), Mode.MC);
		final LiveCheck liveCheck = new LiveCheck(tool, Files.createTempDirectory("Github1554").toString(),
				new DummyBucketStatistics());

		// The behavior x = 0, 1, ..., N.
		final List<TLCState> chain = new ArrayList<>();
		StateVec states = tool.getInitStates();
		while (states.size() > 0) {
			chain.add(states.first());
			states = tool.getNextStates(tool.getActions()[0], states.first());
		}

		final TLCState init = chain.get(0);
		liveCheck.addInitState(tool, init, init.fingerPrint());

		// Other workers finish all successors of the initial state before the worker
		// that generated them adds the initial state to the liveness graph.
		for (int i = 1; i < chain.size(); i++) {
			addNextState(liveCheck, tool, chain, i);
		}

		// Adding the initial state now has to explore the whole chain of done states.
		final AtomicReference<Throwable> error = new AtomicReference<>();
		final Thread worker = new Thread(null, () -> {
			try {
				addNextState(liveCheck, tool, chain, 0);
			} catch (Throwable e) {
				error.set(e);
			}
		}, "Github1554", 256 * 1024);
		worker.start();
		worker.join();
		if (error.get() != null) {
			throw error.get();
		}

		assertEquals(EC.NO_ERROR, liveCheck.finalCheck(tool));
	}

	private static void addNextState(final LiveCheck liveCheck, final ITool tool, final List<TLCState> chain,
			final int i) throws IOException {
		final TLCState s = chain.get(i);
		final SetOfStates successors = new SetOfStates(1);
		if (i + 1 < chain.size()) {
			successors.put(chain.get(i + 1));
		}
		liveCheck.addNextState(tool, s, s.fingerPrint(), successors);
	}
}
