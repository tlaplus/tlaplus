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
package tlc2.tool.liveness;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import java.io.File;
import java.io.IOException;
import java.lang.reflect.Field;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicInteger;

import org.junit.After;
import org.junit.Test;

import tlc2.TLC;
import tlc2.TLCGlobals;
import tlc2.TestMPRecorder;
import tlc2.output.EC;
import tlc2.output.MP;
import tlc2.tool.AbstractChecker;
import tlc2.tool.CommonTestCase;
import tlc2.tool.ITool;
import tlc2.tool.ModelChecker;
import tlc2.tool.TLCState;
import tlc2.tool.queue.IStateQueue;
import tlc2.util.BitVector;
import tlc2.util.FP64;
import tlc2.util.SetOfStates;
import tlc2.value.RandomEnumerableValues;
import util.FileUtil;
import util.InternTable;
import util.ToolIO;
import util.UniqueString;

/**
 * End-to-end regression test for https://github.com/tlaplus/tlaplus/issues/1527.
 */
public class Github1527TableauRecoveryTest extends CommonTestCase {

	static {
		System.setProperty("tlc2.tool.ModelChecker.vetoCleanup", "true");
	}

	private static final long SEED = 1L;
	private static final int FP = 1;
	private static final int WORKERS = 1;
	private static final int CHECKPOINT_MINUTES = Integer.MAX_VALUE / 60000;

	private final long savedSeed = RandomEnumerableValues.getSeed();
	private final long savedPoly = FP64.getIrredPoly();
	private final int savedWorkers = TLCGlobals.getNumWorkers();
	private final long savedChkpt = TLCGlobals.chkptDuration;
	private final String savedMetaDir = TLCGlobals.metaDir;
	private final String savedLnCheck = TLCGlobals.lnCheck;
	private final String savedUserDir = ToolIO.getUserDir();
	private final List<File> scratch = new ArrayList<File>();

	@After
	public void restoreGlobals() {
		RandomEnumerableValues.setSeed(savedSeed);
		FP64.Init(savedPoly);
		TLCGlobals.setNumWorkers(savedWorkers);
		TLCGlobals.chkptDuration = savedChkpt;
		TLCGlobals.metaDir = savedMetaDir;
		TLCGlobals.lnCheck = savedLnCheck;
		ToolIO.setUserDir(savedUserDir);
		System.clearProperty(TLC.class.getName() + ".stopAfter");
		TLCGlobals.mainChecker = null;
		resetDefinitionLocs();
		for (File dir : scratch) {
			FileUtil.deleteDir(dir, true);
		}
	}

	@Test
	public void testLeadsToViolationDetectedAfterCheckpointRecovery() throws Exception {
		final File root = scratchDir("github1527");
		final File metaParent = new File(root, "create");
		assertTrue(metaParent.mkdirs());

		final RunResult reference = run(new File(root, "ref"), null);
		assertEquals(EC.TLC_TEMPORAL_PROPERTY_VIOLATED, reference.exitCode);
		assertTrue(reference.recorder.recordedWithStringValue(EC.TLC_TEMPORAL_PROPERTY_VIOLATED, "Prop"));
		assertTrue(reference.recorder.recorded(EC.TLC_COUNTER_EXAMPLE));

		final File checkpoint = createMidRunCheckpoint(metaParent);
		final RunResult recovered = run(new File(root, "recover"), checkpoint);
		assertTrue(recovered.recorder.recorded(EC.TLC_CHECKPOINT_RECOVER_START));
		assertTrue(recovered.recorder.recorded(EC.TLC_CHECKPOINT_RECOVER_END));
		assertEquals(EC.TLC_TEMPORAL_PROPERTY_VIOLATED, recovered.exitCode);
		assertTrue("records=" + recovered.recorder.getRecords(EC.TLC_TEMPORAL_PROPERTY_VIOLATED),
				recovered.recorder.recordedWithStringValue(EC.TLC_TEMPORAL_PROPERTY_VIOLATED, "Prop"));
		assertTrue(recovered.recorder.recorded(EC.TLC_COUNTER_EXAMPLE));
		assertFalse(recovered.recorder.recorded(EC.GENERAL));
	}

	private File createMidRunCheckpoint(final File metaParent) throws Exception {
		resetDefinitionLocs();
		resetLiveWorkerState();
		TLCGlobals.metaDir = null;
		final TestMPRecorder rec = new TestMPRecorder();
		MP.setRecorder(rec);
		ToolIO.setUserDir(BASE_PATH);
		final TLC tlc = new TLC();
		final List<String> args = baseArgs();
		args.add("-metadir");
		args.add(metaParent.getAbsolutePath());
		args.add("Github1527TableauRecovery");
		assertTrue(args.toString(), tlc.handleParameters(args.toArray(new String[args.size()])));

		final CountDownLatch readyForCheckpoint = new CountDownLatch(1);
		final CountDownLatch workerMayProceed = new CountDownLatch(1);

		final int[] code = new int[] { -1 };
		TLCGlobals.mainChecker = null;
		final Thread runner = new Thread(new Runnable() {
			public void run() {
				code[0] = tlc.process();
			}
		}, "github1527-checkpoint");
		runner.start();
		try {
			final long deadline = System.currentTimeMillis() + 15000L;
			ModelChecker mc = null;
			while (System.currentTimeMillis() < deadline) {
				if (TLCGlobals.mainChecker instanceof ModelChecker) {
					mc = (ModelChecker) TLCGlobals.mainChecker;
					if (installPausingLiveCheckers(mc, 3, readyForCheckpoint, workerMayProceed)) {
						break;
					}
				}
				if (!runner.isAlive()) {
					break;
				}
				Thread.sleep(1L);
			}
			assertTrue("ModelChecker thread exited before LiveCheck hook installed", runner.isAlive());
			assertNotNull("ModelChecker did not initialize LiveCheck in time", mc);
			final ModelChecker checker = mc;
			assertTrue("Worker did not reach checkpoint trigger state",
					readyForCheckpoint.await(15L, TimeUnit.SECONDS));

			// Trigger doPeriodicWork() on a helper thread, wait until suspendAll() marks
			// the queue stopped, then release the worker so it parks at sDequeue().
			TLCGlobals.forceChkpt();
			final int[] periodicCode = new int[] { -1 };
			final Thread periodic = new Thread(new Runnable() {
				public void run() {
					try {
						periodicCode[0] = checker.doPeriodicWork();
					} catch (Exception e) {
						throw new RuntimeException(e);
					}
				}
			}, "github1527-periodic");
			periodic.start();
			try {
				final Field queueField = ModelChecker.class.getDeclaredField("theStateQueue");
				queueField.setAccessible(true);
				final IStateQueue queue = (IStateQueue) queueField.get(mc);
				final Field stopField = queue.getClass().getSuperclass().getDeclaredField("stop");
				stopField.setAccessible(true);
				final long suspendDeadline = System.currentTimeMillis() + 5000L;
				while (!stopField.getBoolean(queue) && periodic.isAlive()
						&& System.currentTimeMillis() < suspendDeadline) {
					Thread.yield();
				}
			} finally {
				workerMayProceed.countDown();
			}
			periodic.join(15000L);
			assertFalse("Periodic checkpoint thread did not exit", periodic.isAlive());
			assertEquals(EC.NO_ERROR, periodicCode[0]);
			assertTrue("Checkpoint did not complete", rec.recorded(EC.TLC_CHECKPOINT_END));

			mc.stop();
			runner.join(15000L);
			assertFalse("ModelChecker thread did not exit", runner.isAlive());
			assertTrue("Unexpected exit code from checkpointed run: " + code[0],
					code[0] == EC.NO_ERROR || code[0] == EC.TLC_TEMPORAL_PROPERTY_VIOLATED);
		} finally {
			workerMayProceed.countDown();
			MP.unsubscribeRecorder(rec);
		}

		final File[] children = metaParent.listFiles(File::isDirectory);
		assertNotNull(children);
		assertEquals(1, children.length);
		return children[0];
	}

	private static boolean installPausingLiveCheckers(final ModelChecker mc, final int pauseAt,
			final CountDownLatch reached, final CountDownLatch release) throws Exception {
		final Field liveCheckField = AbstractChecker.class.getDeclaredField("liveCheck");
		liveCheckField.setAccessible(true);
		final Object liveCheck = liveCheckField.get(mc);
		if (!(liveCheck instanceof LiveCheck)) {
			return false;
		}
		final Field checkersField = LiveCheck.class.getDeclaredField("checker");
		checkersField.setAccessible(true);
		final ILiveChecker[] checkers = (ILiveChecker[]) checkersField.get(liveCheck);
		final AtomicInteger counter = new AtomicInteger(0);
		for (int i = 0; i < checkers.length; i++) {
			checkers[i] = new PausingLiveChecker(checkers[i], counter, pauseAt, reached, release);
		}
		return true;
	}

	private RunResult run(final File metaParent, final File recoverFrom) throws Exception {
		assertTrue(metaParent.mkdirs());
		resetDefinitionLocs();
		resetLiveWorkerState();
		TLCGlobals.metaDir = null;
		final TestMPRecorder rec = new TestMPRecorder();
		MP.setRecorder(rec);
		ToolIO.setUserDir(BASE_PATH);
		final TLC tlc = new TLC();
		final List<String> args = baseArgs();
		if (recoverFrom != null) {
			args.add("-recover");
			args.add(recoverFrom.getAbsolutePath());
		} else {
			args.add("-metadir");
			args.add(metaParent.getAbsolutePath());
		}
		args.add("Github1527TableauRecovery");
		try {
			assertTrue(args.toString(), tlc.handleParameters(args.toArray(new String[args.size()])));
			final int code = tlc.process();
			return new RunResult(code, rec);
		} finally {
			MP.unsubscribeRecorder(rec);
		}
	}

	private List<String> baseArgs() {
		return new ArrayList<String>(Arrays.asList(
				"-deadlock",
				"-noGenerateSpecTE",
				"-lncheck", "final",
				"-workers", Integer.toString(WORKERS),
				"-seed", Long.toString(SEED),
				"-fp", Integer.toString(FP),
				"-checkpoint", Integer.toString(CHECKPOINT_MINUTES),
				"-cleanup",
				"-config", "Github1527TableauRecovery.cfg"));
	}

	private File scratchDir(final String prefix) throws IOException {
		final File dir = File.createTempFile(prefix, "");
		assertTrue(dir.delete());
		assertTrue(dir.mkdirs());
		scratch.add(dir);
		return dir;
	}

	private static void resetLiveWorkerState() {
		try {
			final Field errFound = LiveWorker.class.getDeclaredField("errFoundByThread");
			errFound.setAccessible(true);
			errFound.setInt(null, -1);
		} catch (ReflectiveOperationException e) {
			throw new IllegalStateException(e);
		}
	}

	private static void resetDefinitionLocs() {
		try {
			UniqueString.setVariableCount(0);
			final Field table = InternTable.class.getDeclaredField("table");
			table.setAccessible(true);
			final UniqueString[] entries = (UniqueString[]) table.get(UniqueString.internTbl);
			final Field loc = UniqueString.class.getDeclaredField("loc");
			loc.setAccessible(true);
			if (entries == null) {
				return;
			}
			for (UniqueString entry : entries) {
				if (entry != null) {
					loc.setInt(entry, -1);
				}
			}
		} catch (ReflectiveOperationException e) {
			throw new IllegalStateException(e);
		}
	}

	private static final class RunResult {
		final int exitCode;
		final TestMPRecorder recorder;

		RunResult(int exitCode, TestMPRecorder recorder) {
			this.exitCode = exitCode;
			this.recorder = recorder;
		}
	}

	private static final class PausingLiveChecker implements ILiveChecker {
		private final ILiveChecker delegate;
		private final AtomicInteger counter;
		private final int pauseAt;
		private final CountDownLatch reached;
		private final CountDownLatch release;

		PausingLiveChecker(ILiveChecker delegate, AtomicInteger counter, int pauseAt, CountDownLatch reached,
				CountDownLatch release) {
			this.delegate = delegate;
			this.counter = counter;
			this.pauseAt = pauseAt;
			this.reached = reached;
			this.release = release;
		}

		@Override
		public OrderOfSolution getSolution() {
			return delegate.getSolution();
		}

		@Override
		public AbstractDiskGraph getDiskGraph() {
			return delegate.getDiskGraph();
		}

		@Override
		public void addInitState(ITool tool, TLCState state, long stateFP) {
			delegate.addInitState(tool, state, stateFP);
		}

		@Override
		public void addNextState(ITool tool, TLCState s0, long fp0, SetOfStates nextStates,
				BitVector checkActionResults, boolean[] checkStateResults) throws IOException {
			delegate.addNextState(tool, s0, fp0, nextStates, checkActionResults, checkStateResults);
			if (counter.incrementAndGet() == pauseAt) {
				reached.countDown();
				try {
					release.await(15L, TimeUnit.SECONDS);
				} catch (InterruptedException e) {
					Thread.currentThread().interrupt();
				}
			}
		}

		@Override
		public void close() throws IOException {
			delegate.close();
		}
	}
}
