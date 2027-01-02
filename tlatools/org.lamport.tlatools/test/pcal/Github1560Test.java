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
package pcal;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import java.io.File;
import java.io.IOException;
import java.lang.reflect.Field;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.util.ArrayList;
import java.util.List;

import org.junit.After;
import org.junit.Test;

import tlc2.TLC;
import tlc2.TestMPRecorder;
import tlc2.output.EC;
import tlc2.output.EC.ExitStatus;
import tlc2.output.MP;
import util.FileUtil;
import util.InternTable;
import util.ToolIO;
import util.UniqueString;

/**
 * Regression tests for https://github.com/tlaplus/tlaplus/issues/1560.
 */
public class Github1560Test {

	private final List<File> tempDirs = new ArrayList<File>();
	private final String savedUserDir = ToolIO.getUserDir();

	@After
	public void tearDown() {
		ToolIO.setUserDir(savedUserDir);
		resetDefinitionLocs();
		for (File dir : tempDirs) {
			FileUtil.deleteDir(dir, true);
		}
	}

	@Test
	public void testEmptyProcessSetWhileTrueDoesNotDeadlock() throws Exception {
		final String spec =
				"---- MODULE Workers ----\n" +
				"EXTENDS Integers\n" +
				"CONSTANT N\n" +
				"(* --algorithm Workers\n" +
				"variables x = 0;\n" +
				"process Main = 0\n" +
				"begin\n" +
				"  Start: x := 1;\n" +
				"end process;\n" +
				"process Worker \\in 1..N\n" +
				"begin\n" +
				"  Work: while TRUE do\n" +
				"          await x < 3;\n" +
				"          x := x + 1;\n" +
				"        end while;\n" +
				"end process;\n" +
				"end algorithm; *)\n" +
				"====\n";
		final File dir = writeSpecAndCfg("Workers", spec,
				"SPECIFICATION Spec\nCONSTANT N = 0\n");

		final int transStatus = translate(new File(dir, "Workers.tla"));
		assertEquals(0, transStatus);
		assertFalse("Expected Terminating to be emitted for process set (\\in) with while TRUE",
				ParseAlgorithm.omitStutteringWhenDone);
		final String translated = readFile(new File(dir, "Workers.tla"));
		assertTrue("Expected Terminating action in translation:\n" + translated,
				translated.contains("Terminating =="));

		final RunOutcome outcome = runTLC(dir, "Workers", "Workers.cfg");
		assertEquals(ExitStatus.SUCCESS, ExitStatus.errorConstantToExitStatus(outcome.exitCode));
		assertFalse("Expected no deadlock when N = 0", outcome.recorder.recorded(EC.TLC_DEADLOCK_REACHED));
		assertFalse(outcome.recorder.recorded(EC.GENERAL));
		assertTrue(outcome.recorder.recorded(EC.TLC_FINISHED));
	}

	@Test
	public void testNonEmptyProcessSetWhileTrueStillReportsDeadlock() throws Exception {
		final String spec =
				"---- MODULE Workers ----\n" +
				"EXTENDS Integers\n" +
				"CONSTANT N\n" +
				"(* --algorithm Workers\n" +
				"variables x = 0;\n" +
				"process Main = 0\n" +
				"begin\n" +
				"  Start: x := 1;\n" +
				"end process;\n" +
				"process Worker \\in 1..N\n" +
				"begin\n" +
				"  Work: while TRUE do\n" +
				"          await x < 3;\n" +
				"          x := x + 1;\n" +
				"        end while;\n" +
				"end process;\n" +
				"end algorithm; *)\n" +
				"====\n";
		final File dir = writeSpecAndCfg("Workers", spec,
				"SPECIFICATION Spec\nCONSTANT N = 1\n");

		assertEquals(0, translate(new File(dir, "Workers.tla")));
		final RunOutcome outcome = runTLC(dir, "Workers", "Workers.cfg");
		assertEquals(ExitStatus.VIOLATION_DEADLOCK, ExitStatus.errorConstantToExitStatus(outcome.exitCode));
		assertTrue("Expected deadlock to be reported when N = 1",
				outcome.recorder.recorded(EC.TLC_DEADLOCK_REACHED));
	}

	@Test
	public void testUniprocessWhileTrueDefineUsingPC() throws Exception {
		final String spec =
				"---- MODULE Counter ----\n" +
				"EXTENDS Integers\n" +
				"(* --algorithm Counter\n" +
				"variables x = 0;\n" +
				"define\n" +
				"  TypeOK == x \\in 0..2 /\\ pc = \"Loop\"\n" +
				"end define;\n" +
				"begin\n" +
				"  Loop: while TRUE do\n" +
				"          x := (x + 1) % 3;\n" +
				"        end while;\n" +
				"end algorithm; *)\n" +
				"====\n";
		final File dir = writeSpecAndCfg("Counter", spec,
				"SPECIFICATION Spec\nINVARIANT TypeOK\n");

		assertEquals(0, translate(new File(dir, "Counter.tla")));
		assertFalse("Expected pc to be retained when referenced in define", ParseAlgorithm.omitPC);
		final String translated = readFile(new File(dir, "Counter.tla"));
		assertTrue("Expected VARIABLES pc, x in translation:\n" + translated,
				translated.contains("VARIABLES pc, x"));

		final RunOutcome outcome = runTLC(dir, "Counter", "Counter.cfg");
		assertFalse(outcome.recorder.recorded(EC.GENERAL));
		assertTrue(outcome.recorder.recorded(EC.TLC_FINISHED));
	}

	@Test
	public void testUniprocessWhileTrueAwaitUsingPC() throws Exception {
		final String spec =
				"---- MODULE CounterAwait ----\n" +
				"EXTENDS Integers\n" +
				"(* --algorithm CounterAwait\n" +
				"variables x = 0;\n" +
				"begin\n" +
				"  Loop: while TRUE do\n" +
				"          await pc = \"Loop\";\n" +
				"          x := (x + 1) % 3;\n" +
				"        end while;\n" +
				"end algorithm; *)\n" +
				"====\n";
		final File dir = writeSpecAndCfg("CounterAwait", spec,
				"SPECIFICATION Spec\n");

		assertEquals(0, translate(new File(dir, "CounterAwait.tla")));
		assertFalse("Expected pc to be retained when referenced in await", ParseAlgorithm.omitPC);
		final RunOutcome outcome = runTLC(dir, "CounterAwait", "CounterAwait.cfg");
		assertFalse(outcome.recorder.recorded(EC.GENERAL));
		assertTrue(outcome.recorder.recorded(EC.TLC_FINISHED));
	}

	@Test
	public void testWhileTrueWithoutPCReferenceStillOmitsPCAndTerminating() throws Exception {
		final String spec =
				"---- MODULE PlainLoop ----\n" +
				"EXTENDS Integers\n" +
				"(* --algorithm PlainLoop\n" +
				"variables x = 0, r = [pc |-> 0];\n" +
				"define\n" +
				"  Rec == [pc |-> r.pc]\n" +
				"end define;\n" +
				"begin\n" +
				"  Loop: while TRUE do\n" +
				"          with pc \\in {1, 2} do\n" +
				"            x := pc;\n" +
				"            r := [pc |-> 1];\n" +
				"            assert \"pc\" # \"x\";\n" +
				"          end with;\n" +
				"        end while;\n" +
				"end algorithm; *)\n" +
				"====\n";
		final File dir = writeSpecAndCfg("PlainLoop", spec, "SPECIFICATION Spec\n");
		assertEquals(0, translate(new File(dir, "PlainLoop.tla")));
		assertTrue("Expected pc to be omitted when only shadowed/record/string pc appears",
				ParseAlgorithm.omitPC);

		final String eqProcSpec =
				"---- MODULE SingleEqProc ----\n" +
				"EXTENDS Integers\n" +
				"(* --algorithm SingleEqProc\n" +
				"variables x = 0;\n" +
				"process P = 0\n" +
				"begin\n" +
				"  Loop: while TRUE do\n" +
				"          x := (x + 1) % 3;\n" +
				"        end while;\n" +
				"end process;\n" +
				"end algorithm; *)\n" +
				"====\n";
		final File dir2 = writeSpecAndCfg("SingleEqProc", eqProcSpec, "SPECIFICATION Spec\n");
		assertEquals(0, translate(new File(dir2, "SingleEqProc.tla")));
		assertTrue("Expected pc to be omitted for single-label while TRUE process",
				ParseAlgorithm.omitPC);
		assertTrue("Expected Terminating to be omitted for single (=) while TRUE process",
				ParseAlgorithm.omitStutteringWhenDone);
	}

	private int translate(File tlaFile) {
		ToolIO.setMode(ToolIO.TOOL);
		ToolIO.reset();
		return trans.runMe(new String[] { "-nocfg", "-unixEOL", tlaFile.getAbsolutePath() });
	}

	private RunOutcome runTLC(File dir, String specName, String cfgName) {
		resetDefinitionLocs();
		ToolIO.setUserDir(dir.getAbsolutePath());
		final TestMPRecorder rec = new TestMPRecorder();
		MP.setRecorder(rec);
		final TLC tlc = new TLC();
		try {
			assertTrue(tlc.handleParameters(new String[] {
					"-noGenerateSpecTE", "-cleanup", "-config", cfgName, specName
			}));
			final int code = tlc.process();
			return new RunOutcome(code, rec);
		} finally {
			MP.unsubscribeRecorder(rec);
		}
	}

	private static final class RunOutcome {
		final int exitCode;
		final TestMPRecorder recorder;

		RunOutcome(int exitCode, TestMPRecorder recorder) {
			this.exitCode = exitCode;
			this.recorder = recorder;
		}
	}

	private File writeSpecAndCfg(String name, String tla, String cfg) throws IOException {
		final File dir = Files.createTempDirectory("github1560-" + name).toFile();
		tempDirs.add(dir);
		Files.write(new File(dir, name + ".tla").toPath(), tla.getBytes(StandardCharsets.UTF_8));
		Files.write(new File(dir, name + ".cfg").toPath(), cfg.getBytes(StandardCharsets.UTF_8));
		return dir;
	}

	private static String readFile(File f) throws IOException {
		return new String(Files.readAllBytes(f.toPath()), StandardCharsets.UTF_8);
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
}
