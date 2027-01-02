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
import java.util.Arrays;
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
 * Regression tests for https://github.com/tlaplus/tlaplus/issues/1536.
 */
public class Github1536Test {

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
	public void testLocalInitDependentProcessSet() throws Exception {
		final String spec =
				"---- MODULE LocalInit ----\n" +
				"CONSTANT Ids\n" +
				"(*--algorithm LocalInit\n" +
				"process P \\in Ids\n" +
				"variables a = self, b \\in {a};\n" +
				"begin\n" +
				"  Check:\n" +
				"    await a = b;\n" +
				"  Pass:\n" +
				"    goto Pass;\n" +
				"end process;\n" +
				"end algorithm; *)\n" +
				"Inv == \\E p \\in Ids : pc[p] # \"Pass\"\n" +
				"====\n";
		final File dir = writeSpecAndCfg("LocalInit", spec,
				"SPECIFICATION Spec\nCONSTANTS Ids = {1, 2}\nINVARIANT Inv\n");

		assertEquals(0, translate(new File(dir, "LocalInit.tla")));
		final RunOutcome outcome = runTLC(dir, "LocalInit", "LocalInit.cfg");
		assertEquals(ExitStatus.VIOLATION_SAFETY, ExitStatus.errorConstantToExitStatus(outcome.exitCode));
		assertTrue("Expected Inv to be violated",
				outcome.recorder.recordedWithStringValue(EC.TLC_INVARIANT_VIOLATED_BEHAVIOR, "Inv"));
		assertFalse(outcome.recorder.recorded(EC.GENERAL));
	}

	@Test
	public void testLocalInitMultiElementDependentProcessSet() throws Exception {
		final String spec =
				"---- MODULE LocalInitMulti ----\n" +
				"EXTENDS Naturals\n" +
				"CONSTANT Ids\n" +
				"(*--algorithm LocalInitMulti\n" +
				"process P \\in Ids\n" +
				"variables a = self, b \\in 1..self, c = b + 1, done = FALSE;\n" +
				"begin\n" +
				"  Check:\n" +
				"    await b = a /\\ c = a + 1;\n" +
				"    done := TRUE;\n" +
				"  Pass:\n" +
				"    goto Pass;\n" +
				"end process;\n" +
				"end algorithm; *)\n" +
				"Inv == ~(done[1] /\\ done[2])\n" +
				"====\n";
		final File dir = writeSpecAndCfg("LocalInitMulti", spec,
				"SPECIFICATION Spec\nCONSTANTS Ids = {1, 2}\nINVARIANT Inv\n");

		assertEquals(0, translate(new File(dir, "LocalInitMulti.tla")));
		final RunOutcome outcome = runTLC(dir, "LocalInitMulti", "LocalInitMulti.cfg");
		assertEquals(ExitStatus.VIOLATION_SAFETY, ExitStatus.errorConstantToExitStatus(outcome.exitCode));
		assertTrue("Expected Inv to be violated via b = <<1, 2>> and c = <<2, 3>>",
				outcome.recorder.recordedWithStringValue(EC.TLC_INVARIANT_VIOLATED_BEHAVIOR, "Inv"));
		assertFalse(outcome.recorder.recorded(EC.GENERAL));
	}

	@Test
	public void testLocalInitHeterogeneousBranches() throws Exception {
		final String spec =
				"---- MODULE LocalInitHetero ----\n" +
				"CONSTANT Ids\n" +
				"(*--algorithm LocalInitHetero\n" +
				"process P \\in Ids\n" +
				"variables a = self, b \\in {a, 0}, done = FALSE;\n" +
				"begin\n" +
				"  Check:\n" +
				"    if b = a then\n" +
				"      done := TRUE;\n" +
				"      goto Pass;\n" +
				"    else\n" +
				"      goto Pass;\n" +
				"    end if;\n" +
				"  Pass:\n" +
				"    goto Pass;\n" +
				"end process;\n" +
				"end algorithm; *)\n" +
				"Inv == ~(done[1] /\\ done[2])\n" +
				"====\n";
		final File dir = writeSpecAndCfg("LocalInitHetero", spec,
				"SPECIFICATION Spec\nCONSTANTS Ids = {1, 2}\nINVARIANT Inv\n");

		assertEquals(0, translate(new File(dir, "LocalInitHetero.tla")));
		final RunOutcome outcome = runTLC(dir, "LocalInitHetero", "LocalInitHetero.cfg");
		assertEquals(ExitStatus.VIOLATION_SAFETY, ExitStatus.errorConstantToExitStatus(outcome.exitCode));
		assertTrue("Expected Inv to be violated via b = <<1, 2>>",
				outcome.recorder.recordedWithStringValue(EC.TLC_INVARIANT_VIOLATED_BEHAVIOR, "Inv"));
		assertFalse(outcome.recorder.recorded(EC.GENERAL));
	}

	@Test
	public void testLocalInitEmptyProcessSet() throws Exception {
		final String spec =
				"---- MODULE LocalInitEmpty ----\n" +
				"CONSTANT Ids\n" +
				"(*--algorithm LocalInitEmpty\n" +
				"process P \\in Ids\n" +
				"variables a = self, b \\in {a};\n" +
				"begin\n" +
				"  Check:\n" +
				"    await a = b;\n" +
				"end process;\n" +
				"end algorithm; *)\n" +
				"====\n";
		final File dir = writeSpecAndCfg("LocalInitEmpty", spec,
				"SPECIFICATION Spec\nCONSTANTS Ids = {}\n");

		assertEquals(0, translate(new File(dir, "LocalInitEmpty.tla")));
		final RunOutcome outcome = runTLC(dir, "LocalInitEmpty", "LocalInitEmpty.cfg");
		assertEquals(ExitStatus.SUCCESS, ExitStatus.errorConstantToExitStatus(outcome.exitCode));
		assertFalse(outcome.recorder.recorded(EC.GENERAL));
		assertTrue(outcome.recorder.recorded(EC.TLC_FINISHED));
	}

	@Test
	public void testLocalInitNonCapturingFreshVarName() throws Exception {
		final String spec =
				"---- MODULE LocalInitCapture ----\n" +
				"EXTENDS Naturals, TLC\n" +
				"CONSTANT Ids\n" +
				"(*--algorithm LocalInitCapture\n" +
				"variables initVal = 10;\n" +
				"process P \\in Ids\n" +
				"variables a = self, b \\in {a + initVal};\n" +
				"begin\n" +
				"  Check:\n" +
				"    await b = a + initVal;\n" +
				"    assert FALSE;\n" +
				"end process;\n" +
				"end algorithm; *)\n" +
				"====\n";
		final File dir = writeSpecAndCfg("LocalInitCapture", spec,
				"SPECIFICATION Spec\nCONSTANTS Ids = {1, 2}\n");

		assertEquals(0, translate(new File(dir, "LocalInitCapture.tla")));
		final String translated = readFile(new File(dir, "LocalInitCapture.tla"));
		assertTrue("Expected fresh helper variable initVal_1:\n" + translated,
				translated.contains("\\E initVal_1 "));
		assertFalse("Generated helper variable must not capture user variable initVal:\n" + translated,
				translated.contains("\\E initVal "));
		final RunOutcome outcome = runTLC(dir, "LocalInitCapture", "LocalInitCapture.cfg");
		assertEquals(ExitStatus.VIOLATION_ASSERT, ExitStatus.errorConstantToExitStatus(outcome.exitCode));
		assertFalse(outcome.recorder.recorded(EC.GENERAL));
	}

	@Test
	public void testLocalInitSimulationMode() throws Exception {
		final String spec =
				"---- MODULE LocalInitSim ----\n" +
				"CONSTANT Ids\n" +
				"(*--algorithm LocalInitSim\n" +
				"process P \\in Ids\n" +
				"variables a = self, b \\in {a};\n" +
				"begin\n" +
				"  Check:\n" +
				"    await a = b;\n" +
				"  Pass:\n" +
				"    goto Pass;\n" +
				"end process;\n" +
				"end algorithm; *)\n" +
				"Inv == \\E p \\in Ids : pc[p] # \"Pass\"\n" +
				"====\n";
		final File dir = writeSpecAndCfg("LocalInitSim", spec,
				"SPECIFICATION Spec\nCONSTANTS Ids = {1, 2}\nINVARIANT Inv\n");

		assertEquals(0, translate(new File(dir, "LocalInitSim.tla")));
		final RunOutcome outcome = runTLC(dir, "LocalInitSim", "LocalInitSim.cfg",
				new String[] { "-simulate", "num=20", "-depth", "5", "-seed", "1" });
		assertEquals(ExitStatus.VIOLATION_SAFETY, ExitStatus.errorConstantToExitStatus(outcome.exitCode));
		assertTrue("Expected Inv to be violated in simulation mode",
				outcome.recorder.recordedWithStringValue(EC.TLC_INVARIANT_VIOLATED_BEHAVIOR, "Inv"));
		assertFalse(outcome.recorder.recorded(EC.GENERAL));
	}

	@Test
	public void testIndependentProcessSetInitUnchanged() throws Exception {
		final String spec =
				"---- MODULE LocalInitIndep ----\n" +
				"CONSTANT Ids\n" +
				"(*--algorithm LocalInitIndep\n" +
				"process P \\in Ids\n" +
				"variables a = self, b \\in {1, 2};\n" +
				"begin\n" +
				"  Check:\n" +
				"    skip;\n" +
				"end process;\n" +
				"end algorithm; *)\n" +
				"====\n";
		final File dir = writeSpecAndCfg("LocalInitIndep", spec,
				"SPECIFICATION Spec\nCONSTANTS Ids = {1, 2}\n");

		assertEquals(0, translate(new File(dir, "LocalInitIndep.tla")));
		final String translated = readFile(new File(dir, "LocalInitIndep.tla"));
		assertTrue("Expected standard function-set translation for independent initializer:\n" + translated,
				translated.contains("b \\in [(Ids) -> ({1, 2})]") || translated.contains("b \\in [((Ids)) -> (({1, 2}))]")
				|| (translated.contains("b \\in [") && !translated.contains("\\E initVal")));
	}

	private int translate(File tlaFile) {
		ToolIO.setMode(ToolIO.TOOL);
		ToolIO.reset();
		return trans.runMe(new String[] { "-nocfg", "-unixEOL", tlaFile.getAbsolutePath() });
	}

	private RunOutcome runTLC(File dir, String specName, String cfgName, String... extraArgs) {
		resetDefinitionLocs();
		ToolIO.setUserDir(dir.getAbsolutePath());
		final TestMPRecorder rec = new TestMPRecorder();
		MP.setRecorder(rec);
		final TLC tlc = new TLC();
		final List<String> args = new ArrayList<String>();
		args.add("-noGenerateSpecTE");
		args.add("-cleanup");
		args.add("-config");
		args.add(cfgName);
		args.addAll(Arrays.asList(extraArgs));
		args.add(specName);
		try {
			assertTrue(tlc.handleParameters(args.toArray(new String[args.size()])));
			return new RunOutcome(tlc.process(), rec);
		} finally {
			MP.unsubscribeRecorder(rec);
		}
	}

	private File writeSpecAndCfg(String name, String tla, String cfg) throws IOException {
		final File dir = Files.createTempDirectory("github1536-" + name).toFile();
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

	private static final class RunOutcome {
		final int exitCode;
		final TestMPRecorder recorder;

		RunOutcome(int exitCode, TestMPRecorder recorder) {
			this.exitCode = exitCode;
			this.recorder = recorder;
		}
	}
}
