/*******************************************************************************
 * Copyright (c) 2020 Microsoft Research. All rights reserved. 
 *
 * The MIT License (MIT)
 * 
 * Permission is hereby granted, free of charge, to any person obtaining a copy 
 * of this software and associated documentation files (the "Software"), to deal
 * in the Software without restriction, including without limitation the rights
 * to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies
 * of the Software, and to permit persons to whom the Software is furnished to do
 * so, subject to the following conditions:
 *
 * The above copyright notice and this permission notice shall be included in all
 * copies or substantial portions of the Software. 
 * 
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS
 * FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR
 * COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN
 * AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION
 * WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
 *
 * Contributors:
 *   Markus Alexander Kuppe - initial API and implementation
 ******************************************************************************/
package pcal;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertNotNull;

import java.io.File;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.Arrays;
import java.util.List;

import static org.junit.Assert.assertTrue;

import org.junit.Test;

import tla2sany.drivers.SANY;
import tla2sany.drivers.SanyExitCode;
import tla2sany.drivers.SanySettings;
import tla2sany.modanalyzer.SpecObj;
import tla2sany.output.SilentSanyOutput;
import tla2sany.semantic.ErrorCode;
import util.SimpleFilenameToStream;
import util.TestPrintStream;
import util.ToolIO;


//TODO The asserts below could be strengthened if the error message about the divergence would include the actual hash mismatch.

// Plz can haz https://openjdk.java.net/jeps/355 ?
public class DivergenceTest extends PCalTest {
	@Test
	public void divergenceTest00() throws IOException {
		final String filename = "divergenceTest001" + System.currentTimeMillis();
		final String absolutePath = writeFile(System.getProperty("java.io.tmpdir") + File.separator + filename,
				"---- MODULE " + filename + " ----\n" +
				"\n" +
				"(*\n" +
				"--algorithm a\n" +
				"begin\n" +
				"  skip;\n" +
				"end algorithm; *)\n" +
				"\\* BEGIN TRANSLATION\n" +
				"VARIABLE pc\n" +
				"\n" +
				"vars == << pc >>\n" +
				"\n" +
				"Init == /\\ pc = \"Lbl_1\"\n" +
				"\n" +
				"Lbl_1 == /\\ pc = \"Lbl_1\"\n" +
				"         /\\ TRUE\n" +
				"         /\\ pc' = \"Done\"\n" +
				"\n" +
				"(* Allow infinite stuttering to prevent deadlock on termination. *)\n" +
				"Terminating == pc = \"Done\" /\\ UNCHANGED vars\n" +
				"\n" +
				"Next == Lbl_1\n" +
				"           \\/ Terminating\n" +
				"\n" +
				"Spec == Init /\\ [][Next]_vars\n" +
				"\n" +
				"Termination == <>(pc = \"Done\")\n" +
				"\n" +
				"\\* END TRANSLATION\n" +
				"\n=========================");
		// Parse with SANY and check for errors (collects parse errors into ToolIO.out)
		final TestPrintStream testPrintStream = new TestPrintStream();
		ToolIO.out = testPrintStream;
		ToolIO.err = testPrintStream;
		SANY.SANYmain(new String[] { absolutePath });
		testPrintStream.assertSubstring("Semantic processing of module " + filename);
		testPrintStream.assertNoSubstring("!! WARNING " + filename);
	}

	@Test
	public void noDivergenceWithInFileOptions() throws IOException {
		final String filename = "divergenceTestOptions" + System.currentTimeMillis();
		// The algorithm parses only with the option.
		final Translator translator = new Translator("---- MODULE " + filename + " ----\n" +
				"EXTENDS Naturals\n" +
				"(* PlusCal options (version 1.5) *)\n" +
				"(* --algorithm A { variable x = 0; fair { while (x < 10) { x := x + 1; } } } *)\n" +
				"====", new String[] { filename });
		assertTrue(translator.translate(new ValidationCallBack.Noop()));
		final String absolutePath = writeFile(System.getProperty("java.io.tmpdir") + File.separator + filename,
				translator.getOutput());
		PcalParams.resetParams();
		final TestPrintStream testPrintStream = new TestPrintStream();
		ToolIO.out = testPrintStream;
		ToolIO.err = testPrintStream;
		SANY.SANYmain(new String[] { absolutePath });
		testPrintStream.assertSubstring("Semantic processing of module " + filename);
		testPrintStream.assertNoSubstring("has changed since its last translation");
	}

	@Test
	public void divergenceTest01() throws IOException {
		final String filename = "divergenceTest01" + System.currentTimeMillis();
		final String absolutePath = writeFile(System.getProperty("java.io.tmpdir") + File.separator + filename,
				"---- MODULE " + filename + " ----\n" +
				"\n" +
				"(*\n" +
				"--algorithm a\n" +
				"begin\n" +
				"  skip;\n" +
				"end algorithm; *)\n" +
				"\\* BEGIN TRANSLATION (chksum(PCal) \\in STRING /\\ chksum(TLA+) \\in STRING)\n" +
				"VARIABLE pc\n" +
				"\n" +
				"vars == << pc >>\n" +
				"\n" +
				"Init == /\\ pc = \"Lbl_1\"\n" +
				"\n" +
				"Lbl_1 == /\\ pc = \"Lbl_1\"\n" +
				"         /\\ TRUE\n" +
				"         /\\ pc' = \"Done\"\n" +
				"\n" +
				"(* Allow infinite stuttering to prevent deadlock on termination. *)\n" +
				"Terminating == pc = \"Done\" /\\ UNCHANGED vars\n" +
				"\n" +
				"Next == Lbl_1\n" +
				"           \\/ Terminating\n" +
				"\n" +
				"Spec == Init /\\ [][Next]_vars\n" +
				"\n" +
				"Termination == <>(pc = \"Done\")\n" +
				"\n" +
				"\\* END TRANSLATION\n" +
				"\n=========================");
		// Parse with SANY and check for errors (collects parse errors into ToolIO.out)
		final TestPrintStream testPrintStream = new TestPrintStream();
		ToolIO.out = testPrintStream;
		ToolIO.err = testPrintStream;
		SANY.SANYmain(new String[] { absolutePath });
		testPrintStream.assertSubstring("Semantic processing of module " + filename);
		testPrintStream.assertNoSubstring("!! WARNING " + filename);
	}

	@Test
	public void divergenceTest01fair() throws IOException {
		final String filename = "divergenceTest01" + System.currentTimeMillis();
		final String absolutePath = writeFile(System.getProperty("java.io.tmpdir") + File.separator + filename,
				"---- MODULE " + filename + " ----\n" +
				"\n" +
				"(*\n" +
				"--fair algorithm a\n" + // Divergence because "fair" was added after the translation.
				"begin\n" +
				"  skip;\n" +
				"end algorithm; *)\n" +
				"\\* BEGIN TRANSLATION (checksum(PlusCal) = \"4860ac97\" /\\ chksum(TLA+) \\in STRING)\n" +
				"\\* END TRANSLATION\n" +
				"\n=========================");
		// Parse with SANY and check for errors (collects parse errors into ToolIO.out)
		final TestPrintStream testPrintStream = new TestPrintStream();
		ToolIO.out = testPrintStream;
		ToolIO.err = testPrintStream;
		SANY.SANYmain(new String[] { absolutePath });
		testPrintStream.assertSubstring("Semantic processing of module " + filename);
		testPrintStream.assertSubstring(String.format(
				"The PlusCal algorithm in module %s has changed since its last translation.",
				filename));
	}
	
	@Test
	public void divergenceTest01unfair() throws IOException {
		final String filename = "divergenceTest01" + System.currentTimeMillis();
		final String absolutePath = writeFile(System.getProperty("java.io.tmpdir") + File.separator + filename,
				"---- MODULE " + filename + " ----\n" +
				"\n" +
				"(*\n" +
				"--algorithm a\n" + // Divergence because "fair" was removed after the translation.
				"begin\n" +
				"  skip;\n" +
				"end algorithm; *)\n" +
				"\\* BEGIN TRANSLATION (checksum(PlusCal) = \"dd670dbd\" /\\ chksum(TLA+) \\in STRING)\n" +
				"\\* END TRANSLATION\n" +
				"\n=========================");
		// Parse with SANY and check for errors (collects parse errors into ToolIO.out)
		final TestPrintStream testPrintStream = new TestPrintStream();
		ToolIO.out = testPrintStream;
		ToolIO.err = testPrintStream;
		SANY.SANYmain(new String[] { absolutePath });
		testPrintStream.assertSubstring("Semantic processing of module " + filename);
		testPrintStream.assertSubstring(String.format(
				"The PlusCal algorithm in module %s has changed since its last translation.",
				filename));
	}
	
	@Test
	public void divergenceTestIndentation() throws IOException {
		final String filename = "divergenceTest01" + System.currentTimeMillis();
		final String absolutePath = writeFile(System.getProperty("java.io.tmpdir") + File.separator + filename,
				"---- MODULE " + filename + " ----\n" +
				"\n" +
				"(*\n" +
				"--algorithm a\nvariable f;" + 
				"begin\n" +
				"  f := /\\ TRUE\n" + 
				"    /\\ TRUE;\n" +  // Divergence because indentation was changed after the translation.
				"end algorithm; *)\n" +
				"\\* BEGIN TRANSLATION (checksum(PlusCal) = \"996afab0\" /\\ chksum(TLA+) \\in STRING)\n" +
				"\\* END TRANSLATION\n" +
				"\n=========================");
		// Parse with SANY and check for errors (collects parse errors into ToolIO.out)
		final TestPrintStream testPrintStream = new TestPrintStream();
		ToolIO.out = testPrintStream;
		ToolIO.err = testPrintStream;
		SANY.SANYmain(new String[] { absolutePath });
		testPrintStream.assertSubstring("Semantic processing of module " + filename);
		testPrintStream.assertSubstring(String.format(
				"The PlusCal algorithm in module %s has changed since its last translation.",
				filename));
	}

	@Test
	public void divergenceTest02() throws IOException {
		final String filename = "divergenceTest02" + System.currentTimeMillis();
		final String absolutePath = writeFile(System.getProperty("java.io.tmpdir") + File.separator + filename,
				"---- MODULE " + filename + " ----\n" +
				"\n" +
				"(*\n" +
				"--algorithm a\n" +
				"begin\n" +
				"  print \"msg\";\n" + // PlusCal diverged
				"end algorithm; *)\n" +
				"\\* BEGIN TRANSLATION (chksum(PCal) = \"4860ac97\" /\\ chksum(TLA+) = \"af3d9146\")\n" +
				"VARIABLE pc\n" +
				"\n" +
				"vars == << pc >>\n" +
				"\n" +
				"Init == /\\ pc = \"Lbl_1\"\n" +
				"\n" +
				"Lbl_1 == /\\ pc = \"Lbl_1\"\n" +
				"         /\\ TRUE\n" +
				"         /\\ pc' = \"Done\"\n" +
				"\n" +
				"(* Allow infinite stuttering to prevent deadlock on termination. *)\n" +
				"Terminating == pc = \"Done\" /\\ UNCHANGED vars\n" +
				"\n" +
				"Next == Lbl_1\n" +
				"           \\/ Terminating\n" +
				"\n" +
				"Spec == Init /\\ [][Next]_vars\n" +
				"\n" +
				"Termination == <>(pc = \"Done\")\n" +
				"\n" +
				"\\* END TRANSLATION\n" +
				"\n=========================");
		// Parse with SANY and check for errors (collects parse errors into ToolIO.out)
		final TestPrintStream testPrintStream = new TestPrintStream();
		ToolIO.out = testPrintStream;
		ToolIO.err = testPrintStream;
		SANY.SANYmain(new String[] { absolutePath });
		testPrintStream.assertSubstring("Semantic processing of module " + filename);
		testPrintStream.assertSubstring(String.format(
				"The PlusCal algorithm in module %s has changed since its last translation.",
				filename));
	}

	@Test
	public void divergenceTest03() throws IOException {
		final String filename = "divergenceTest03" + System.currentTimeMillis();
		final String absolutePath = writeFile(System.getProperty("java.io.tmpdir") + File.separator + filename,
				"---- MODULE " + filename + " ----\n" +
				"\n" +
				"(*\n" +
				"--algorithm a\n" +
				"begin\n" +
				"  skip;\n" +
				"end algorithm; *)\n" +
				"\\* BEGIN TRANSLATION (checksum(PlusCal) = \"4860ac97\" /\\ ChkSum(tla+) = \"af3d9146\")\n" +
				"VARIABLE pc\n" +
				"\n" +
				"vars == << pc >>\n" +
				"\n" +
				"Init == /\\ pc = \"Lbl_1\"\n" +
				"\n" +
				"Lbl_1 == /\\ pc = \"Lbl_1\"\n" +
				"         /\\ TRUE\n" +
				"         /\\ pc' = \"Done\"\n" +
				"\n" +
				"(* Allow infinite stuttering to prevent deadlock on termination. *)\n" +
				"Terminating == pc = \"Done\" /\\ UNCHANGED vars\n" +
				"\n" +
				"Next == Lbl_1\n" + // TLA+ diverged.
				"\n" +
				"Spec == Init /\\ [][Next]_vars\n" +
				"\n" +
				"Termination == <>(pc = \"Done\")\n" +
				"\n" +
				"\\* END TRANSLATION\n" +
				"\n=========================");
		// Parse with SANY and check for errors (collects parse errors into ToolIO.out)
		final TestPrintStream testPrintStream = new TestPrintStream();
		ToolIO.out = testPrintStream;
		ToolIO.err = testPrintStream;
		SANY.SANYmain(new String[] { absolutePath });
		testPrintStream.assertSubstring("Semantic processing of module " + filename);
		testPrintStream.assertSubstring(String.format(
				"The TLA+ translation in module %s has changed since its last translation.",
				filename));
	}

	@Test
	public void divergenceTest04() throws IOException {
		final String filename = "divergenceTest04" + System.currentTimeMillis();
		final String absolutePath = writeFile(System.getProperty("java.io.tmpdir") + File.separator + filename,
				"---- MODULE " + filename + " ----\n" +
				"\n" +
				"(*\n" +
				"--algorithm a\n" +
				"begin\n" +
				"  print \"msg\";\n" + // PlusCal diverged
				"end algorithm; *)\n" +
				"\\* BEGIN TRANSLATION   (checksum(PlusCal) = \"4860ac97\" /\\ ChkSum(tla+) = \"af3d9146\")  \n" +
				"VARIABLE pc\n" +
				"\n" +
				"vars == << pc >>\n" +
				"\n" +
				"Init == /\\ pc = \"Lbl_1\"\n" +
				"\n" +
				"Lbl_1 == /\\ pc = \"Lbl_1\"\n" +
				"         /\\ TRUE\n" +
				"         /\\ pc' = \"Done\"\n" +
				"\n" +
				"(* Allow infinite stuttering to prevent deadlock on termination. *)\n" +
				"Terminating == pc = \"Done\" /\\ UNCHANGED vars\n" +
				"\n" +
				"Next == Lbl_1\n" + // TLA+ diverged.
				"\n" +
				"Spec == Init /\\ [][Next]_vars\n" +
				"\n" +
				"Termination == <>(pc = \"Done\")\n" +
				"\n" +
				"\\* END TRANSLATION\n" +
				"\n=========================");
		// Parse with SANY and check for errors (collects parse errors into ToolIO.out)
		final TestPrintStream testPrintStream = new TestPrintStream();
		ToolIO.out = testPrintStream;
		ToolIO.err = testPrintStream;
		SANY.SANYmain(new String[] { absolutePath });
		testPrintStream.assertSubstring("Semantic processing of module " + filename);
		testPrintStream.assertSubstring(String.format(
				"Both the PlusCal algorithm and its TLA+ translation in module %s have changed since the last translation.",
				filename));
	}
	@Test
	public void divergenceTest05() throws IOException {
		final String filename = "divergenceTest04" + System.currentTimeMillis();
		final String absolutePath = writeFile(System.getProperty("java.io.tmpdir") + File.separator + filename,
				"---- MODULE " + filename + " ----\n" +
				"\n" +
				"(*\n" +
				"--algorithm a\n" +
				"begin\n" +
				"  print \"msg\";\n" + // PlusCal diverged
				"end algorithm; *)\n" +
				"\\* BEGIN TRANSLATION   (checksum(PlusCal) \\in  STRING /\\ ChkSum(tla+) \\in STRING)  \n" +
				"VARIABLE pc\n" +
				"\n" +
				"vars == << pc >>\n" +
				"\n" +
				"Init == /\\ pc = \"Lbl_1\"\n" +
				"\n" +
				"Lbl_1 == /\\ pc = \"Lbl_1\"\n" +
				"         /\\ TRUE\n" +
				"         /\\ pc' = \"Done\"\n" +
				"\n" +
				"(* Allow infinite stuttering to prevent deadlock on termination. *)\n" +
				"Terminating == pc = \"Done\" /\\ UNCHANGED vars\n" +
				"\n" +
				"Next == Lbl_1\n" + // TLA+ diverged.
				"\n" +
				"Spec == Init /\\ [][Next]_vars\n" +
				"\n" +
				"Termination == <>(pc = \"Done\")\n" +
				"\n" +
				"\\* END TRANSLATION\n" +
				"\n=========================");
		// Parse with SANY and check for errors (collects parse errors into ToolIO.out)
		final TestPrintStream testPrintStream = new TestPrintStream();
		ToolIO.out = testPrintStream;
		ToolIO.err = testPrintStream;
		SANY.SANYmain(new String[] { absolutePath });
		testPrintStream.assertSubstring("Semantic processing of module " + filename);
		testPrintStream.assertNoSubstring(String.format(
				"!! WARNING:",
				filename));
	}

	@Test
	public void divergenceTest06() throws IOException {
		final String filename = "divergenceTest05" + System.currentTimeMillis();
		final String absolutePath = writeFile(System.getProperty("java.io.tmpdir") + File.separator + filename,
				"---- MODULE " + filename + " ----\n" +
				"\n" +
				"(*\n" +
				"--algorithm a\n" +
				"begin\n" +
				"  skip;\n" +
				"end algorithm; *)\n" +
				"\n=========================");
		// Parse with SANY and check for errors (collects parse errors into ToolIO.out)
		final TestPrintStream testPrintStream = new TestPrintStream();
		ToolIO.out = testPrintStream;
		ToolIO.err = testPrintStream;
		SANY.SANYmain(new String[] { absolutePath });
		testPrintStream.assertSubstring("Semantic processing of module " + filename);
		testPrintStream.assertNoSubstring("!! WARNING " + filename);
	}

	@Test
	public void divergenceTestFairAlgorithmBodyEdit() throws IOException {
		// Regression test for https://github.com/tlaplus/tlaplus/issues/1541 (case 1.1).
		final String filename = "divergenceTestFairBody" + System.currentTimeMillis();
		final String absolutePath = writeFile(System.getProperty("java.io.tmpdir") + File.separator + filename,
				"---- MODULE " + filename + " ----\n" +
				"(* --fair algorithm A {\n" +
				"variables x = 0;\n" +
				"  { Check: x := 1; }\n" +
				"}\n" +
				"*)\n" +
				"EventuallyX == <> (x = 1)\n" +
				"====\n");

		assertEquals(0, trans.runMe(new String[] { "-nocfg", "-noold", absolutePath }));

		// Unmodified translated fair algorithm must not emit a divergence warning.
		final TestPrintStream cleanOut = new TestPrintStream();
		ToolIO.out = cleanOut;
		ToolIO.err = cleanOut;
		SANY.SANYmain(new String[] { absolutePath });
		cleanOut.assertSubstring("Semantic processing of module " + filename);
		cleanOut.assertNoSubstring("has changed since its last translation.");

		// Editing the fair algorithm body without re-translating must emit a warning.
		final Path path = Paths.get(absolutePath);
		final String translated = Files.readString(path, StandardCharsets.UTF_8);
		Files.writeString(path, translated.replace("x := 1;", "x := 2;"), StandardCharsets.UTF_8);

		final TestPrintStream divergedOut = new TestPrintStream();
		ToolIO.out = divergedOut;
		ToolIO.err = divergedOut;
		SANY.SANYmain(new String[] { absolutePath });
		divergedOut.assertSubstring("Semantic processing of module " + filename);
		divergedOut.assertSubstring(String.format(
				"The PlusCal algorithm in module %s has changed since its last translation.",
				filename));
	}

	@Test
	public void divergenceTestFairAlgorithmMigratedChecksum() throws IOException {
		// Regression test for https://github.com/tlaplus/tlaplus/issues/1541 (case 1.1,
		// Generate.DO_IT checksum migration branch in trans.performTranslation).
		final String filename = "divergenceTestFairMigrate" + System.currentTimeMillis();
		final List<String> lines = Arrays.asList(
				"---- MODULE " + filename + " ----",
				"(* --fair algorithm A {",
				"variables x = 0;",
				"  { Check: x := 1; }",
				"}",
				"*)",
				"\\* BEGIN TRANSLATION",
				"\\* END TRANSLATION",
				"====");

		PcalParams.resetParams();
		final List<String> translatedLines = trans.performTranslation(lines, new ValidationCallBack() {
			@Override
			public boolean shouldCancel() {
				return false;
			}

			@Override
			public Generate shouldGenerate() {
				return Generate.DO_IT;
			}
		});
		assertNotNull(translatedLines);

		final String content = String.join("\n", translatedLines) + "\n";
		final String absolutePath = writeFile(System.getProperty("java.io.tmpdir") + File.separator + filename,
				content);

		// Unmodified migrated translation must validate cleanly.
		final TestPrintStream cleanOut = new TestPrintStream();
		ToolIO.out = cleanOut;
		ToolIO.err = cleanOut;
		SANY.SANYmain(new String[] { absolutePath });
		cleanOut.assertSubstring("Semantic processing of module " + filename);
		cleanOut.assertNoSubstring("has changed since its last translation.");

		// Editing the fair algorithm body must trigger divergence.
		final Path path = Paths.get(absolutePath);
		Files.writeString(path, content.replace("x := 1;", "x := 2;"), StandardCharsets.UTF_8);

		final TestPrintStream divergedOut = new TestPrintStream();
		ToolIO.out = divergedOut;
		ToolIO.err = divergedOut;
		SANY.SANYmain(new String[] { absolutePath });
		divergedOut.assertSubstring("Semantic processing of module " + filename);
		divergedOut.assertSubstring(String.format(
				"The PlusCal algorithm in module %s has changed since its last translation.",
				filename));
	}

	@Test
	public void divergenceTestInstancedModule() throws Exception {
		// Regression test for https://github.com/tlaplus/tlaplus/issues/1541 (case 4.1).
		final Path tempDir = Files.createTempDirectory("divergenceInstance");
		tempDir.toFile().deleteOnExit();

		final Path targetPath = tempDir.resolve("Target.tla");
		final Path rootPath = tempDir.resolve("Root.tla");
		targetPath.toFile().deleteOnExit();
		rootPath.toFile().deleteOnExit();

		Files.writeString(targetPath,
				"---- MODULE Target ----\n" +
				"EXTENDS Naturals\n" +
				"(* --algorithm Target {\n" +
				"variables x = 0;\n" +
				"fair process (P = 1) {\n" +
				"L:\n" +
				"  x := 1;\n" +
				"}\n" +
				"} *)\n" +
				"EventuallyX == <> (x = 1)\n" +
				"====\n", StandardCharsets.UTF_8);

		Files.writeString(rootPath,
				"---- MODULE Root ----\n" +
				"VARIABLES x, pc\n" +
				"INSTANCE Target WITH x <- x, pc <- pc\n" +
				"RootSpec == Spec\n" +
				"RootProperty == EventuallyX\n" +
				"====\n", StandardCharsets.UTF_8);

		assertEquals(0, trans.runMe(new String[] { "-nocfg", "-noold", targetPath.toString() }));

		// Unmodified translated instanced module must not emit a warning.
		final SimpleFilenameToStream resolver = new SimpleFilenameToStream(tempDir.toString());
		final SpecObj cleanSpec = new SpecObj(rootPath.toString(), resolver);
		assertEquals(SanyExitCode.OK,
				SANY.parse(cleanSpec, rootPath.toString(), new SilentSanyOutput(), SanySettings.defaultSettings()));
		assertEquals(0, cleanSpec.parseErrors.getWarningDetails().size());

		// Modifying the instanced module's PlusCal source without re-translating must emit a warning.
		final String translatedTarget = Files.readString(targetPath, StandardCharsets.UTF_8);
		Files.writeString(targetPath, translatedTarget.replace("fair process (P = 1)", "process (P = 1)"),
				StandardCharsets.UTF_8);

		final SpecObj divergedSpec = new SpecObj(rootPath.toString(), resolver);
		assertEquals(SanyExitCode.OK,
				SANY.parse(divergedSpec, rootPath.toString(), new SilentSanyOutput(), SanySettings.defaultSettings()));
		assertEquals(1, divergedSpec.parseErrors.getWarningDetails().size());
		assertEquals(ErrorCode.PLUSCAL_ALGORITHM_CHANGED_SINCE_LAST_TRANSLATION,
				divergedSpec.parseErrors.getWarningDetails().get(0).getCode());
		assertEquals("The PlusCal algorithm in module Target has changed since its last translation.",
				divergedSpec.parseErrors.getWarningDetails().get(0).getMessage());

		// Disabling PlusCal translation validation must suppress warnings for instanced modules too.
		final SpecObj skippedSpec = new SpecObj(rootPath.toString(), resolver);
		assertEquals(SanyExitCode.OK,
				SANY.parse(skippedSpec, rootPath.toString(), new SilentSanyOutput(), SanySettings.validAstSettings()));
		assertEquals(0, skippedSpec.parseErrors.getWarningDetails().size());

		// Modifying only the generated TLA+ translation in the instanced module must emit a TLA+ divergence warning.
		Files.writeString(targetPath, translatedTarget.replace("x' = [x EXCEPT ![self] = 1]", "x' = 2")
				.replace("x' = 1", "x' = 2"), StandardCharsets.UTF_8);

		final SpecObj tlaDivergedSpec = new SpecObj(rootPath.toString(), resolver);
		assertEquals(SanyExitCode.OK, SANY.parse(tlaDivergedSpec, rootPath.toString(), new SilentSanyOutput(),
				SanySettings.defaultSettings()));
		assertEquals(1, tlaDivergedSpec.parseErrors.getWarningDetails().size());
		assertEquals(ErrorCode.PLUSCAL_TRANSLATION_CHANGED_SINCE_LAST_TRANSLATION,
				tlaDivergedSpec.parseErrors.getWarningDetails().get(0).getCode());
		assertEquals("The TLA+ translation in module Target has changed since its last translation.",
				tlaDivergedSpec.parseErrors.getWarningDetails().get(0).getMessage());
	}

	@Test
	public void divergenceTestMultipleAndTransitiveInstance() throws Exception {
		// Verify named/repeated INSTANCE, transitive INSTANCE -> INSTANCE, and diamond EXTENDS + INSTANCE
		// all validate cleanly and emit a single warning.
		final Path tempDir = Files.createTempDirectory("divergenceTransitiveInstance");
		tempDir.toFile().deleteOnExit();

		final Path leafPath = tempDir.resolve("Leaf.tla");
		final Path midPath = tempDir.resolve("Mid.tla");
		final Path outerPath = tempDir.resolve("Outer.tla");
		final Path extPath = tempDir.resolve("Ext.tla");
		final Path rootPath = tempDir.resolve("Root.tla");
		leafPath.toFile().deleteOnExit();
		midPath.toFile().deleteOnExit();
		outerPath.toFile().deleteOnExit();
		extPath.toFile().deleteOnExit();
		rootPath.toFile().deleteOnExit();

		Files.writeString(leafPath,
				"---- MODULE Leaf ----\n" +
				"(* --algorithm Leaf {\n" +
				"variables x = 0;\n" +
				"  { L: x := 1; }\n" +
				"} *)\n" +
				"====\n", StandardCharsets.UTF_8);

		Files.writeString(midPath,
				"---- MODULE Mid ----\n" +
				"VARIABLES x, pc\n" +
				"I1 == INSTANCE Leaf WITH x <- x, pc <- pc\n" +
				"I2 == INSTANCE Leaf WITH x <- x, pc <- pc\n" +
				"====\n", StandardCharsets.UTF_8);

		Files.writeString(outerPath,
				"---- MODULE Outer ----\n" +
				"VARIABLES x, pc\n" +
				"M == INSTANCE Mid WITH x <- x, pc <- pc\n" +
				"====\n", StandardCharsets.UTF_8);

		Files.writeString(extPath,
				"---- MODULE Ext ----\n" +
				"EXTENDS Leaf\n" +
				"====\n", StandardCharsets.UTF_8);

		Files.writeString(rootPath,
				"---- MODULE Root ----\n" +
				"EXTENDS Ext\n" +
				"M == INSTANCE Mid WITH x <- x, pc <- pc\n" +
				"====\n", StandardCharsets.UTF_8);

		assertEquals(0, trans.runMe(new String[] { "-nocfg", "-noold", leafPath.toString() }));

		final String translatedLeaf = Files.readString(leafPath, StandardCharsets.UTF_8);
		Files.writeString(leafPath, translatedLeaf.replace("x := 1;", "x := 2;"), StandardCharsets.UTF_8);

		// Transitive INSTANCE -> repeated named INSTANCE without an EXTENDS path.
		final SimpleFilenameToStream resolver = new SimpleFilenameToStream(tempDir.toString());
		final SpecObj instSpec = new SpecObj(outerPath.toString(), resolver);
		assertEquals(SanyExitCode.OK,
				SANY.parse(instSpec, outerPath.toString(), new SilentSanyOutput(), SanySettings.defaultSettings()));
		assertEquals(1, instSpec.parseErrors.getWarningDetails().size());
		assertEquals(ErrorCode.PLUSCAL_ALGORITHM_CHANGED_SINCE_LAST_TRANSLATION,
				instSpec.parseErrors.getWarningDetails().get(0).getCode());
		assertEquals("The PlusCal algorithm in module Leaf has changed since its last translation.",
				instSpec.parseErrors.getWarningDetails().get(0).getMessage());

		// Diamond EXTENDS + transitive INSTANCE reaching the same stale module.
		final SpecObj diamondSpec = new SpecObj(rootPath.toString(), resolver);
		assertEquals(SanyExitCode.OK,
				SANY.parse(diamondSpec, rootPath.toString(), new SilentSanyOutput(), SanySettings.defaultSettings()));
		assertEquals(1, diamondSpec.parseErrors.getWarningDetails().size());
		assertEquals(ErrorCode.PLUSCAL_ALGORITHM_CHANGED_SINCE_LAST_TRANSLATION,
				diamondSpec.parseErrors.getWarningDetails().get(0).getCode());
		assertEquals("The PlusCal algorithm in module Leaf has changed since its last translation.",
				diamondSpec.parseErrors.getWarningDetails().get(0).getMessage());
	}
}
