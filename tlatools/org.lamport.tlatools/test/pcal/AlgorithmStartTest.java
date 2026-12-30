package pcal;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertTrue;

import org.junit.After;
import org.junit.Test;

public class AlgorithmStartTest extends PCalTest {
	@After
	public void resetParams() {
		PcalParams.resetParams();
	}

	@Test
	public void algorithmAfterPreambleTextUsesExplicitTranslationRegion() {
		String source = "Notes on this specification.\n"
				+ "--algorithm A\nvariable counter = 0;\nbegin counter := 1; end algorithm\n"
				+ "---- MODULE Sample ----\n\\* BEGIN TRANSLATION\n\\* END TRANSLATION\n====";
		Translator translator = new Translator(source, new String[] { "Sample.tla" });
		assertTrue(translator.translate(new ValidationCallBack.Noop()));
		assertEquals(1, translator.getMapping().algLine);
		assertTrue(translator.getOutput().contains("counter' = 1"));
	}

	@Test
	public void splitFairHeaderStartsAfterTabExpansion() {
		String source = "---- MODULE Sample ----\n(*\n\t--fair\nalgorithm A\n"
				+ "begin skip; end algorithm; *)\n====";
		Translator translator = new Translator(source, new String[] { "Sample.tla" });
		assertTrue(translator.translate(new ValidationCallBack.Noop()));
		assertEquals(2, translator.getMapping().algLine);
		assertEquals(14, translator.getMapping().algColumn);
		assertTrue(translator.getOutput().contains("WF_vars"));
	}
}
