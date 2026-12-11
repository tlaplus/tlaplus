/*******************************************************************************
 * Copyright (c) 2026 The Linux Foundation. All rights reserved.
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
 ******************************************************************************/
package tla2sany.xml;

import java.io.ByteArrayInputStream;
import java.io.File;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import javax.xml.parsers.DocumentBuilderFactory;

import org.junit.Assert;
import org.junit.Test;
import org.w3c.dom.Document;
import org.w3c.dom.Element;
import org.w3c.dom.NodeList;

import tla2sany.semantic.ExternalModuleTable;

/**
 * Tests that {@link XMLExporter} exports the comments following a definition,
 * where TLAPS reads a backend pragma like (*{ by (prover:"smt3") }*).
 */
public class TestPostCommentsXMLExport {

	private static final String BASE_DIR = System.getProperty("basedir", System.getProperty("user.dir", "."));
	private static final String TEST_MODEL = "test-model" + File.separator;
	private static final String BASE_PATH = System.getProperty("basepath", BASE_DIR + File.separator + TEST_MODEL);

	@Test
	public void test() throws Exception {
		final ExternalModuleTable emt = XMLExporter.parseSpec(BASE_PATH + "PostComments.tla");
		// Not offline, so the output is validated against the schema
		final String output = XMLExporter.specToXMLString(emt, false, false, false, false);
		final Document doc = DocumentBuilderFactory.newInstance().newDocumentBuilder()
				.parse(new ByteArrayInputStream(output.getBytes(StandardCharsets.UTF_8)));

		final Map<String, List<String>> postComments = new HashMap<>();
		final NodeList ops = doc.getElementsByTagName("UserDefinedOpKind");
		for (int i = 0; i < ops.getLength(); i++) {
			final Element op = (Element) ops.item(i);
			final String name = op.getElementsByTagName("uniquename").item(0).getTextContent();
			final List<String> comments = new ArrayList<>();
			// The body of an operator holds no UserDefinedOpKind, so these are its own
			final NodeList cs = op.getElementsByTagName("comment");
			for (int j = 0; j < cs.getLength(); j++) {
				comments.add(cs.item(j).getTextContent());
			}
			postComments.put(name, comments);
		}

		Assert.assertEquals(List.of("(*{ by (prover:\"zenon\") }*)"), postComments.get("P"));
		Assert.assertEquals(List.of("(*{ by (prover:\"zenon\") }*)"), postComments.get("Pragma"));
		Assert.assertEquals(List.of("(*{ by (prover:\"smt3\"; timeout:@) }*)"), postComments.get("NextLine"));
		Assert.assertEquals(List.of("(* first *)", "\\* second", "(* third *)"), postComments.get("Several"));
		Assert.assertEquals(List.of("(* a (* b (* c *) *) d *)"), postComments.get("Nested"));
		Assert.assertEquals(List.of("(* function *)"), postComments.get("f"));
		Assert.assertEquals(List.of("(* in LET *)"), postComments.get("L"));
		Assert.assertEquals(List.of("(* last *)"), postComments.get("Last"));
		Assert.assertEquals(List.of(), postComments.get("Plain"));
		Assert.assertEquals(List.of(), postComments.get("Let"));
		// Inlined by INSTANCE
		Assert.assertEquals(List.of(), postComments.get("I!P"));
	}
}
