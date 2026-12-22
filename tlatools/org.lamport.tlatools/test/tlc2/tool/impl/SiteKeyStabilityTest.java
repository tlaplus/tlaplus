package tlc2.tool.impl;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertTrue;

import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import org.junit.Test;

import tla2sany.drivers.SANY;
import tla2sany.modanalyzer.SpecObj;
import tla2sany.output.SilentSanyOutput;
import tla2sany.semantic.ModuleNode;
import tla2sany.st.Location;
import util.SimpleFilenameToStream;
import util.UniqueString;

/**
 * Site keys ({@code operator|line|index}) must survive appending definitions to
 * a spec, as the evaluation follow-up passes do (witness goals, larger-bound
 * properties). SANY walks definitions in Hashtable order, so walk-order indices
 * shifted when names were added; keys are now line-local ordinals in source order.
 */
public class SiteKeyStabilityTest {

    private static final String MODULE = "KeySubject";

    private static final String BODY =
            "EXTENDS Naturals, Sequences\n" +
            "CONSTANT N\n" +
            "VARIABLES x, y, log\n" +
            "vars == <<x, y, log>>\n" +
            "TypeOK == /\\ x \\in 0..N /\\ y \\in BOOLEAN /\\ log \\in Seq(0..N)\n" +
            "Init == x = 0 /\\ y = FALSE /\\ log = <<>>\n" +
            "Inc == /\\ x < N /\\ ~y /\\ x' = x + 1 /\\ UNCHANGED <<y, log>>\n" +
            "Flip == \\/ y /\\ y' = FALSE /\\ UNCHANGED <<x, log>>\n" +
            "        \\/ ~y /\\ x # 2 /\\ y' = TRUE /\\ UNCHANGED <<x, log>>\n" +
            "Push == /\\ Len(log) < 2 /\\ log' = Append(log, x) /\\ UNCHANGED <<x, y>>\n" +
            "Drop == /\\ log # <<>> /\\ log' = Tail(log) /\\ UNCHANGED <<x, y>>\n" +
            "Next == Inc \\/ Flip \\/ Push \\/ Drop\n" +
            "Spec == Init /\\ [][Next]_vars\n" +
            "Bounded == \\A i \\in DOMAIN log : log[i] <= N\n" +
            "SomeBig == \\E i \\in DOMAIN log : log[i] >= 1\n" +
            "Mixed == (x * 2 - 1 > 0) => (x \\div 2 >= 0 /\\ x % 2 \\in {0, 1})\n" +
            "Sets == ({x} \\cup {1}) \\cap ({2} \\ {3}) = {}\n" +
            "Live == []<>(x = 0) /\\ <>[](y = TRUE)\n";

    private static String spec(String extra) {
        return "---- MODULE " + MODULE + " ----\n" + BODY + extra + "====\n";
    }

    /** Definitions appended at the end, like evaluate.py's spec_copy_with_defs. */
    private static String appended() {
        StringBuilder sb = new StringBuilder();
        for (int k = 0; k < 40; k++) {
            sb.append("MTWitness_").append(k).append(" == ~(\\E i \\in DOMAIN log : log[i] = ")
              .append(k % 3).append(" /\\ x # ").append(k).append(") \\/ y = TRUE\n");
        }
        return sb.toString();
    }

    @SuppressWarnings("deprecation") // SANY.frontEndMain(SpecObj, String, SanyOutput)
    private static ModuleNode parse(String text) throws Exception {
        Path dir = Files.createTempDirectory("sitekeys");
        dir.toFile().deleteOnExit();
        Path tla = dir.resolve(MODULE + ".tla");
        Files.write(tla, text.getBytes(StandardCharsets.UTF_8));
        tla.toFile().deleteOnExit();
        SpecObj specObj = new SpecObj(MODULE, new SimpleFilenameToStream(dir.toString()));
        SANY.frontEndMain(specObj, MODULE, new SilentSanyOutput());
        if (!specObj.parseErrors.isSuccess() || !specObj.semanticErrors.isSuccess()) {
            throw new IllegalStateException("subject module failed to parse");
        }
        return specObj.getExternalModuleTable().getModuleNode(UniqueString.uniqueStringOf(MODULE));
    }

    private static List<MutationOperator> allOperators() {
        List<MutationOperator> ops = new ArrayList<>(StandardMutationOperators.all());
        ops.add(NumeralOffsetOperator.increment());
        ops.add(NumeralOffsetOperator.decrement());
        ops.add(new NegationInsertOperator());
        return ops;
    }

    private static String key(MutationOperator op, Mutation m) {
        return op.name() + "|" + m.line() + "|" + m.siteIndex();
    }

    private static String span(Location l) {
        return l.beginLine() + ":" + l.beginColumn() + "-" + l.endLine() + ":" + l.endColumn();
    }

    @Test
    public void keysSurviveAppendedDefinitions() throws Exception {
        ModuleNode original = parse(spec(""));
        ModuleNode extended = parse(spec(appended()));
        int checked = 0;
        List<String> moved = new ArrayList<>();
        for (MutationOperator op : allOperators()) {
            Map<String, String> after = new HashMap<>();
            for (Mutation m : op.enumerate(extended)) after.put(key(op, m), span(m.location()));
            for (Mutation m : op.enumerate(original)) {
                String k = key(op, m);
                String expected = span(m.location());
                if (!expected.equals(after.get(k))) moved.add(k + " " + expected + " -> " + after.get(k));
                checked++;
            }
        }
        assertTrue("too few sites to be meaningful: " + checked, checked > 100);
        assertEquals("keys that moved: " + moved, 0, moved.size());
    }

    @Test
    public void keysAreUniqueAndLineLocal() throws Exception {
        ModuleNode root = parse(spec(""));
        for (MutationOperator op : allOperators()) {
            Map<String, String> seen = new HashMap<>();
            for (Mutation m : op.enumerate(root)) {
                String k = key(op, m);
                assertTrue("duplicate key " + k, seen.put(k, span(m.location())) == null);
                assertEquals("key line must be the site's line: " + k, m.location().beginLine(), m.line());
            }
        }
    }
}
