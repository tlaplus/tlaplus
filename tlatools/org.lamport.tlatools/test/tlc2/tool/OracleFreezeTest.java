package tlc2.tool;

import static org.junit.Assert.assertEquals;

import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import org.junit.Test;

import tlc2.tool.impl.NumeralOffsetOperator;

/**
 * A definition used by both the behaviour and the invariant ({@code Bound}) must be
 * mutated in the system only: {@code Bound == 3 -> 4} lets {@code x} reach 4, which
 * the original invariant {@code x <= 3} catches. Mutated in place, the invariant
 * moves along ({@code x <= 4}) and the mutant survives.
 */
public class OracleFreezeTest {

    private static final String SPEC =
            "---- MODULE FreezeSubject ----\n" +
            "EXTENDS Naturals\n" +
            "VARIABLE x\n" +
            "Bound == 3\n" +
            "Init == x = 0\n" +
            "Next == x < Bound /\\ x' = x + 1\n" +
            "Inv == /\\ x <= Bound\n" +
            "       /\\ x >= 0\n" +
            "====\n";
    private static final String CFG =
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    /** Rows of the campaign CSV keyed by "line|index". */
    private static Map<String, Map<String, String>> campaign(boolean freeze) throws Exception {
        Path dir = Files.createTempDirectory("freeze");
        Path tla = dir.resolve("FreezeSubject.tla");
        Path cfg = dir.resolve("FreezeSubject.cfg");
        Path csv = dir.resolve("out.csv");
        Files.write(tla, SPEC.getBytes(StandardCharsets.UTF_8));
        Files.write(cfg, CFG.getBytes(StandardCharsets.UTF_8));
        MutationEngine engine = new MutationEngine(tla.toString(),
                new String[] { "-config", cfg.toString(), "-workers", "1", tla.toString() },
                Arrays.asList(NumeralOffsetOperator.increment()), false, csv, 0L);
        engine.setFreezeOracle(freeze);
        String userDir = util.ToolIO.getUserDir();
        engine.run();
        // Runs of the frozen variant must not leave the module resolver pointing at it.
        assertEquals(userDir, util.ToolIO.getUserDir());
        List<String> lines = Files.readAllLines(csv, StandardCharsets.UTF_8);
        List<String> header = Arrays.asList(lines.get(0).split(",", -1));
        Map<String, Map<String, String>> rows = new HashMap<>();
        for (String l : lines.subList(1, lines.size())) {
            List<String> f = new ArrayList<>(Arrays.asList(l.split(",", -1)));
            Map<String, String> row = new HashMap<>();
            for (int i = 0; i < header.size(); i++) row.put(header.get(i), f.get(i));
            rows.put(row.get("line") + "|" + row.get("index"), row);
        }
        return rows;
    }

    @Test
    public void sharedMutantIsJudgedAgainstTheOriginalInvariant() throws Exception {
        Map<String, String> frozen = campaign(true).get("4|0");
        assertEquals("KILLED", frozen.get("outcome"));
        assertEquals("true", frozen.get("frozen"));
        assertEquals("Inv", frozen.get("violated")); // reported under the original name

        Map<String, String> inPlace = campaign(false).get("4|0");
        assertEquals("SURVIVED", inPlace.get("outcome"));
        assertEquals("false", inPlace.get("frozen"));
    }

    @Test
    public void unsharedMutantsRunInPlace() throws Exception {
        // x + 1 -> x + 2 in Next: not reachable from the invariant; x reaches 4 either way.
        Map<String, String> frozen = campaign(true).get("6|0");
        Map<String, String> inPlace = campaign(false).get("6|0");
        assertEquals("false", frozen.get("shared"));
        assertEquals("false", frozen.get("frozen"));
        assertEquals("KILLED", frozen.get("outcome"));
        assertEquals(inPlace.get("outcome"), frozen.get("outcome"));
        assertEquals(inPlace.get("distinct_states"), frozen.get("distinct_states"));
    }
}
