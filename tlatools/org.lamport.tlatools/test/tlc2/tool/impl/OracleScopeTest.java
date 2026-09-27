package tlc2.tool.impl;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;

import org.junit.BeforeClass;
import org.junit.Test;

import tla2sany.drivers.SANY;
import tla2sany.modanalyzer.SpecObj;
import tla2sany.output.SilentSanyOutput;
import tla2sany.semantic.ModuleNode;
import tla2sany.semantic.OpDefNode;
import util.SimpleFilenameToStream;
import util.UniqueString;

/**
 * Unit tests for {@link OracleScope} and {@link EquivalentMutantFilter} — the
 * two static reachability analyses that scope a mutation campaign.
 *
 * <p>Both are exercised against one small subject module so their duality is
 * explicit: {@code OracleScope} keeps exactly the definitions reachable from the
 * config's {@code INVARIANT}/{@code PROPERTY}, while {@code EquivalentMutantFilter}
 * marks as dead everything <em>not</em> reachable from any checked formula (plus
 * bare {@code THEOREM}s). Line numbers are queried from the parsed AST rather
 * than hard-coded, so the tests survive edits to the subject text.
 */
public class OracleScopeTest {

    private static final String MODULE = "OScopeSubject";

    private static final String SPEC =
            "---- MODULE OScopeSubject ----\n" +
            "EXTENDS Naturals\n" +
            "VARIABLE x\n" +
            "Init == x = 0\n" +
            "Next == x' = (x + 1) % 3\n" +
            "Helper == x + 1\n" +
            "Inv == /\\ x >= 0\n" +
            "       /\\ x < Helper + 1\n" +
            "Unused == x * 99\n" +
            "THEOREM Init => TRUE\n" +
            "====\n";

    private static final String CFG =
            "INIT Init\n" +
            "NEXT Next\n" +
            "INVARIANT Inv\n";

    private static ModuleNode rootModule;
    private static ModelConfig config;

    @BeforeClass
    @SuppressWarnings("deprecation") // SANY.frontEndMain(SpecObj, String, SanyOutput)
    public static void parse() throws Exception {
        Path dir = Files.createTempDirectory("oraclescope");
        dir.toFile().deleteOnExit();
        Path tla = dir.resolve(MODULE + ".tla");
        Path cfg = dir.resolve(MODULE + ".cfg");
        Files.write(tla, SPEC.getBytes(StandardCharsets.UTF_8));
        Files.write(cfg, CFG.getBytes(StandardCharsets.UTF_8));
        tla.toFile().deleteOnExit();
        cfg.toFile().deleteOnExit();

        SimpleFilenameToStream resolver = new SimpleFilenameToStream(dir.toString());
        SpecObj specObj = new SpecObj(MODULE, resolver);
        SANY.frontEndMain(specObj, MODULE, new SilentSanyOutput());
        if (!specObj.parseErrors.isSuccess() || !specObj.semanticErrors.isSuccess()) {
            throw new IllegalStateException("subject module failed to parse");
        }
        rootModule = specObj.getExternalModuleTable()
                .getModuleNode(UniqueString.uniqueStringOf(MODULE));

        config = new ModelConfig(MODULE + ".cfg", new SimpleFilenameToStream(dir.toString()));
        config.parse();
    }

    private static int lineOf(String opName) {
        OpDefNode d = rootModule.getOpDef(opName);
        return d.getTreeNode().getLocation().beginLine();
    }

    private static int theoremLine() {
        return rootModule.getTheorems()[0].getTreeNode().getLocation().beginLine();
    }

    // ---- OracleScope: keep only invariant/property-reachable definitions -----

    @Test
    public void oracleScopeKeepsInvariantAndItsHelper() {
        OracleScope scope = new OracleScope(rootModule, config);
        assertTrue("invariant is in scope", scope.inScope(lineOf("Inv")));
        assertTrue("helper reached from invariant is in scope", scope.inScope(lineOf("Helper")));
        assertEquals("scope = {Inv, Helper}", 2, scope.oracleDefCount());
    }

    @Test
    public void oracleScopeExcludesSystemModel() {
        OracleScope scope = new OracleScope(rootModule, config);
        assertFalse("Init is not part of the checked oracle", scope.inScope(lineOf("Init")));
        assertFalse("Next is not part of the checked oracle", scope.inScope(lineOf("Next")));
        assertFalse("unused def is not part of the checked oracle", scope.inScope(lineOf("Unused")));
    }

    // ---- EquivalentMutantFilter: mark only genuinely dead code as dead --------

    @Test
    public void filterKeepsReachableDefinitions() {
        EquivalentMutantFilter filter = new EquivalentMutantFilter(rootModule, config);
        assertFalse("Init is reachable from INIT", filter.isDead(lineOf("Init")));
        assertFalse("Next is reachable from NEXT", filter.isDead(lineOf("Next")));
        assertFalse("Inv is reachable from INVARIANT", filter.isDead(lineOf("Inv")));
        assertFalse("Helper is reached transitively from Inv", filter.isDead(lineOf("Helper")));
    }

    @Test
    public void filterMarksUnreachableDefAndTheoremDead() {
        EquivalentMutantFilter filter = new EquivalentMutantFilter(rootModule, config);
        assertTrue("Unused is unreachable from the oracle", filter.isDead(lineOf("Unused")));
        assertTrue("bare THEOREM is never checked by TLC", filter.isDead(theoremLine()));
        assertEquals("one dead user definition (Unused)", 1, filter.deadDefCount());
        assertEquals("one dead theorem", 1, filter.deadTheoremCount());
    }
}
