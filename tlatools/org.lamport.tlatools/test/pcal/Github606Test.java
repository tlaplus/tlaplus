package pcal;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import org.junit.Test;

import tlc2.output.EC;

/**
 * The example of <a href="https://github.com/tlaplus/tlaplus/issues/606">GitHub issue #606</a>.
 * It has the same cause as {@link Github1562Test}, but the procedures are called
 * by a set of processes, so the parameter has a {@code self} subscript.
 */
public class Github606Test extends PCalModelCheckerTestCase {

    public Github606Test() {
        super("Github606", "pcal");
    }

    @Test
    public void testSpec() {
        assertTrue(recorder.recordedWithStringValue(EC.TLC_INIT_GENERATED1, "1"));
        assertTrue(recorder.recorded(EC.TLC_FINISHED));
        assertFalse(recorder.recorded(EC.GENERAL));
        assertTrue(recorder.recordedWithStringValues(EC.TLC_STATS, "86", "49", "0"));
        assertTrue(recorder.recordedWithStringValue(EC.TLC_SEARCH_DEPTH, "13"));

        assertZeroUncovered();
    }
}
