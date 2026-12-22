package pcal;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import org.junit.Test;

import tlc2.output.EC;

/**
 * Reproducer for <a href="https://github.com/tlaplus/tlaplus/issues/1562">GitHub issue #1562</a>.
 * PlusCal translated {@code call P(); return;} in procedure {@code Q} without
 * restoring {@code Q}'s parameter {@code b}. The outer call of {@code Q}
 * resumed with the argument of the inner call.
 */
public class Github1562Test extends PCalModelCheckerTestCase {

    public Github1562Test() {
        super("Github1562", "pcal");
    }

    @Test
    public void testSpec() {
        assertTrue(recorder.recordedWithStringValue(EC.TLC_INIT_GENERATED1, "1"));
        assertTrue(recorder.recorded(EC.TLC_FINISHED));
        assertFalse(recorder.recorded(EC.GENERAL));
        assertTrue(recorder.recordedWithStringValues(EC.TLC_STATS, "9", "8", "0"));
        assertTrue(recorder.recordedWithStringValue(EC.TLC_SEARCH_DEPTH, "8"));

        assertZeroUncovered();
    }
}
