package pcal;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import org.junit.Test;

import tlc2.output.EC;

/**
 * <a href="https://github.com/tlaplus/tlaplus/issues/1555">GitHub issue #1555</a>
 * for a variable declaration. The initial value {@code TRUE /\ FALSE} spans two
 * lines. PlusCal translated it without parentheses to {@code x = TRUE /\ FALSE},
 * which leaves {@code Init} without initial states. It should be {@code x = FALSE},
 * which violates {@code Inv}.
 */
public class Github1555InitTest extends PCalModelCheckerTestCase {

    public Github1555InitTest() {
        super("Github1555Init", "pcal", EC.ExitStatus.VIOLATION_SAFETY);
    }

    @Test
    public void testSpec() {
        assertTrue(recorder.recordedWithStringValues(EC.TLC_INVARIANT_VIOLATED_INITIAL, "Inv",
                "/\\ x = FALSE\n/\\ pc = \"Lbl\"\n"));
        assertTrue(recorder.recorded(EC.TLC_FINISHED));
        assertFalse(recorder.recorded(EC.GENERAL));
    }
}
