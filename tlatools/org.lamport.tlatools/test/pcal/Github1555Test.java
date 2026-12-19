package pcal;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import java.util.ArrayList;
import java.util.List;

import org.junit.Test;

import tlc2.output.EC;

/**
 * Reproducer for <a href="https://github.com/tlaplus/tlaplus/issues/1555">GitHub issue #1555</a>.
 * The right-hand side of {@code x := TRUE /\ FALSE} spans two lines. PlusCal
 * translated it without parentheses to {@code x' = TRUE /\ FALSE}, which
 * disables the first branch of the either. TLC reported success. It should
 * report that {@code Inv} is violated.
 */
public class Github1555Test extends PCalModelCheckerTestCase {

    public Github1555Test() {
        super("Github1555", "pcal", EC.ExitStatus.VIOLATION_SAFETY);
    }

    @Test
    public void testSpec() {
        assertTrue(recorder.recordedWithStringValue(EC.TLC_INIT_GENERATED1, "1"));
        assertTrue(recorder.recordedWithStringValue(EC.TLC_INVARIANT_VIOLATED_BEHAVIOR, "Inv"));
        assertTrue(recorder.recorded(EC.TLC_FINISHED));
        assertFalse(recorder.recorded(EC.GENERAL));

        assertTrue(recorder.recorded(EC.TLC_STATE_PRINT2));
        final List<String> expectedTrace = new ArrayList<String>(2);
        expectedTrace.add("/\\ x = TRUE\n/\\ pc = \"Choose\"");
        expectedTrace.add("/\\ x = FALSE\n/\\ pc = \"Done\"");
        assertTraceWith(recorder.getRecords(EC.TLC_STATE_PRINT2), expectedTrace);
    }
}
