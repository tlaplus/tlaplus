package pcal;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import java.util.ArrayList;
import java.util.List;

import org.junit.Test;

import tlc2.output.EC;

/**
 * After expanding {@code Update(x)}, only the first tuple element in
 * {@code [Q!x EXCEPT !.x = <<x, Q!x>>]} needs {@code [self]}.
 * Subscripting either occurrence of {@code Q!x} hides the violation of {@code Inv}.
 */
public class Github1542Test extends PCalModelCheckerTestCase {

    public Github1542Test() {
        super("Github1542", "pcal", EC.ExitStatus.VIOLATION_SAFETY);
    }

    @Test
    public void testSpec() {
        assertTrue(recorder.recordedWithStringValue(EC.TLC_INIT_GENERATED1, "1"));
        assertTrue(recorder.recordedWithStringValue(EC.TLC_INVARIANT_VIOLATED_BEHAVIOR, "Inv"));
        assertTrue(recorder.recorded(EC.TLC_FINISHED));
        assertFalse(recorder.recorded(EC.GENERAL));
        assertTrue(recorder.recordedWithStringValues(EC.TLC_STATS, "3", "3", "0"));
        assertTrue(recorder.recordedWithStringValue(EC.TLC_SEARCH_DEPTH, "3"));

        final List<String> expectedTrace = new ArrayList<String>(3);
        expectedTrace.add("/\\ result = <<>>\n"
                + "/\\ x = [p |-> FALSE]\n"
                + "/\\ pc = [p |-> \"Start\", r |-> \"Check\"]\n"
                + "/\\ x_ = [r |-> 1]");
        expectedTrace.add("/\\ result = <<2, 1>>\n"
                + "/\\ x = [p |-> FALSE]\n"
                + "/\\ pc = [p |-> \"Start\", r |-> \"Done\"]\n"
                + "/\\ x_ = [r |-> 2]");
        expectedTrace.add("/\\ result = <<2, 1>>\n"
                + "/\\ x = [p |-> [x |-> <<FALSE, [x |-> TRUE, p |-> [x |-> TRUE]]>>, p |-> [x |-> TRUE]]]\n"
                + "/\\ pc = [p |-> \"Done\", r |-> \"Done\"]\n"
                + "/\\ x_ = [r |-> 2]");
        assertTraceWith(recorder.getRecords(EC.TLC_STATE_PRINT2), expectedTrace);
    }
}
