package tlc2.tool.impl;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertNull;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

import org.junit.Test;

import tlc2.value.impl.FcnRcdValue;
import tlc2.value.impl.IntValue;
import tlc2.value.impl.RecordValue;
import tlc2.value.impl.SetEnumValue;
import tlc2.value.impl.StringValue;
import tlc2.value.impl.TupleValue;
import tlc2.value.impl.Value;
import util.UniqueString;

/**
 * Path semantics of {@link OutcomeProjection#prune}: a path keeps the subtree
 * below it, {@code *} matches any function/sequence key, record fields are
 * selected by name, and a path that cannot descend selects nothing. The
 * symmetry handling is validated end to end against the FDR pilot.
 */
public class OutcomeProjectionTest {

    private static List<List<String>> paths(String... ps) {
        List<List<String>> out = new ArrayList<>();
        for (String p : ps) out.add(Arrays.asList(p.split("\\.")));
        return out;
    }

    private static RecordValue rec(String[] names, Value... vals) {
        UniqueString[] us = new UniqueString[names.length];
        for (int i = 0; i < names.length; i++) us[i] = UniqueString.uniqueStringOf(names[i]);
        return new RecordValue(us, vals, false);
    }

    /** [vote |-> "yes", decision |-> "commit", sent |-> TRUE-ish int 1] */
    private static RecordValue participant(String vote, String decision, int sent) {
        return rec(new String[] {"vote", "decision", "sent"},
                new StringValue(vote), new StringValue(decision), IntValue.gen(sent));
    }

    @Test
    public void emptyTailKeepsWholeValue() {
        Value v = participant("yes", "commit", 1);
        List<List<String>> exhausted = new ArrayList<>();
        exhausted.add(new ArrayList<>());
        assertEquals(v, OutcomeProjection.prune(v, exhausted));
    }

    @Test
    public void starOverSequenceSelectsFieldOfEveryElement() {
        Value v = new TupleValue(participant("yes", "commit", 1), participant("no", "abort", 0));
        Value got = OutcomeProjection.prune(v, paths("*.decision"));
        Value expected = new FcnRcdValue(new Value[] {IntValue.gen(1), IntValue.gen(2)},
                new Value[] {rec(new String[] {"decision"}, new StringValue("commit")),
                             rec(new String[] {"decision"}, new StringValue("abort"))}, false);
        assertEquals(0, expected.compareTo(got));
    }

    @Test
    public void bookkeepingOnlyDifferenceDisappears() {
        Value a = new TupleValue(participant("yes", "commit", 1));
        Value b = new TupleValue(participant("yes", "commit", 0));
        List<List<String>> p = paths("*.vote", "*.decision");
        assertEquals(0, OutcomeProjection.prune(a, p).compareTo(OutcomeProjection.prune(b, p)));
    }

    @Test
    public void specificKeySelectsOnlyThatElement() {
        Value v = new TupleValue(new Value[] {IntValue.gen(7), IntValue.gen(8), IntValue.gen(9)});
        Value got = OutcomeProjection.prune(v, paths("2"));
        Value expected = new FcnRcdValue(new Value[] {IntValue.gen(2)}, new Value[] {IntValue.gen(8)}, false);
        assertEquals(0, expected.compareTo(got));
    }

    @Test
    public void pathThatCannotDescendSelectsNothing() {
        Value set = new SetEnumValue(new Value[] {IntValue.gen(1), IntValue.gen(2)}, false);
        assertNull(OutcomeProjection.prune(set, paths("*.x")));
        assertNull(OutcomeProjection.prune(participant("yes", "commit", 1), paths("missing")));
    }
}
