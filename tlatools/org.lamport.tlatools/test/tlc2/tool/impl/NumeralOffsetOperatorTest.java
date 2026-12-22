package tlc2.tool.impl;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertNull;
import static org.junit.Assert.assertTrue;

import org.junit.Test;

import tla2sany.semantic.NumeralNode;

/**
 * Regression test for {@link NumeralOffsetOperator#applyOffset}: a mutated
 * int-range numeral must keep {@code bigVal() == null}. SANY/TLC read a
 * non-null {@code bigVal()} as "too big for an int", so setting it made every
 * numeric LVR mutant abort with TLC_INTEGER_TOO_BIG.
 */
public class NumeralOffsetOperatorTest {

    @Test
    public void incrementKeepsIntRepresentation() throws Exception {
        NumeralNode n = new NumeralNode("0", null, null);
        NumeralOffsetOperator.applyOffset(n, +1);
        assertEquals(1, n.val());
        assertNull(n.bigVal());
        assertTrue(n.useVal());
    }

    @Test
    public void decrementKeepsIntRepresentation() throws Exception {
        NumeralNode n = new NumeralNode("3", null, null);
        NumeralOffsetOperator.applyOffset(n, -1);
        assertEquals(2, n.val());
        assertNull(n.bigVal());
        assertTrue(n.useVal());
    }
}
