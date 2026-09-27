package tlc2.tool;

import static org.junit.Assert.assertEquals;

import org.junit.Test;

import tlc2.output.EC;
import tlc2.tool.impl.MutationResult.Outcome;

/**
 * Unit tests for {@link MutationEngine#classify(int)} — the outcome classifier
 * that decides whether a per-mutant TLC run counts as {@code KILLED},
 * {@code SURVIVED}, or {@code ERROR}.
 *
 * <p>This is the classifier fixed in the 2026-09-27 oracle correction: a mutant
 * is {@code KILLED} only on a genuine {@code VIOLATION_*} status, never on a
 * mere evaluation/config/parse failure. Regressions here silently re-inflate the
 * mutation score with false-positive kills, so the mapping is pinned down
 * exhaustively across the four exit-status bands.
 */
public class MutationEngineClassifyTest {

    @Test
    public void noErrorSurvives() {
        assertEquals(Outcome.SURVIVED, MutationEngine.classify(EC.NO_ERROR));
    }

    @Test
    public void assumptionViolationIsKilled() {
        assertEquals(Outcome.KILLED, MutationEngine.classify(EC.TLC_ASSUMPTION_FALSE));
    }

    @Test
    public void invariantViolationIsKilled() {
        assertEquals(Outcome.KILLED, MutationEngine.classify(EC.TLC_INVARIANT_VIOLATED_INITIAL));
        assertEquals(Outcome.KILLED, MutationEngine.classify(EC.TLC_INVARIANT_VIOLATED_BEHAVIOR));
    }

    @Test
    public void deadlockIsKilled() {
        assertEquals(Outcome.KILLED, MutationEngine.classify(EC.TLC_DEADLOCK_REACHED));
    }

    @Test
    public void integerTooBigIsError() {
        // A numeric-literal mutation on dead code overflows -> inevaluable, not a
        // genuine property violation. Must NOT be counted as a kill.
        assertEquals(Outcome.ERROR, MutationEngine.classify(EC.TLC_INTEGER_TOO_BIG));
    }

    @Test
    public void generalFailureIsError() {
        assertEquals(Outcome.ERROR, MutationEngine.classify(EC.GENERAL));
    }
}
