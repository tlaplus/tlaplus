package tlc2.tool.impl;

import java.io.IOException;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;

import tla2sany.semantic.SemanticNode;
import tlc2.tool.Action;
import tlc2.tool.TLCState;
import tlc2.util.BitVector;
import tlc2.util.IStateWriter;

/**
 * An {@link IStateWriter} that records the fingerprint of every reachable,
 * in-model state instead of writing it to a file. Installed via
 * {@code -dump class,tlc2.tool.impl.StateFingerprintCollector}.
 *
 * <p>Fingerprints are TLC's own state fingerprints, so they already respect
 * {@code SYMMETRY} (canonical representative) and {@code VIEW}. Comparing the
 * fingerprint set of a mutant with that of the unmutated spec gives a sound
 * (modulo 64-bit collisions) bounded classification of a surviving mutant:
 * <ul>
 *   <li>no new states and none missing: <em>state-equivalent</em> — no state
 *       invariant can ever distinguish it from the original;</li>
 *   <li>no new states, some missing: <em>behaviour-restricting</em> — every state
 *       invariant the original satisfies also holds, so invariants are blind to
 *       it by construction;</li>
 *   <li>new states: the mutant reaches states the original cannot, yet no checked
 *       invariant failed — an oracle-gap candidate.</li>
 * </ul>
 *
 * <p>TLC instantiates the writer reflectively with a no-arg constructor, so the
 * collected set is exposed through a static field that the mutation engine
 * resets before each run. Runs are sequential, so a single slot suffices.
 */
public final class StateFingerprintCollector implements IStateWriter {

    private static volatile Set<Long> current = ConcurrentHashMap.newKeySet();

    /** Discard previously collected fingerprints; call before each TLC run. */
    public static void reset() {
        current = ConcurrentHashMap.newKeySet();
    }

    /** Fingerprints collected since the last {@link #reset()}. */
    public static Set<Long> collected() {
        return current;
    }

    public StateFingerprintCollector() {
    }

    private static void add(TLCState s) {
        if (s != null) current.add(s.fingerPrint());
    }

    private void addSucc(TLCState successor, short flags) {
        // Only states TLC has not seen before: each distinct state is recorded
        // exactly once (as an initial state or as its first discovery), which keeps
        // the per-transition overhead to a flag test.
        if (!isSet(flags, IsNotInModel) && !isSet(flags, IsSeen)) add(successor);
    }

    @Override public void writeState(TLCState state) { add(state); }

    @Override public void writeState(TLCState state, TLCState successor, short stateFlags) {
        addSucc(successor, stateFlags);
    }

    @Override public void writeState(TLCState state, TLCState successor, short stateFlags, Action action) {
        addSucc(successor, stateFlags);
    }

    @Override public void writeState(TLCState state, TLCState successor, short stateFlags, Action action,
            SemanticNode pred) {
        addSucc(successor, stateFlags);
    }

    @Override public void writeState(TLCState state, TLCState successor, short stateFlags,
            Visualization visualization) {
        if (visualization != Visualization.STUTTERING) addSucc(successor, stateFlags);
    }

    @Override public void writeState(TLCState state, TLCState successor, BitVector actionChecks, int from,
            int length, short stateFlags) {
        addSucc(successor, stateFlags);
    }

    @Override public void writeState(TLCState state, TLCState successor, BitVector actionChecks, int from,
            int length, short stateFlags, Visualization visualization) {
        if (visualization != Visualization.STUTTERING) addSucc(successor, stateFlags);
    }

    @Override public void close() { }

    @Override public String getDumpFileName() { return "<fingerprint-collector>"; }

    @Override public boolean isNoop() { return false; }

    @Override public boolean isDot() { return false; }

    @Override public boolean isConstrained() { return false; }

    @Override public void snapshot() throws IOException { }
}
