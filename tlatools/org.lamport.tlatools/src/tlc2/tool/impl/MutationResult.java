package tlc2.tool.impl;

/**
 * The result of running TLC against a single mutant.
 *
 * <p>A mutation is <em>killed</em> if TLC detects a property violation in the
 * mutated specification, indicating the original spec's invariants are strong
 * enough to distinguish correct from mutated behaviour. A mutation
 * <em>survives</em> if TLC completes without finding any violation, which may
 * indicate a weak specification. An {@code ERROR} outcome means TLC itself
 * failed to complete normally (configuration error, crash, etc.).
 */
public class MutationResult {

    /** Possible outcomes of running TLC on a single mutant. */
    public enum Outcome {
        /** TLC found a property violation — the mutation was detected. */
        KILLED,
        /** TLC completed without finding any violation — potential weak spec. */
        SURVIVED,
        /** TLC exceeded the per-mutant time budget; outcome is inconclusive. */
        TIMEOUT,
        /** TLC failed to complete normally (config error, exception, etc.). */
        ERROR
    }

    /** The mutation that was tested. */
    public final Mutation mutation;

    /** The outcome of TLC model checking on the mutant. */
    public final Outcome outcome;

    /**
     * A short human-readable detail string: a success/failure note,
     * a TLC exit code, or an error message depending on outcome.
     */
    public final String details;

    public MutationResult(Mutation mutation, Outcome outcome, String details) {
        this.mutation = mutation;
        this.outcome = outcome;
        this.details = details;
    }

    @Override
    public String toString() {
        return String.format("[%-8s] %s  (%s)", outcome, mutation.describe(), details);
    }
}
