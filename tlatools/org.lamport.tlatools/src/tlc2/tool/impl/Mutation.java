package tlc2.tool.impl;

import java.util.Collections;
import java.util.List;

import tla2sany.semantic.ModuleNode;
import tla2sany.st.Location;

/**
 * A single, targeted mutation of a parsed TLA+ specification.
 *
 * <p>Each {@code Mutation} instance represents one mutation site (e.g., a
 * specific {@code \lor} operator at a given location). When a
 * {@link MutationOperator} enumerates sites from a parsed module, it returns
 * one {@code Mutation} per site.
 *
 * <p>{@link #apply} is designed to be called against a <em>freshly parsed</em>
 * {@link ModuleNode}: implementations must re-locate the target site within
 * the fresh AST (e.g., by enumeration index) rather than holding a stale
 * reference from a previous parse.
 */
public interface Mutation {

    /**
     * Apply this mutation to the given freshly parsed module.
     *
     * <p>Implementations should locate the target site within {@code rootModule}
     * (e.g., by re-enumerating to a stable index) and mutate it in place.
     *
     * @param rootModule freshly parsed root module; modified in place
     */
    void apply(ModuleNode rootModule);

    /**
     * Collect text-level edits that represent this mutation in a source file
     * (used by {@code --dump-transformed}).
     *
     * <p>The default implementation returns no edits, which is correct when
     * file output is not needed.
     *
     * @param rootModule the parsed root module
     * @param lines      mutable copy of source lines (index 0 = line 1)
     * @return list of edits; never null
     */
    default List<SpecTransformer.TextEdit> collectEdits(ModuleNode rootModule, List<String> lines) {
        return Collections.emptyList();
    }

    /**
     * Returns a human-readable description of this mutation site, suitable for
     * progress reporting and result summaries.
     *
     * <p>Example: {@code "LorLandSwap \lor→\land at line 42 [index 3]"}
     */
    String describe();

    /**
     * Source line of this mutation site (1-based), or {@code -1} if unknown.
     * Used for structured (CSV) reporting.
     */
    default int line() {
        return -1;
    }

    /**
     * Stable enumeration index of this site within its operator, or {@code -1}
     * if not index-addressable. Used for structured (CSV) reporting.
     */
    default int siteIndex() {
        return -1;
    }

    /** Source location of this mutation site, or {@code null} if unknown. */
    default Location location() {
        return null;
    }
}
