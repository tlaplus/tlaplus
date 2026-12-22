package tlc2.tool.impl;

import java.util.Comparator;
import java.util.List;
import java.util.function.Function;

import tla2sany.st.Location;

/**
 * Source-order numbering of mutation sites.
 *
 * <p>SANY's {@code ModuleNode.walkGraph} visits definitions in the iteration
 * order of a {@code Hashtable}, so adding definitions to a spec (e.g. witness
 * goals appended by the evaluation follow-up passes) can reorder the walk and
 * shift walk-order indices. Sites are therefore sorted by source position and
 * keyed by their ordinal among the operator's sites on the same line, which
 * edits elsewhere in the file cannot change.
 */
final class SiteOrder {

    private SiteOrder() {}

    static final Comparator<Location> BY_POSITION = Comparator
            .comparingInt(Location::beginLine)
            .thenComparingInt(Location::beginColumn)
            .thenComparingInt(Location::endLine)
            .thenComparingInt(Location::endColumn);

    /** Stable sort by source position; ties (same span) keep walk order. */
    static <T> void sortBySource(List<T> sites, Function<T, Location> location) {
        sites.sort(Comparator.comparing(location, BY_POSITION));
    }

    /** For a source-sorted list, each site's ordinal among the sites starting on its line. */
    static <T> int[] lineOrdinals(List<T> sorted, Function<T, Location> location) {
        int[] ordinals = new int[sorted.size()];
        for (int i = 0; i < sorted.size(); i++) {
            ordinals[i] = (i > 0 && location.apply(sorted.get(i - 1)).beginLine()
                    == location.apply(sorted.get(i)).beginLine()) ? ordinals[i - 1] + 1 : 0;
        }
        return ordinals;
    }
}
