package tlc2.tool.impl;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.Hashtable;
import java.util.List;
import java.util.Map;

import tla2sany.explorer.ExploreNode;
import tla2sany.explorer.ExplorerVisitor;
import tla2sany.modanalyzer.SpecObj;
import tla2sany.semantic.Context;
import tla2sany.semantic.ModuleNode;
import tla2sany.semantic.OpApplNode;
import tla2sany.semantic.OpDefNode;
import tla2sany.semantic.SymbolNode;
import tla2sany.st.Location;
import util.UniqueString;

/**
 * Swaps {@code \lor} (disjunction) and {@code \land} (conjunction) in a TLA+
 * specification.
 *
 * <p>Implements both interfaces:
 * <ul>
 *   <li>{@link SpecTransformer} — applies the swap at <em>every</em> matching
 *       site in one pass; used by the existing {@code --swap-op} single-run mode.</li>
 *   <li>{@link MutationOperator} — enumerates one {@link Mutation} per matching
 *       site so that a {@link tlc2.tool.MutationEngine} can test each site
 *       independently.</li>
 * </ul>
 *
 * <p>Text-level edits ({@link #collectEdits}) are also supported so that
 * {@code --dump-transformed} produces a correctly rewritten source file.
 */
public class LorLandSwapOperator implements SpecTransformer, MutationOperator {

    /**
     * Canonical operator name → textual forms that may appear in TLA+ source.
     * E.g. {@code \lor} can be written as {@code \/} or {@code \lor}.
     */
    private static final Map<String, String[]> OPERATOR_TEXT_FORMS = new HashMap<>();
    static {
        OPERATOR_TEXT_FORMS.put("\\lor",  new String[]{ "\\/", "\\lor" });
        OPERATOR_TEXT_FORMS.put("\\land", new String[]{ "/\\", "\\land" });
    }

    private final UniqueString sourceOpName;
    private final UniqueString targetOpName;

    /**
     * @param sourceOpName the operator to replace (e.g. {@code "\\lor"})
     * @param targetOpName the operator to substitute (e.g. {@code "\\land"})
     */
    public LorLandSwapOperator(UniqueString sourceOpName, UniqueString targetOpName) {
        this.sourceOpName = sourceOpName;
        this.targetOpName = targetOpName;
    }

    // =========================================================================
    // SpecTransformer — apply the swap at all matching sites in one pass
    // =========================================================================

    @Override
    public void transform(SpecObj specObj, ModuleNode rootModule) {
        OpDefNode targetOpDef = lookupTargetOp();
        for (OpApplNode node : findMatchingSites(rootModule)) {
            node.resetOperator(targetOpDef);
        }
    }

    @Override
    public List<TextEdit> collectEdits(ModuleNode rootModule, List<String> lines) {
        List<TextEdit> all = new ArrayList<>();
        for (OpApplNode node : findMatchingSites(rootModule)) {
            all.addAll(collectEditsForNode(node, lines));
        }
        return all;
    }

    // =========================================================================
    // MutationOperator — enumerate one Mutation per matching site
    // =========================================================================

    @Override
    public List<Mutation> enumerate(ModuleNode rootModule) {
        List<OpApplNode> sites = findMatchingSites(rootModule);
        int[] ordinals = SiteOrder.lineOrdinals(sites, n -> n.getTreeNode().getLocation());
        List<Mutation> mutations = new ArrayList<>(sites.size());
        for (int i = 0; i < sites.size(); i++) {
            mutations.add(new LorLandSwapMutation(i, ordinals[i], sites.get(i).getTreeNode().getLocation()));
        }
        return mutations;
    }

    @Override
    public String name() {
        return String.format("LorLandSwap(%s\u2192%s)", sourceOpName, targetOpName);
    }

    // =========================================================================
    // Internal helpers shared by both modes
    // =========================================================================

    /**
     * Walk the AST and return all {@link OpApplNode}s whose operator matches
     * {@link #sourceOpName} (including the bulleted list forms {@code $DisjList}
     * and {@code $ConjList}).
     *
     * <p>The walk order is deterministic for a given parsed module, which
     * guarantees that per-site indices are stable across fresh re-parses of the
     * same source file.
     */
    List<OpApplNode> findMatchingSites(ModuleNode rootModule) {
        final List<UniqueString> sourceNames = sourceAstNames();
        final String rootName = rootModule.getName().toString();
        final List<OpApplNode> sites = new ArrayList<>();
        rootModule.walkGraph(new Hashtable<>(), new ExplorerVisitor<Void>() {
            @Override
            public void preVisit(ExploreNode node) {
                if (node instanceof OpApplNode) {
                    OpApplNode opAppl = (OpApplNode) node;
                    if (!sourceNames.contains(opAppl.getOperator().getName())) return;
                    // Exclude nodes in imported/extended modules.
                    if (opAppl.getTreeNode() == null) return;
                    Location loc = opAppl.getTreeNode().getLocation();
                    if (loc == null || !rootName.equals(loc.source())) return;
                    sites.add(opAppl);
                }
            }
        });
        SiteOrder.sortBySource(sites, n -> n.getTreeNode().getLocation());
        return sites;
    }

    /**
     * Collect text-level edits to replace the source operator text within the
     * source range of a single {@link OpApplNode}.
     */
    List<TextEdit> collectEditsForNode(OpApplNode node, List<String> lines) {
        if (node.getTreeNode() == null) return Collections.emptyList();
        Location loc = node.getTreeNode().getLocation();
        if (loc == null) return Collections.emptyList();

        String src = sourceOpName.toString();
        String tgt = targetOpName.toString();
        String[] sourceForms = OPERATOR_TEXT_FORMS.getOrDefault(src, new String[]{ src });
        String[] targetForms = OPERATOR_TEXT_FORMS.getOrDefault(tgt, new String[]{ tgt });

        Map<String, String> formMapping = new HashMap<>();
        for (int i = 0; i < sourceForms.length; i++) {
            formMapping.put(sourceForms[i], i < targetForms.length ? targetForms[i] : targetForms[0]);
        }

        // Bound the scan to the node's own column span so operator text elsewhere
        // on the begin/end lines is not mis-edited. Columns are 1-based in SANY
        // Locations. A disjunction/conjunction list node legitimately contains
        // several operator tokens (one per junct), so all in-span occurrences of
        // this node's operator are replaced.
        List<TextEdit> edits = new ArrayList<>();
        for (int lineIdx = loc.beginLine(); lineIdx <= loc.endLine() && lineIdx <= lines.size(); lineIdx++) {
            String line = lines.get(lineIdx - 1);
            int from   = (lineIdx == loc.beginLine()) ? Math.max(0, Math.min(loc.beginColumn() - 1, line.length())) : 0;
            int toExcl = (lineIdx == loc.endLine())   ? Math.min(line.length(), loc.endColumn()) : line.length();
            for (String sourceForm : sourceForms) {
                int col = line.indexOf(sourceForm, from);
                while (col >= 0 && col + sourceForm.length() <= toExcl) {
                    edits.add(new TextEdit(lineIdx, col, sourceForm, formMapping.get(sourceForm)));
                    col = line.indexOf(sourceForm, col + 1);
                }
            }
        }
        return edits;
    }

    /** Resolve the target operator's {@link OpDefNode} from the global context. */
    private OpDefNode lookupTargetOp() {
        SymbolNode sym = Context.getGlobalContext().getSymbol(targetOpName);
        if (sym == null) {
            throw new IllegalArgumentException(
                    "Target operator '" + targetOpName + "' not found in global context");
        }
        if (!(sym instanceof OpDefNode)) {
            throw new IllegalArgumentException(
                    "Target operator '" + targetOpName + "' is not an OpDefNode");
        }
        return (OpDefNode) sym;
    }

    /**
     * Returns the AST operator names that correspond to {@link #sourceOpName},
     * including the bulleted list variants ({@code $DisjList}/{@code $ConjList}).
     */
    private List<UniqueString> sourceAstNames() {
        List<UniqueString> names = new ArrayList<>();
        names.add(sourceOpName);
        if ("\\lor".equals(sourceOpName.toString()))  names.add(UniqueString.uniqueStringOf("$DisjList"));
        if ("\\land".equals(sourceOpName.toString())) names.add(UniqueString.uniqueStringOf("$ConjList"));
        return names;
    }

    // =========================================================================
    // Inner class: single-site Mutation
    // =========================================================================

    /**
     * A single-site mutation that swaps the operator at one specific
     * {@link OpApplNode}, identified by its stable index in the enumeration
     * order of the enclosing {@link LorLandSwapOperator}.
     */
    private class LorLandSwapMutation implements Mutation {

        /** Position in the source-sorted site list of the same file; used to re-find the node. */
        private final int listIndex;
        /** Ordinal among this operator's sites on the same line; the reported key index. */
        private final int siteIndex;

        /** Location at enumeration time, used for {@link #describe()}. */
        private final Location location;

        LorLandSwapMutation(int listIndex, int siteIndex, Location location) {
            this.listIndex = listIndex;
            this.siteIndex = siteIndex;
            this.location  = location;
        }

        /**
         * Re-enumerates matching sites in the freshly parsed {@code rootModule}
         * and applies the operator swap to the site at {@link #listIndex}.
         *
         * <p>Re-enumeration is necessary because this instance was created from
         * an earlier parse; the {@code rootModule} passed here is a new object
         * from a TLC-internal re-parse of the same source file.
         */
        @Override
        public void apply(ModuleNode rootModule) {
            List<OpApplNode> sites = findMatchingSites(rootModule);
            if (listIndex >= sites.size()) {
                throw new IllegalStateException(
                        "Site " + listIndex + " out of range; fresh parse found "
                        + sites.size() + " site(s) for " + name());
            }
            sites.get(listIndex).resetOperator(lookupTargetOp());
        }

        @Override
        public List<SpecTransformer.TextEdit> collectEdits(ModuleNode rootModule, List<String> lines) {
            List<OpApplNode> sites = findMatchingSites(rootModule);
            if (listIndex >= sites.size()) return Collections.emptyList();
            return collectEditsForNode(sites.get(listIndex), lines);
        }

        @Override
        public String describe() {
            String locStr = location != null
                    ? "line " + location.beginLine()
                    : "unknown location";
            return String.format("LorLandSwap %s\u2192%s at %s [index %d]",
                    sourceOpName, targetOpName, locStr, siteIndex);
        }

        @Override
        public int line() {
            return location != null ? location.beginLine() : -1;
        }

        @Override
        public int siteIndex() {
            return siteIndex;
        }

        @Override
        public Location location() {
            return location;
        }
    }
}
