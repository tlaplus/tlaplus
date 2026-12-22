package tlc2.tool.impl;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.Hashtable;
import java.util.List;
import java.util.Map;

import tla2sany.explorer.ExploreNode;
import tla2sany.explorer.ExplorerVisitor;
import tla2sany.semantic.Context;
import tla2sany.semantic.ExprOrOpArgNode;
import tla2sany.semantic.ModuleNode;
import tla2sany.semantic.OpApplNode;
import tla2sany.semantic.OpDefNode;
import tla2sany.semantic.SymbolNode;
import tla2sany.st.Location;
import util.UniqueString;

/**
 * A configurable {@link MutationOperator} and {@link SpecTransformer} that
 * swaps one built-in TLA+ operator for another at every matching site.
 *
 * <p>Used for all simple operator-replacement mutation types:
 * <ul>
 *   <li><b>ROR</b> — Relational Operator Replacement ({@code =}↔{@code /=},
 *       {@code <}↔{@code \leq}, etc.)</li>
 *   <li><b>QOR</b> — Quantifier Operator Replacement
 *       ({@code \A}↔{@code \E})</li>
 *   <li><b>TOR</b> — Temporal Operator Replacement
 *       ({@code []}↔{@code <>})</li>
 *   <li><b>COR</b> — Conditional Operator Replacement
 *       ({@code =>}↔{@code \land}, {@code \equiv}↔{@code =>}, etc.)</li>
 *   <li><b>AOR</b> — Arithmetic Operator Replacement
 *       ({@code +}↔{@code -}, {@code *}↔{@code +})</li>
 * </ul>
 *
 * <p>Each instance represents a single directed swap (source → target). To
 * test both directions, register two instances with source/target swapped.
 *
 * <p>The site-index-based identity ensures stability across fresh re-parses of
 * the same source file (same as {@link LorLandSwapOperator}).
 */
public class GenericOpSwapOperator implements SpecTransformer, MutationOperator {

    private final String displayName;
    private final UniqueString sourceOp;
    private final UniqueString targetOp;
    /** Text forms of {@link #sourceOp} as they appear in .tla source. */
    private final String[] sourceForms;
    /** Corresponding target text forms (parallel array to {@link #sourceForms}). */
    private final String[] targetForms;
    /**
     * All AST operator names whose {@link OpApplNode}s count as source sites.
     * Always includes {@link #sourceOp}; may include extras like
     * {@code $DisjList} for {@code \lor}.
     */
    private final List<UniqueString> allSourceNames;

    /**
     * @param displayName  short operator-type name used in logs, e.g.
     *                     {@code "ROR(=→/=)"}
     * @param sourceOp     canonical AST name of the operator to replace
     * @param targetOp     canonical AST name of the replacement operator
     * @param sourceForms  text forms of {@code sourceOp} in TLA+ source, e.g.
     *                     {@code {"/=", "#", "\\neq"}}
     * @param targetForms  corresponding target text forms (parallel to
     *                     {@code sourceForms}); if shorter, last entry is reused
     * @param extraAstNames additional AST operator names that also count as
     *                     source sites (e.g. {@code $DisjList} for {@code \lor})
     */
    public GenericOpSwapOperator(String displayName,
                                  UniqueString sourceOp, UniqueString targetOp,
                                  String[] sourceForms, String[] targetForms,
                                  UniqueString... extraAstNames) {
        this.displayName = displayName;
        this.sourceOp    = sourceOp;
        this.targetOp    = targetOp;
        this.sourceForms = sourceForms;
        this.targetForms = targetForms;
        this.allSourceNames = new ArrayList<>();
        this.allSourceNames.add(sourceOp);
        for (UniqueString extra : extraAstNames) {
            this.allSourceNames.add(extra);
        }
    }

    // =========================================================================
    // SpecTransformer — apply the swap at all matching sites in one pass
    // =========================================================================

    @Override
    public void transform(tla2sany.modanalyzer.SpecObj specObj, ModuleNode rootModule) {
        OpDefNode targetOpDef = lookupTargetOp(rootModule);
        if (targetOpDef == null) return;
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
        // Skip entirely if the target operator is not in scope for this spec.
        if (lookupTargetOp(rootModule) == null) return Collections.emptyList();
        List<OpApplNode> sites = findMatchingSites(rootModule);
        int[] ordinals = SiteOrder.lineOrdinals(sites, n -> n.getTreeNode().getLocation());
        List<Mutation> mutations = new ArrayList<>(sites.size());
        for (int i = 0; i < sites.size(); i++) {
            mutations.add(new GenericMutation(i, ordinals[i], sites.get(i).getTreeNode().getLocation()));
        }
        return mutations;
    }

    @Override
    public String name() {
        return displayName;
    }

    // =========================================================================
    // Internal helpers shared by both modes
    // =========================================================================

    /**
     * Walk the AST and return all {@link OpApplNode}s whose operator matches
     * any name in {@link #allSourceNames}. Walk order is deterministic.
     *
     * <p>Only nodes whose source location matches the root module are included;
     * operator applications inside imported standard modules are excluded.
     */
    List<OpApplNode> findMatchingSites(ModuleNode rootModule) {
        final String rootName = rootModule.getName().toString();
        final List<OpApplNode> sites = new ArrayList<>();
        rootModule.walkGraph(new Hashtable<>(), new ExplorerVisitor<Void>() {
            @Override
            public void preVisit(ExploreNode node) {
                if (node instanceof OpApplNode) {
                    OpApplNode opAppl = (OpApplNode) node;
                    if (!allSourceNames.contains(opAppl.getOperator().getName())) return;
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
     * Collect text-level edits for a single {@link OpApplNode}: search the
     * source text within the node's location for each source form and replace
     * it with the corresponding target form.
     */
    List<TextEdit> collectEditsForNode(OpApplNode node, List<String> lines) {
        if (node.getTreeNode() == null) return Collections.emptyList();
        Location loc = node.getTreeNode().getLocation();
        if (loc == null) return Collections.emptyList();

        Map<String, String> formMapping = new HashMap<>();
        for (int i = 0; i < sourceForms.length; i++) {
            formMapping.put(sourceForms[i],
                    i < targetForms.length ? targetForms[i] : targetForms[targetForms.length - 1]);
        }

        // Restrict the text search to the window that actually contains this
        // node's operator token. For a binary infix application that window is
        // the gap between the two operands; confining the scan there prevents a
        // nested same-operator expression (e.g. the outer "\/" in "a \/ b \/ c")
        // from being mis-edited at an inner operator. Columns are 1-based in
        // SANY Locations; wBeginCol0 is a 0-based inclusive start and
        // wEndCol0Excl a 0-based exclusive end.
        int wBeginLine, wBeginCol0, wEndLine, wEndCol0Excl;
        Location l0 = null, l1 = null;
        ExprOrOpArgNode[] args = node.getArgs();
        if (args != null && args.length == 2
                && args[0] != null && args[1] != null
                && args[0].getTreeNode() != null && args[1].getTreeNode() != null) {
            l0 = args[0].getTreeNode().getLocation();
            l1 = args[1].getTreeNode().getLocation();
        }
        if (l0 != null && l1 != null) {
            wBeginLine = l0.endLine();    wBeginCol0   = l0.endColumn();
            wEndLine   = l1.beginLine();  wEndCol0Excl = l1.beginColumn() - 1;
        } else {
            wBeginLine = loc.beginLine();  wBeginCol0   = loc.beginColumn() - 1;
            wEndLine   = loc.endLine();    wEndCol0Excl = loc.endColumn();
        }

        List<TextEdit> edits = new ArrayList<>();
        for (int lineIdx = wBeginLine; lineIdx <= wEndLine && lineIdx <= lines.size(); lineIdx++) {
            String line = lines.get(lineIdx - 1);
            int from   = (lineIdx == wBeginLine) ? Math.max(0, Math.min(wBeginCol0, line.length())) : 0;
            int toExcl = (lineIdx == wEndLine)   ? Math.min(line.length(), wEndCol0Excl) : line.length();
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

    /**
     * Resolve the target operator's {@link OpDefNode}.  Checks the global
     * built-in context first; if not found, falls back to the module's own
     * context (which includes operators from {@code EXTENDS} and
     * {@code INSTANCE}).  Returns {@code null} when {@code rootModule} is
     * {@code null} and the operator is not a built-in.
     */
    private OpDefNode lookupTargetOp(ModuleNode rootModule) {
        SymbolNode sym = Context.getGlobalContext().getSymbol(targetOp);
        if (sym == null && rootModule != null) {
            sym = rootModule.getContext().getSymbol(targetOp);
        }
        if (sym == null) {
            return null;  // operator not in scope for this spec; callers skip gracefully
        }
        if (!(sym instanceof OpDefNode)) {
            return null;  // unexpected symbol kind; skip gracefully
        }
        return (OpDefNode) sym;
    }

    // =========================================================================
    // Inner class: single-site Mutation
    // =========================================================================

    /**
     * A single-site mutation that swaps the operator at the site identified
     * by its position in the source-sorted site list of the enclosing
     * {@link GenericOpSwapOperator}.
     */
    private class GenericMutation implements Mutation {

        /** Position in {@link #findMatchingSites} of the same file; used to re-find the node. */
        private final int listIndex;
        /** Ordinal among this operator's sites on the same line; the reported key index. */
        private final int siteIndex;
        private final Location location;

        GenericMutation(int listIndex, int siteIndex, Location location) {
            this.listIndex = listIndex;
            this.siteIndex = siteIndex;
            this.location  = location;
        }

        @Override
        public void apply(ModuleNode rootModule) {
            OpDefNode targetOpDef = lookupTargetOp(rootModule);
            if (targetOpDef == null) {
                throw new IllegalStateException(
                        "Target operator '" + targetOp + "' not in scope during apply()");
            }
            List<OpApplNode> sites = findMatchingSites(rootModule);
            if (listIndex >= sites.size()) {
                throw new IllegalStateException(
                        "Site " + listIndex + " out of range; fresh parse found "
                        + sites.size() + " site(s) for " + name());
            }
            sites.get(listIndex).resetOperator(targetOpDef);
        }

        @Override
        public List<SpecTransformer.TextEdit> collectEdits(ModuleNode rootModule,
                                                           List<String> lines) {
            List<OpApplNode> sites = findMatchingSites(rootModule);
            if (listIndex >= sites.size()) return Collections.emptyList();
            return collectEditsForNode(sites.get(listIndex), lines);
        }

        @Override
        public String describe() {
            String locStr = location != null
                    ? "line " + location.beginLine()
                    : "unknown location";
            return String.format("%s at %s [index %d]", displayName, locStr, siteIndex);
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
