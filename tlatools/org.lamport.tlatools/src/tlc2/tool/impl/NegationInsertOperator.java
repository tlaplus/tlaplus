package tlc2.tool.impl;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Hashtable;
import java.util.List;

import tla2sany.explorer.ExploreNode;
import tla2sany.explorer.ExplorerVisitor;
import tla2sany.modanalyzer.SpecObj;
import tla2sany.semantic.ExprOrOpArgNode;
import tla2sany.semantic.ModuleNode;
import tla2sany.semantic.OpApplNode;
import tla2sany.st.Location;
import tla2sany.st.TreeNode;
import tlc2.tool.ToolGlobals;
import util.UniqueString;

/**
 * COI (Conditional Operator Insertion) mutation operator: wraps a
 * boolean-valued sub-expression {@code P} in a negation, producing {@code ~P}.
 *
 * <p>Unlike the swap operators (which change the operator token on an existing
 * {@link OpApplNode} via {@code resetOperator}), COI is structural: it inserts a
 * new {@code \lnot} application node into the AST. To keep the inserted negation
 * well-typed without static type information, sites are restricted to the direct
 * operands of the boolean connectives {@code \land}, {@code \lor}, {@code =>},
 * {@code \equiv} (and their list forms {@code $ConjList} / {@code $DisjList}).
 * Every operand of such a connective is itself boolean-valued, so negating it
 * yields a well-typed mutant rather than a type error.
 *
 * <p>The new {@code \lnot} node is built with SANY's builtin constructor
 * ({@link OpApplNode#OpApplNode(UniqueString, ExprOrOpArgNode[], TreeNode, ModuleNode)}),
 * which resolves the {@code \lnot} operator from the global built-in context, and
 * spliced into the parent's operand array via {@link OpApplNode#setArgs}.
 */
public class NegationInsertOperator implements MutationOperator, SpecTransformer {

    /** AST operator names whose direct operands are boolean-valued COI targets. */
    private static final List<UniqueString> CONNECTIVES = Arrays.asList(
            ToolGlobals.OP_land, ToolGlobals.OP_lor,
            ToolGlobals.OP_implies, ToolGlobals.OP_equiv,
            UniqueString.uniqueStringOf("$ConjList"),
            UniqueString.uniqueStringOf("$DisjList"));

    @Override
    public String name() {
        return "COI(P\u2192~P)";
    }

    // =========================================================================
    // MutationOperator
    // =========================================================================

    @Override
    public List<Mutation> enumerate(ModuleNode rootModule) {
        List<Site> sites = findSites(rootModule);
        if (sites.isEmpty()) return Collections.emptyList();
        int[] ordinals = SiteOrder.lineOrdinals(sites, site -> site.location);
        List<Mutation> mutations = new ArrayList<>(sites.size());
        for (int i = 0; i < sites.size(); i++) {
            mutations.add(new NegationMutation(i, ordinals[i], sites.get(i).location));
        }
        return mutations;
    }

    // =========================================================================
    // SpecTransformer (bulk — negate every site at once)
    // =========================================================================

    @Override
    public void transform(SpecObj specObj, ModuleNode rootModule) {
        for (Site site : findSites(rootModule)) {
            wrap(site, rootModule);
        }
    }

    // =========================================================================
    // Internal helpers
    // =========================================================================

    /**
     * Walk the AST and collect every (connective, operand-index) pair whose
     * operand lives in the root module, sorted by source position
     * (see {@link SiteOrder}).
     */
    List<Site> findSites(ModuleNode rootModule) {
        final String rootName = rootModule.getName().toString();
        final List<Site> sites = new ArrayList<>();
        rootModule.walkGraph(new Hashtable<>(), new ExplorerVisitor<Void>() {
            @Override
            public void preVisit(ExploreNode node) {
                if (!(node instanceof OpApplNode)) return;
                OpApplNode parent = (OpApplNode) node;
                if (parent.getOperator() == null
                        || !CONNECTIVES.contains(parent.getOperator().getName())) return;
                ExprOrOpArgNode[] operands = parent.getArgs();
                if (operands == null) return;
                for (int j = 0; j < operands.length; j++) {
                    ExprOrOpArgNode operand = operands[j];
                    if (operand == null || operand.getTreeNode() == null) continue;
                    Location loc = operand.getTreeNode().getLocation();
                    if (loc == null || !rootName.equals(loc.source())) continue;
                    sites.add(new Site(parent, j, loc));
                }
            }
        });
        SiteOrder.sortBySource(sites, site -> site.location);
        return sites;
    }

    /** Wrap the operand identified by {@code site} in a fresh {@code \lnot} node. */
    private static void wrap(Site site, ModuleNode rootModule) {
        ExprOrOpArgNode[] operands = site.parent.getArgs();
        if (site.index >= operands.length) return;
        ExprOrOpArgNode target = operands[site.index];
        TreeNode stn = target.getTreeNode();
        OpApplNode negated = new OpApplNode(
                ToolGlobals.OP_lnot,
                new ExprOrOpArgNode[]{target},
                stn, rootModule);
        ExprOrOpArgNode[] replacement = operands.clone();
        replacement[site.index] = negated;
        site.parent.setArgs(replacement);
    }

    /** A single COI target: one operand slot of one boolean connective. */
    static final class Site {
        final OpApplNode parent;
        final int index;
        final Location location;

        Site(OpApplNode parent, int index, Location location) {
            this.parent = parent;
            this.index = index;
            this.location = location;
        }
    }

    // =========================================================================
    // Inner class: single-site Mutation
    // =========================================================================

    final class NegationMutation implements Mutation {

        /** Position in the source-sorted site list of the same file; used to re-find the node. */
        private final int listIndex;
        /** Ordinal among this operator's sites on the same line; the reported key index. */
        private final int siteIndex;
        private final Location location;

        NegationMutation(int listIndex, int siteIndex, Location location) {
            this.listIndex = listIndex;
            this.siteIndex = siteIndex;
            this.location = location;
        }

        @Override
        public void apply(ModuleNode rootModule) {
            List<Site> sites = findSites(rootModule);
            if (listIndex >= sites.size()) {
                throw new IllegalStateException(
                        "Site " + listIndex + " out of range; fresh parse found "
                        + sites.size() + " site(s) for " + name());
            }
            wrap(sites.get(listIndex), rootModule);
        }

        @Override
        public String describe() {
            String loc = location != null
                    ? "at line " + location.beginLine()
                    : "(unknown location)";
            return String.format("%s %s [index %d]", name(), loc, siteIndex);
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
