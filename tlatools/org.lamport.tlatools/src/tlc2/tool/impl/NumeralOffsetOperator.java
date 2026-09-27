package tlc2.tool.impl;

import java.lang.reflect.Field;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Hashtable;
import java.util.List;

import tla2sany.explorer.ExploreNode;
import tla2sany.explorer.ExplorerVisitor;
import tla2sany.modanalyzer.SpecObj;
import tla2sany.semantic.ModuleNode;
import tla2sany.semantic.NumeralNode;
import tla2sany.st.Location;

/**
 * LVR (Literal Value Replacement) mutation operator for integer literals.
 *
 * <p>Each instance mutates every integer literal found in the specification by
 * the configured {@link #delta} (either {@code +1} or {@code -1}).  For a
 * delta of {@code -1}, literals with value {@code 0} are skipped (to avoid
 * producing {@code -1} where only natural numbers are valid).
 *
 * <p>Mutation is applied in-place on the live SANY {@link NumeralNode} using
 * reflection to write the {@code private int value} and {@code private
 * BigInteger bigValue} fields, because SANY provides no public setter.
 */
public class NumeralOffsetOperator implements MutationOperator, SpecTransformer {

    // Resolved once at class-load time to avoid repeated reflection lookups.
    private static final Field VALUE_FIELD;
    private static final Field BIG_VALUE_FIELD;

    static {
        try {
            VALUE_FIELD = NumeralNode.class.getDeclaredField("value");
            VALUE_FIELD.setAccessible(true);
            BIG_VALUE_FIELD = NumeralNode.class.getDeclaredField("bigValue");
            BIG_VALUE_FIELD.setAccessible(true);
        } catch (NoSuchFieldException e) {
            throw new ExceptionInInitializerError(
                    "NumeralNode field layout changed — update NumeralOffsetOperator: " + e.getMessage());
        }
    }

    /** {@code +1} variant. */
    public static NumeralOffsetOperator increment() {
        return new NumeralOffsetOperator(+1);
    }

    /** {@code -1} variant (skips literals that equal 0). */
    public static NumeralOffsetOperator decrement() {
        return new NumeralOffsetOperator(-1);
    }

    // -------------------------------------------------------------------------

    private final int delta;

    private NumeralOffsetOperator(int delta) {
        if (delta != 1 && delta != -1) throw new IllegalArgumentException("delta must be +1 or -1");
        this.delta = delta;
    }

    @Override
    public String name() {
        return delta > 0 ? "LVR(n\u2192n+1)" : "LVR(n\u2192n-1)";
    }

    // =========================================================================
    // MutationOperator
    // =========================================================================

    @Override
    public List<Mutation> enumerate(ModuleNode rootModule) {
        List<NumeralNode> sites = findMatchingSites(rootModule);
        if (sites.isEmpty()) return Collections.emptyList();
        List<Mutation> mutations = new ArrayList<>(sites.size());
        for (int i = 0; i < sites.size(); i++) {
            NumeralNode site = sites.get(i);
            Location loc = site.getTreeNode() != null ? site.getTreeNode().getLocation() : null;
            mutations.add(new NumeralMutation(i, site.val(), delta, loc));
        }
        return mutations;
    }

    // =========================================================================
    // SpecTransformer (bulk — all sites at once)
    // =========================================================================

    @Override
    public void transform(SpecObj specObj, ModuleNode rootModule) {
        for (NumeralNode node : findMatchingSites(rootModule)) {
            applyOffset(node, delta);
        }
    }

    // =========================================================================
    // Internal helpers
    // =========================================================================

    /**
     * Walk the AST and collect all {@link NumeralNode}s that are valid targets
     * for the configured delta (skip value==0 when delta==-1).
     *
     * <p>Only nodes whose source location matches the root module are included;
     * literals inside imported standard modules (Integers, Sequences, etc.)
     * are excluded.
     */
    List<NumeralNode> findMatchingSites(ModuleNode rootModule) {
        final String rootName = rootModule.getName().toString();
        final List<NumeralNode> sites = new ArrayList<>();
        rootModule.walkGraph(new Hashtable<>(), new ExplorerVisitor<Void>() {
            @Override
            public void preVisit(ExploreNode node) {
                if (node instanceof NumeralNode) {
                    NumeralNode nn = (NumeralNode) node;
                    // Exclude literals in imported/extended standard modules.
                    if (nn.getTreeNode() == null) return;
                    Location loc = nn.getTreeNode().getLocation();
                    if (loc == null || !rootName.equals(loc.source())) return;
                    if (delta > 0 || nn.val() != 0) {
                        sites.add(nn);
                    }
                }
            }
        });
        return sites;
    }

    /**
     * Mutate a {@link NumeralNode}'s value in place using reflection.
     *
     * @param node  the node to modify
     * @param delta {@code +1} or {@code -1}
     */
    static void applyOffset(NumeralNode node, int delta) {
        int newValue = node.val() + delta;
        try {
            VALUE_FIELD.setInt(node, newValue);
            BIG_VALUE_FIELD.set(node, BigInteger.valueOf(newValue));
        } catch (IllegalAccessException e) {
            throw new RuntimeException("Cannot mutate NumeralNode via reflection: " + e.getMessage(), e);
        }
    }

    // =========================================================================
    // Inner class: single-site Mutation
    // =========================================================================

    /**
     * A single-site mutation that changes the integer literal at one specific
     * {@link NumeralNode}, identified by its stable index in the enumeration
     * order of the enclosing {@link NumeralOffsetOperator}.
     */
    final class NumeralMutation implements Mutation {

        private final int siteIndex;
        private final int originalValue;
        private final int delta;
        private final Location location;

        NumeralMutation(int siteIndex, int originalValue, int delta, Location location) {
            this.siteIndex = siteIndex;
            this.originalValue = originalValue;
            this.delta = delta;
            this.location = location;
        }

        @Override
        public void apply(ModuleNode rootModule) {
            List<NumeralNode> sites = findMatchingSites(rootModule);
            if (siteIndex >= sites.size()) {
                throw new IllegalStateException(
                        "Site index " + siteIndex + " out of range; fresh parse found "
                        + sites.size() + " site(s) for " + name());
            }
            applyOffset(sites.get(siteIndex), delta);
        }

        @Override
        public String describe() {
            int newVal = originalValue + delta;
            String loc = location != null
                    ? "at line " + location.beginLine()
                    : "(unknown location)";
            return String.format("%s %d\u2192%d %s [index %d]",
                    name(), originalValue, newVal, loc, siteIndex);
        }

        @Override
        public int line() {
            return location != null ? location.beginLine() : -1;
        }

        @Override
        public int siteIndex() {
            return siteIndex;
        }
    }
}
