package tlc2.tool.impl;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.Hashtable;
import java.util.List;
import java.util.Set;

import tla2sany.explorer.ExploreNode;
import tla2sany.explorer.ExplorerVisitor;
import tla2sany.semantic.ModuleNode;
import tla2sany.semantic.OpApplNode;
import tla2sany.semantic.OpArgNode;
import tla2sany.semantic.OpDefNode;
import tla2sany.semantic.SemanticNode;
import tla2sany.semantic.SymbolNode;
import tla2sany.st.Location;
import tlc2.util.Vect;

/**
 * Computes the source lines belonging to the <em>checked oracle</em> — the
 * transitive closure of definitions reachable from the {@code INVARIANT} and
 * {@code PROPERTY} formulas named in the model {@code .cfg}.
 *
 * <p>This is the dual of {@link EquivalentMutantFilter}. Where that filter
 * removes sites TLC never evaluates, {@code OracleScope} keeps <em>only</em> the
 * sites that make up the specification's stated correctness claims. Restricting
 * a mutation campaign to this scope turns the campaign into an
 * <b>oracle-mutation</b> run: instead of perturbing the system model and asking
 * whether the oracle notices, it perturbs the oracle and asks whether the
 * <em>unmodified</em> system model still satisfies it.
 *
 * <p><b>Roots.</b> Only {@code INVARIANTS} and {@code PROPERTIES} seed the scope.
 * {@code SPECIFICATION}/{@code INIT}/{@code NEXT}, constraints, and constant
 * overrides are deliberately excluded so the campaign mutates the correctness
 * claims rather than the transition system. Note that a refinement property such
 * as {@code Impl!Spec} transitively references the implementation's
 * {@code Init}/{@code Next}; those definitions are then in scope by design, since
 * they are part of what the property asserts.
 *
 * <p><b>Over-approximation.</b> Like the sibling filter this is deliberately
 * conservative: {@code walkGraph} does not descend from an operator application
 * into the applied operator's definition body, so the scope is grown with an
 * explicit worklist BFS. Adding a definition we are unsure about only widens the
 * scope; it never drops a genuine oracle site.
 */
public final class OracleScope {

    /** Inclusive [beginLine, endLine] ranges of oracle (invariant/property) definitions. */
    private final List<int[]> oracleRanges = new ArrayList<>();
    private int oracleDefCount;

    public OracleScope(ModuleNode rootModule, ModelConfig config) {
        build(rootModule, config);
    }

    /**
     * @return {@code true} if a mutation at the given 1-based source line falls
     *         inside a definition reachable from the config's invariants or
     *         properties.
     */
    public boolean inScope(int line) {
        if (line < 0) return false;
        for (int[] r : oracleRanges) {
            if (line >= r[0] && line <= r[1]) return true;
        }
        return false;
    }

    /** Number of distinct oracle definitions whose line ranges are in scope. */
    public int oracleDefCount() { return oracleDefCount; }

    // -------------------------------------------------------------------------

    private void build(ModuleNode rootModule, ModelConfig config) {
        final String rootName = rootModule.getName().toString();

        // 1. Only invariant/property formulas seed the oracle scope.
        Set<String> rootNames = collectOracleNames(config);

        // 2. Transitive closure of reachable definitions via worklist BFS.
        final Set<OpDefNode> reachable = new HashSet<>();
        final java.util.ArrayDeque<OpDefNode> work = new java.util.ArrayDeque<>();
        for (String n : rootNames) {
            OpDefNode d = rootModule.getOpDef(n);
            if (d != null) work.add(d);
        }
        while (!work.isEmpty()) {
            OpDefNode d = work.poll();
            if (reachable.add(d)) {
                collectDirectRefs(d.getBody(), work);
            }
        }

        // 3. Record ranges for reachable definitions declared in the root module.
        for (OpDefNode d : reachable) {
            Location loc = locOf(d);
            if (loc == null || !rootName.equals(loc.source())) continue; // root-module defs only
            oracleRanges.add(range(loc));
            oracleDefCount++;
        }
    }

    /**
     * Walk {@code start}'s own subtree and enqueue every directly-referenced
     * operator definition. Does not follow references into other definitions'
     * bodies; the caller's BFS provides the transitive closure.
     */
    private static void collectDirectRefs(SemanticNode start, java.util.Deque<OpDefNode> out) {
        if (start == null) return;
        start.walkGraph(new Hashtable<Integer, ExploreNode>(), new ExplorerVisitor<Void>() {
            @Override
            public void preVisit(ExploreNode node) {
                if (node instanceof OpApplNode) {
                    SymbolNode op = ((OpApplNode) node).getOperator();
                    if (op instanceof OpDefNode) out.add((OpDefNode) op);
                } else if (node instanceof OpArgNode) {
                    SymbolNode op = ((OpArgNode) node).getOp();
                    if (op instanceof OpDefNode) out.add((OpDefNode) op);
                }
            }
        });
    }

    /** Gather the operator names TLC checks as invariants or properties. */
    private static Set<String> collectOracleNames(ModelConfig config) {
        Set<String> names = new HashSet<>();
        addVect(names, config.getInvariants());
        addVect(names, config.getProperties());
        return names;
    }

    private static void addName(Set<String> names, String n) {
        if (n != null && !n.trim().isEmpty()) names.add(n.trim());
    }

    @SuppressWarnings("rawtypes")
    private static void addVect(Set<String> names, Vect v) {
        if (v == null) return;
        for (int i = 0; i < v.size(); i++) {
            Object o = v.elementAt(i);
            if (o != null) addName(names, o.toString());
        }
    }

    private static Location locOf(SemanticNode n) {
        return n != null && n.getTreeNode() != null ? n.getTreeNode().getLocation() : null;
    }

    private static int[] range(Location loc) {
        return new int[] { loc.beginLine(), loc.endLine() };
    }
}
