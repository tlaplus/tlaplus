package tlc2.tool.impl;

import java.util.ArrayList;
import java.util.Enumeration;
import java.util.HashSet;
import java.util.Hashtable;
import java.util.List;
import java.util.Set;

import tla2sany.explorer.ExploreNode;
import tla2sany.explorer.ExplorerVisitor;
import tla2sany.semantic.AssumeNode;
import tla2sany.semantic.ModuleNode;
import tla2sany.semantic.OpApplNode;
import tla2sany.semantic.OpArgNode;
import tla2sany.semantic.OpDefNode;
import tla2sany.semantic.SemanticNode;
import tla2sany.semantic.SymbolNode;
import tla2sany.semantic.ThmOrAssumpDefNode;
import tla2sany.semantic.TheoremNode;
import tla2sany.st.Location;
import tlc2.util.Vect;

/**
 * A static pre-filter that identifies mutation sites TLC provably cannot
 * evaluate, so the campaign can skip them as trivially-equivalent mutants.
 *
 * <p>Two classes of site are dead code with respect to the model config's
 * oracle and are therefore always {@code SURVIVED} for a reason unrelated to
 * spec strength:
 * <ol>
 *   <li><b>{@code THEOREM} statements</b> — TLC evaluates only the
 *       {@code SPECIFICATION}/{@code INIT}/{@code NEXT} and the
 *       {@code INVARIANT}/{@code PROPERTY} formulas named in the {@code .cfg}.
 *       It never checks a bare {@code THEOREM}, so a mutation inside one can
 *       never change any checked outcome.</li>
 *   <li><b>Unreachable operator definitions</b> — an operator not transitively
 *       referenced from any config-named formula (nor from an {@code ASSUME})
 *       is never elaborated during model checking, so mutating it is a no-op.</li>
 * </ol>
 *
 * <p><b>Safety.</b> The filter is deliberately conservative: it computes an
 * <em>over-approximation</em> of the live (reachable) definitions and only
 * marks a site dead when its line falls in a dead unit and in no live unit.
 * A {@code KILLED} mutant is by definition reachable, so the filter must never
 * remove one; this invariant is checked empirically by comparing filtered and
 * unfiltered campaign runs.
 */
public final class EquivalentMutantFilter {

    /** Inclusive [beginLine, endLine] ranges of live (reachable) top-level units. */
    private final List<int[]> liveRanges = new ArrayList<>();
    /** Inclusive [beginLine, endLine] ranges of dead (unreachable/theorem) units. */
    private final List<int[]> deadRanges = new ArrayList<>();

    private int deadTheoremCount;
    private int deadDefCount;

    public EquivalentMutantFilter(ModuleNode rootModule, ModelConfig config) {
        build(rootModule, config);
    }

    /**
     * @return {@code true} if a mutation at the given 1-based source line is
     *         provably dead code for the current oracle. Live units always win,
     *         so a line covered by any reachable definition is never dead.
     */
    public boolean isDead(int line) {
        if (line < 0) return false;
        for (int[] r : liveRanges) {
            if (line >= r[0] && line <= r[1]) return false;
        }
        for (int[] r : deadRanges) {
            if (line >= r[0] && line <= r[1]) return true;
        }
        return false;
    }

    public int deadTheoremCount() { return deadTheoremCount; }
    public int deadDefCount()     { return deadDefCount; }

    // -------------------------------------------------------------------------

    private void build(ModuleNode rootModule, ModelConfig config) {
        final String rootName = rootModule.getName().toString();

        // 1. Config-named formulas are the live roots.
        Set<String> rootNames = collectRootNames(config);

        // 2. Compute the transitive set of reachable definitions with an explicit
        //    worklist BFS. walkGraph does NOT descend from an operator application
        //    into the applied operator's *definition body*, so we must walk each
        //    discovered definition's body ourselves to follow references. Over-
        //    approximating (adding a def we are unsure about) is safe: it only
        //    keeps more sites live, never removes a reachable one.
        final Set<OpDefNode> reachable = new HashSet<>();
        final java.util.ArrayDeque<OpDefNode> work = new java.util.ArrayDeque<>();

        for (String n : rootNames) {
            OpDefNode d = rootModule.getOpDef(n);
            if (d != null) work.add(d);
        }
        for (AssumeNode a : rootModule.getAssumptions()) {
            collectDirectRefs(a, work);          // assumptions are checked by TLC
        }

        // 3. Classify theorems: dead unless named by the config (rare, e.g. a
        //    named THEOREM used as a PROPERTY). A live theorem seeds reachability.
        final List<int[]> theoremLive = new ArrayList<>();
        for (TheoremNode t : rootModule.getTheorems()) {
            Location loc = locOf(t);
            if (loc == null || !rootName.equals(loc.source())) continue;
            ThmOrAssumpDefNode def = t.getDef();
            boolean liveByName = def != null && rootNames.contains(def.getName().toString());
            if (liveByName) {
                collectDirectRefs(t, work);
                theoremLive.add(range(loc));
            } else {
                deadRanges.add(range(loc));
                deadTheoremCount++;
            }
        }

        while (!work.isEmpty()) {
            OpDefNode d = work.poll();
            if (reachable.add(d)) {
                collectDirectRefs(d.getBody(), work);
            }
        }

        // 4. Record live ranges for reachable definitions in the root module,
        //    and dead ranges for every unreachable user definition.
        liveRanges.addAll(theoremLive);
        for (OpDefNode d : rootModule.getOpDefs()) {
            Location loc = locOf(d);
            if (loc == null || !rootName.equals(loc.source())) continue; // only user defs
            if (reachable.contains(d)) {
                liveRanges.add(range(loc));
            } else {
                deadRanges.add(range(loc));
                deadDefCount++;
            }
        }
        for (AssumeNode a : rootModule.getAssumptions()) {
            Location loc = locOf(a);
            if (loc != null && rootName.equals(loc.source())) liveRanges.add(range(loc));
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

    /** Gather every operator name the config could make TLC evaluate. */
    private static Set<String> collectRootNames(ModelConfig config) {
        Set<String> names = new HashSet<>();
        addName(names, config.getSpec());
        addName(names, config.getInit());
        addName(names, config.getNext());
        addName(names, config.getView());
        addName(names, config.getSymmetry());
        addName(names, config.getAlias());
        addVect(names, config.getInvariants());
        addVect(names, config.getProperties());
        addVect(names, config.getConstraints());
        addVect(names, config.getActionConstraints());
        addVect(names, config.getPostConditions());
        // Constant overrides `Foo <- Bar` make Bar an evaluated operator.
        Hashtable<String, String> overrides = config.getOverrides();
        if (overrides != null) {
            for (Enumeration<String> e = overrides.keys(); e.hasMoreElements();) {
                addName(names, overrides.get(e.nextElement()));
            }
        }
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
