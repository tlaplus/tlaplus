package tlc2.tool.impl;

import java.util.ArrayDeque;
import java.util.ArrayList;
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
import tla2sany.semantic.TheoremNode;
import tla2sany.st.Location;
import tlc2.util.Vect;

/**
 * Classifies every source line of the root module into the <em>region</em> a
 * mutation at that line affects, so that mutation outcomes can be reported per
 * region (evaluation methodology: dead-code mutants are "no coverage" and are
 * excluded from scores; config/assumption mutants are reported separately; oracle
 * mutants change the checked claim rather than the system).
 *
 * <p>Regions, in priority order (a line reachable from several roots takes the
 * first matching region):
 * <ol>
 *   <li>{@link Region#BEHAVIOUR} — reachable from {@code SPECIFICATION}/{@code INIT}/
 *       {@code NEXT}: the mutation changes the transition system.</li>
 *   <li>{@link Region#ORACLE} — reachable only from {@code INVARIANT}/{@code PROPERTY}:
 *       the mutation changes what is checked.</li>
 *   <li>{@link Region#CONFIG} — reachable only from {@code CONSTRAINT},
 *       {@code ACTION_CONSTRAINT}, {@code SYMMETRY}, {@code VIEW}, or inside an
 *       {@code ASSUME}: the mutation changes the model set-up.</li>
 *   <li>{@link Region#DEAD} — never evaluated by TLC under this config (unreachable
 *       definitions, unnamed {@code THEOREM}s).</li>
 * </ol>
 * Lines that belong to no root-module definition (e.g. inner modules) are
 * {@link Region#BEHAVIOUR} — a conservative choice: such a mutant is never excluded.
 *
 * <p>Like {@link EquivalentMutantFilter} and {@link OracleScope}, reachability is a
 * definition-level over-approximation computed with an explicit worklist BFS.
 */
public final class SiteRegions {

    public enum Region { BEHAVIOUR, ORACLE, CONFIG, DEAD }

    private final List<int[]> behaviour = new ArrayList<>();
    private final List<int[]> oracle = new ArrayList<>();
    private final List<int[]> config = new ArrayList<>();
    private final List<int[]> dead = new ArrayList<>();
    /**
     * Definitions reachable from both the behaviour roots and the judging side (checked
     * properties, CONSTRAINT/ACTION_CONSTRAINT, SYMMETRY, VIEW).
     */
    private final List<int[]> shared = new ArrayList<>();

    public SiteRegions(ModuleNode rootModule, ModelConfig cfg) {
        final String rootName = rootModule.getName().toString();

        Set<OpDefNode> beh = closure(rootModule, names(cfg.getSpec(), cfg.getInit(), cfg.getNext()), null);
        Set<OpDefNode> orc = closure(rootModule, vectNames(cfg.getInvariants(), cfg.getProperties()), null);
        Set<String> confNames = vectNames(cfg.getConstraints(), cfg.getActionConstraints());
        confNames.addAll(names(cfg.getSymmetry(), cfg.getView()));
        List<SemanticNode> assumes = new ArrayList<>();
        for (AssumeNode a : rootModule.getAssumptions()) assumes.add(a);
        Set<OpDefNode> conf = closure(rootModule, confNames, assumes);
        Set<OpDefNode> judging = judgingClosure(rootModule, cfg);

        for (OpDefNode d : rootModule.getOpDefs()) {
            Location loc = locOf(d);
            if (loc == null || !rootName.equals(loc.source())) continue;
            int[] r = range(loc);
            if (beh.contains(d) && judging.contains(d)) shared.add(r);
            if (beh.contains(d)) behaviour.add(r);
            else if (orc.contains(d)) oracle.add(r);
            else if (conf.contains(d)) config.add(r);
            else dead.add(r);
        }
        for (AssumeNode a : rootModule.getAssumptions()) {
            Location loc = locOf(a);
            if (loc != null && rootName.equals(loc.source())) config.add(range(loc));
        }
        Set<String> rootNames = new HashSet<>();
        rootNames.addAll(names(cfg.getSpec(), cfg.getInit(), cfg.getNext()));
        rootNames.addAll(vectNames(cfg.getInvariants(), cfg.getProperties()));
        for (TheoremNode t : rootModule.getTheorems()) {
            Location loc = locOf(t);
            if (loc == null || !rootName.equals(loc.source())) continue;
            boolean named = t.getDef() != null && rootNames.contains(t.getDef().getName().toString());
            (named ? oracle : dead).add(range(loc));
        }
    }

    /** Region of a mutation at the given 1-based line. */
    public Region regionOf(int line) {
        if (in(behaviour, line)) return Region.BEHAVIOUR;
        if (in(oracle, line)) return Region.ORACLE;
        if (in(config, line)) return Region.CONFIG;
        if (in(dead, line)) return Region.DEAD;
        return Region.BEHAVIOUR;
    }

    // -------------------------------------------------------------------------

    /**
     * True if a mutation at the line lies in a definition used by both the behaviour and
     * the judging side, so it would change the system and the oracle at the same time
     * (see {@link OracleFreezer}).
     */
    public boolean isShared(int line) {
        return in(shared, line);
    }

    private static boolean in(List<int[]> ranges, int line) {
        for (int[] r : ranges) if (line >= r[0] && line <= r[1]) return true;
        return false;
    }

    /** Names of the config's judging roots: checked properties and model-bounding operators. */
    static Set<String> judgingRootNames(ModelConfig cfg) {
        Set<String> n = vectNames(cfg.getInvariants(), cfg.getProperties(), cfg.getConstraints(),
                cfg.getActionConstraints());
        n.addAll(names(cfg.getSymmetry(), cfg.getView()));
        return n;
    }

    /** Definitions reachable from the judging roots (any module). */
    static Set<OpDefNode> judgingClosure(ModuleNode root, ModelConfig cfg) {
        return closure(root, judgingRootNames(cfg), null);
    }

    static Set<OpDefNode> closure(ModuleNode root, Set<String> rootNames, List<SemanticNode> extraRoots) {
        Set<OpDefNode> reach = new HashSet<>();
        ArrayDeque<OpDefNode> work = new ArrayDeque<>();
        for (String n : rootNames) {
            OpDefNode d = root.getOpDef(n);
            if (d != null) work.add(d);
        }
        if (extraRoots != null) for (SemanticNode s : extraRoots) collectDirectRefs(s, work);
        while (!work.isEmpty()) {
            OpDefNode d = work.poll();
            if (reach.add(d)) collectDirectRefs(d.getBody(), work);
        }
        return reach;
    }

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

    private static Set<String> names(String... ns) {
        Set<String> s = new HashSet<>();
        for (String n : ns) if (n != null && !n.trim().isEmpty()) s.add(n.trim());
        return s;
    }

    @SuppressWarnings("rawtypes")
    private static Set<String> vectNames(Vect... vs) {
        Set<String> s = new HashSet<>();
        for (Vect v : vs) {
            if (v == null) continue;
            for (int i = 0; i < v.size(); i++) {
                Object o = v.elementAt(i);
                if (o != null && !o.toString().trim().isEmpty()) s.add(o.toString().trim());
            }
        }
        return s;
    }

    private static Location locOf(SemanticNode n) {
        return n != null && n.getTreeNode() != null ? n.getTreeNode().getLocation() : null;
    }

    private static int[] range(Location loc) {
        return new int[] { loc.beginLine(), loc.endLine() };
    }
}
