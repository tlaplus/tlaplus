package tlc2.tool.impl;

import java.lang.reflect.Field;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Deque;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;

import tla2sany.semantic.OpDeclNode;
import tlc2.tool.TLCState;
import tlc2.tool.TLCStateMut;
import tlc2.util.FP64;
import tlc2.value.IMVPerm;
import tlc2.value.impl.FcnRcdValue;
import tlc2.value.impl.IntValue;
import tlc2.value.impl.ModelValue;
import tlc2.value.impl.RecordValue;
import tlc2.value.impl.StringValue;
import tlc2.value.impl.TupleValue;
import tlc2.value.impl.Value;
import util.UniqueString;

/**
 * Projects TLC states onto annotated <em>outcome</em> paths (the corpus
 * {@code observables}) and keys each projection up to symmetry.
 *
 * <p>Paths are dot-separated: the first token names a state variable, later
 * tokens select record fields or function keys, and {@code *} matches any
 * function key. A path keeps the whole subtree below it; a path that cannot
 * descend further (e.g. into a set) selects nothing.
 *
 * <p>Symmetry: TLC's {@code SYMMETRY} value is the union of the per-set
 * permutations (e.g. {@code Permutations(A) \cup Permutations(B)}), so the
 * permutations are closed under composition to the full group, and a
 * projection's key is the smallest fingerprint over its orbit.
 */
public final class OutcomeProjection {

    private static final int MAX_GROUP = 100_000;
    private static final Field PERMS_FIELD;

    static {
        try {
            PERMS_FIELD = TLCStateMut.class.getDeclaredField("perms");
            PERMS_FIELD.setAccessible(true);
        } catch (NoSuchFieldException e) {
            throw new ExceptionInInitializerError("TLCStateMut.perms not found: " + e.getMessage());
        }
    }

    private final List<List<String>> paths = new ArrayList<>();
    private final Map<Long, Long> canonical = new ConcurrentHashMap<>();
    private IMVPerm[] groupSource;
    private IMVPerm[] group;

    public OutcomeProjection(List<String> observables) {
        for (String p : observables) {
            String t = p.trim();
            if (!t.isEmpty()) paths.add(Arrays.asList(t.split("\\.")));
        }
        if (paths.isEmpty()) throw new IllegalArgumentException("no observable paths");
    }

    /** Symmetry-canonical fingerprint of the projection of {@code state}. */
    public long key(TLCState state) {
        Value projected = project(state);
        long raw = projected.fingerPrint(FP64.New());
        IMVPerm[] g = group();
        if (g == null) return raw;
        return canonical.computeIfAbsent(raw, r -> {
            long min = r;
            for (IMVPerm perm : g) {
                long fp = ((Value) projected.permute(perm)).fingerPrint(FP64.New());
                if (fp < min) min = fp;
            }
            return min;
        });
    }

    /** The projection of {@code state}: a record from variable name to its pruned value. */
    Value project(TLCState state) {
        OpDeclNode[] vars = state.getVars();
        List<UniqueString> names = new ArrayList<>();
        List<Value> values = new ArrayList<>();
        for (OpDeclNode var : vars) {
            UniqueString name = var.getName();
            List<List<String>> tails = new ArrayList<>();
            for (List<String> p : paths) if (p.get(0).equals(name.toString())) tails.add(p.subList(1, p.size()));
            if (tails.isEmpty()) continue;
            Value v = prune((Value) state.lookup(name), tails);
            if (v != null) { names.add(name); values.add(v); }
        }
        return new RecordValue(names.toArray(new UniqueString[0]), values.toArray(new Value[0]), false);
    }

    static Value prune(Value v, List<List<String>> tails) {
        if (v == null) return null;
        for (List<String> t : tails) if (t.isEmpty()) return v;
        if (v instanceof RecordValue) {
            RecordValue r = (RecordValue) v;
            List<UniqueString> names = new ArrayList<>();
            List<Value> vals = new ArrayList<>();
            for (int i = 0; i < r.names.length; i++) {
                Value sub = prune(r.values[i], descend(tails, r.names[i].toString()));
                if (sub != null) { names.add(r.names[i]); vals.add(sub); }
            }
            return names.isEmpty() ? null
                    : new RecordValue(names.toArray(new UniqueString[0]), vals.toArray(new Value[0]), false);
        }
        Value[] domain;
        Value[] range;
        if (v instanceof TupleValue) {
            range = ((TupleValue) v).elems;
            domain = new Value[range.length];
            for (int i = 0; i < range.length; i++) domain[i] = IntValue.gen(i + 1);
        } else if (v instanceof FcnRcdValue) {
            FcnRcdValue f = (FcnRcdValue) v;
            range = f.values;
            if (f.domain != null) domain = f.domain;
            else {
                domain = new Value[range.length];
                for (int i = 0; i < range.length; i++) domain[i] = IntValue.gen(f.intv.low + i);
            }
        } else {
            Value f = v.toFcnRcd();
            return (f != null && f != v) ? prune(f, tails) : null;
        }
        List<Value> dom = new ArrayList<>();
        List<Value> vals = new ArrayList<>();
        for (int i = 0; i < domain.length; i++) {
            Value sub = prune(range[i], descend(tails, keyName(domain[i])));
            if (sub != null) { dom.add(domain[i]); vals.add(sub); }
        }
        return dom.isEmpty() ? null
                : new FcnRcdValue(dom.toArray(new Value[0]), vals.toArray(new Value[0]), false);
    }

    private static List<List<String>> descend(List<List<String>> tails, String key) {
        List<List<String>> out = new ArrayList<>();
        for (List<String> t : tails) {
            if (!t.isEmpty() && (t.get(0).equals("*") || t.get(0).equals(key))) out.add(t.subList(1, t.size()));
        }
        return out;
    }

    private static String keyName(Value k) {
        if (k instanceof ModelValue) return ((ModelValue) k).val.toString();
        if (k instanceof IntValue) return String.valueOf(((IntValue) k).val);
        if (k instanceof StringValue) return ((StringValue) k).val.toString();
        return k.toString();
    }

    /** Full symmetry group of the current run (null without SYMMETRY). */
    private synchronized IMVPerm[] group() {
        IMVPerm[] base;
        try {
            base = (IMVPerm[]) PERMS_FIELD.get(null);
        } catch (IllegalAccessException e) {
            throw new IllegalStateException(e);
        }
        if (base != groupSource) {
            groupSource = base;
            canonical.clear();
            group = base == null || base.length == 0 ? null : close(base);
        }
        return group;
    }

    private static IMVPerm[] close(IMVPerm[] base) {
        Set<IMVPerm> g = new LinkedHashSet<>(Arrays.asList(base));
        Deque<IMVPerm> work = new ArrayDeque<>(g);
        while (!work.isEmpty() && g.size() < MAX_GROUP) {
            IMVPerm a = work.poll();
            for (IMVPerm b : base) {
                IMVPerm c = a.compose(b);
                if (g.add(c)) work.add(c);
            }
        }
        return g.toArray(new IMVPerm[0]);
    }
}
