// Copyright (c) 2003 Compaq Corporation.  All rights reserved.
// Portions Copyright (c) 2003 Microsoft Corporation.  All rights reserved.
// Last modified on Mon 30 Apr 2007 at 15:30:03 PST by lamport
//      modified on Fri Feb 16 14:26:21 PST 2001 by yuanyu

package tlc2.util;

import java.util.HashMap;
import java.util.Iterator;
import java.util.Map;
import java.util.function.BiConsumer;
import java.util.function.Function;

import tla2sany.semantic.SymbolNode;
import tlc2.value.impl.StringValue;
import tlc2.value.impl.Value;
import util.UniqueString;

// Context is used two times:
// 1) To determine the level boundedness of the expression appearing in the spec
//    (see Tool#getLevelBounds*). This is done once as part of parsing.
// 2) To store the variable/name binding at each scope during state exploration.
//    The hierarchy of levels/scopes is represented as a chain of context instances 
//    (link-list or associative list). The Empty context is the outer most scope 
//    (first level).
// 1) is not relevant performance-wise, but 2) has - provided non-trivial level -
// a significant performance impact because of excessive lookups. What makes
// optimizations difficult, is the fact that the context chain is recreated each
// time a state is generated, as part of the next state relation. An optimization
// thus has to ensure that it doesn't trade fast - ideally constant - lookups for
// an equally expensive creation complexity.
//
// The contrived spec at the bottom exhibits this problem. Increasing the level,
// the number of lookups go through the roof.
public final class Context implements Iterator<Context> {
	/**
	 * A persistent chain of {@code <name, value>} bindings, branch sentinels
	 * ({@code name == null && value == null}), and immutable {@link BuiltTable}
	 * frames ({@code name == null && value instanceof BuiltTable}).
	 *
	 * {@code kindMasks} packs two conservative mod-16 symbol-kind bitmasks into
	 * a single {@code int}: bits 0..15 track {@code cons} bindings and bits
	 * 16..31 track {@link BuiltTable} bindings anywhere in the chain.
	 */

	private final SymbolNode name;
	private final Object value;
	private final Context next;
	private final int kindMasks;
	private final Context nextTable;

	public final static Context Empty = new Context(null, null, null, 0, null);
	
	private final static Context BaseBranch = new Context(null, null, Empty, 0, null);

	/**
	 * Returns the conservative mod-16 bit mask representing a semantic node
	 * kind in this class's kind filters.
	 */
	public static int kindBit(final int kind) {
		return 1 << (kind & 15);
	}

	private static int kbit(final SymbolNode s) {
		return 1 << (s.getKind() & 15);
	}

	private boolean isTableNode() {
		return this.name == null && this.value instanceof BuiltTable;
	}

	/**
	 * Immutable open-addressed identity hash table for static batch bindings
	 * (such as pre-resolved {@code INSTANCE ... WITH} substitutions).
	 */
	public static final class BuiltTable {
		private static final SymbolNode[] EMPTY_KEYS = new SymbolNode[0];
		private static final Object[] EMPTY_VALS = new Object[0];

		final SymbolNode[] keys;
		final Object[] vals;
		final int mask;
		final int shift;
		final SymbolNode[] origKeys;
		final Object[] origVals;
		final int kindMask;
		final int forbiddenOuterKinds;
		final Context emptyBased;

		/**
		 * Constructs an immutable lookup table from {@code count} parallel
		 * {@code (k[i], v[i])} pairs. Later entries shadow earlier entries with
		 * the same key, matching repeated {@link Context#cons} calls.
		 */
		public BuiltTable(final SymbolNode[] k, final Object[] v, final int count,
				final int forbiddenOuterKinds) {
			if (count < 0 || k == null || v == null || k.length < count || v.length < count) {
				throw new IllegalArgumentException("Invalid BuiltTable arguments: count=" + count);
			}
			this.forbiddenOuterKinds = forbiddenOuterKinds;
			if (count == 0) {
				this.keys = null;
				this.vals = null;
				this.mask = 0;
				this.shift = 0;
				this.origKeys = EMPTY_KEYS;
				this.origVals = EMPTY_VALS;
				this.kindMask = 0;
				this.emptyBased = Empty;
				return;
			}
			int cap = 8;
			while (cap < count * 2) {
				cap <<= 1;
			}
			final int m = cap - 1;
			final int sh = 32 - Integer.numberOfTrailingZeros(cap);
			final SymbolNode[] tk = new SymbolNode[cap];
			final Object[] tv = new Object[cap];
			final SymbolNode[] ok = new SymbolNode[count];
			final Object[] ov = new Object[count];
			int km = 0;
			for (int i = 0; i < count; i++) {
				final SymbolNode sym = k[i];
				final Object val = v[i];
				if (sym == null || val == null) {
					throw new IllegalArgumentException("BuiltTable keys and values must be non-null");
				}
				ok[i] = sym;
				ov[i] = val;
				km |= kbit(sym);
				int idx = (sym.myUID * 0x9e3779b9) >>> sh;
				while (tk[idx] != null && tk[idx] != sym) {
					idx = (idx + 1) & m;
				}
				tk[idx] = sym;
				tv[idx] = val;
			}
			this.keys = tk;
			this.vals = tv;
			this.mask = m;
			this.shift = sh;
			this.origKeys = ok;
			this.origVals = ov;
			this.kindMask = km;
			this.emptyBased = new Context(null, this, Empty, km << 16, null);
		}

		/**
		 * Returns {@code true} if this table holds no bindings (e.g. all
		 * substitutions in an instantiation were elided identity variables).
		 */
		public final boolean isEmpty() {
			return this.origKeys.length == 0;
		}

		/**
		 * Returns the bitmask of outer {@link Context} symbol kinds that
		 * preclude reusing this cached table.
		 */
		public final int getForbiddenOuterKinds() {
			return this.forbiddenOuterKinds;
		}

		final Object get(final SymbolNode var) {
			final SymbolNode[] tk = this.keys;
			final int m = this.mask;
			int idx = (var.myUID * 0x9e3779b9) >>> this.shift;
			while (true) {
				final SymbolNode k = tk[idx];
				if (k == var) {
					return this.vals[idx];
				}
				if (k == null) {
					return null;
				}
				idx = (idx + 1) & m;
			}
		}
	}

	private Context(SymbolNode name, Object value, final Context next,
			final int kindMasks, final Context nextTable) {
		this.name = name;
		this.value = value;
		this.next = next;
		this.kindMasks = kindMasks;
		this.nextTable = nextTable;
	}

	// This method is only called within the context of the ENABLED (temporal)
	// operator. A branching context is specially handled during lookup below
	// if cutoff is true.
	public static Context branch(Context base) {
		if (base == Empty) {
			// Avoid new instance if the next context in the chain is the Empty
			// one (Branch -> Empty).
			return BaseBranch;
		}
		final Context nt = ((base.kindMasks >>> 16) == 0)
				? null
				: (base.isTableNode() ? base : base.nextTable);
		return new Context(null, null, base, base.kindMasks, nt);
	}

	public final Context cons(SymbolNode name, Object value) {
		final int baseMasks = this.kindMasks;
		final Context nt = ((baseMasks >>> 16) == 0)
				? null
				: (this.isTableNode() ? this : this.nextTable);
		final int km = (name == null) ? baseMasks : (baseMasks | kbit(name));
		return new Context(name, value, this, km, nt);
	}

	/**
	 * Pushes a pre-built immutable binding table onto this context in O(1)
	 * time.
	 */
	public final Context consTable(final BuiltTable bt) {
		if (bt.isEmpty()) {
			return this;
		}
		if (this == Empty) {
			return bt.emptyBased;
		}
		final int baseMasks = this.kindMasks;
		final Context nt = ((baseMasks >>> 16) == 0)
				? null
				: (this.isTableNode() ? this : this.nextTable);
		return new Context(null, bt, this,
				baseMasks | (bt.kindMask << 16), nt);
	}

	/**
	 * Returns {@code true} if this context chain contains any binding whose
	 * kind bit is set in {@code kindMask}.
	 */
	public final boolean hasAnyKind(final int kindMask) {
		return ((this.kindMasks | (this.kindMasks >>> 16)) & kindMask) != 0;
	}

	/**
	 * Visits every binding in this context chain from innermost to outermost,
	 * expanding any {@link BuiltTable} frames in reverse insertion order and
	 * skipping branch sentinels.
	 */
	public final void forEach(final BiConsumer<SymbolNode, Object> consumer) {
		Context cur = this;
		while (cur != Empty) {
			if (cur.isTableNode()) {
				final BuiltTable bt = (BuiltTable) cur.value;
				final SymbolNode[] keys = bt.origKeys;
				final Object[] vals = bt.origVals;
				for (int i = keys.length - 1; i >= 0; i--) {
					consumer.accept(keys[i], vals[i]);
				}
			} else if (cur.name != null || cur.value != null) {
				consumer.accept(cur.name, cur.value);
			}
			cur = cur.next;
		}
	}

	/**
	 * This method returns the value for the name var. It returns null if this
	 * context does not contain var.
	 */
	public final Object lookup(final SymbolNode var) {
		if (var == null) {
			return lookupNull();
		}
		if (var == this.name) {
			return this.value;
		}
		final int kb = kbit(var);
		final int km = this.kindMasks;
		if ((km >>> 16) == 0) {
			if ((km & kb) == 0) {
				return null;
			}
			Context cur = this.next;
			while ((cur.kindMasks & kb) != 0) {
				if (var == cur.name) {
					return cur.value;
				}
				cur = cur.next;
			}
			return null;
		}
		return lookupWithTables(var, kb, km);
	}

	private Object lookupWithTables(final SymbolNode var, final int kb, final int km) {
		final int tkb = kb << 16;
		if ((km & (kb | tkb)) == 0) {
			return null;
		}
		Context cur = (this.name != null) ? this.next : (this.value instanceof BuiltTable ? this : this.next);
		while (true) {
			if (cur.name != null) {
				if ((cur.kindMasks & kb) != 0) {
					if (var == cur.name) {
						return cur.value;
					}
					cur = cur.next;
				} else if ((cur.kindMasks & tkb) != 0) {
					cur = cur.nextTable;
				} else {
					return null;
				}
			} else if (cur.value instanceof BuiltTable) {
				final BuiltTable bt = (BuiltTable) cur.value;
				if ((bt.kindMask & kb) != 0) {
					final Object v = bt.get(var);
					if (v != null) {
						return v;
					}
				}
				if ((cur.kindMasks & kb) != 0) {
					cur = cur.next;
				} else if (cur.nextTable != null && (cur.nextTable.kindMasks & tkb) != 0) {
					cur = cur.nextTable;
				} else {
					return null;
				}
			} else if ((cur.kindMasks & kb) != 0) {
				cur = cur.next;
			} else if ((cur.kindMasks & tkb) != 0) {
				cur = cur.nextTable;
			} else {
				return null;
			}
		}
	}

	private Object lookupNull() {
		Context cur = this;
		while (cur != Empty) {
			if (cur.name == null && !(cur.value instanceof BuiltTable)) {
				return cur.value;
			}
			cur = cur.next;
		}
		return null;
	}
	
	public final Object lookup(final Function<SymbolNode, Boolean> f) {
		Context cur = this;
		while (cur != Empty) {
			if (cur.isTableNode()) {
				final BuiltTable bt = (BuiltTable) cur.value;
				final SymbolNode[] keys = bt.origKeys;
				for (int i = keys.length - 1; i >= 0; i--) {
					if (f.apply(keys[i])) {
						return bt.origVals[i];
					}
				}
			} else if (f.apply(cur.name)) {
				return cur.value;
			}
			cur = cur.next;
		}
		return null;
	}

	public final SymbolNode lookupName(final Function<SymbolNode, Boolean> f) {
		Context cur = this;
		while (cur != Empty) {
			if (cur.isTableNode()) {
				final BuiltTable bt = (BuiltTable) cur.value;
				final SymbolNode[] keys = bt.origKeys;
				for (int i = keys.length - 1; i >= 0; i--) {
					if (f.apply(keys[i])) {
						return keys[i];
					}
				}
			} else if (f.apply(cur.name)) {
				return cur.name;
			}
			cur = cur.next;
		}
		return null;
	}

	/**
	 * @param var
	 *            The SymbolNode to lookup
	 * @param cutoff
	 *            Iff true, lookup stops at a branching Context. Follows
	 *            complete chain if false.
	 * @return value associated with the {@link SymbolNode} var or null if var
	 *         could not be found in the search along the Context "chain"
	 */
	public final Object lookup(final SymbolNode var, final boolean cutoff) {
		if (!cutoff) {
			return lookup(var);
		}
		if (var == null) {
			return null;
		}
		if (var == this.name) {
			return this.value;
		}
		final int kb = kbit(var);
		final int both = kb | (kb << 16);
		if ((this.kindMasks & both) == 0) {
			return null;
		}
		Context cur = (this.name != null) ? this.next : this;
		while ((cur.kindMasks & both) != 0) {
			if (cur.name != null) {
				if (var == cur.name) {
					return cur.value;
				}
			} else if (cur.value instanceof BuiltTable) {
				final BuiltTable bt = (BuiltTable) cur.value;
				if ((bt.kindMask & kb) != 0) {
					final Object v = bt.get(var);
					if (v != null) {
						return v;
					}
				}
			} else {
				// reached a branching context (value is null)
				assert cur.value == null;
				return null;
			}
			cur = cur.next;
		}
		return null;
	}

	public final Map<UniqueString, Value> toMap() {
		if (this == Empty) {
			return new HashMap<>();
		}
		if (this.isTableNode()) {
			final BuiltTable bt = (BuiltTable) this.value;
			final Map<UniqueString, Value> res = new HashMap<>();
			final SymbolNode[] keys = bt.origKeys;
			final Object[] vals = bt.origVals;
			for (int i = keys.length - 1; i >= 0; i--) {
				res.put(keys[i].getName(),
						vals[i] instanceof Value ? (Value) vals[i] : new StringValue(vals[i].toString()));
			}
			res.putAll(this.next.toMap());
			return res;
		}
		if (this.name == null) {
			return this.next.toMap();
		}
		final Map<UniqueString, Value> res = new HashMap<>();
		res.put(this.name.getName(),
				this.value instanceof Value ? (Value) this.value : new StringValue(this.value.toString()));

		Context cur;
		for (cur = this.next; cur.name != null; cur = cur.next) {
			res.put(cur.name.getName(),
					cur.value instanceof Value ? (Value) cur.value : new StringValue(cur.value.toString()));
		}
		res.putAll(cur.toMap());

		return res;
	}
	
	public final StringBuffer toString(StringBuffer sb) {
		if (this == Empty) {
			return sb;
		}
		if (this.isTableNode()) {
			final BuiltTable bt = (BuiltTable) this.value;
			final SymbolNode[] keys = bt.origKeys;
			final Object[] vals = bt.origVals;
			for (int i = keys.length - 1; i >= 0; i--) {
				if (sb.length() > 1) {
					sb.append(", ");
				}
				sb.append(keys[i].getName());
				sb.append("->");
				sb.append(vals[i]);
			}
			return this.next.toString(sb);
		}
		if (this.name == null) {
			return this.next.toString(sb);
		}
		if (sb.length() > 1) {
			sb.append(", ");
		}
		sb.append(this.name.getName());
		sb.append("->");
		sb.append(this.value);
		Context cur;
		for (cur = this.next; cur.name != null; cur = cur.next) {
			sb.append(", ");
			sb.append(cur.name.getName());
			sb.append("->");
			sb.append(cur.value);
		}
		cur.toString(sb);
		return sb;
	}

	public final String toString() {
		StringBuffer sb = new StringBuffer("[");
		sb = this.toString(sb);
		sb.append("]");
		return sb.toString();
	}

	@Override
	public boolean hasNext() {
		return this.next != null;
	}

	@Override
	public Context next() {
		return this.next;
	}

	public final SymbolNode getName() {
		return name;
	}

	public final Object getValue() {
		return this.isTableNode() ? null : value;
	}
	
	public final boolean isEmpty() {
		return this == Empty;
	}

	public final boolean isDeepEmpty() {
		if (this.isEmpty() || this == BaseBranch) {
			return true;
		}
		return false;
	}

	public final int depth() {
		int depth = this.isTableNode() ? ((BuiltTable) this.value).origKeys.length : 1;
		Context child = next();
		while (child.hasNext()) {
			depth += child.isTableNode() ? ((BuiltTable) child.value).origKeys.length : 1;
			child = child.next();
		}
		return depth;
	}

	public Context deepCopy() {
		if (this == Empty) {
			return this;
		}
		final Context nextCopy = this.next.deepCopy();
		if (this.isTableNode()) {
			return nextCopy.consTable((BuiltTable) this.value);
		}
		if (this.name == null && this.value == null) {
			return branch(nextCopy);
		}
		return nextCopy.cons(this.name, this.value);
	}
}
/*
----------------------------- MODULE Scoping -----------------------------
EXTENDS Naturals
CONSTANT Limit
VARIABLE var

A(a) == TRUE
B(b) == A(b)
C(c) == B(c)
D(d) == C(d)
E(e) == D(e)
F(f) == E(f)
G(g) == F(g)
H(h) == G(h)
I(i) == H(i)
J(j) == I(j)
K(k) == J(k)
L(l) == K(l)
M(m) == L(m)
N(n) == M(n) 
O(o) == N(o)
P(p) == O(p)
Q(q) == P(q)
R(r) == Q(r) 
S(s) == R(s)
T(t) == S(t)
U(u) == T(u)
V(v) == U(v)
W(w) == V(w)
X(x) == W(x)
Y(y) == X(y)
Z(z) == U(z)

Next == /\ var' = var + 1
        /\ var < 1
        /\ Z(1)

Spec == var=0 /\ [][Next]_<<var>>
=============================================================================
*/
