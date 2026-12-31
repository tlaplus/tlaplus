/*******************************************************************************
 * Copyright (c) 2026 Google LLC. All rights reserved.
 *
 * The MIT License (MIT)
 *
 * Permission is hereby granted, free of charge, to any person obtaining a copy
 * of this software and associated documentation files (the "Software"), to deal
 * in the Software without restriction, including without limitation the rights
 * to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies
 * of the Software, and to permit persons to whom the Software is furnished to do
 * so, subject to the following conditions:
 *
 * The above copyright notice and this permission notice shall be included in all
 * copies or substantial portions of the Software.
 *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS
 * FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR
 * COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN
 * AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION
 * WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
 ******************************************************************************/
package tlc2.util;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNull;
import static org.junit.Assert.assertSame;
import static org.junit.Assert.assertTrue;
import static org.junit.Assert.fail;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.function.BiPredicate;
import java.util.function.Function;

import org.junit.Test;
import org.w3c.dom.Document;
import org.w3c.dom.Element;

import tla2sany.parser.SyntaxTreeNode;
import tla2sany.semantic.ASTConstants;
import tla2sany.semantic.AbortException;
import tla2sany.semantic.Errors;
import tla2sany.semantic.ModuleNode;
import tla2sany.semantic.OpApplNode;
import tla2sany.semantic.SemanticNode;
import tla2sany.semantic.SymbolNode;
import tla2sany.xml.SymbolContext;
import tlc2.value.impl.IntValue;
import tlc2.value.impl.StringValue;
import tlc2.value.impl.Value;
import util.UniqueString;

/**
 * Unit and differential property tests for {@link Context.BuiltTable},
 * kind-filtered lookup, {@link Context#forEach}, and branch cutoff semantics.
 */
public class ContextBuiltTableTest {

	@Test
	public void testEmptyBuiltTableIsNoOp() {
		final Context.BuiltTable empty = new Context.BuiltTable(
				new SymbolNode[0], new Object[0], 0,
				Context.kindBit(ASTConstants.VariableDeclKind));
		assertTrue(empty.isEmpty());
		assertEquals(Context.kindBit(ASTConstants.VariableDeclKind), empty.getForbiddenOuterKinds());
		assertSame(Context.Empty, Context.Empty.consTable(empty));
		final DummySymbolNode sym = new DummySymbolNode("a", ASTConstants.FormalParamKind);
		final Context base = Context.Empty.cons(sym, "v");
		assertSame(base, base.consTable(empty));
	}

	@Test
	public void testBuiltTableLookupShadowingAndNextTableSkip() {
		final DummySymbolNode c1 = new DummySymbolNode("c1", ASTConstants.ConstantDeclKind);
		final DummySymbolNode c2 = new DummySymbolNode("c2", ASTConstants.ConstantDeclKind);
		final DummySymbolNode c3 = new DummySymbolNode("c3", ASTConstants.ConstantDeclKind);
		final DummySymbolNode cMiss = new DummySymbolNode("cMiss", ASTConstants.ConstantDeclKind);
		final DummySymbolNode f1 = new DummySymbolNode("f1", ASTConstants.FormalParamKind);
		final DummySymbolNode f2 = new DummySymbolNode("f2", ASTConstants.FormalParamKind);

		// Duplicate key inside BuiltTable: later entry shadows earlier entry.
		final Context.BuiltTable t1 = new Context.BuiltTable(
				new SymbolNode[] { c1, c2, c1 },
				new Object[] { "old1", "v2", "v1" },
				3, 0);
		Context ctx = Context.Empty.consTable(t1);
		assertEquals("v1", ctx.lookup(c1));
		assertEquals("v2", ctx.lookup(c2));
		assertNull(ctx.lookup(cMiss));
		assertNull(ctx.lookup(f1));

		// Stack cons frames of a different kind on top of BuiltTable (exercises
		// nextTable skip across non-matching cons frames).
		for (int i = 0; i < 16; i++) {
			ctx = ctx.cons(new DummySymbolNode("p" + i, ASTConstants.FormalParamKind), i);
		}
		ctx = ctx.cons(f1, "fv1");
		assertEquals("v1", ctx.lookup(c1));
		assertEquals("v2", ctx.lookup(c2));
		assertEquals("fv1", ctx.lookup(f1));
		assertNull(ctx.lookup(f2));
		assertNull(ctx.lookup(cMiss));

		// Same-kind cons shadows table entry without hiding sibling table entries.
		ctx = ctx.cons(c1, "shadow1");
		assertEquals("shadow1", ctx.lookup(c1));
		assertEquals("v2", ctx.lookup(c2));
		assertNull(ctx.lookup(cMiss));

		// Second BuiltTable on top shadows both cons and lower BuiltTable.
		final Context.BuiltTable t2 = new Context.BuiltTable(
				new SymbolNode[] { c2, c3 },
				new Object[] { "v2_top", "v3" },
				2, 0);
		ctx = ctx.consTable(t2);
		assertEquals("shadow1", ctx.lookup(c1));
		assertEquals("v2_top", ctx.lookup(c2));
		assertEquals("v3", ctx.lookup(c3));
		assertEquals("fv1", ctx.lookup(f1));
		assertNull(ctx.lookup(cMiss));
	}

	@Test
	public void testNullConsShadowsBuiltTableEntry() {
		final DummySymbolNode c1 = new DummySymbolNode("c1", ASTConstants.ConstantDeclKind);
		final DummySymbolNode c2 = new DummySymbolNode("c2", ASTConstants.ConstantDeclKind);
		final Context.BuiltTable t = new Context.BuiltTable(
				new SymbolNode[] { c1, c2 },
				new Object[] { "v1", "v2" },
				2, 0);
		final Context ctx = Context.Empty.consTable(t).cons(c1, null);
		assertNull(ctx.lookup(c1));
		assertEquals("v2", ctx.lookup(c2));
		assertNull(ctx.lookup(c1, true));
		assertEquals("v2", ctx.lookup(c2, true));
	}

	@Test
	public void testBuiltTableGrowthAndDisjointStacking() {
		final int n = 24;
		final SymbolNode[] keys = new SymbolNode[n];
		final Object[] vals = new Object[n];
		for (int i = 0; i < n; i++) {
			keys[i] = new DummySymbolNode("k" + i, ASTConstants.ConstantDeclKind);
			vals[i] = IntValue.gen(i);
		}
		final Context.BuiltTable large = new Context.BuiltTable(keys, vals, n, 0);
		final DummySymbolNode u1 = new DummySymbolNode("u1", ASTConstants.UserDefinedOpKind);
		final DummySymbolNode uMiss = new DummySymbolNode("uMiss", ASTConstants.UserDefinedOpKind);
		final Context.BuiltTable disjoint = new Context.BuiltTable(
				new SymbolNode[] { u1 }, new Object[] { IntValue.ValOne }, 1, 0);

		final Context ctx = Context.Empty.consTable(large).consTable(disjoint);
		for (int i = 0; i < n; i++) {
			assertEquals(IntValue.gen(i), ctx.lookup(keys[i]));
		}
		assertEquals(IntValue.ValOne, ctx.lookup(u1));
		assertNull(ctx.lookup(uMiss));
		assertNull(ctx.lookup(new DummySymbolNode("miss", ASTConstants.ConstantDeclKind)));
	}

	@Test
	public void testBuiltTableWithBranchCutoff() {
		final DummySymbolNode cBelow = new DummySymbolNode("cBelow", ASTConstants.ConstantDeclKind);
		final DummySymbolNode cAbove = new DummySymbolNode("cAbove", ASTConstants.ConstantDeclKind);
		final DummySymbolNode vBelow = new DummySymbolNode("vBelow", ASTConstants.VariableDeclKind);
		final DummySymbolNode vAbove = new DummySymbolNode("vAbove", ASTConstants.VariableDeclKind);

		final Context.BuiltTable tBelow = new Context.BuiltTable(
				new SymbolNode[] { cBelow, vBelow },
				new Object[] { "cb", "vb" },
				2, 0);
		final Context.BuiltTable tAbove = new Context.BuiltTable(
				new SymbolNode[] { cAbove },
				new Object[] { "ca" },
				1, 0);

		final Context branchAtHead = Context.branch(Context.Empty.consTable(tBelow));
		assertEquals("cb", branchAtHead.lookup(cBelow, false));
		assertNull(branchAtHead.lookup(cBelow, true));

		final Context ctx = branchAtHead.cons(vAbove, "va").consTable(tAbove);

		// Without cutoff, all bindings are visible.
		assertEquals("cb", ctx.lookup(cBelow, false));
		assertEquals("vb", ctx.lookup(vBelow, false));
		assertEquals("ca", ctx.lookup(cAbove, false));
		assertEquals("va", ctx.lookup(vAbove, false));

		// With cutoff, bindings above branch are visible; bindings below are cut off.
		assertEquals("ca", ctx.lookup(cAbove, true));
		assertEquals("va", ctx.lookup(vAbove, true));
		assertNull(ctx.lookup(cBelow, true));
		assertNull(ctx.lookup(vBelow, true));
	}

	@Test
	public void testHasAnyKindAndNullNameCons() {
		assertFalse(Context.Empty.hasAnyKind(~0));

		final DummySymbolNode v = new DummySymbolNode("v", ASTConstants.VariableDeclKind);
		final DummySymbolNode c = new DummySymbolNode("c", ASTConstants.ConstantDeclKind);
		final Context.BuiltTable t = new Context.BuiltTable(
				new SymbolNode[] { c }, new Object[] { "cv" }, 1, 0);

		Context ctx = Context.Empty.consTable(t);
		assertTrue(ctx.hasAnyKind(Context.kindBit(ASTConstants.ConstantDeclKind)));
		assertFalse(ctx.hasAnyKind(Context.kindBit(ASTConstants.VariableDeclKind)));

		ctx = ctx.cons(v, "vv");
		assertTrue(ctx.hasAnyKind(Context.kindBit(ASTConstants.VariableDeclKind)));
		assertTrue(ctx.hasAnyKind(Context.kindBit(ASTConstants.ConstantDeclKind)));
		assertFalse(ctx.hasAnyKind(Context.kindBit(ASTConstants.FormalParamKind)));

		// Debugger tests construct contexts with null SymbolNode names.
		final Context nullNamed = Context.Empty.cons(null, IntValue.ValOne);
		assertEquals(IntValue.ValOne, nullNamed.lookup((SymbolNode) null));
		assertNull(nullNamed.lookup(c));
		final Context copied = nullNamed.deepCopy();
		assertEquals(IntValue.ValOne, copied.getValue());
		assertNull(copied.getName());
	}

	@Test
	public void testBuiltTableInspectionAndForEachMatchCons() {
		final DummySymbolNode a = new DummySymbolNode("a", ASTConstants.ConstantDeclKind);
		final DummySymbolNode b = new DummySymbolNode("b", ASTConstants.ConstantDeclKind);
		final DummySymbolNode p = new DummySymbolNode("p", ASTConstants.FormalParamKind);

		final Context consCtx = Context.branch(
				Context.Empty.cons(a, IntValue.ValZero).cons(b, IntValue.ValOne))
				.cons(p, IntValue.ValZero);
		final Context.BuiltTable t = new Context.BuiltTable(
				new SymbolNode[] { a, b },
				new Object[] { IntValue.ValZero, IntValue.ValOne },
				2, 0);
		final Context tableCtx = Context.branch(Context.Empty.consTable(t))
				.cons(p, IntValue.ValZero);

		assertEquals(consCtx.depth(), tableCtx.depth());
		assertEquals(consCtx.toString(), tableCtx.toString());
		assertEquals(consCtx.toMap(), tableCtx.toMap());
		assertEquals(
				consCtx.lookup(s -> s != null && s.getName().equals(b.getName())),
				tableCtx.lookup(s -> s != null && s.getName().equals(b.getName())));
		assertEquals(
				consCtx.lookupName(s -> s != null && s.getName().equals(a.getName())),
				tableCtx.lookupName(s -> s != null && s.getName().equals(a.getName())));

		final List<String> expectedOrder = new ArrayList<>();
		consCtx.forEach((k, v) -> expectedOrder.add(k.getName() + "=" + v));
		final List<String> actualOrder = new ArrayList<>();
		tableCtx.forEach((k, v) -> actualOrder.add(k.getName() + "=" + v));
		assertEquals(expectedOrder, actualOrder);

		final Context copy = tableCtx.deepCopy();
		assertEquals(IntValue.ValZero, copy.lookup(a));
		assertEquals(IntValue.ValOne, copy.lookup(b));
		assertEquals(IntValue.ValZero, copy.lookup(p));
	}

	@Test
	public void testBuiltTableRejectsInvalidArguments() {
		final DummySymbolNode a = new DummySymbolNode("a", ASTConstants.ConstantDeclKind);
		expectIAE(() -> new Context.BuiltTable(new SymbolNode[0], new Object[0], -1, 0));
		expectIAE(() -> new Context.BuiltTable(null, new Object[0], 0, 0));
		expectIAE(() -> new Context.BuiltTable(new SymbolNode[0], null, 0, 0));
		expectIAE(() -> new Context.BuiltTable(new SymbolNode[0], new Object[1], 1, 0));
		expectIAE(() -> new Context.BuiltTable(new SymbolNode[] { null }, new Object[] { "v" }, 1, 0));
		expectIAE(() -> new Context.BuiltTable(new SymbolNode[] { a }, new Object[] { null }, 1, 0));
	}

	private static void expectIAE(final Runnable r) {
		try {
			r.run();
			fail("Expected IllegalArgumentException");
		} catch (IllegalArgumentException expected) {
			// expected
		}
	}

	@Test
	public void testRandomizedDifferentialEquivalence() {
		final int[] kinds = {
				ASTConstants.ConstantDeclKind,
				ASTConstants.VariableDeclKind,
				ASTConstants.FormalParamKind,
				ASTConstants.UserDefinedOpKind,
				ASTConstants.BuiltInKind,
				ASTConstants.BoundSymbolKind,
				-1,
		};
		final DummySymbolNode[] syms = new DummySymbolNode[32];
		for (int i = 0; i < syms.length; i++) {
			syms[i] = new DummySymbolNode("s" + (i % 12), kinds[i % kinds.length]);
		}
		final Random rng = new Random(0xC0FFEE);
		for (int trial = 0; trial < 500; trial++) {
			Context actual = Context.Empty;
			RefCtx ref = RefCtx.EMPTY;
			final int steps = 1 + rng.nextInt(20);
			boolean hasNullNonBranch = false;
			for (int s = 0; s < steps; s++) {
				final int op = rng.nextInt(10);
				if (op < 5) {
					final DummySymbolNode sym = syms[rng.nextInt(syms.length)];
					final Value val = IntValue.gen(rng.nextInt(50));
					actual = actual.cons(sym, val);
					ref = ref.cons(sym, val);
				} else if (op < 8) {
					final int cnt = rng.nextInt(8);
					final SymbolNode[] k = new SymbolNode[cnt];
					final Object[] v = new Object[cnt];
					for (int i = 0; i < cnt; i++) {
						final DummySymbolNode sym = syms[rng.nextInt(syms.length)];
						final Value val = IntValue.gen(rng.nextInt(50));
						k[i] = sym;
						v[i] = val;
						ref = ref.cons(sym, val);
					}
					actual = actual.consTable(new Context.BuiltTable(k, v, cnt, 0));
				} else if (op == 8) {
					actual = Context.branch(actual);
					ref = ref.branch();
				} else {
					final Value val = IntValue.gen(rng.nextInt(50));
					actual = actual.cons(null, val);
					ref = ref.cons(null, val);
					hasNullNonBranch = true;
				}
			}

			for (DummySymbolNode sym : syms) {
				assertEquals(ref.lookup(sym), actual.lookup(sym));
				assertEquals(ref.lookup(sym, false), actual.lookup(sym, false));
				if (!hasNullNonBranch) {
					assertEquals(ref.lookup(sym, true), actual.lookup(sym, true));
				}
			}
			assertEquals(ref.lookup(null), actual.lookup((SymbolNode) null));
			assertEquals(ref.lookup(null, true), actual.lookup(null, true));
			assertEquals(ref.toStr(), actual.toString());
			assertEquals(ref.toMap(), actual.toMap());
			if (ref != RefCtx.EMPTY) {
				assertEquals(ref.depth(), actual.depth());
			}
			final DummySymbolNode target = syms[rng.nextInt(syms.length)];
			final Function<SymbolNode, Boolean> pred = x -> x == target;
			assertEquals(ref.lookupPred(pred), actual.lookup(pred));
			assertEquals(ref.lookupNamePred(pred), actual.lookupName(pred));

			final List<String> refEntries = new ArrayList<>();
			ref.forEach((k, v) -> refEntries.add((k == null ? "null" : k.getName()) + "=" + v));
			final List<String> actEntries = new ArrayList<>();
			actual.forEach((k, v) -> actEntries.add((k == null ? "null" : k.getName()) + "=" + v));
			assertEquals(refEntries, actEntries);

			final Context copy = actual.deepCopy();
			assertEquals(ref.toStr(), copy.toString());
		}
	}

	private static final class RefCtx {
		final SymbolNode name;
		final Object value;
		final RefCtx next;
		static final RefCtx EMPTY = new RefCtx(null, null, null);

		RefCtx(SymbolNode n, Object v, RefCtx next) {
			this.name = n;
			this.value = v;
			this.next = next;
		}

		RefCtx cons(SymbolNode n, Object v) {
			return new RefCtx(n, v, this);
		}

		RefCtx branch() {
			return new RefCtx(null, null, this);
		}

		Object lookup(SymbolNode var) {
			for (RefCtx cur = this; cur != EMPTY; cur = cur.next) {
				if (var == cur.name) {
					return cur.value;
				}
			}
			return null;
		}

		Object lookup(SymbolNode var, boolean cutoff) {
			if (!cutoff) {
				return lookup(var);
			}
			if (var == null) {
				return null;
			}
			for (RefCtx cur = this; cur != EMPTY; cur = cur.next) {
				if (cur.name != null) {
					if (var == cur.name) {
						return cur.value;
					}
				} else {
					return null;
				}
			}
			return null;
		}

		Object lookupPred(Function<SymbolNode, Boolean> f) {
			for (RefCtx cur = this; cur != EMPTY; cur = cur.next) {
				if (f.apply(cur.name)) {
					return cur.value;
				}
			}
			return null;
		}

		SymbolNode lookupNamePred(Function<SymbolNode, Boolean> f) {
			for (RefCtx cur = this; cur != EMPTY; cur = cur.next) {
				if (f.apply(cur.name)) {
					return cur.name;
				}
			}
			return null;
		}

		void forEach(java.util.function.BiConsumer<SymbolNode, Object> c) {
			for (RefCtx cur = this; cur != EMPTY; cur = cur.next) {
				if (cur.name != null || cur.value != null) {
					c.accept(cur.name, cur.value);
				}
			}
		}

		Map<UniqueString, Value> toMap() {
			if (this == EMPTY) {
				return new HashMap<>();
			}
			if (this.name == null) {
				return this.next.toMap();
			}
			final Map<UniqueString, Value> res = new HashMap<>();
			res.put(this.name.getName(),
					this.value instanceof Value ? (Value) this.value : new StringValue(this.value.toString()));
			RefCtx cur;
			for (cur = this.next; cur != EMPTY && cur.name != null; cur = cur.next) {
				res.put(cur.name.getName(),
						cur.value instanceof Value ? (Value) cur.value : new StringValue(cur.value.toString()));
			}
			res.putAll(cur.toMap());
			return res;
		}

		StringBuffer toStr(StringBuffer sb) {
			if (this == EMPTY) {
				return sb;
			}
			if (this.name == null) {
				return this.next.toStr(sb);
			}
			if (sb.length() > 1) {
				sb.append(", ");
			}
			sb.append(this.name.getName()).append("->").append(this.value);
			RefCtx cur;
			for (cur = this.next; cur != EMPTY && cur.name != null; cur = cur.next) {
				sb.append(", ").append(cur.name.getName()).append("->").append(cur.value);
			}
			cur.toStr(sb);
			return sb;
		}

		String toStr() {
			final StringBuffer sb = new StringBuffer("[");
			toStr(sb);
			sb.append("]");
			return sb.toString();
		}

		int depth() {
			int d = 0;
			for (RefCtx cur = this; cur != EMPTY; cur = cur.next) {
				d++;
			}
			return d;
		}
	}

	private static class DummySymbolNode extends SymbolNode {
		DummySymbolNode(String name, int kind) {
			super(kind, new SyntaxTreeNode(), UniqueString.uniqueStringOf(name));
		}

		@Override
		public int getArity() {
			return 0;
		}

		@Override
		public boolean isLocal() {
			return false;
		}

		@Override
		public boolean match(OpApplNode test, ModuleNode mn, Errors errors) throws AbortException {
			return false;
		}

		@Override
		protected Element getSymbolElement(Document doc, SymbolContext context,
				BiPredicate<SemanticNode, SemanticNode> filter) {
			return null;
		}

		@Override
		protected String getNodeRef() {
			return null;
		}
	}
}
