/*******************************************************************************
 * Copyright (c) 2015 Microsoft Research. All rights reserved. 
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
 *
 * Contributors:
 *   Markus Alexander Kuppe - initial API and implementation
 ******************************************************************************/

package tlc2.value.impl;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;
import static org.junit.Assert.fail;

import org.junit.Test;

import util.Assert.TLCRuntimeException;
import util.InternTable;
import util.UniqueString;

public class RecordValueTest {

	/**
	 * Test method for {@link tlc2.value.impl.RecordValue#deepCopy()}.
	 * 
	 * This test reveals a bug in the implementation of RecordValue#deepCopy()
	 * when the original instance from which the deep copy has been created is
	 * normalized afterwards and the normalization incorrectly ripples through
	 * to the copy.
	 */
	@Test
	public void testDeepCopy() {
		final InternTable internTable = new InternTable(2);
		final UniqueString a = internTable.put("a");
		final UniqueString b = internTable.put("b");
		
		final Value aVal = new StringValue("aVal");
		final Value bVal = new StringValue("bVal");
		
		// Create the source to create a deep copy of
		final RecordValue orig = new RecordValue(new UniqueString[] {b, a}, new Value[] {bVal, aVal}, false);
		
		// Verify the mappings in RecordValue are correct
		assertTrue(orig.names[0].equals(b));
		assertTrue(orig.names[1].equals(a));
		assertTrue(orig.values[0].equals(bVal));
		assertTrue(orig.values[1].equals(aVal));
		
		// Make a deep copy of te origina record value
		final RecordValue deepCopy = (RecordValue) orig.deepCopy();
		
		// Normalize the original record value and check its mappings have been
		// re-organized
		orig.deepNormalize();
		assertTrue(orig.names[0].equals(a));
		assertTrue(orig.names[1].equals(b));
		assertTrue(orig.values[0].equals(aVal));
		assertTrue(orig.values[1].equals(bVal));
		
		// Check that the mappings in the deep copy didn't change.
		assertTrue(deepCopy.names[0].equals(b));
		assertTrue(deepCopy.names[1].equals(a));
		assertTrue(deepCopy.values[0].equals(bVal));
		assertTrue(deepCopy.values[1].equals(aVal));
	}

	@Test
	public void testErrorMessages() {
		final Value aVal = new StringValue("aVal");
		final RecordValue recVal = new RecordValue(UniqueString.of("a"), aVal);

		try{
			recVal.apply(new StringValue("b"), 0);
		} catch(util.Assert.TLCRuntimeException ex){
			assertTrue(ex.getMessage().contains("Attempted to access nonexistent field 'b' of record\n[a |-> \"aVal\"]"));
		}

		try{
			recVal.apply(IntValue.gen(0), 0);
		} catch(util.Assert.TLCRuntimeException ex){
			assertTrue(ex.getMessage().contains("Attempted to access record by a non-string argument: 0"));
		}

		try{
			recVal.select(IntValue.gen(0));
		} catch(util.Assert.TLCRuntimeException ex){
			assertTrue(ex.getMessage().contains("Attempted to access record by a non-string argument: 0"));
		}
	}

	// https://github.com/tlaplus/tlaplus/issues/1539
	@Test
	public void testEqualsFunctionOfDifferentDomainSize() {
		final RecordValue rcd = new RecordValue(UniqueString.of("a"), IntValue.gen(1));

		// <<1, 2>>
		final Value tuple = new TupleValue(IntValue.gen(1), IntValue.gen(2));
		assertFalse(rcd.equals(tuple));
		assertFalse(tuple.equals(rcd));

		// [x \in {1, 2} |-> 1]
		final Value fcn = new FcnRcdValue(new Value[] { IntValue.gen(1), IntValue.gen(2) },
				new Value[] { IntValue.gen(1), IntValue.gen(1) }, true);
		assertFalse(rcd.equals(fcn));
		assertFalse(fcn.equals(rcd));

		// <<>>
		final Value empty = new TupleValue(new Value[0]);
		assertFalse(rcd.equals(empty));
		assertFalse(empty.equals(rcd));
	}

	@Test
	public void testEqualsFunctionOfStringDomain() {
		final RecordValue rcd = new RecordValue(UniqueString.of("a"), IntValue.gen(1));

		// [x \in {"a"} |-> 1]
		final Value fcn = new FcnRcdValue(new Value[] { new StringValue("a") }, new Value[] { IntValue.gen(1) }, true);
		assertTrue(rcd.equals(fcn));
		assertTrue(fcn.equals(rcd));
	}

	@Test
	public void testEqualsIncomparableDomainOfSameSize() {
		final RecordValue rcd = new RecordValue(UniqueString.of("a"), IntValue.gen(1));

		// <<1>> has the domain {1}, which is incomparable with {"a"}.
		final Value tuple = new TupleValue(IntValue.gen(1));
		try {
			rcd.equals(tuple);
			fail();
		} catch (TLCRuntimeException expected) {
		}
		try {
			tuple.equals(rcd);
			fail();
		} catch (TLCRuntimeException expected) {
		}
	}

	@Test
	public void testEqualsNonFunction() {
		final RecordValue rcd = new RecordValue(UniqueString.of("a"), IntValue.gen(1));
		try {
			rcd.equals(IntValue.gen(1));
			fail();
		} catch (TLCRuntimeException e) {
			assertTrue(e.getMessage().contains("Attempted to check equality of record:\n[a |-> 1]\nwith non-record\n1"));
		}
	}

	@Test
	public void testCompareToFunctionOfDifferentDomainSize() {
		final RecordValue rcd = new RecordValue(UniqueString.of("a"), IntValue.gen(1));

		// <<1, 2>>
		final Value tuple = new TupleValue(IntValue.gen(1), IntValue.gen(2));
		assertTrue(rcd.compareTo(tuple) < 0);
		assertTrue(tuple.compareTo(rcd) > 0);

		// [x \in {1, 2} |-> 1]
		final Value fcn = new FcnRcdValue(new Value[] { IntValue.gen(1), IntValue.gen(2) },
				new Value[] { IntValue.gen(1), IntValue.gen(1) }, true);
		assertTrue(rcd.compareTo(fcn) < 0);
		assertTrue(fcn.compareTo(rcd) > 0);

		// <<>>
		final Value empty = new TupleValue(new Value[0]);
		assertTrue(rcd.compareTo(empty) > 0);
		assertTrue(empty.compareTo(rcd) < 0);
	}

	@Test
	public void testCompareToFunctionOfStringDomain() {
		final RecordValue rcd = new RecordValue(UniqueString.of("a"), IntValue.gen(1));

		// [x \in {"a"} |-> 1]
		final Value fcn = new FcnRcdValue(new Value[] { new StringValue("a") }, new Value[] { IntValue.gen(1) }, true);
		assertTrue(rcd.compareTo(fcn) == 0);
		assertTrue(fcn.compareTo(rcd) == 0);
	}

	@Test
	public void testCompareToIncomparableDomainOfSameSize() {
		final RecordValue rcd = new RecordValue(UniqueString.of("a"), IntValue.gen(1));

		// <<1>> has the domain {1}, which is incomparable with {"a"}.
		final Value tuple = new TupleValue(IntValue.gen(1));
		try {
			rcd.compareTo(tuple);
			fail();
		} catch (TLCRuntimeException expected) {
		}
		try {
			tuple.compareTo(rcd);
			fail();
		} catch (TLCRuntimeException expected) {
		}
	}

	@Test
	public void testCompareToNonFunction() {
		final RecordValue rcd = new RecordValue(UniqueString.of("a"), IntValue.gen(1));
		try {
			rcd.compareTo(IntValue.gen(1));
			fail();
		} catch (TLCRuntimeException e) {
			assertTrue(e.getMessage().contains("Attempted to compare record:\n[a |-> 1]\nwith non-record\n1"));
		}
	}

	@Test
	public void testSetOfRecordAndFunctionOfDifferentDomainSize() {
		final Value rcd = new RecordValue(UniqueString.of("a"), IntValue.gen(1));
		final Value tuple = new TupleValue(IntValue.gen(1), IntValue.gen(2));

		// {[a |-> 1], <<1, 2>>} and {<<1, 2>>, [a |-> 1]}
		final SetEnumValue rcdFirst = new SetEnumValue(new Value[] { rcd, tuple }, false);
		final SetEnumValue tupleFirst = new SetEnumValue(new Value[] { tuple, rcd }, false);
		assertTrue(rcdFirst.size() == 2);
		assertTrue(tupleFirst.size() == 2);
		assertTrue(rcdFirst.equals(tupleFirst));

		assertTrue(rcdFirst.member(rcd));
		assertTrue(rcdFirst.member(tuple));
		assertFalse(rcdFirst.member(new RecordValue(UniqueString.of("a"), IntValue.gen(2))));
		assertFalse(rcdFirst.member(new TupleValue(IntValue.gen(1), IntValue.gen(3))));
	}
}
