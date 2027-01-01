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

package tlc2.tool.liveness;

import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;

/**
 * {@link TableauNodePtrTable} (and its sibling {@link NodePtrTable} for
 * tableau-less liveness checking) is a - highly optimized - set of all nodes in
 * the behavior graph {@link TableauDiskGraph}.
 * <p>
 * Each node in the behavior graph consists of the pair <<state, tidx>> (where
 * state is a state's fingerprint) and auxiliary information. The auxiliary
 * information is:
 * <ul>
 * <li>An offset into the second set (@see {@link AbstractDiskGraph#nodeRAF})
 * which represents the arcs between the nodes (logically outgoing transitions).
 * Technically this is a pointer location into the second disk file of
 * {@link TableauDiskGraph}.</li>
 * <li>The node's link number during Tarjan's SCC search.</li>
 * <li>A flag if the node is done or not (see {@link TableauNodePtrTable#UNDONE}
 * below).</li>
 * <li>A flag that marks a node an initial node.</li>
 * <li>A flag if the node has been seen before during error trace re-creation
 * (see {@link LiveWorker#printTrace}.</li>
 * </ul>
 * <p>
 * The last item indicates that this class is used in two scenarios. It's
 * primary purpose is to be the backing store of the liveness/behavior disc
 * graph. Additionally though, LiveWorker#printTrace independently instantiates
 * a new {@link TableauNodePtrTable} to do its work.
 * <p>
 * To minimize {@link TableauNodePtrTable}'s space/memory requirements, the
 * auxiliary information replace each other depending on the phase of liveness
 * checking.<br>
 * During model checking (safety checking) the auxiliary information is set to a
 * pointer location (long) pointing into the arcs set and the high bits of the
 * long are used to mark nodes as done or undone.<br>
 * As soon as the SCC search starts, the pointer location is replaced by the SCC
 * link number.<br>
 * Once a liveness violation has been detected, the seen flag is set during the
 * error trace path reconstruction.
 * <p>
 * Internally {@link TableauNodePtrTable} hashes the node's fingerprint to a
 * bucket address. In case of hash collision, open addressing is used.
 * 
 * 
 * 
 * Each int[] node has the following format:
 *
 *	+---------------------------------+
 *	| 32 high-order bits of key       | \
 *	+---------------------------------+  |  header
 *	| 32 low-order bits of key        | /
 *	+---------------------------------+
 *	| 32 bit tidx (\in Nat)           | \
 *	+---------------------------------+  |
 *	| 32 high-order bits of aux info  |  |  repeated 0..N times
 *	+---------------------------------+  |
 *	| 32 low-order bits of aux info   |  |
 *	+---------------------------------+ /
 *	
 *	The 64-bit auxiliary information is one of:
 *	
 *	    - UNDONE (a specific negative long with high-order bits equal to -2)
 *	    - DONE (a specific negative long with high-order bits equal to -3)
 *	    - a positive long representing an offset into the disk graph file
 *
 *  If setDone(fp) is called before any put for that fingerprint fp, only the
 *  header will be created.
 *
 */
public class TableauNodePtrTable {

	/**
	 * A node is marked UNDONE if it is:
	 * <ul>
	 * <li>An initial node <b>s0</b> and not yet visited again by
	 * LiveChecker#addNextState(<b>s0</b>)</li>
	 * <li>A previously unseen successor node <b>t</b> of a node <b>s</b> that
	 * is added as an outgoing transition of <b>s</b> when <b>s</b> is being
	 * added via LiveChecker#addNextState(<b>s</b> )</li>
	 * </ul>
	 * <p>
	 * It logically markers the successor node <b>t</b> to be incomplete which
	 * can only happen during liveness checking of a <b>partial</b> liveness
	 * graph.
	 */
	static final long UNDONE = 0xFFFFFFFE00000000L;
	static final long DONE = 0xFFFFFFFD00000000L;
	
	//@ public model \datagroup content;
	private /*@ spec_public */ int count; //@ in content;
	private /*@ spec_public */ int length; //@ in content;
	private /*@ spec_public */ int thresh; //@ in content;
	private /*@ spec_public */ int[][] nodes; //@ in content; maps nodes[*] \into content;

	public TableauNodePtrTable(int size) {
		this.count = 0;
		this.length = size;
		this.thresh = (int) (size * 0.75);
		this.nodes = new int[size][];
	}

	/* The number of elements in this table. */
	public final int size() {
		return this.count;
	}

	public final int getSize() {
		return this.length;
	}

	/**
	 * Return the value associated with the key <k, tidx> if the table contains
	 * <k, tidx>. Otherwise, return -1.
	 */
	public final long get(final long k, final int tidx) {
		assert tidx >= -1;
		if (count >= thresh) {
			this.grow();
		}
		int loc = ((int) k & 0x7FFFFFFF) % this.length;
		while (true) {
			int[] node = this.nodes[loc];
			if (node == null) {
				return -1;
			}
			if (getKey(node) == k) {
				int idx = getIdx(node, tidx);
				if (idx == -1) {
					return -1;
				}
				return getElem(node, idx);
			}
			loc = (loc + 1) % this.length;
		}
	}

	public final void put(final long k, final int tidx) {
		// Writing (long) UNDONE will result in node[3] = -2,
		// and DONE will be node[3] = -3.  isDone is
		// true if node[3] = -2.  Method setDone also sets
		// node[3] = - 3 to mark the node as done.
		put(k, tidx, UNDONE, DONE);
	}
	
	/**
	 * Add the triple <k, tidx, elem> into the table. If the table already contains
	 * and entry with the composite key <k, tdix>, the old elem will be replaced with
	 * the new one.
	 */
	public final void put(long k, int tidx, long elem) {
		put(k, tidx, elem, elem);
	}

	private final void put(long k, int tidx, long addElem, long newElem) {
		assert tidx >= -1;
		if (this.count >= this.thresh) {
			this.grow();
		}
		int loc = ((int) k & 0x7FFFFFFF) % this.length;
		while (true) {
			int[] node = this.nodes[loc];
			if (node == null) {
				this.nodes[loc] = addElem(k, tidx, addElem);
				this.count++;
				return;
			}
			// Verify that the node at position loc has the correct key. Due to
			// hash collisions, it might be a different node that hashes to the
			// same bucket. If this is the case, increment the location to check
			// the next bucket (loc + 1 below).
			if (getKey(node) == k) {
				// Iff this is the correct key, search through the nodes and get
				// the one with the matching tableau index.
				int cloc = getIdx(node, tidx);
				if (cloc == -1) {
					// The list of nodes does not contain the give tableau idx
					// yet, thus append a new element. Technically, it means we
					// grow the nodes array by three and insert the tableau idx
					// and its element.
					this.nodes[loc] = appendElem(node, tidx, newElem);
				} else {
					// Nodes already contains an entry for the given tableau.
					// Update its element. The element is either a pointer
					// location, MAX_LINK, MAX_PTR or a REACHABLE mark. The
					// previous value is overwritten.
					putElem(this.nodes[loc], addElem, cloc);
				}
				return;
			}
			loc = (loc + 1) % this.length;
		}
	}

	/**
	 * Return k's location if the table contains <k, tidx>. Otherwise, return
	 * -1.
	 *
	 * This method must not resize or rehash the table because
	 * LiveWorker.checkComponent relies on stable bucket
	 * locations throughout the SCC acceptance scan.
	 */
	public final int getLoc(long k, int tidx) {
		assert tidx >= -1;
		if (this.length == 0) {
			return -1;
		}
		int loc = ((int) k & 0x7FFFFFFF) % this.length;
		final int start = loc;
		while (true) {
			int[] node = this.nodes[loc];
			if (node == null) {
				return -1;
			}
			if (getKey(node) == k) {
				if (getIdx(node, tidx) == -1) {
					return -1;
				}
				return loc;
			}
			loc = (loc + 1) % this.length;
			// A full table has no empty bucket. If the key is absent,
			// stop after probing every bucket once.
			if (loc == start) {
				return -1;
			}
		}
	}

	/* Return all nodes with key k. Return null if this does not contain k. */
	public final int[] getNodes(long k) {
		if (count >= thresh) {
			this.grow();
		}
		int loc = ((int) k & 0x7FFFFFFF) % this.length;
		while (true) {
			int[] node = this.nodes[loc];
			if (node == null) {
				return null;
			}
			if (getKey(node) == k) {
				return this.nodes[loc];
			}
			loc = (loc + 1) % this.length;
		}
	}

	/* Return k's location. Return -1 if this does not contain k. */
	public final int getNodesLoc(long k) {
		if (count >= thresh) {
			this.grow();
		}
		int loc = ((int) k & 0x7FFFFFFF) % this.length;
		while (true) {
			int[] node = this.nodes[loc];
			if (node == null) {
				return -1;
			}
			if (getKey(node) == k) {
				return loc;
			}
			loc = (loc + 1) % this.length;
		}
	}

	public final int[] getNodesByLoc(int loc) {
		return this.nodes[loc];
	}

	/**
	 * Persist in-memory-only state of this table during checkpointing: recorded
	 * entries that do not yet have a non-negative on-disk pointer (UNDONE/DONE)
	 * and key-only done entries (buckets with no recorded tableau indices).
	 */
	public final void writeChkpt(final DataOutputStream dos) throws IOException {
		int nonDiskCount = 0;
		int keyOnlyCount = 0;
		final int elemLen = getElemLength();
		for (int i = 0; i < this.nodes.length; i++) {
			final int[] node = this.nodes[i];
			if (node == null) {
				continue;
			}
			if (node.length == 2) {
				keyOnlyCount++;
			} else {
				for (int j = 2; j < node.length; j += elemLen) {
					if (getElem(node, j) < 0) {
						nonDiskCount++;
					}
				}
			}
		}
		dos.writeInt(nonDiskCount);
		for (int i = 0; i < this.nodes.length; i++) {
			final int[] node = this.nodes[i];
			if (node == null || node.length == 2) {
				continue;
			}
			final long fp = getKey(node);
			for (int j = 2; j < node.length; j += elemLen) {
				final long elem = getElem(node, j);
				if (elem < 0) {
					dos.writeLong(fp);
					dos.writeInt(node[j]);
					dos.writeLong(elem);
				}
			}
		}
		dos.writeInt(keyOnlyCount);
		for (int i = 0; i < this.nodes.length; i++) {
			final int[] node = this.nodes[i];
			if (node != null && node.length == 2) {
				dos.writeLong(getKey(node));
			}
		}
	}

	/**
	 * Restore in-memory-only state persisted by {@link #writeChkpt(DataOutputStream)}.
	 * Existing on-disk entries already loaded into this table are preserved.
	 */
	public final void readChkpt(final DataInputStream dis) throws IOException {
		final int nonDiskCount = dis.readInt();
		for (int i = 0; i < nonDiskCount; i++) {
			final long fp = dis.readLong();
			final int tidx = dis.readInt();
			final long elem = dis.readLong();
			if (this.get(fp, tidx) == -1) {
				this.put(fp, tidx, elem);
			}
		}
		final int keyOnlyCount = dis.readInt();
		for (int i = 0; i < keyOnlyCount; i++) {
			final long fp = dis.readLong();
			this.setDone(fp);
		}
	}

	/**
	 * This method returns true iff we have already done the nodes with key k.
	 * If we have done with k and a new node is being added, we must get this
	 * new node done.
	 */
	public final boolean isDone(long k) {
		int[] node = this.getNodes(k);
		if (node == null) {
			return false;
		}
		if (node.length == 2) {
			return true;
		}
		// see NOT_DONE constant".
		return node[3] != -2;
	}

	// Called by addNextState
	public final int setDone(long k) {
		if (this.count >= this.thresh) {
			this.grow();
		}
		int loc = ((int) k & 0x7FFFFFFF) % this.length;
		while (true) {
			int[] node = this.nodes[loc];
			if (node == null) {
				this.nodes[loc] = addKey(k);
				this.count++;
				return loc;
			}
			if (getKey(node) == k) {
				if (node.length > 2 && node[3] == -2) {
					// Set this to something other than -2 (see NOT_DONE).
					node[3] = -3;
				}
				return loc;
			}
			loc = (loc + 1) % this.length;
		}
	}

	//@ assignable content;
	private final void put(int[] node) {
		long k = getKey(node);
		int loc = ((int) k & 0x7FFFFFFF) % this.length;
		while (true) {
			if (this.nodes[loc] == null) {
				this.nodes[loc] = node;
				return;
			}
			loc = (loc + 1) % this.length;
		}
	}
	
	/**
	 * Clears the seen flag of all records set by static setSeen(..) calls
	 * earlier.
	 * <p>
	 * Post-Condition: None of the records is marked seen.
	 * 
	 * @see TableauNodePtrTable#setSeen(int[])
	 * @see TableauNodePtrTable#setSeen(int[], int)
	 */
	public final void resetElems() {
		// Only called when the error trace is being printed. 
		for (int i = 0; i < this.nodes.length; i++) {
			int[] node = this.nodes[i];
			if (node != null) {
				for (int j = 3; j < node.length; j += getElemLength()) {
					node[j] &= 0x7FFFFFFF; // Clear the MSB set by setSeen(..)
				}
			}
		}
	}

	/* Double the table when the table is full by the threshhold. */
	//@ requires 0 <= length;
	private final void grow() {
		this.length = (int) Math.min(2L * this.length + 1, Integer.MAX_VALUE);
		this.thresh = (int) (this.length * 0.75);
		int[][] oldNodes = this.nodes;
		this.nodes = new int[this.length][];
		//@ maintaining 0 <= i;
		//@ loop_writes i, content;
		for (int i = 0; i < oldNodes.length; i++) {
			int[] node = oldNodes[i];
			if (node != null) {
				this.put(node);
			}
		}
	}
	
	/**
	 * @return The length of an elem "record" in nodes[]
	 */
	public int getElemLength() {
		return 3;
	}

	/*
	 * Private static helper methods below
	 */

	private static int[] addKey(long key) {
		int[] node = new int[2];
		node[0] = (int) (key >>> 32);
		node[1] = (int) (key & 0xFFFFFFFFL);
		return node;
	}

	protected int[] addElem(long key, int tidx, long elem) {
		assert tidx >= -1;
		int[] node = new int[3 + getElemLength() - 1];
		node[0] = (int) (key >>> 32);
		node[1] = (int) (key & 0xFFFFFFFFL);
		node[2] = tidx;
		node[3] = (int) (elem >>> 32);
		node[4] = (int) (elem & 0xFFFFFFFFL);
		return node;
	}

	protected int[] appendElem(int[] node, int tidx, long elem) {
		assert tidx >= -1;
		int len = node.length;
		int[] newNode = new int[len + getElemLength()];
		System.arraycopy(node, 0, newNode, 0, len);
		newNode[len] = tidx;
		newNode[len + 1] = (int) (elem >>> 32);
		newNode[len + 2] = (int) (elem & 0xFFFFFFFFL);
		return newNode;
	}

	/*
	 * Static helper methods below
	 */
	
	public static long getKey(int[] node) {
		long high = node[0];
		long low = node[1];
		return (high << 32) | (low & 0xFFFFFFFFL);
	}

	public static long getElem(int[] node, int loc) {
		long high = node[loc + 1];
		long low = node[loc + 2];
		return (high << 32) | (low & 0xFFFFFFFFL);
	}
	

	public final int getIdx(int[] node, int tidx) {
		assert tidx >= -1;
		int len = node.length;
		for (int i = 2; i < len; i += getElemLength()) {
			if (node[i] == tidx) {
				return i;
			}
		}
		return -1;
	}
	
	public int getElemTidx(int[] node, int loc) {
		// This implementation does not store the tableau index.
		return -1;
	}

	public void putElem(int[] node, long elem, int tableauIdx, int loc) {
		assert tableauIdx >= -1;
		node[loc + 1] = (int) (elem >>> 32);
		node[loc + 2] = (int) (elem & 0xFFFFFFFFL);
		// ignores tableau index
	}

	public static void putElem(int[] node, long elem, int loc) {
		node[loc + 1] = (int) (elem >>> 32);
		node[loc + 2] = (int) (elem & 0xFFFFFFFFL);
	}

	public static int getTidx(int[] node, int loc) {
		return node[loc];
	}

	/*
	 * Helper methods used by LiveWorker#printTrace(..) only. Note that
	 * printTrace does not use the TNPT instance of the DiskGraph but its own
	 * instance only containing a single SCC.
	 */
	public static final int END_MARKER = -1;
	
	public static int startLoc(int[] node) {
		return (node.length > 2) ? 2 : END_MARKER;
	}

	public static int nextLoc(int[] node, int curLoc) {
		int loc = curLoc + 3;
		return (loc < node.length) ? loc : END_MARKER;
	}

	/**
	 * @param nodes
	 * @return True, iff the record at tloc has been marked seen.
	 * @see TableauNodePtrTable#setSeen(int[], int)
	 */
	public static boolean isSeen(int[] nodes, int tloc) {
		return getElem(nodes, tloc) < 0;
	}

	/**
	 * Marks the record at tloc seen.
	 * 
	 * @param nodes
	 * @see TableauNodePtrTable#setSeen(int[])
	 * @see TableauNodePtrTable#resetElems()
	 */
	public static void setSeen(int[] nodes, int tloc) {
		long ptr = getElem(nodes, tloc);
		putElem(nodes, (ptr | 0x8000000000000000L), tloc); // Set the MSB
	}

	public static long getPtr(long ptr) {
		return (ptr & 0x7FFFFFFFFFFFFFFFL);
	}

	/**
	 * @see TableauNodePtrTable#setSeen(int[])
	 * @param nodes
	 * @return True, iff the record has been marked seen.
	 */
	public static boolean isSeen(int[] nodes) {
		return nodes[3] < 0;
	}

	/**
	 * Marks this record seen.
	 * 
	 * @param nodes
	 * @see TableauNodePtrTable#resetElems()
	 */
	public static void setSeen(int[] nodes) {
		nodes[3] |= 0x80000000; // Set the MSB
	}

	public static final int NO_PARENT = -1;
	
	public static int getParent(int[] nodes) {
		return nodes[4];
	}

	public static void setParent(int[] nodes, int loc) {
		assert loc >= NO_PARENT && loc <= AbstractDiskGraph.MAX_PTR;
		nodes[4] = loc;
	}

  	/*
	 * The detailed formatter below can be activated in Eclipse's variable view
	 * by choosing "New detailed formatter" from the nodePtrTable's context menu.
	 * Insert "TableauNodePtrTable.DetailedFormatter.toString(this);".
	 */
  	public static class DetailedFormatter {
  		public static String toString(final TableauNodePtrTable table) {
  			final StringBuffer buf = new StringBuffer(table.count);
  			for (int i = 0; i < table.nodes.length; i++) {
  				if (table.nodes[i] != null) {
  					final int[] node = table.nodes[i];
  					
  					// fingerprint
  					final long fp = ((long) node[0] << 32) | ((long) node[1] & 0xFFFFFFFFL);
  					buf.append("fp (key): " + fp);
  					buf.append(" (idx: " + i + ")");
  					buf.append(" isDone: " + (node.length == 2 || (node.length > 2 && node[3] != -2)));
  					buf.append("\n");
  					
					// A node maintains n records. Each record logically
					// contains information - combined with the fingerprint -
					// about the full tuple <<fp, tidx, loc>>.
  					// Depending on the state of the record, the loc might
  					// also be overwritten by the SCC link number. 
  					int j = 2;
  					for (; j < node.length - 1; j+=table.getElemLength()) { // don't miss the ptr at the end
  						buf.append("\t");
  						// tableau index
  						final int tidx = node[j];
  						buf.append(" tidx: " + tidx);
  						// element
  						final long elem = getElem(node, j);
  						if (AbstractDiskGraph.isFilePointer(elem)) {
  							if (elem == UNDONE) {
  								buf.append("  ptr: undone");
  							} else if (elem == DONE) {
  								buf.append("  ptr: done");
  							} else {
  								buf.append("  ptr: " + elem);
  							}
  						} else if (AbstractDiskGraph.MAX_PTR == elem){
  							buf.append(" elem: Init State");
  						} else {
  							final long offset = AbstractDiskGraph.MAX_PTR + 1;
  							buf.append(" pred: " + (elem - offset));
  						}
  						final int predTidx = table.getElemTidx(node, j);
  						if (predTidx != -1) {
  							buf.append(" predtidx: " + predTidx);
  						}
  						buf.append(", isSeen: " + !isSeen(node, j));
  						buf.append("\n");
  					}
  				}
  			}
  			return buf.toString();
  		}
  	}

	public String toDotViz() {
		final StringBuffer sb = new StringBuffer();
		sb.append("subgraph cluster_table {");
		sb.append("graph[style=bold];");
		sb.append("label = \"NodePtrTable\" style=\"solid\"\n");
		sb.append("node [ labeljust=\"l\",shape=record ]\n");
		
		sb.append("key [label=<<table border=\"1\" cellpadding=\"2\" cellspacing=\"0\" cellborder=\"1\">\n");
		sb.append("<tr> "
				+ "<td BGCOLOR=\"lightblue\">fp</td> "
				+ "<td BGCOLOR=\"lightblue\">tid</td> "
				+ "<td BGCOLOR=\"lightblue\">idx</td> "
				+ "<td BGCOLOR=\"lightblue\">isDone</td> "
				+ "<td BGCOLOR=\"lightblue\">isSeen</td> "
				+ "<td BGCOLOR=\"lightblue\">ptr</td> "
				+ "<td BGCOLOR=\"lightblue\">pred tid</td> "
				+ "</tr>\n");
		
		for (int i = 0; i < nodes.length; i++) {
			if (nodes[i] != null) {
				final int[] node = nodes[i];
				
				final long fp = ((long) node[0] << 32) | ((long) node[1] & 0xFFFFFFFFL);
				
				
				int j = 2;
				if (j == node.length - 1) {
					sb.append(String.format(
							"<tr> <td>%s</td> <td>%s</td> <td>%s</td> <td>%s</td> <td>%s</td> <td>%s</td> <td>%s</td> </tr>\n",
							Long.toString(fp).substring(0, 6), "NA", i, isDone(fp), "NA", "NA", "NA"));
				}
				for (; j < node.length - 1; j+= getElemLength()) { // don't miss the ptr at the end

					// tableau index
					final int tidx = node[j];

					// element
					final String ptr; 
					final long elem = getElem(node, j);
					if (AbstractDiskGraph.isFilePointer(elem)) {
						if (elem == UNDONE) {
							ptr = "undone";
						} else if (elem == DONE) {
							ptr = "done";
						} else {
							ptr = Long.toString(elem);
						}
					} else if (AbstractDiskGraph.MAX_PTR == elem){
						ptr = "Initial";
					} else {
						final long offset = AbstractDiskGraph.MAX_PTR + 1;
						ptr = Long.toString(elem - offset);
					}

					
					final int predTidx = getElemTidx(node, j);
					final String predTid;
					if (predTidx != -1) {
						predTid = Integer.toString(predTidx);
					} else {
						predTid = "-";
					}
					
					sb.append(String.format(
							"<tr> <td>%s</td> <td>%s</td> <td>%s</td> <td>%s</td> <td>%s</td> <td>%s</td> <td>%s</td> </tr>\n",
							Long.toString(fp).substring(0, 6), tidx, i, isDone(fp), !isSeen(node, j), ptr, predTid));
				}
			}
		}
		sb.append("</table>>]\n");

		sb.append("}");
		
		return sb.toString();
	}
}
