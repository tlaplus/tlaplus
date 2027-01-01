// Copyright (c) 2003 Compaq Corporation.  All rights reserved.
// Portions Copyright (c) 2003 Microsoft Corporation.  All rights reserved.
// Copyright (c) 2025, Oracle and/or its affiliates.
// Last modified on Wed 12 Jul 2017 at 16:10:00 PST by ian morris nieves
//      modified on Wed  4 Jul 2007 at 17:31:23 PST by lamport
//      modified on Thu Dec  6 21:46:34 PST 2001 by yuanyu

package tlc2.value.impl;

import java.io.IOException;
import java.io.ObjectInputStream;
import java.io.ObjectOutputStream;

import tla2sany.semantic.FormalParamNode;
import tla2sany.semantic.SemanticNode;
import tla2sany.semantic.SymbolNode;
import tlc2.TLCGlobals;
import tlc2.tool.EvalControl;
import tlc2.tool.EvalException;
import tlc2.tool.FingerprintException;
import tlc2.tool.ITool;
import tlc2.tool.TLCState;
import tlc2.tool.TLCStateFun;
import tlc2.tool.coverage.CostModel;
import tlc2.util.Context;
import tlc2.value.IFcnLambdaValue;
import tlc2.value.IMVPerm;
import tlc2.value.IValue;
import tlc2.value.IValueOutputStream;
import tlc2.value.Values;
import util.Assert;
import util.UniqueString;

public class FcnLambdaValue extends Value implements FunctionValue, IFcnLambdaValue {
  private final FcnParams params;      // the function formals
  public final SemanticNode body;      // the function body
  private ValueExcept[] excepts;  // the EXCEPTs
  private final ITool tool;
  private Context con;
  private final TLCState state;
  private final TLCState pstate;
  private int control;
  public volatile FcnRcdValue fcnRcd;

	/*
	 * Constructor: E.g. [ s \in {"A", "B", "C"} |-> "foo" ] where s \in {"A", "B",
	 * "C"} is FcnLambdaValue and body is the expression "foo".
	 */
  public FcnLambdaValue(FcnParams params, SemanticNode body, ITool tool,
      Context c, TLCState s0, TLCState s1, int control) {
    this.params = params;
    this.body = body;
    this.excepts = null;
    this.tool = tool;
    this.con = c;
    this.state = s0.copy();  // copy() added 12 Mar 2010 by Yuan Yu.
    if (s1 != null) {        // see SetPredValue constructor.
        this.pstate = s1.copy();
    } else {
        this.pstate = null;
    }

    this.control = control;
    this.fcnRcd = null;
  }

  public FcnLambdaValue(FcnParams params, SemanticNode body, ITool tool,
	      Context c, TLCState s0, TLCState s1, int control, CostModel cm) {
	  this(params, body, tool, c, s0, s1, control);
	  this.cm = cm;
  }

  public FcnLambdaValue(FcnLambdaValue fcn, ITool tool) {
    this.params = fcn.params;
    this.body = fcn.body;
    this.excepts = fcn.excepts;
    this.tool = tool;
    this.con = fcn.con;
    this.state = fcn.state;
    this.pstate = fcn.pstate;
    this.control = fcn.control;
    this.fcnRcd = fcn.fcnRcd;
  }

  public FcnLambdaValue(FcnLambdaValue fcn) {
	  this(fcn, fcn.tool);
  }

  @Override
  public final byte getKind() { return FCNLAMBDAVALUE; }

  public final void makeRecursive(SymbolNode fname) {
    try {
      this.con = this.con.cons(fname, this);
      this.control = EvalControl.setKeepLazy(this.control);
    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

  @Override
  public final int compareTo(Object obj) {
    try {
      FcnRcdValue fcn = (FcnRcdValue) this.toFcnRcd();
      return fcn.compareTo(obj);
    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

  public final boolean equals(Object obj) {
    try {
      FcnRcdValue fcn = (FcnRcdValue) this.toFcnRcd();
      return fcn.equals(obj);
    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

  @Override
  public final boolean member(Value elem) {
    try {
      Assert.fail("Attempted to check if the value:\n" + Values.ppr(elem.toString()) +
      "\nis an element of the function " + Values.ppr(this.toString()), getSource());
      return false;   // make compiler happy
    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

  @Override
  public final boolean isFinite() {
    try {
      Assert.fail("Attempted to check if the function:\n" + Values.ppr(this.toString()) +
      "\nis a finite set.", getSource());
      return false;   // make compiler happy
    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

  public static final class ExceptMatch {
    public static final ExceptMatch EMPTY = new ExceptMatch(null, null);

    public final Value replacement;
    public final ValueExcept[] suffixes;

    private ExceptMatch(Value replacement, ValueExcept[] suffixes) {
      this.replacement = replacement;
      this.suffixes = suffixes;
    }

    public boolean isEmpty() {
      return this.replacement == null && this.suffixes == null;
    }

    public Value applyTo(Value base) {
      Value res = (this.replacement != null) ? this.replacement : base;
      if (this.suffixes == null) {
        return res;
      }
      return res.takeExcept(this.suffixes);
    }
  }

  public final ExceptMatch matchExcepts(Value arg) {
    if (this.excepts == null) {
      return ExceptMatch.EMPTY;
    }
    Value res = null;
    int num = 0;
    ValueExcept[] excepts1 = null;
    int exlen = this.excepts.length;
    for (int i = exlen - 1; i >= 0; i--) {
      ValueExcept ex = this.excepts[i];
      if (ex.current().equals(arg)) {
        if (ex.isLast()) {
          res = ex.value;
          break;
        }
        if (excepts1 == null) {
          excepts1 = new ValueExcept[exlen];
        }
        excepts1[num++] = new ValueExcept(ex, ex.idx + 1);
      }
    }
    if (res == null && num == 0) {
      return ExceptMatch.EMPTY;
    }
    ValueExcept[] suffixes = null;
    if (num != 0) {
      suffixes = new ValueExcept[num];
      for (int i = 0; i < num; i++) {
        suffixes[num - 1 - i] = excepts1[i];
      }
    }
    return new ExceptMatch(res, suffixes);
  }

  /* Apply this function to the arguments given by args.  */
  @Override
  public final Value apply(Value args, int control) throws EvalException {
    try {

      if (this.fcnRcd != null) {
        return this.fcnRcd.apply(args, control);
      }

      // First, find all the excepts that match args.
      final ExceptMatch match = matchExcepts(args);
      Value res = match.replacement;

      // Second, evaluate the function application.
      if (res == null) {
        Context c1 = this.con;
        FormalParamNode[][] formals = this.params.formals;
        Value [] domains = this.params.domains;
        boolean[] isTuples = this.params.isTuples;
        int plen = this.params.length();

        if (plen == 1) {
          if (!domains[0].member(args)) {
            Assert.fail("In applying the function\n" + Values.ppr(this.toString()) +
            ",\nthe first argument is:\n" + Values.ppr(args.toString()) +
            "\nwhich is not in its domain.\n", getSource());
          }
          if (isTuples[0]) {
            FormalParamNode[] ids = formals[0];
            TupleValue argVal = (TupleValue) args.toTuple();
            if (argVal == null || argVal.size() != ids.length) {
              Assert.fail("In applying the function\n" + Values.ppr(this.toLambdaString()) +
              ",\nthe first argument is:\n" + Values.ppr(args.toString()) +
              "\nwhich does not match its formal parameter.\n", getSource());
            }
            Value [] elems = argVal.elems;
            for (int i = 0; i < ids.length; i++) {
              c1 = c1.cons(ids[i], elems[i]);
            }
          }
          else {
            c1 = c1.cons(formals[0][0], args);
          }
        }
        else {
          TupleValue tv = (TupleValue) args.toTuple();
          if (tv == null) {
            Assert.fail("In applying the function\n" + Values.ppr(this.toString()) +
                  ",\nthe argument list is:\n" + Values.ppr(args.toString()) +
                  "\nwhich does not match its formal parameter.\n", getSource());
          }
          Value[] elems = tv.elems;
          int argn = 0;
          for (int i = 0; i < formals.length; i++) {
            FormalParamNode[] ids = formals[i];
            Value  domain = domains[i];
            if (isTuples[i]) {
              if (!domain.member(elems[argn])) {
                Assert.fail("In applying the function\n" + Values.ppr(this.toString()) +
                ",\nthe argument number " + (argn+1) + " is:\n" +
                Values.ppr(elems[argn].toString()) +
                "\nwhich is not in its domain.\n", getSource());
              }
              TupleValue tv1 = (TupleValue) elems[argn++].toTuple();
              if (tv1 == null || tv1.size() != ids.length) {
                Assert.fail("In applying the function\n" + Values.ppr(this.toLambdaString()) +
                ",\nthe argument number " + argn + " is:\n" +
                Values.ppr(elems[argn-1].toString()) +
                "\nwhich does not match its formal parameter.\n", getSource());
              }
              Value [] avals = tv1.elems;
              for (int j = 0; j < ids.length; j++) {
                c1 = c1.cons(ids[j], avals[j]);
              }
            }
            else {
              for (int j = 0; j < ids.length; j++) {
                if (!domain.member(elems[argn])) {
                  Assert.fail("In applying the function\n" + Values.ppr(this.toString()) +
                        ",\nthe argument number " + (argn+1) + " is:\n" +
                        Values.ppr(elems[argn].toString()) + "\nwhich is not in the function's domain " + this.getDomain().toString() +".\n", getSource());
                }
                c1 = c1.cons(ids[j], elems[argn++]);
              }
            }
          }
        }
        res = evalBody(c1, control);
      }

      // Finally, apply the matching excepts on the result.
      return match.applyTo(res);

    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

  @Override
  public final Value select(Value arg) {
    try {

      if (this.fcnRcd != null) {
        return this.fcnRcd.select(arg);
      }

      // First, find all the excepts that match arg.
      final ExceptMatch match = matchExcepts(arg);
      Value res = match.replacement;

      // Second, evaluate the function application.
      if (res == null) {
        Context c1 = this.con;
        FormalParamNode[][] formals = this.params.formals;
        Value[] domains = this.params.domains;
        boolean[] isTuples = this.params.isTuples;
        int plen = this.params.length();

        if (plen == 1) {
          if (!domains[0].member(arg)) return null;
          if (isTuples[0]) {
            FormalParamNode[] ids = formals[0];
            TupleValue argVal = (TupleValue) arg.toTuple();
            /*
             * SZA: Changed from argVal.toString() to arg.toString() to prevent a NullPointerException
             */
            if (argVal == null || argVal.size() != ids.length) {
              Assert.fail("In applying the function\n" + Values.ppr(this.toLambdaString()) +
              ",\nthe first argument is:\n" + Values.ppr(arg.toString()) +
              "\nwhich does not match its formal parameter.\n", getSource());
            }
            Value [] elems = argVal.elems;
            for (int i = 0; i < ids.length; i++) {
              c1 = c1.cons(ids[i], elems[i]);
            }
          }
          else {
            c1 = c1.cons(formals[0][0], arg);
          }
        }
        else {
          TupleValue tv = (TupleValue) arg.toTuple();
          if (tv == null) {
            Assert.fail("In applying the function\n" + Values.ppr(this.toString()) +
                  ",\nthe argument list is:\n" + Values.ppr(arg.toString()) +
                  "\nwhich does not match its formal parameter.\n", getSource());
          }
          Value[] elems = tv.elems;
          int argn = 0;
          for (int i = 0; i < formals.length; i++) {
            FormalParamNode[] ids = formals[i];
            Value domain = domains[i];
            if (isTuples[i]) {
              if (!domain.member(elems[argn])) return null;
              TupleValue tv1 = (TupleValue) elems[argn++].toTuple();
              if (tv1 == null || tv1.size() != ids.length) {
                Assert.fail("In applying the function\n" + Values.ppr(this.toLambdaString()) +
                ",\nthe argument number " + argn + " is:\n" +
                Values.ppr(elems[argn-1].toString()) +
                "\nwhich does not match its formal parameter.\n", getSource());
              }
              Value [] avals = tv1.elems;
              for (int j = 0; j < ids.length; j++) {
                c1 = c1.cons(ids[j], avals[j]);
              }
            }
            else {
              for (int j = 0; j < ids.length; j++) {
                if (!domain.member(elems[argn])) return null;
                c1 = c1.cons(ids[j], elems[argn++]);
              }
            }
          }
        }
        res = evalBody(c1);
      }

      // Finally, apply the matching excepts on the result.
      return match.applyTo(res);

    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

  protected Value evalBody(Context ctx) {
    return evalBody(ctx, this.control);
  }

  protected Value evalBody(Context ctx, int control) {
	return (Value) this.tool.eval(this.body, ctx, this.state, this.pstate, control, this.cm);
  }

  /**
   * Returns true iff this lazy function captured the exact step states
   * {@code (s0, s1)} currently being evaluated by next-state generation or
   * {@code ENABLED}. A function constructed on an earlier step (for instance,
   * stored in a state variable) returns false so its action-level body is
   * evaluated against the states it closed over rather than the current step.
   */
  public boolean isCapturedFrom(final TLCState s0, final TLCState s1) {
    if (s0 == null || !this.state.hasSameBindings(s0)) {
      return false;
    }
    if (this.pstate == null || s1 == null) {
      return this.pstate == null && s1 == null;
    }
    if (s1 instanceof TLCStateFun) {
      return (this.pstate instanceof TLCStateFun)
          && ((TLCStateFun) this.pstate).isSuffixOf((TLCStateFun) s1);
    }
    return this.pstate.hasSameBindings(s1);
  }

  /* This method returns a new function value by taking except. */
  @Override
  public final Value takeExcept(ValueExcept ex) {
    try {

      if (ex.idx >= ex.path.length) return ex.value;

      if (this.fcnRcd != null) {
        return this.fcnRcd.takeExcept(ex);
      }
      FcnLambdaValue fcn = new FcnLambdaValue(this);
      // Another worker may have set this.fcnRcd since the check above. The
      // cache lacks ex, so the copy fcn must not inherit it.
      fcn.fcnRcd = null;
      if (this.excepts == null) {
        fcn.excepts = new ValueExcept[1];
        fcn.excepts[0] = ex;
      }
      else {
        int exlen = this.excepts.length;
        fcn.excepts = new ValueExcept[exlen+1];
        for (int i = 0; i < exlen; i++) {
          fcn.excepts[i] = this.excepts[i];
        }
        fcn.excepts[exlen] = ex;
      }
      return fcn;

    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

  /* This method returns a new function value by taking excepts. */
  @Override
  public final Value takeExcept(ValueExcept[] exs) {
    try {

      if (this.fcnRcd != null) {
        return this.fcnRcd.takeExcept(exs);
      }
      FcnLambdaValue fcn = new FcnLambdaValue(this);
      // See takeExcept(ValueExcept).
      fcn.fcnRcd = null;
      int exslen = exs.length;
      if (exslen != 0) {
        int i = 0;
        for (i = exs.length-1; i >= 0; i--) {
          if (exs[i].idx >= exs[i].path.length) break;
        }
        if (i >= 0) {
          int xlen = exslen-i-1;
          fcn.excepts = new ValueExcept[xlen];
          System.arraycopy(exs, i+1, fcn.excepts, 0, xlen);
        }
        else if (this.excepts == null) {
          fcn.excepts = new ValueExcept[exslen];
          System.arraycopy(exs, 0, fcn.excepts, 0, exslen);
        }
        else {
          int len = this.excepts.length;
          fcn.excepts = new ValueExcept[len + exslen];
          System.arraycopy(this.excepts, 0, fcn.excepts, 0, len);
          System.arraycopy(exs, 0, fcn.excepts, len, exslen);
        }
      }
      return fcn;

    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

  @Override
  public final Value getDomain() {
    try {

      if (this.fcnRcd != null) {
        return this.fcnRcd.getDomain();
      }
      int len = this.params.length();
      if (len == 1) {
        return this.params.domains[0];
      }
      Value [] sets = new Value [len];
      int dlen = this.params.domains.length;
      boolean[] isTuples = this.params.isTuples;
      int idx = 0;
      for (int i = 0; i < dlen; i++) {
        FormalParamNode[] formal = this.params.formals[i];
        Value  domain = this.params.domains[i];
        if (isTuples[i]) {
          sets[idx++] = domain;
        }
        else {
          for (int j = 0; j < formal.length; j++) {
            sets[idx++] = domain;
          }
        }
      }
      return new SetOfTuplesValue(sets);

    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

  @Override
  public final int size() {
    try {
      if (this.fcnRcd == null) {
        return this.params.size();
      }
      return this.fcnRcd.size();
    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

  @Override
  public final boolean isDefined() { return true; }

  @Override
  public final IValue deepCopy() {
    try {
      FcnLambdaValue fcn = new FcnLambdaValue(this);
      // A bug occured when printing a function whose domain is a Cartesian product because this.fcnRcd 
      // is null at this point.  On 5 Mar 2012, LL wrapped the following null test around the assignment.
      if (this.fcnRcd != null) {
        fcn.fcnRcd = (FcnRcdValue)this.fcnRcd.deepCopy();
      }
      return fcn;
    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

  private void readObject(ObjectInputStream ois) throws IOException, ClassNotFoundException {
    this.fcnRcd = (FcnRcdValue)ois.readObject();
  }

  private void writeObject(ObjectOutputStream oos) throws IOException {
    FcnRcdValue res = (FcnRcdValue) this.toFcnRcd();
    oos.writeObject(res);
  }

  @Override
  public final boolean isNormalized() {
    try {
      if (this.fcnRcd == null) {
        return false;
      }
      return this.fcnRcd.isNormalized();
    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

  @Override
  public final Value normalize() {
    try {
      if (this.fcnRcd != null) {
        this.fcnRcd.normalize();
      }
      return this;
    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

  @Override
  public final void deepNormalize() {
	    try {
      if (fcnRcd == null) {
        if (excepts != null) {
          for (int i = 0; i < excepts.length; i++) {
            excepts[i].value.deepNormalize();
            for (int j = 0; j < excepts[i].path.length; j++) {
        excepts[i].path[j].deepNormalize();
            }
          }
        }
        IValue[] paramDoms = params.domains;
        for (int i = 0; i < paramDoms.length; i++) {
          paramDoms[i].deepNormalize();
        }
      }
      else {
        fcnRcd.deepNormalize();
      }
	    }
	    catch (RuntimeException | OutOfMemoryError e) {
	      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
	      else { throw e; }
	    }
  }

  @Override
  public final Value toTuple() {
      if (this.params.length() != 1) return null;
      Value  dom = this.params.domains[0];
      if (dom instanceof IntervalValue) {
        IntervalValue intv = (IntervalValue)dom;
        final int sz = intv.size();
        if (intv.low != 1 && sz != 0) return null;
        Value [] elems = new Value [sz];
        for (int i = 0; i < sz; i++) {
          elems[i] = select(IntValue.gen(i + 1));
        }
        if (coverage) {cm.incSecondary(elems.length);}
        return new TupleValue(elems, cm);
      }
      else {
        SetEnumValue eSet = (SetEnumValue) dom.toSetEnum();
        if (eSet == null)
          Assert.fail("To convert a function of form [x \\in S |-> f(x)] " +
                "to a tuple, the set S must be enumerable.", getSource());
        eSet.normalize();
        int len = eSet.size();
        Value [] elems = new Value [len];
        for (int i = 0; i < len; i++) {
          Value  argVal = eSet.elems.elementAt(i);
          if (!(argVal instanceof IntValue)) return null;
          if (((IntValue)argVal).val != i + 1) return null;
          elems[i] = select(argVal);
        }
        cm.incSecondary(elems.length);
        return new TupleValue(elems, cm);
      }
  }

  @Override
  public final Value toRcd() {
      FcnRcdValue fcn = (FcnRcdValue) this.toFcnRcd();
      if (fcn == null || fcn.domain == null) { return null; }
      fcn.normalize();
      UniqueString[] vars = new UniqueString[fcn.domain.length];
      for (int i = 0; i < fcn.domain.length; i++) {
        if (!(fcn.domain[i] instanceof StringValue)) {
          return null;
        }
        vars[i] = ((StringValue)fcn.domain[i]).getVal();
      }
      if (coverage) {cm.incSecondary(vars.length);}
      return new RecordValue(vars, fcn.values, fcn.isNormalized(), cm);
  }

  @Override
  public final Value toFcnRcd() {
    try {

      FcnRcdValue fcnRcd = this.fcnRcd;
      if (fcnRcd == null) {
        int sz = this.params.size();
        FormalParamNode[][] formals = this.params.formals;
        boolean[] isTuples = this.params.isTuples;

        Value [] domain = new Value [sz];
        Value [] values = new Value [sz];
        int idx = 0;
        ValueEnumeration Enum = this.params.elements();
        Value  arg;
        if (this.params.length() == 1) {
          while ((arg = Enum.nextElement()) != null) {
            domain[idx] = arg;
            Context c1 = this.con;
            if (isTuples[0]) {
              FormalParamNode[] ids = formals[0];
              // A domain element may be a tuple represented by a function
              // with domain 1..n, such as [i \in 1..2 |-> i].
              TupleValue argVal = (TupleValue) arg.toTuple();
              if (argVal == null || argVal.size() != ids.length) {
                Assert.fail("In applying the function\n" + Values.ppr(this.toLambdaString()) +
                ",\nthe first argument is:\n" + Values.ppr(arg.toString()) +
                "\nwhich does not match its formal parameter.\n", getSource());
              }
              Value [] avals = argVal.elems;
              for (int j = 0; j < ids.length; j++) {
                c1 = c1.cons(ids[j], avals[j]);
              }
            }
            else {
              c1 = c1.cons(formals[0][0], arg);
            }
            values[idx++] = evalBody(c1);
          }
	      if (this.params.domains[0] instanceof IntervalValue) {
	      	final IntervalValue iv = (IntervalValue) this.params.domains[0];
	      	fcnRcd = new FcnRcdValue(iv, values, cm);
	      } else {
	        fcnRcd = new FcnRcdValue(domain, values, false, cm);
	      }
        }
        else {
          while ((arg = Enum.nextElement()) != null) {
            domain[idx] = arg;
            Value [] argList = ((TupleValue)arg).elems;
            int argn = 0;
            Context c1 = this.con;
            for (int i = 0; i < formals.length; i++) {
              FormalParamNode[] ids = formals[i];
              if (isTuples[i]) {
                TupleValue tv1 = (TupleValue) argList[argn++].toTuple();
                if (tv1 == null || tv1.size() != ids.length) {
                  Assert.fail("In applying the function\n" + Values.ppr(this.toLambdaString()) +
                  ",\nthe argument number " + argn + " is:\n" +
                  Values.ppr(argList[argn-1].toString()) +
                  "\nwhich does not match its formal parameter.\n", getSource());
                }
                Value [] avals = tv1.elems;
                for (int j = 0; j < ids.length; j++) {
                  c1 = c1.cons(ids[j], avals[j]);
                }
              }
              else {
                for (int j = 0; j < ids.length; j++) {
                  c1 = c1.cons(ids[j], argList[argn++]);
                }
              }
            }
            values[idx++] = evalBody(c1);
          }
          fcnRcd = new FcnRcdValue(domain, values, false, cm);
        }
        if (coverage) {cm.incSecondary(sz);}
        if (this.excepts != null) {
			// Creating fresh ValueExcept instances before takeExcept ensures toFcnRcd() has
			// no side effects beyond setting fcnRcd. That keeps the FcnLambdaValue safe to
			// use afterward (e.g. for takeExcept, select, or apply) without its excepts
			// being mutated by the conversion.
			final ValueExcept[] excepts = new ValueExcept[this.excepts.length];
			for (int i = 0; i < this.excepts.length; i++) {
				excepts[i] = new ValueExcept(this.excepts[i]);
			}
			// TODO:
			// tlc2.tool.simulation.NQSpecTest is the only test in our test suite that
			// exercises this code path--it works fine. In the general case, however,
			// it is not clear why the cast to FRV should be safe. As a matter of fact,
			// this threw a ClassCastException when working on the TLA+ debugger, where
			// toFcnRcd is called from toString below. Given that the API contract of
			// Value#toFcnRcd allows null, the cast could be secured with a conditional
			// and null returned otherwise. In case of null, toString returns the symbolic
			// value.
	        fcnRcd = (FcnRcdValue)fcnRcd.takeExcept(excepts);
        }
        fcnRcd.normalize();
        this.fcnRcd = fcnRcd;
      }
      return fcnRcd;

    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

	@Override
	public final void write(final IValueOutputStream vos) throws IOException {
		this.toFcnRcd().write(vos);
	}
  
  /* The fingerprint methods.  */
  @Override
  public final long fingerPrint(long fp) {
    try {
      Value  fcn = this.toFcnRcd();
      return fcn.fingerPrint(fp);
    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

  @Override
  public final IValue permute(IMVPerm perm) {
    try {
      Value  fcn = this.toFcnRcd();
      return fcn.permute(perm);
    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

  /* The string representation of this function.  */
  public final StringBuffer toString(StringBuffer sb, int offset) {
	return toString(sb, offset, true);
}

  /*
   * This function without materializing it.  toString() calls toFcnRcd(), so a
   * message raised while materializing must not call toString().
   */
  private String toLambdaString() {
    return "[" + this.params.toString() + " |-> <expression " + this.body + ">]";
  }

/* The string representation of this function.  */
  @Override
  public final StringBuffer toString(StringBuffer sb, int offset, boolean swallow) {
    try {
      if (TLCGlobals.expand || this.params == null) {
        try {
          Value  val = this.toFcnRcd();
          return val.toString(sb, offset, true);
        }
        catch (Throwable e) { /*SKIP*/ }
      }
      sb.append("[" + this.params.toString());
      sb.append(" |-> <expression " + this.body + ">]");
      return sb;
    }
    catch (RuntimeException | OutOfMemoryError e) {
      if (hasSource()) { throw FingerprintException.getNewHead(this, e); }
      else { throw e; }
    }
  }

	@Override
	public final SemanticNode getBody() {
		return body;
	}
	
	@Override
	public final FcnRcdValue getRcd() {
		return fcnRcd;
	}

	@Override
	public FcnParams getParams() {
		return params;
	}

	@Override
	public Context getCon() {
		return con;
	}

	@Override
	public boolean hasRcd() {
		return fcnRcd != null;
	}
}
