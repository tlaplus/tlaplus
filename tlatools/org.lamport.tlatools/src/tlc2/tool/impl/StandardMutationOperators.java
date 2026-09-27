package tlc2.tool.impl;

import java.util.ArrayList;
import java.util.List;

import tla2sany.semantic.ASTConstants;
import tlc2.tool.ToolGlobals;
import util.UniqueString;

/**
 * Factory class that produces the standard set of {@link GenericOpSwapOperator}
 * instances covering the mutation operators defined in the project's operator
 * catalog.
 *
 * <h2>Operator groups</h2>
 * <dl>
 *   <dt><b>ROR</b> — Relational Operator Replacement</dt>
 *   <dd>{@code =}↔{@code /=}, {@code <}↔{@code \leq},
 *       {@code >}↔{@code \geq}, {@code <}↔{@code >},
 *       {@code \leq}↔{@code \geq}, {@code \in}↔{@code \notin},
 *       {@code \subseteq}↔{@code \in}</dd>
 *
 *   <dt><b>QOR</b> — Quantifier Operator Replacement</dt>
 *   <dd>{@code \A}↔{@code \E} (bounded and unbounded)</dd>
 *
 *   <dt><b>TOR</b> — Temporal Operator Replacement</dt>
 *   <dd>{@code []}↔{@code <>}</dd>
 *
 *   <dt><b>COR</b> — Conditional Operator Replacement (extended)</dt>
 *   <dd>{@code =>}↔{@code \land}, {@code =>}↔{@code \lor},
 *       {@code \equiv}↔{@code =>}</dd>
 *
 *   <dt><b>AOR</b> — Arithmetic Operator Replacement</dt>
 *   <dd>{@code +}↔{@code -}, {@code *}↔{@code +}</dd>
 * </dl>
 *
 * <p>Each pair produces two directed operators (A→B and B→A), except where
 * noted.  Use {@link #all()} to get every operator, or the group-specific
 * methods for targeted campaigns.
 */
public final class StandardMutationOperators {

    private StandardMutationOperators() {}

    // =========================================================================
    // ROR — Relational Operator Replacement
    // =========================================================================

    /** {@code =} → {@code /=} */
    public static GenericOpSwapOperator rorEqToNoteq() {
        return new GenericOpSwapOperator(
                "ROR(=\u2192/=)",
                us("="), us("/="),
                new String[]{ "=" }, new String[]{ "/=" });
    }

    /** {@code /=} → {@code =} (includes {@code #} and {@code \neq} text forms) */
    public static GenericOpSwapOperator rorNoteqToEq() {
        return new GenericOpSwapOperator(
                "ROR(/=\u2192=)",
                us("/="), us("="),
                new String[]{ "/=", "#", "\\neq" }, new String[]{ "=" });
    }

    /** {@code <} → {@code \leq} */
    public static GenericOpSwapOperator rorLtToLeq() {
        return new GenericOpSwapOperator(
                "ROR(<\u2192\\leq)",
                us("<"), us("\\leq"),
                new String[]{ "<" }, new String[]{ "\\leq" });
    }

    /** {@code \leq} → {@code <} */
    public static GenericOpSwapOperator rorLeqToLt() {
        return new GenericOpSwapOperator(
                "ROR(\\leq\u2192<)",
                us("\\leq"), us("<"),
                new String[]{ "=<", "\\leq" }, new String[]{ "<" });
    }

    /** {@code >} → {@code \geq} */
    public static GenericOpSwapOperator rorGtToGeq() {
        return new GenericOpSwapOperator(
                "ROR(>\u2192\\geq)",
                us(">"), us("\\geq"),
                new String[]{ ">" }, new String[]{ "\\geq" });
    }

    /** {@code \geq} → {@code >} */
    public static GenericOpSwapOperator rorGeqToGt() {
        return new GenericOpSwapOperator(
                "ROR(\\geq\u2192>)",
                us("\\geq"), us(">"),
                new String[]{ ">=", "\\geq" }, new String[]{ ">" });
    }

    /** {@code <} → {@code >} (flip order direction) */
    public static GenericOpSwapOperator rorLtToGt() {
        return new GenericOpSwapOperator(
                "ROR(<\u2192>)",
                us("<"), us(">"),
                new String[]{ "<" }, new String[]{ ">" });
    }

    /** {@code \leq} → {@code \geq} (flip non-strict order direction) */
    public static GenericOpSwapOperator rorLeqToGeq() {
        return new GenericOpSwapOperator(
                "ROR(\\leq\u2192\\geq)",
                us("\\leq"), us("\\geq"),
                new String[]{ "=<", "\\leq" }, new String[]{ "\\geq" });
    }

    /** {@code \in} → {@code \notin} */
    public static GenericOpSwapOperator rorInToNotin() {
        return new GenericOpSwapOperator(
                "ROR(\\in\u2192\\notin)",
                us("\\in"), us("\\notin"),
                new String[]{ "\\in" }, new String[]{ "\\notin" });
    }

    /** {@code \notin} → {@code \in} */
    public static GenericOpSwapOperator rorNotinToIn() {
        return new GenericOpSwapOperator(
                "ROR(\\notin\u2192\\in)",
                us("\\notin"), us("\\in"),
                new String[]{ "\\notin" }, new String[]{ "\\in" });
    }

    /** {@code \subseteq} → {@code \in} */
    public static GenericOpSwapOperator rorSubseteqToIn() {
        return new GenericOpSwapOperator(
                "ROR(\\subseteq\u2192\\in)",
                us("\\subseteq"), us("\\in"),
                new String[]{ "\\subseteq" }, new String[]{ "\\in" });
    }

    /** All ROR operators (11 directed swaps). */
    public static List<MutationOperator> rorAll() {
        List<MutationOperator> ops = new ArrayList<>();
        ops.add(rorEqToNoteq());
        ops.add(rorNoteqToEq());
        ops.add(rorLtToLeq());
        ops.add(rorLeqToLt());
        ops.add(rorGtToGeq());
        ops.add(rorGeqToGt());
        ops.add(rorLtToGt());
        ops.add(rorLeqToGeq());
        ops.add(rorInToNotin());
        ops.add(rorNotinToIn());
        ops.add(rorSubseteqToIn());
        return ops;
    }

    // =========================================================================
    // QOR — Quantifier Operator Replacement  (\A ↔ \E)
    // =========================================================================

    /**
     * Bounded {@code \A} → {@code \E}  ({@code \A x \in S : P}
     * → {@code \E x \in S : P}).
     */
    public static GenericOpSwapOperator qorBoundedForallToExists() {
        return new GenericOpSwapOperator(
                "QOR(\\A\u2192\\E, bounded)",
                ASTConstants.OP_bf, ASTConstants.OP_be,
                new String[]{ "\\A", "\\forall" }, new String[]{ "\\E" });
    }

    /** Bounded {@code \E} → {@code \A}. */
    public static GenericOpSwapOperator qorBoundedExistsToForall() {
        return new GenericOpSwapOperator(
                "QOR(\\E\u2192\\A, bounded)",
                ASTConstants.OP_be, ASTConstants.OP_bf,
                new String[]{ "\\E", "\\exists" }, new String[]{ "\\A" });
    }

    /**
     * Unbounded {@code \A} → {@code \E}  ({@code \A x : P}
     * → {@code \E x : P}).
     */
    public static GenericOpSwapOperator qorUnboundedForallToExists() {
        return new GenericOpSwapOperator(
                "QOR(\\A\u2192\\E, unbounded)",
                ASTConstants.OP_uf, ASTConstants.OP_ue,
                new String[]{ "\\A", "\\forall" }, new String[]{ "\\E" });
    }

    /** Unbounded {@code \E} → {@code \A}. */
    public static GenericOpSwapOperator qorUnboundedExistsToForall() {
        return new GenericOpSwapOperator(
                "QOR(\\E\u2192\\A, unbounded)",
                ASTConstants.OP_ue, ASTConstants.OP_uf,
                new String[]{ "\\E", "\\exists" }, new String[]{ "\\A" });
    }

    /** All QOR operators (4 directed swaps). */
    public static List<MutationOperator> qorAll() {
        List<MutationOperator> ops = new ArrayList<>();
        ops.add(qorBoundedForallToExists());
        ops.add(qorBoundedExistsToForall());
        ops.add(qorUnboundedForallToExists());
        ops.add(qorUnboundedExistsToForall());
        return ops;
    }

    // =========================================================================
    // TOR — Temporal Operator Replacement  ([] ↔ <>)
    // =========================================================================

    /** {@code []} → {@code <>} (always → eventually). */
    public static GenericOpSwapOperator torBoxToDiamond() {
        return new GenericOpSwapOperator(
                "TOR([]\u2192<>)",
                ToolGlobals.OP_box, ToolGlobals.OP_diamond,
                new String[]{ "[]" }, new String[]{ "<>" });
    }

    /** {@code <>} → {@code []} (eventually → always). */
    public static GenericOpSwapOperator torDiamondToBox() {
        return new GenericOpSwapOperator(
                "TOR(<>\u2192[])",
                ToolGlobals.OP_diamond, ToolGlobals.OP_box,
                new String[]{ "<>" }, new String[]{ "[]" });
    }

    /** All TOR operators (2 directed swaps). */
    public static List<MutationOperator> torAll() {
        List<MutationOperator> ops = new ArrayList<>();
        ops.add(torBoxToDiamond());
        ops.add(torDiamondToBox());
        return ops;
    }

    // =========================================================================
    // TOD — Temporal Operator Deletion  ([] or <> dropped via $Nop identity)
    //   TLC evaluates $Nop(P) identically to P in all evaluation contexts,
    //   so swapping [] or <> to $Nop effectively removes the temporal wrapper.
    // =========================================================================

    /** {@code []P} → {@code P}  (always dropped to plain predicate). */
    public static GenericOpSwapOperator todBoxToNop() {
        return new GenericOpSwapOperator(
                "TOD([]\u2192drop)",
                ToolGlobals.OP_box, ASTConstants.OP_nop,
                new String[0], new String[0]);
    }

    /** {@code <>P} → {@code P}  (eventually dropped to plain predicate). */
    public static GenericOpSwapOperator todDiamondToNop() {
        return new GenericOpSwapOperator(
                "TOD(<>\u2192drop)",
                ToolGlobals.OP_diamond, ASTConstants.OP_nop,
                new String[0], new String[0]);
    }

    /** All TOD operators (2 deletion mutations). */
    public static List<MutationOperator> todAll() {
        List<MutationOperator> ops = new ArrayList<>();
        ops.add(todBoxToNop());
        ops.add(todDiamondToNop());
        return ops;
    }

    // =========================================================================
    // COR — Conditional Operator Replacement (extended)
    //   Note: \lor↔\land is handled by LorLandSwapOperator.
    // =========================================================================

    /** {@code =>} → {@code \land}  (implication weakened to conjunction). */
    public static GenericOpSwapOperator corImplToLand() {
        return new GenericOpSwapOperator(
                "COR(=>\u2192\\land)",
                ToolGlobals.OP_implies, ToolGlobals.OP_land,
                new String[]{ "=>" }, new String[]{ "/\\" });
    }

    /** {@code =>} → {@code \lor}  (implication weakened to disjunction). */
    public static GenericOpSwapOperator corImplToLor() {
        return new GenericOpSwapOperator(
                "COR(=>\u2192\\lor)",
                ToolGlobals.OP_implies, ToolGlobals.OP_lor,
                new String[]{ "=>" }, new String[]{ "\\/" });
    }

    /** {@code \equiv} → {@code =>}  (equivalence weakened to implication). */
    public static GenericOpSwapOperator corEquivToImpl() {
        return new GenericOpSwapOperator(
                "COR(\\equiv\u2192=>)",
                ToolGlobals.OP_equiv, ToolGlobals.OP_implies,
                new String[]{ "<=>", "\\equiv" }, new String[]{ "=>" });
    }

    /** {@code \land} → {@code =>}  (conjunction strengthened to implication). */
    public static GenericOpSwapOperator corLandToImpl() {
        return new GenericOpSwapOperator(
                "COR(\\land\u2192=>)",
                ToolGlobals.OP_land, ToolGlobals.OP_implies,
                new String[]{ "/\\", "\\land" }, new String[]{ "=>" });
    }

    /** All COR extension operators (4 directed swaps, excluding \lor↔\land). */
    public static List<MutationOperator> corAll() {
        List<MutationOperator> ops = new ArrayList<>();
        ops.add(corImplToLand());
        ops.add(corImplToLor());
        ops.add(corEquivToImpl());
        ops.add(corLandToImpl());
        return ops;
    }

    // =========================================================================
    // COD — Conditional Operator Deletion  (\lnot dropped via $Nop identity)
    //   TLC evaluates $Nop(P) identically to P, so swapping \lnot to $Nop
    //   removes the negation wrapper without changing arity.
    // =========================================================================

    /** {@code \lnot P} → {@code P}  (negation dropped). */
    public static GenericOpSwapOperator codLnotToNop() {
        return new GenericOpSwapOperator(
                "COD(~\u2192drop)",
                ToolGlobals.OP_lnot, ASTConstants.OP_nop,
                new String[0], new String[0]);
    }

    /** All COD operators (1 deletion mutation). */
    public static List<MutationOperator> codAll() {
        List<MutationOperator> ops = new ArrayList<>();
        ops.add(codLnotToNop());
        return ops;
    }

    // =========================================================================
    // AOR — Arithmetic Operator Replacement
    // =========================================================================

    /** {@code +} → {@code -}. */
    public static GenericOpSwapOperator aorPlusToMinus() {
        return new GenericOpSwapOperator(
                "AOR(+\u2192-)",
                ToolGlobals.OP_plus, ToolGlobals.OP_minus,
                new String[]{ "+" }, new String[]{ "-" });
    }

    /** {@code -} → {@code +}. */
    public static GenericOpSwapOperator aorMinusToPlus() {
        return new GenericOpSwapOperator(
                "AOR(-\u2192+)",
                ToolGlobals.OP_minus, ToolGlobals.OP_plus,
                new String[]{ "-" }, new String[]{ "+" });
    }

    /** {@code *} → {@code +}. */
    public static GenericOpSwapOperator aorTimesToPlus() {
        return new GenericOpSwapOperator(
                "AOR(*\u2192+)",
                ToolGlobals.OP_times, ToolGlobals.OP_plus,
                new String[]{ "*" }, new String[]{ "+" });
    }

    /** {@code *} → {@code \div} (integer division). */
    public static GenericOpSwapOperator aorTimesToDiv() {
        return new GenericOpSwapOperator(
                "AOR(*\u2192\\div)",
                ToolGlobals.OP_times, us("\\div"),
                new String[]{ "*" }, new String[]{ "\\div" });
    }

    /** {@code \div} → {@code *}. */
    public static GenericOpSwapOperator aorDivToTimes() {
        return new GenericOpSwapOperator(
                "AOR(\\div\u2192*)",
                us("\\div"), ToolGlobals.OP_times,
                new String[]{ "\\div" }, new String[]{ "*" });
    }

    /** {@code \div} → {@code %} (modulo). */
    public static GenericOpSwapOperator aorDivToMod() {
        return new GenericOpSwapOperator(
                "AOR(\\div\u2192%)",
                us("\\div"), us("%"),
                new String[]{ "\\div" }, new String[]{ "%" });
    }

    /** {@code %} → {@code \div}. */
    public static GenericOpSwapOperator aorModToDiv() {
        return new GenericOpSwapOperator(
                "AOR(%\u2192\\div)",
                us("%"), us("\\div"),
                new String[]{ "%" }, new String[]{ "\\div" });
    }

    /** All AOR operators (8 directed swaps). */
    public static List<MutationOperator> aorAll() {
        List<MutationOperator> ops = new ArrayList<>();
        ops.add(aorPlusToMinus());
        ops.add(aorMinusToPlus());
        ops.add(aorTimesToPlus());
        ops.add(aorTimesToDiv());
        ops.add(aorDivToTimes());
        ops.add(aorDivToMod());
        ops.add(aorModToDiv());
        return ops;
    }

    // =========================================================================
    // SEQ — Sequence Operator Replacement  (Head ↔ Tail)
    //   Both are defined in the standard Sequences module; lookupTargetOp()
    //   resolves them via the spec's module context if EXTENDS Sequences.
    // =========================================================================

    /** {@code Head(s)} → {@code Tail(s)}. */
    public static GenericOpSwapOperator seqHeadToTail() {
        return new GenericOpSwapOperator(
                "SEQ(Head\u2192Tail)",
                us("Head"), us("Tail"),
                new String[]{ "Head" }, new String[]{ "Tail" });
    }

    /** {@code Tail(s)} → {@code Head(s)}. */
    public static GenericOpSwapOperator seqTailToHead() {
        return new GenericOpSwapOperator(
                "SEQ(Tail\u2192Head)",
                us("Tail"), us("Head"),
                new String[]{ "Tail" }, new String[]{ "Head" });
    }

    /** All SEQ swap operators (2 directed swaps). */
    public static List<MutationOperator> seqAll() {
        List<MutationOperator> ops = new ArrayList<>();
        ops.add(seqHeadToTail());
        ops.add(seqTailToHead());
        return ops;
    }

    // =========================================================================
    // SOR-set — Set Operator Replacement
    // =========================================================================

    /** Set union (UNION) → set intersect. */
    public static GenericOpSwapOperator sorUnionToIntersect() {
        return new GenericOpSwapOperator(
                "SOR(\\union\u2192\\intersect)",
                us("\\union"), us("\\intersect"),
                new String[]{ "\\union", "\\cup" }, new String[]{ "\\intersect" });
    }

    /** Set intersect → set union (UNION). */
    public static GenericOpSwapOperator sorIntersectToUnion() {
        return new GenericOpSwapOperator(
                "SOR(\\intersect\u2192\\union)",
                us("\\intersect"), us("\\union"),
                new String[]{ "\\intersect", "\\cap" }, new String[]{ "\\union" });
    }

    /** Set union (UNION) → set difference ({@code S \ T}). */
    public static GenericOpSwapOperator sorUnionToSetdiff() {
        return new GenericOpSwapOperator(
                "SOR(\\union\u2192\\)",
                us("\\union"), us("\\"),
                new String[0], new String[0]);
    }

    /** {@code \intersect} → set difference ({@code S \ T}). */
    public static GenericOpSwapOperator sorIntersectToSetdiff() {
        return new GenericOpSwapOperator(
                "SOR(\\intersect\u2192\\)",
                us("\\intersect"), us("\\"),
                new String[0], new String[0]);
    }

    /** All SOR-set operators (4 directed swaps). */
    public static List<MutationOperator> sorAll() {
        List<MutationOperator> ops = new ArrayList<>();
        ops.add(sorUnionToIntersect());
        ops.add(sorIntersectToUnion());
        ops.add(sorUnionToSetdiff());
        ops.add(sorIntersectToSetdiff());
        return ops;
    }

    // =========================================================================
    // LVR boolean — Literal Value Replacement  (TRUE ↔ FALSE)
    //   Both are arity-0 built-ins registered in the global context.
    // =========================================================================

    /** {@code TRUE} → {@code FALSE}. */
    public static GenericOpSwapOperator lvrTrueToFalse() {
        return new GenericOpSwapOperator(
                "LVR(TRUE\u2192FALSE)",
                us("TRUE"), us("FALSE"),
                new String[]{ "TRUE" }, new String[]{ "FALSE" });
    }

    /** {@code FALSE} → {@code TRUE}. */
    public static GenericOpSwapOperator lvrFalseToTrue() {
        return new GenericOpSwapOperator(
                "LVR(FALSE\u2192TRUE)",
                us("FALSE"), us("TRUE"),
                new String[]{ "FALSE" }, new String[]{ "TRUE" });
    }

    /** All LVR boolean operators (2 directed swaps). */
    public static List<MutationOperator> lvrBoolAll() {
        List<MutationOperator> ops = new ArrayList<>();
        ops.add(lvrTrueToFalse());
        ops.add(lvrFalseToTrue());
        return ops;
    }

    // =========================================================================
    // Composite collections
    // =========================================================================

    /**
     * Returns all standard operators across ROR, QOR, TOR, TOD, COR, COD,
     * AOR, SEQ, SOR, and LVR-bool groups.
     *
     * <p>Does <em>not</em> include the {@link LorLandSwapOperator} (basic COR
     * {@code \lor}↔{@code \land}); register that separately if desired.
     */
    public static List<MutationOperator> all() {
        List<MutationOperator> ops = new ArrayList<>();
        ops.addAll(rorAll());
        ops.addAll(qorAll());
        ops.addAll(torAll());
        ops.addAll(todAll());
        ops.addAll(corAll());
        ops.addAll(codAll());
        ops.addAll(aorAll());
        ops.addAll(seqAll());
        ops.addAll(sorAll());
        ops.addAll(lvrBoolAll());
        return ops;
    }

    /**
     * Curated set of <em>strengthening</em> operators: directed swaps that,
     * applied in positive (monotone) position, replace a predicate {@code P}
     * with a strictly stronger predicate {@code P'} such that {@code P' => P}.
     *
     * <p>Intended for oracle-mutation campaigns (see {@link OracleScope}). When
     * a strengthening mutation is applied to an {@code INVARIANT} formula and
     * the unmodified spec still satisfies it (the mutant {@code SURVIVED}), the
     * original invariant was weaker than necessary — a stronger invariant also
     * holds. When the strengthened invariant is violated (the mutant
     * {@code KILLED}), the original invariant is already tight at that site.
     *
     * <p>The set:
     * <ul>
     *   <li>{@code \leq} → {@code <} and {@code \geq} → {@code >} (tighten bounds)</li>
     *   <li>{@code \E} → {@code \A}, bounded and unbounded (universal is stronger)</li>
     *   <li>{@code \subseteq} → {@code \in} (membership is stronger than inclusion
     *       for the common {@code x \subseteq S} vs {@code x \in S} shape)</li>
     *   <li>{@code \lor} → {@code \land} (conjunction is stronger)</li>
     *   <li>{@code <>} → {@code []} (always is stronger than eventually)</li>
     * </ul>
     *
     * <p><b>Caveat.</b> The {@code P' => P} guarantee holds only in positive
     * position. Under an odd number of negations (or on the antecedent of an
     * implication) the same swap weakens instead of strengthens, so a
     * {@code SURVIVED} result there is not a valid strengthening. The tool
     * therefore reports {@code SURVIVED} oracle sites as <em>candidate</em>
     * strengthenings; TLC confirms soundly that the mutated formula is an
     * invariant, but the "stronger than the original" claim assumes positive
     * position.
     */
    public static List<MutationOperator> strengthening() {
        List<MutationOperator> ops = new ArrayList<>();
        ops.add(rorLeqToLt());
        ops.add(rorGeqToGt());
        ops.add(rorSubseteqToIn());
        ops.add(qorBoundedExistsToForall());
        ops.add(qorUnboundedExistsToForall());
        ops.add(new LorLandSwapOperator(us("\\lor"), us("\\land")));
        ops.add(torDiamondToBox());
        return ops;
    }

    // =========================================================================
    // Helper
    // =========================================================================

    private static UniqueString us(String s) {
        return UniqueString.uniqueStringOf(s);
    }
}
