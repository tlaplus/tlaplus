// Copyright (c) 2026 Oracle and/or its affiliates. All rights reserved.
package tlc2.tool.impl;

import java.util.Collections;
import java.util.Hashtable;
import java.util.IdentityHashMap;
import java.util.Map;
import java.util.Set;

import tla2sany.explorer.ExploreNode;
import tla2sany.explorer.ExplorerVisitor;
import tla2sany.semantic.ASTConstants;
import tla2sany.semantic.AtNode;
import tla2sany.semantic.ExternalModuleTable;
import tla2sany.semantic.FormalParamNode;
import tla2sany.semantic.LetInNode;
import tla2sany.semantic.OpApplNode;
import tla2sany.semantic.OpDefNode;
import tla2sany.semantic.SemanticNode;
import tla2sany.semantic.SymbolNode;
import tlc2.output.EC;
import tlc2.tool.ToolGlobals;
import util.Assert;

/** Rejects uses of EXCEPT @ that TLC's eager value binding cannot evaluate correctly. */
final class PrimedAtCheck extends ExplorerVisitor<Void> implements ToolGlobals {
    private final Set<OpApplNode> checked = Collections.newSetFromMap(new IdentityHashMap<>());

    private PrimedAtCheck() { }

    static void validate(ExternalModuleTable modules) {
        modules.walkGraph(new Hashtable<>(), new PrimedAtCheck());
    }

    @Override
    public void preVisit(ExploreNode node) {
        if (node instanceof AtNode) {
            final OpApplNode clause = ((AtNode) node).getExceptComponentRef();
            if (checked.add(clause)
                    && reachesShiftedAt(clause.getArgs()[1], clause, false, Map.of(),
                            Collections.newSetFromMap(new IdentityHashMap<>()))) {
                Assert.fail(EC.TLC_UNSUPPORTED_PRIMED_EXCEPT_AT, clause.getLocation().toString());
            }
        }
    }

    private static boolean reachesShiftedAt(SemanticNode node, OpApplNode clause, boolean shifted,
            Map<SymbolNode, Argument> bindings, Set<OpDefNode> active) {
        if (node == null) {
            return false;
        }
        if (node instanceof AtNode) {
            return shifted && ((AtNode) node).getExceptComponentRef() == clause;
        }
        if (node instanceof LetInNode) {
            // Local definitions are evaluated when called. Ignore unused definitions here.
            return reachesShiftedAt(((LetInNode) node).getBody(), clause, shifted, bindings, active);
        }
        if (node instanceof OpApplNode) {
            final OpApplNode call = (OpApplNode) node;
            final SemanticNode[] args = call.getArgs();
            if (call.hasOpcode(OPCODE_prime) || call.hasOpcode(OPCODE_unchanged)) {
                return reachesShiftedAt(args[0], clause, true, bindings, active);
            }
            if (call.hasOpcode(OPCODE_aa) || call.hasOpcode(OPCODE_sa)) {
                return reachesShiftedAt(args[0], clause, shifted, bindings, active)
                        || reachesShiftedAt(args[1], clause, true, bindings, active);
            }
            final SymbolNode operator = call.getOperator();
            final Argument argument = bindings.get(operator);
            if (argument != null && args.length == 0) {
                return reachesShiftedAt(argument.expression, clause, shifted, argument.bindings, active);
            }
            if (operator instanceof OpDefNode && operator.getKind() == ASTConstants.UserDefinedOpKind) {
                return visitCall((OpDefNode) operator, args, clause, shifted, bindings, active);
            }
        }
        final SemanticNode[] children = node.getChildren();
        if (children != null) {
            for (SemanticNode child : children) {
                if (reachesShiftedAt(child, clause, shifted, bindings, active)) {
                    return true;
                }
            }
        }
        return false;
    }

    private static boolean visitCall(OpDefNode definition, SemanticNode[] args, OpApplNode clause,
            boolean shifted, Map<SymbolNode, Argument> bindings, Set<OpDefNode> active) {
        final FormalParamNode[] parameters = definition.getParams();
        if (parameters.length != args.length || !active.add(definition)) {
            return false;
        }
        try {
            final Map<SymbolNode, Argument> callee = new IdentityHashMap<>(bindings);
            for (int i = 0; i < parameters.length; i++) {
                callee.put(parameters[i], new Argument(args[i], bindings));
            }
            return reachesShiftedAt(definition.getBody(), clause, shifted, callee, active);
        } finally {
            active.remove(definition);
        }
    }

    /** Operator arguments are evaluated in the caller's lexical context. */
    private static final class Argument {
        final SemanticNode expression;
        final Map<SymbolNode, Argument> bindings;

        Argument(SemanticNode expression, Map<SymbolNode, Argument> bindings) {
            this.expression = expression;
            this.bindings = bindings;
        }
    }
}
