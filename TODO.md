# TODO

## Session 8 follow-ups (2026-11-02; see HANDOFF.md "Open items" + RESULTS.md)

- [ ] **Paper:** write intro/method/eval per the framing in HANDOFF.md (primary = invariant-adequacy
  assessment; novelty = reachable-state survivor classification; practical = 1 new bug + missing
  properties). Verify "first TLA+ mutation tool" on Scholar/DBLP before claiming it.
- [ ] **Human:** 2-rater equivalence labelling of `evaluation/2026-11-02/equivalence_sample.csv`, then
  `scripts/evaluate.py agreement` for κ + equivalent-adjusted score.
- [ ] **Report MultiPaxos-SMR agreement bug upstream** (tlaplus/Examples) — evidence in
  `evaluation/2026-11-02/findings/multipaxos-agreement/`.
- [ ] **L1-oracle experiment:** add the discovered missing properties (RESULTS.md §6.2/§6.4) as a
  strengthened oracle level and re-run — direct test of "stronger oracle → higher score".
- [ ] **Liveness+deadlock oracle level** for specs defining liveness properties (Huang, SimpleAllocator,
  NbacgGuer01, DijkstraMutex, SwarmKit, AbaAsynByz, BcastByz) + message-limit `cfg_large` for
  ZenWithTerms; re-run affected seeded faults (one JVM per mutant for temporal configs).
- [ ] **Drop numeric `LVR(n±1)` from the default operator set** (61% of ERROR, mostly dead-code).
- [ ] Re-run E10 on an idle machine for publication-quality timeout numbers.

## High Priority

- [ ] Add more mutation operators — e.g. `=`→`#` (equality flip), `P`→`~P` (predicate negation), `>`→`>=` (comparison weakening) — `tlc2/tool/impl/`
- [x] Fix `collectEdits` false-match risk: bound the text search to the operator-token window (binary-infix operand gap in `GenericOpSwapOperator`; node column span in `LorLandSwapOperator`) instead of a full-line `indexOf` scan — 2026-09-27
- [ ] Write unit tests for `LorLandSwapOperator.findMatchingSites()` and `LorLandSwapMutation.apply()` — `tlatools/org.lamport.tlatools/test/`

## Corpus Expansion (toward n>=30)

Corpus is **n=30 — target reached** (`configs/corpus.json`). Batch 1 (2026-09-28):
Lock, Peterson, SimpleAllocator, SchedulingAllocator, AsyncTerminationDetection,
SingleLaneBridge, SpanTree. Batch 2: Queens, DijkstraMutex, AbaAsynByz,
BcastFolklore, Cf1sFolklore, NbacgGuer01, AcpSb, ABCorrectness. Batch 3
(community-module specs, CommunityModules vendored per-spec-dir): Ewd998,
Ewd998Chan, Ewd998ChanID, BcastByz, Huang. Import rule: single-root, EXTENDS
bundled modules only (Naturals/Integers/Sequences/FiniteSets/TLC/TLCExt) or
vendored CommunityModules bundled into the spec dir, config-expressible constants,
small finite state space, passing `tlc2.TLC` baseline. For multi-module protocols
(e.g. ACP), campaign the **base** module directly as root (the engine mutates only
the root AST); declare model values in the cfg without `EXTENDS TLC`. See
EXPERIMENTS.md E9.

- [x] Reached n>=30 (n=30). Vendored CommunityModules Functions, Folds,
  SequencesExt, FiniteSetsExt, DyadicRationals (MIT) into the EWD998-family /
  Huang / bcastByz spec dirs.
- [ ] Optional further growth: `YoYo/YoYoNoPruning` and
  `FiniteMonotonic/DistributedReplicatedLog` are MC-wrapper specs whose graph/log
  constants are MC-module operators (not cfg model values) — need base-module
  retarget with reconstructed constants before importing.
  - **YoYoNoPruning attempted 2026-09-28 — BLOCKED.** Base-module retarget is
    otherwise clean (constants `Nodes = {1,2,3,4,5}`, `Edges = {{1,2},{1,5},{3,4},
    {3,5},{4,5}}` are cfg-expressible and satisfy the ASSUME; invariants
    `TypeOK`/`NeighborInv` are safety; needs `CHECK_DEADLOCK FALSE`; deps
    UndirectedGraphs+SequencesExt+FiniteSetsExt+Folds+Functions vendor fine).
    Blocker: the base module's `ASSUME` calls `IsStronglyConnected(G)`, and the
    current CommunityModules `UndirectedGraphs.IsStronglyConnected` →
    `ConnectedComponents` transitively quantifies over `Seq({1})`
    (non-enumerable — see `docs/seq-unenumerable.md`), so TLC aborts before model
    checking. Would require sourcing the exact `UndirectedGraphs` version the
    example was authored against, or rewriting `IsStronglyConnected` to an
    enumerable form (edits a vendored module's semantics — undesirable). Deferred.
- [ ] `BlockingQueuePoisonApple`: needs `CHECK_DEADLOCK FALSE` + verify the
  intended-termination "deadlock" is benign (or use `SSpec`); currently rejected
  because plain `Spec` deadlocks without its `SF` fairness.
- [ ] **Now that n>=30**: re-run the corpus baseline table (E6) and per-operator
  table (E3) across the full set (exclude Ewd998ChanID from per-operator error
  rates — outlier 90%-error profile); refresh `docs/module-coverage-statistics.md`.

## Operator Implementation — Critical

Most "critical" operators are **already implemented** and wired into
`--all-operators` (see `StandardMutationOperators.all()` +
`NumeralOffsetOperator` + `NegationInsertOperator`). Verified against the source
and the E6 per-operator CSVs.

- [x] **ROR**: relational operator replacement — `=`↔`#`, `<`↔`<=`↔`>`↔`>=`,
  `\in`↔`\notin`, `\subseteq`↔`\in` — `GenericOpSwapOperator` via
  `StandardMutationOperators.rorAll()` (11 directed swaps).
- [x] **COD**: delete negation — `~P` → `P` (`\lnot`→`$Nop` identity swap) —
  `StandardMutationOperators.codLnotToNop()`.
- [x] **COI**: insert negation — `P` → `~P`, scoped to boolean-connective
  operands (`\land`/`\lor`/`=>`/`\equiv` and their list forms) so the inserted
  `\lnot` is well-typed — `tlc2/tool/impl/NegationInsertOperator.java`
  (2026-09-28). Structural AST insertion (not a token swap); built with the
  SANY builtin `OpApplNode` constructor + `setArgs` splice.
- [x] **COR extension**: `=>`↔`\land`, `=>`↔`\lor`, `\equiv`↔`=>`,
  `\land`↔`=>` alongside the base `\lor`↔`\land` — `corAll()` + `LorLandSwapOperator`.
- [x] **QOR**: quantifier operator replacement — `\A`↔`\E` (bounded + unbounded) —
  `qorAll()`.
- [x] **TOR**: temporal operator replacement — `[]`↔`<>` — `torAll()`.
- [x] **TOD**: temporal operator deletion — `[]P`→`P`, `<>P`→`P` — `todAll()`.
- [ ] **BBR**: replace boolean binary expression with `TRUE`/`FALSE` — `tlc2/tool/impl/BoolBinaryReplaceOperator.java` (structural node replacement; not yet implemented)
- [ ] **EVR**: replace expression with type-appropriate default (`0`, `{}`, `<<>>`, `TRUE`) — `tlc2/tool/impl/ExprValueReplaceOperator.java` (structural node replacement; not yet implemented)

## Operator Implementation — High

- [x] **AOR**: arithmetic operator replacement — `+`↔`-`, `*`↔`+`, `*`↔`\div`,
  `\div`↔`%` — `StandardMutationOperators.aorAll()`.
- [x] **LVR**: literal value replacement — `TRUE`↔`FALSE` (`lvrBoolAll()`) and
  numeric `n`→`n±1` (`NumeralOffsetOperator`). Note: numeric offsets are
  effectively pure-error noise on most specs (see E3) — candidate for
  selective-mutation exclusion.
- [x] **SOR-set**: set operator replacement — `\union`↔`\intersect`↔`\` —
  `StandardMutationOperators.sorAll()`.
- [ ] **QGW**: quantifier guard weakening — replace guard predicate `G` with a weaker `G'` such that `G' => G`; e.g. `i#j => P` → `i<j => P` — `tlc2/tool/impl/QuantifierGuardWeakenOperator.java`

## Operator Implementation — Medium (after Critical/High are stable)

- [ ] **VER**: variable expression replacement — requires prior TLC run to collect per-variable type information from the state space; replace variable with same-type in-scope variable — `tlc2/tool/impl/VarExprReplaceOperator.java`; add type-collection step to `MutationEngine`
- [ ] **CIR**: collection init replacement — `{1,2}` → `{}`, `<<1,2>>` → `<<>>` — `tlc2/tool/impl/CollectionInitReplaceOperator.java`
- [ ] **SEQ**: sequence operator replacement — `Head`↔`Tail`, `Len(s)`→`Len(s)±1`, `seq[i]`→`seq[i±1]` — `tlc2/tool/impl/SeqOpSwapOperator.java`
- [ ] **IVR**: init value replacement — scope LVR to `Init` predicate only — `tlc2/tool/impl/InitValueReplaceOperator.java`
- [ ] **EXR**: EXCEPT replacement — `[f EXCEPT ![k] = v]` → `[f EXCEPT ![k] = v±1]` — `tlc2/tool/impl/ExceptReplaceOperator.java`
- [ ] **SAR**: argument swapping — swap arguments of same type in operator/function applications — `tlc2/tool/impl/ArgumentSwapOperator.java`

## Medium Priority

- [ ] Strengthen `TwoPhase.cfg`: add `INVARIANT TPConsistent` and/or `PROPERTY TC!TCSpec` to raise mutation score (currently 37.5%; 5 survivors are due to spec being safety-only)
- [ ] Compound mutations: enumerate site pairs, apply both to one fresh parse, run TLC once — check interaction effects between two simultaneous mutations
- [ ] Make `output/` directory creation automatic in `TlaFileRewriter.rewrite()` (currently fails if absent)
- [ ] Add `TCommit` as a second campaign target (already in `input/`) to broaden coverage
- [ ] Handle overlapping mutation sites in compound mutants: detect conflicts by comparing `(line, col, operator)` triples before applying, skip conflicting combinations

## Low Priority

- [ ] Consider a `--dry-run` flag that prints enumerated sites without running TLC
- [ ] Evaluate `--dump-transformed` with multiple `--swap-op` flags (verify all edits appear, not just last transformer's)
- [ ] Tag a stable commit once tests exist

## Done

- [x] Implement `OperatorSwapTransformer` (`\lor` ↔ `\land` AST swap) — 2026-05-11
- [x] Implement `TlaFileRewriter` for text-level output — 2026-05-11
- [x] Implement `TransformingTLC` CLI entry point — 2026-05-11
- [x] Refactor: add `SpecTransformer.TextEdit` + `collectEdits()` interface — 2026-05-20
- [x] Refactor: move text-replacement logic into `OperatorSwapTransformer.collectEdits()` — 2026-05-20
- [x] Refactor: simplify `TlaFileRewriter` to delegate to `collectEdits()` — 2026-05-20
- [x] Fix: replace reflection hack for `checkEnvironment` with direct call (made `public`) — 2026-05-20
- [x] Verify TwoPhase: original passes, `\lor→\land` mutant killed at depth 1 — 2026-05-20
- [x] Rename `OperatorSwapTransformer` → `LorLandSwapOperator` (git mv) — 2026-05-21
- [x] Define `Mutation` interface (one site: `apply`, `collectEdits`, `describe`) — 2026-05-21
- [x] Define `MutationOperator` interface (`enumerate`, `name`) — 2026-05-21
- [x] Implement `MutationResult` (`KILLED / SURVIVED / ERROR`, details string) — 2026-05-21
- [x] Implement `MutationEngine` (campaign runner: enumerate → re-parse per site → TLC → summary) — 2026-05-21
- [x] Refactor `LorLandSwapOperator` to implement both `SpecTransformer` and `MutationOperator` — 2026-05-21
- [x] Add `--run-campaign` and `--verbose` flags to `TransformingTLC` — 2026-05-21
- [x] Fix TLC output suppression: assign `ToolIO.out`/`ToolIO.err` directly (System.setOut alone is insufficient) — 2026-05-21
- [x] Fix locale-sensitive score: use `Locale.ROOT` in `printf("%.1f%%", ...)` — 2026-05-21
- [x] Verify campaign on TwoPhase: 8 sites, 3 killed, 5 survived, 37.5% — 2026-05-21
- [x] Rename QGD → QGW; change mutation direction from deletion to guard weakening — 2026-06-03
- [x] Remove PlusCal-only operators (EBD, LCR) from operator set — 2026-06-03
