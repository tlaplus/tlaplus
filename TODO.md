# TODO

## High Priority

- [ ] Add more mutation operators — e.g. `=`→`#` (equality flip), `P`→`~P` (predicate negation), `>`→`>=` (comparison weakening) — `tlc2/tool/impl/`
- [x] Fix `collectEdits` false-match risk: bound the text search to the operator-token window (binary-infix operand gap in `GenericOpSwapOperator`; node column span in `LorLandSwapOperator`) instead of a full-line `indexOf` scan — 2026-09-27
- [ ] Write unit tests for `LorLandSwapOperator.findMatchingSites()` and `LorLandSwapMutation.apply()` — `tlatools/org.lamport.tlatools/test/`

## Corpus Expansion (toward n>=30)

Corpus is **n=25** (`configs/corpus.json`). Batch 1 (2026-09-28): Lock, Peterson,
SimpleAllocator, SchedulingAllocator, AsyncTerminationDetection, SingleLaneBridge,
SpanTree. Batch 2 (2026-09-28): Queens, DijkstraMutex, AbaAsynByz, BcastFolklore,
Cf1sFolklore, NbacgGuer01, AcpSb, ABCorrectness (all validated clean baselines).
Import rule: single-root, EXTENDS bundled modules only (Naturals/Integers/
Sequences/FiniteSets/TLC/TLCExt), config-expressible constants, small finite
state space, passing `tlc2.TLC` baseline. For multi-module protocols (e.g. ACP),
campaign the **base** module directly as root (the engine mutates only the root
AST); declare model values in the cfg without `EXTENDS TLC`. See EXPERIMENTS.md E9.

- [ ] Need **5 more** to reach n>=30. Highest-yield path: vendor the community
  modules `DyadicRationals`, `SequencesExt`, `UndirectedGraphs`, `FiniteSetsExt`,
  `Functions` (from CommunityModules) into a shared `input/external/lib/`, then
  import `Huang`, `YoYo/YoYoNoPruning`, `FiniteMonotonic/DistributedReplicatedLog`,
  `ewd998/EWD998`, and `bcastByz` (needs `Functions`). Requires a network fetch of
  the official CommunityModules `.tla` files.
- [ ] Alternative single-file candidates still to try: `SpanTreeRandom`,
  `ewd687a/EWD687a` (needs the community `Graphs` module via INSTANCE),
  the memory family `InternalMemory`/`WriteThroughCache` (interface constants come
  via INSTANCE substitution — not cfg-expressible as-is).
- [ ] `BlockingQueuePoisonApple`: needs `CHECK_DEADLOCK FALSE` + verify the
  intended-termination "deadlock" is benign (or use `SSpec`); currently rejected
  because plain `Spec` deadlocks without its `SF` fairness.
- [ ] Consider muratdem/PlusCal-examples (diningRound0/1 EXTENDS Naturals) —
  author configs, validate before importing (not in the local tree; needs fetch).
- [ ] Once n>=30: re-run the corpus baseline table (E6) and per-operator table
  (E3) across the full set; refresh `docs/module-coverage-statistics.md`.

## Operator Implementation — Critical (implement in order)

- [ ] **ROR**: relational operator replacement — `=`↔`#`, `<`↔`<=`↔`>`↔`>=`, `\in`↔`\notin`, `\subseteq`↔`\in` — `tlc2/tool/impl/RelationalOpSwapOperator.java`
- [ ] **COI/COD**: insert/delete negation — `P` → `~P` (COI), `~P` → `P` (COD) — `tlc2/tool/impl/NegationInsertOperator.java`, `NegationDeleteOperator.java`
- [ ] **COR extension**: add `=>`↔`/\`, `=>`↔`\/`, `<=>`↔`=>` variants alongside existing `\lor`↔`\land` — extend `LorLandSwapOperator` or add `ImplicationSwapOperator.java`
- [ ] **QOR**: quantifier operator replacement — `\A`↔`\E` — `tlc2/tool/impl/QuantifierSwapOperator.java`
- [ ] **TOR**: temporal operator replacement — `[]`↔`<>`, `<>[]`↔`[]<>` — `tlc2/tool/impl/TemporalOpSwapOperator.java`
- [ ] **TOD**: temporal operator deletion — `[]P` → `P`, `<>P` → `P` — `tlc2/tool/impl/TemporalOpDeleteOperator.java`
- [ ] **BBR**: replace boolean binary expression with `TRUE`/`FALSE` — `tlc2/tool/impl/BoolBinaryReplaceOperator.java`
- [ ] **EVR**: replace expression with type-appropriate default (`0`, `{}`, `<<>>`, `TRUE`) — `tlc2/tool/impl/ExprValueReplaceOperator.java`

## Operator Implementation — High

- [ ] **AOR**: arithmetic operator replacement — `+`↔`-`, `*`↔`\div` — `tlc2/tool/impl/ArithOpSwapOperator.java`
- [ ] **LVR**: literal value replacement — `TRUE`↔`FALSE`, numeric `n`→`n±1` — `tlc2/tool/impl/LiteralValueReplaceOperator.java`
- [ ] **SOR-set**: set operator replacement — `\union`↔`\intersect`↔`\` — `tlc2/tool/impl/SetOpSwapOperator.java`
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
