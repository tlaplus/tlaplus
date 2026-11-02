# Decisions

## 2026-11-02: Evaluation methodology follows mutation-testing best practice (EVALUATION.md)

**Decision:**
Results for the final evaluation are produced and scored as specified in
`EVALUATION.md`, implemented by `scripts/run_campaign_corpus.sh --follow-up`,
`scripts/evaluate.py` and `scripts/mstats.py`. Engine changes supporting it:
- every campaign first model-checks the unmutated spec and aborts if it is not
  clean (`--allow-failing-baseline` to override);
- the CSV gains `kind` (fine outcome: safety/liveness/deadlock/assert/assumption,
  stillborn/config/runtime/crash, survived/timeout), `region`
  (behaviour/oracle/config/dead, `SiteRegions`), `exit_code`, `violated`,
  `distinct_states`, `trace_length`, `states_new`, `states_missing` (first seven
  columns unchanged), plus `<csv>.meta.json` provenance;
- `--state-diff` compares reachable-state fingerprints with the baseline
  (`StateFingerprintCollector`, installed through TLC's `-dump class,...` hook,
  polynomial pinned with `-fp 0`);
- `--select-sites FILE` re-runs selected sites (survivors, killed mutants) so
  follow-up passes align with the campaign by `operator|line|index`.

**Why.** Raw scores mix incomparable things: mutated `ASSUME`s that fail at start-up
were counted as kills (Paxos: 18 of 98 "kills"); dead-code and config mutants
were scored; survivors that no invariant can kill by construction (reachable
states a subset of the original's) were indistinguishable from weak-oracle
survivors; redundant kills were counted individually. The literature requires
these to be separated (Papadakis et al. ISSTA 2016; Ammann et al. ICST 2014;
Hoskote et al. DAC 1999; Kupferman CONCUR 2006).

**Compatibility.** `classify()` and the KILLED/SURVIVED/ERROR/TIMEOUT outcomes
are unchanged, so older CSVs and scripts remain valid; the evaluation layer
applies the stricter conventions using `kind` (derived for legacy CSVs).

**Build.** `scripts/build_engine.sh` compiles into the private `target/mt-class`
and snapshots it as `dist/mutation-tools.jar`, which the scripts put first on
the classpath. Using `class/` directly broke long runs: the IDE's Java builder
recompiles `class/` with a different compiler mid-run (`NoSuchMethodError` on
synthetic accessors), and an older `tla2tools.jar` contains stale engine classes.

**Liveness configs.** TLC keeps liveness-checker state across in-process runs,
producing spurious temporal "kills"; configs with `PROPERTY`s are run one mutant
per JVM by `evaluate.py` and the engine prints a warning. Invariant-only
campaigns verified deterministic (60/60).

## 2026-11-02: Real-fault ground truth as seeded copies of corpus specs

**Decision:** Historical specification bugs are re-introduced into copies of the
current corpus specs (`<Module>_seeded[_tag].tla`, same directory, one fault per
file, otherwise identical) with a discovery config each, and listed in
`configs/seeded_faults.json`. The fixed corpus spec stays the evaluation
subject; `evaluate.py faults` measures detection by the corpus oracle and
coupling to mutants. FPaxos's upstream `Decided` (`\A b`) was corrected to
`\E b` in the corpus; the upstream form is kept as an oracle fault.

## 2026-09-28: Report subsuming mutation score, not raw kill count

**Decision:**
Add a `--subsume` mode to `scripts/analyze_campaign.py` that computes *dynamic
subsumption* over a multi-config kill matrix (one CSV per config/oracle applied
to the same spec, mutants aligned by `(operator,line,index)`), following Ammann
et al. 2014 and Papadakis et al. 2016. The raw mutation score double-counts
redundant mutants; the subsuming (minimal) set is the honest denominator.

**Definitions used.**
- kill-vector `killvec(m)` = set of configs that report `KILLED` for `m`.
- `m` is *killable* iff `killvec(m)` is non-empty (ERROR/SURVIVED-only excluded).
- `m1` subsumes `m2` iff `killvec(m1) ⊆ killvec(m2)`.
- equal kill-vectors ⇒ mutually subsuming ⇒ **redundant** (keep one rep).
- **subsuming set** = one representative per distinct kill-vector that is
  *minimal* under set-inclusion (no other distinct vector is a proper subset).
  A suite killing all subsuming mutants kills every killable mutant.

**Validation (E1 ladder, TwoPhase under L0⊂L1⊂L2).** 47 sites, 18 always-ERROR,
10 always-SURVIVED, 19 killable. Because the three oracles form a *refinement
chain*, the kill-vectors are nested (`{L2} ⊂ {L1,L2} ⊂ {L0,L1,L2}`), so all 19
killable mutants collapse to **1 subsuming mutant** (`ROR(=→/=)` at line 108,
killable only under the strongest oracle L2) — a 94.7% redundancy reduction.

**Caveat.** The near-total collapse is a property of chain-structured oracles;
suites of *incomparable* configs would yield several incomparable subsuming
mutants. The tool is general — the E1 chain is simply the extreme case that most
starkly shows how raw kill counts over-report.

**Alternatives considered.** Static/structural subsumption (operator-level
domination rules) was rejected: it needs per-operator semantic lattices we do
not have, and dynamic subsumption falls straight out of the CSVs we already
produce.

## 2026-09-28: Invariant-strengthening = oracle-scoped strengthening mutation

**Decision:**
Implement "invariant-strengthening operators" (the future-work item flagged by
the E5 survivor triage and the TLA-Prover invariant-mutation frontier) as an
**oracle-scoped strengthening campaign** that reuses the existing engine rather
than as a new bespoke synthesis pass. Three pieces:

1. `OracleScope` (`src/tlc2/tool/impl/OracleScope.java`) — dual of
   `EquivalentMutantFilter`. Computes the transitive closure of definitions
   reachable **only** from the config's `INVARIANT`/`PROPERTY` formulas.
   `inScope(line)` restricts a campaign to the checked oracle.
2. `StandardMutationOperators.strengthening()` — a curated set of directed swaps
   that make a predicate strictly stronger in positive position (`P' => P`):
   `\leq→<`, `\geq→>`, `\subseteq→\in`, `\E→\A` (bounded+unbounded),
   `\lor→\land`, `<>→[]`.
3. Flags `--target-oracle` (scope to invariants/properties) and `--strengthen`
   (load the strengthening set) on `TransformingTLC`; `MutationEngine.setTargetOracle`.

**Interpretation (inverse of ordinary mutation testing).** In an oracle-scoped
strengthening campaign the engine keeps its literal semantics (KILLED = TLC
violation) but the reading flips:

- **SURVIVED** — the strengthened invariant still holds on the *unmodified*
  spec ⇒ the stated invariant is **weaker than necessary** (a strengthening
  candidate; the spec actually obeys a tighter property).
- **KILLED** — the strengthened invariant is violated ⇒ the invariant is
  already **tight** at that site.
- **ERROR** — the strengthening made the formula inevaluable.

`scripts/analyze_campaign.py --oracle` reports the *strengthenable rate*
= SURVIVED / (SURVIVED + KILLED) and lists the candidate sites.

**Why this design.** It is faithful to the cited frontier (mutate the oracle,
not the system model), minimal (reuses the BFS from `EquivalentMutantFilter`,
the existing directed operators, and the engine/CSV path), and testable. TLC
soundly confirms the mutated formula *is* an invariant of the spec, so the
"stronger invariant also holds" claim is exact.

**Known limitation (recorded).** The `P' => P` guarantee holds only in positive
(monotone) position. Under an odd number of negations, or on the antecedent of
an implication, the same swap weakens instead of strengthens, so a SURVIVED
result there is not a valid strengthening. SURVIVED sites are therefore reported
as **candidate** strengthenings; the soundness of "the mutated formula is an
invariant" is unconditional, but "stronger than the original" assumes positive
position. Polarity-aware enumeration is deferred.

**Alternatives considered:**
- Invariant *synthesis* (generate fresh candidate invariants and test them):
  much larger, not a mutation operator, deferred.
- Reversing KILLED/SURVIVED labels inside the engine: rejected — it would make
  the engine's semantics config-dependent and confuse the shared CSV/analysis
  path. The inversion lives only in the `--oracle` analysis view.

**Validation:** `input/OracleDemo.tla` with a tight and a slack invariant
(`configs/e7_oracle/`). Tight invariant → 2/2 KILLED (0% strengthenable); slack
`x <= N+1` → 1 SURVIVED (`\leq→<` at the upper bound) + 1 KILLED (50%
strengthenable), correctly flagging the slack bound. See EXPERIMENTS.md E7.

---

## 2026-09-27: E1 configs must name local aliases, not instance-qualified operators

**Decision:**
Added two local aliases to `input/TwoPhase.tla` and pointed the E1 monotonicity
configs at them:

```tla
TCConsistentInv == TC!TCConsistent
TCSpecProp      == TC!TCSpec
```

`configs/e1_monotonicity/TwoPhase_L1.cfg` now uses `INVARIANTS TPTypeOK
TCConsistentInv`; `TwoPhase_L2.cfg` adds `PROPERTY TCSpecProp`.

**Reason:**
A TLC `.cfg` file **cannot reference instance-qualified names** (`TC!TCConsistent`).
The original L1/L2 configs used `TC!TCConsistent` / `TC!TCSpec` directly, so even
the *unmutated* spec failed with `TLC_CONFIG_SPECIFIED_NOT_DEFINED` (EC 2229,
"the invariant TC ... is not defined"). Every L1/L2 mutant therefore errored, and
under the old classifier all 47 errors were miscounted as kills — the prior E1
"68.1% → 100% → 100%" headline was **entirely an artifact** of broken configs +
the classifier bug. The aliases are bare instance references, so they add **0
mutation sites** (the corpus TwoPhase baseline stays 47 sites, verified).

**Consequences:**
- Corrected E1 is genuinely monotone: **48.3% → 62.1% → 65.5%**, 0
  killed→survived regressions (L1 +4 kills, L2 +1). The core hypothesis
  (stronger properties ⇒ higher score) holds on a real oracle.
- `input/TwoPhase.tla` now carries two extra definitions used only by the E1
  configs; they do not affect the corpus-baseline config (`input/TwoPhase.cfg`
  checks `TPTypeOK`) or any other experiment.

**Alternatives considered:**
- Leaving E1 broken and dropping the experiment. Rejected: monotonicity under
  invariant strengthening is the headline claim; it must run on a valid config.
- Inlining the refinement expressions into the cfg. Not possible — `.cfg`
  syntax only names operators, it cannot contain expressions.

---

## 2026-09-27: Drop TestArithSeq from the corpus

**Decision:**
Removed the `TestArithSeq` entry from `configs/corpus.json`. The canonical corpus
is now **10 specs** (down from 11).

**Reason:**
Under the corrected classifier, `TestArithSeq` produces 0 KILLED / 0 SURVIVED /
39 ERROR (all `GENERAL` 1000). Its prior "100%" score was entirely false kills;
it exercises no real oracle and only adds noise to corpus aggregates.

**Consequences:**
- Corpus baseline drops from 726 → 687 sites; corpus score reported over the 10
  informative specs.
- E3/E4 corpus tables are computed over the 10 specs (exclude TestArithSeq).

**Alternatives considered:**
- Bounding numeric-literal (`LVR`) mutations so TestArithSeq stops overflowing.
  Deferred (see below) — a broader change affecting all specs; revisit only if
  the `ERROR` noise distorts a result we care about.

---

## 2026-09-27: KILLED means a genuine property violation, not any non-zero TLC exit

**Decision:**
`MutationEngine.runTLCOnce` now classifies a mutant's outcome by mapping the raw
TLC error-code (returned by `TLC.process()`) through
`EC.ExitStatus.errorConstantToExitStatus`:

- exit `0` (`NO_ERROR`) → `SURVIVED`
- a `VIOLATION_*` status (assumption / deadlock / safety / liveness / assert,
  i.e. EC 2104, 2107, 2110, 2114, temporal/action-property, postcondition) → `KILLED`
- anything else (`FAILURE_*` and `ERROR_*`: `TLC_NESTED_EXPRESSION` 2103,
  `TLC_INTEGER_TOO_BIG` 2265, config-binding errors 2231/2232/2239, `GENERAL`
  1000, parse errors, …) → `ERROR`

**Reason:**
The previous rule was `exit == 0 ? SURVIVED : KILLED`, i.e. **any** non-zero exit
counted as a kill. That conflated *the spec detected a bad behavior* (a real
kill) with *the mutant made the model inevaluable* (a TLC error). Concretely,
numeric-literal mutations (`LVR n→n±1`) on **dead code** raised
`TLC_INTEGER_TOO_BIG` and were scored as KILLED — false positives on code TLC
never even reaches. This was discovered when the equivalent-mutant pre-filter's
safety net flagged 27 "KILLED" mutants removed at provably-dead sites (all
`exit=2265`); a dead-code mutant cannot be a genuine kill.

**Consequences (research integrity — important):**
- Prior mutation scores (E1–E5, `results/2026-09-27_610b42085/` and
  `results/2026-09-27_corpus-growth/`) were **inflated by false kills** and must
  not be cited without re-running under the corrected classifier.
- Corpus-level effect (11 specs, corrected classifier, unfiltered baseline
  `results/2026-09-27_e6_baseline/`): 726 sites → 148 KILLED / 205 SURVIVED /
  373 ERROR·TIMEOUT, score **41.9%** (down from the previously-reported inflated
  figures). The 373 errors are dominated by `LVR` numeric-overflow and
  config-binding mutations.
- `TestArithSeq` collapses to 0 KILLED / 0 SURVIVED / 39 ERROR (all `GENERAL`
  1000): its prior "100%" was entirely false kills. It is now a degenerate
  target and should be dropped from or fixed in the corpus.
- Follow-up worth considering: many errors are uninformative `LVR` overflows;
  bounding/guarding numeric-literal mutations would reduce ERROR noise.

**Alternatives considered:**
- Counting evaluation errors as kills (mutation-testing tradition treats a
  crash as "killed"). Rejected for *this* research: the goal is to detect
  **weak/vacuous specifications**, so a kill must mean the spec's stated
  properties distinguished the mutant, not that TLC choked.

---

## 2026-05-21: Rename OperatorSwapTransformer → LorLandSwapOperator

**Decision:**
Renamed the operator-swap class from `OperatorSwapTransformer` to `LorLandSwapOperator`
using `git mv`.

**Reason:**
`OperatorSwapTransformer` was too generic — the class is specifically a `\lor`↔`\land`
swap, not an arbitrary operator swap. The new name encodes the specific mutation and
its direction. Future swap operators (e.g., `=`→`#`) will be separate classes with
their own names, keeping each operator narrowly scoped.

**Consequences:**
- Class, file, and all references updated.
- The class now also implements `MutationOperator` in addition to `SpecTransformer`.

---

## 2026-05-21: Per-site mutation via index-stable re-enumeration

**Decision:**
`LorLandSwapMutation` (inner class) identifies its site by a stable integer index into
the list returned by `findMatchingSites(ModuleNode)`. `apply(freshModule)` re-calls
`findMatchingSites` on the fresh AST and picks `sites.get(siteIndex)`.

**Reason:**
Each `Mutation` instance is created during an initial enumeration parse, but `apply()`
is called against a *different*, freshly parsed `ModuleNode` for each TLC run (TLC
modifies the AST during model checking, so the same AST cannot be reused). Storing
a reference to the original `OpApplNode` would point into stale memory. Index-based
re-enumeration is safe because `findMatchingSites` does a deterministic depth-first
AST walk, so the order is stable across independent parses of the same source file.

**Alternatives considered:**
- Store `(line, column)` and re-find by location: works but requires an extra lookup by
  coordinates and is fragile if SANY ever changes location reporting.
- Deep-copy the entire `ModuleNode` per run and reuse the original node reference:
  SANY's AST is not designed for deep copying; this would require significant upstream
  changes.

**Consequences:**
- `LorLandSwapMutation` stores `final int siteIndex` only; no reference to the original
  `OpApplNode` is retained between enumeration and apply.
- `findMatchingSites` must remain deterministic — no HashMap iteration or unordered set
  traversal in the AST walk.

---

## 2026-05-21: TLC output suppression via ToolIO field assignment

**Decision:**
`MutationEngine` suppresses per-site TLC output (in non-verbose mode) by assigning
`ToolIO.out = sink` and `ToolIO.err = sink` directly (public static fields), in
addition to `System.setOut(sink)` / `System.setErr(sink)`.

**Reason:**
TLC routes all user-facing output through `util.ToolIO.out`/`ToolIO.err` rather than
writing to `System.out`/`System.err` directly. Setting only `System.setOut` suppresses
standard Java output but does not silence TLC's own messages. `ToolIO` exposes `out`
and `err` as public static `PrintStream` fields — direct assignment is the correct and
supported way to redirect them; there are no setter methods.

**Consequences:**
Both fields are saved before the run and restored in a `finally` block. The suppress
→ run → restore cycle is not thread-safe (static field), so concurrent campaign runs
on the same JVM would interfere. Single-threaded sequential campaign (current design)
is unaffected.

---

## 2026-05-20: SpecTransformer owns both AST mutation and text rewriting

**Decision:**
Add `collectEdits(ModuleNode, List<String>)` as a default method on `SpecTransformer`
so each transformer is responsible for both its AST mutation (`transform`) and its
corresponding source-text edits (`collectEdits`).

**Reason:**
The original design had `TlaFileRewriter` contain hardcoded knowledge of operator text
forms (`\\lor` → `\\/` etc.), making it necessary to modify `TlaFileRewriter` for every
new mutation type. Moving this knowledge into the transformer keeps the implementation
co-located and makes `TlaFileRewriter` a generic engine that requires no changes.

**Alternatives considered:**
- Keep `TlaFileRewriter` owning the operator map and pass `(sourceOp, targetOp)` strings
  to it: works for operator swaps but cannot generalise to structurally different mutations.
- Separate `FileRewriter` interface implemented optionally by transformers: adds another
  interface but no real benefit over a default method on the existing interface.

**Consequences:**
- `TlaFileRewriter.rewrite()` signature changed from
  `(path, output, sourceOp, targetOp, resolver)` to `(path, output, transformers)`.
- `OperatorSwapTransformer` now owns `OPERATOR_TEXT_FORMS` and the AST-walk for edits.
- New mutation types need only implement `SpecTransformer` — no other files change.

---

## 2026-05-20: Make TLC.checkEnvironment() public

**Decision:**
Changed `TLC.checkEnvironment()` from `private` to `public`.

**Reason:**
`TransformingTLC` (in package `tlc2.tool`) needed to call this method. The original code
used reflection with `setAccessible(true)` as a workaround, which is fragile and bypasses
access control. Making it `public` is the cleaner solution since the method only checks JVM
environment properties and has no security implications.

**Alternatives considered:**
- Move `TransformingTLC` into the `tlc2` package: would allow package-private access but
  changes the class path and entry point.
- Make `TransformingTLC` extend `TLC`: would allow `protected` access but creates an
  inheritance relationship that is conceptually wrong (TransformingTLC is a coordinator,
  not a subtype of TLC).

**Consequences:**
External callers can now call `tlc.checkEnvironment()` directly. The method is benign
(returns true except when the GC is non-ideal, in which case it only prints a warning).

---

## 2026-05-11: Two-phase text+AST strategy for dump-transformed

**Decision:**
`--dump-transformed` rewrites the source file via a separate SANY parse, independent of
the in-memory AST mutation used for model checking. The two paths do not share state.

**Reason:**
The in-memory AST mutation happens after SANY parsing and modifies operator references
directly on `OpApplNode` objects. These changes are not reflected back to the source
text. A second SANY parse on the original file gives clean location information for
text replacement without interfering with the model-checking run.

**Consequences:**
Text output may diverge from the in-memory mutation if `collectEdits` is not kept in
sync with `transform`. Each transformer is responsible for ensuring consistency between
the two methods. Tests should verify both.
