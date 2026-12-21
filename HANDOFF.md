# Handoff

## Current Goal

Research into mutation testing of TLA+ specifications, as a way to assess whether a spec's
invariants/properties are strong enough (invariant adequacy). The infrastructure is complete; the focus
is now the **research paper** (see "Open items / next steps" under Session 8). Central message:
*model checking tells us whether a spec satisfies the properties we wrote; mutation testing — with an
analysis of why mutants survive — tells us whether those properties are strong enough, and where not.*


## Current State

Branch `transformer-develop` (this work on worktree branch `agents/repo-status-check-doc-review`,
based on `transformer-develop`, **27 commits ahead of `origin/transformer-develop`, UNPUSHED**).

### Session 8 (2026-11-02) — real-system corpus, evaluation methodology, full E10 run (committed, UNPUSHED)

Large session. Commits `ed5dbdef8`..`5394c20cf` (10 commits) on worktree branch
`agents/repo-status-check-doc-review`. Nothing pushed. The main checkout at
`/Users/berkay/Documents/Research/tlaplus-spec-transformer` is a *separate worktree* still on
`d017fbe48` without these changes — this work lives only in the
`...worktrees/repo-status-check-doc-review` checkout.

**What changed (read these docs first):**
- **`RESULTS.md`** — the full E10 evaluation write-up (answers "what did we find"). Sections: scores,
  survivor taxonomy, seeded-fault detection, discovered specification weaknesses, §6.5 upstream status.
- **`EVALUATION.md`** — the methodology the scripts implement (score ladder, survivor classes, witnesses,
  kill vectors, real-fault coupling), with citations.
- **`EXPERIMENTS.md` E10** — ledger entry pointing at `RESULTS.md`.
- **`evaluation/2026-11-02/`** — versioned summary tables + `findings/` (MultiPaxos bug evidence,
  CRDB upstream-oracle verification) + `case-studies/`. Raw per-mutant data is in the **git-ignored**
  `results/2026-11-02_eval/`.

**Corpus (`configs/corpus.json`): n=31 → 37.** Dropped 11 toy/puzzle/demo specs (files kept on disk for
E1/E2); added 17 real-system specs: StandardRaft, MongoStaticRaft, MongoDynamicRaft, KRaft, RaftMongo
(Raft family), FPaxos/Paxos/FastPaxos/MultiPaxos, Percolator, KVsnap, CrdbStoreLiveness,
CrdbParallelCommits, ZenWithTerms, SwarmKit, VSR, KafkaReplication. Each in `input/external/<Name>/` with
a `SOURCE.md` (upstream URL @ commit, license, every modification). 35 specs have `witnesses` (reachable
protocol goals), 28 have `cfg_large` (larger-bound config). FPaxos's upstream `Decided` (`\A`, nearly
vacuous `Safety`) was corrected to `\E`.

**Seeded real-fault ground truth: `configs/seeded_faults.json` (20 bugs).** Historical spec bugs
re-introduced as `<Module>_seeded*.tla` next to the fixed specs (17 model, 3 oracle). Verified by
`scripts/evaluate.py faults`.

**Engine changes (`tlatools/.../src/tlc2/tool/`):**
- `MutationEngine.java` — baseline check before every campaign (`--allow-failing-baseline` to override);
  CSV gains `kind` (fine outcome), `region` (behaviour/oracle/config/dead, via new `SiteRegions.java`),
  `violated`/`violated_all`, `distinct_states`, `states_new`/`states_missing`; `--state-diff` (reachable
  fingerprint diff via new `StateFingerprintCollector.java`, installed through TLC `-dump class,...`,
  `-fp 0` pinned); `--select-sites`; `--no-baseline`; `<csv>.meta.json` provenance; warns on
  temporal-property configs.
- `TransformingTLC.java` — the new flags.
- `Worker.java` — under `-continue`, keep checking remaining invariants of a state (so kill vectors see
  every violated invariant), and skip trace reconstruction when
  `-Dtlc2.tool.Worker.continueWithoutTraces=true` (used for kill vectors).
- `classify()` and KILLED/SURVIVED/ERROR/TIMEOUT are UNCHANGED — old CSVs/scripts still valid.

**Scripts:**
- **`scripts/build_engine.sh`** — compiles into private `target/mt-class` and snapshots
  `dist/mutation-tools.jar`. **Always build with this and run with
  `mutation-tools.jar:tla2tools.jar` on the classpath (engine jar FIRST).** Reason: the VS Code Java
  extension recompiles `class/` mid-run and `tla2tools.jar` carries stale engine classes.
- **`scripts/evaluate.py`** — subcommands: `timeouts`, `survivors` (state diff + witnesses + larger
  bound), `killvec`, `report`, `sample`, `agreement`, `determinism`, `faults`, `inspect`, `stats`.
  Budgeted (`--budget-minutes`) so follow-up passes don't run for hours.
- **`scripts/mstats.py`** — dependency-free stats (Wilson CI, Cohen's κ, Vargha-Delaney Â12, Wilcoxon,
  Mann-Whitney, Spearman, Holm), validated against SciPy/sklearn/statsmodels.
- **`scripts/run_campaign_corpus.sh`** — `--jobs N` (parallel specs), `--follow-up` (runs the whole
  pipeline), `--workers`, `-Xmx` cap. One-command full run:
  `scripts/build_engine.sh && scripts/run_campaign_corpus.sh configs/corpus.json --jobs 5 --follow-up`.

**E10 results (full 37-spec run, `results/2026-11-02_eval/`, commit `f4c6fcd83`, 13,421 mutants):**
- Pooled strict score 31.4%, covered (excl. dead/config) 44.2% (median 47.9%). Covered score correlates
  with #invariants (Spearman ρ=0.42, p=0.012).
- 56.5% ERROR, 61% of it from numeric `LVR(n±1)` → **recommend dropping numeric LVR from the default set.**
- 3,707 survivors: 38% dead-code, 38% state-equivalent/behaviour-restricting (invariant-blind by
  construction), only **13% `expanding` = genuine oracle-gap candidates**.
- 1,619 killed mutants → 147 distinct kill vectors, 95 subsuming (raw kill count over-reports ~11-18×).
- **Seeded bugs:** of 17 model faults, corpus invariants catch 7 (8 with a larger bound — see below), 4
  more only under their discovery config, 6 uncaught (1 is "no observable effect", 1 untested-expensive).
  Of 3 oracle faults, **mutation testing exposes 2** (FPaxos `Decided`, Huang vacuous `Safe`: score drops
  9-11 pts + distinguishing mutants). So "detected *because of* mutation testing" = **2**; the 11 behaviour
  bugs TLC catches via existing invariants (mutation testing's role there is *coupling* evidence).
- **Findings (survivor → candidate property → TLC-confirmed):** 1 new upstream spec bug — **MultiPaxos-SMR
  (tlaplus/Examples HEAD) violates replica agreement** on its own 3-replica model (stale ex-leader commits
  on a ballot-less CommitNotice; `Linearizability` misses it; evidence in
  `evaluation/2026-11-02/findings/multipaxos-agreement/`, UNREPORTED upstream). Plus oracle gaps: **10
  upstream specs** genuinely miss a property (MultiPaxos, TwoPhase, AcpSb, VSR are high-importance; see
  `RESULTS.md` §6.5 table), and 3 more (NbacgGuer01, SwarmKit, CrdbParallelCommits) are only gaps in our
  invariant-only corpus configs (upstream checks them via temporal properties we dropped).

**Verified after the run (in §6.5):** all imported specs are still at upstream HEAD; the MultiPaxos bug
and the 10 oracle gaps are present upstream now.

### Open items / next steps for the paper and tool

1. **Paper framing** (discussed with the intro-drafting agent): primary = mutation-based assessment of
   invariant adequacy (approach A); methodological novelty = reachable-state comparison to classify
   survivors (C); practical = 1 new bug + missing properties in real specs. Second key message: a raw
   mutation score is misleading for specs (75% of survivors are in dead code or cannot be killed by any state invariant). Keep the
   ERROR rate as an engineering note, not a result. **Do not claim "first TLA+ mutation tool"** without a
   proper Scholar/DBLP search (our lit search was partial — Scholar/DBLP were blocked).
2. **Human task:** 2-rater equivalence labelling of `evaluation/2026-11-02/equivalence_sample.csv` (200
   stratified survivors), then `evaluate.py agreement` for κ + equivalent-adjusted score.
3. **Report the MultiPaxos bug upstream** (tlaplus/Examples), with the evidence dir.
4. **Add a liveness+deadlock oracle level** for specs that already define liveness properties (Huang,
   SimpleAllocator, NbacgGuer01, DijkstraMutex, SwarmKit, AbaAsynByz, BcastByz) and a message-limit
   `cfg_large` for ZenWithTerms, then re-run the affected seeded faults (would move SimpleAllocator /
   Huang-idleldr / ZenWithTerms #34 from "discovery-only" to "caught"). NOTE: liveness configs need one
   JVM per mutant (TLC keeps liveness state across in-process runs → false kills); `evaluate.py` already
   does this for configs with `PROPERTY`s.
5. **The "L1 oracle" experiment:** add the discovered missing properties (`RESULTS.md` §6.2/§6.4) as a
   strengthened oracle level and re-run — a direct test of "stronger oracle → higher score" on real
   systems.
6. **Machine load caveat:** the E10 run shared a loaded machine (load 9-19 on 10 cores), inflating
   timeouts; re-run on an idle machine for publication numbers.

### Known gotchas (this session)

- **Build/classpath:** always `scripts/build_engine.sh`; engine jar before `tla2tools.jar`. Using
  `class/` directly breaks long runs (IDE recompiles it; `NoSuchMethodError` on synthetic accessors).
- **Liveness in-process state:** configs with temporal `PROPERTY`s must run one mutant per JVM.
- **`-continue` + kill vectors:** needs the `Worker.java` change (patched this session) to report *all*
  violated invariants, not just the first.
- **Numeric LVR** dominates ERROR and dead-code mutants.
- **Agents deleting shared scratch:** two sub-agents' cleanup `find`s deleted peers' metadirs under the
  session `files/casework/`; no repo files were touched and no results were lost, but scope agent cleanup
  to their own dirs.


### Session 7 (2026-09-28) — research Tasks 2–5 (committed, UNPUSHED)

All four deferred research tasks landed as focused commits on `transformer-develop`
(HEAD `d783ad87c`, ~10 commits ahead of origin — **do not push**).

- **Task 2 — invariant-strengthening operators** (`aafe490a7`): oracle-scoped
  strengthening mutation. `OracleScope` (dual of `EquivalentMutantFilter`, scopes a
  campaign to defs reachable only from the config `INVARIANT`/`PROPERTY`),
  `StandardMutationOperators.strengthening()`, flags `--target-oracle`/`--strengthen`,
  `analyze_campaign.py --oracle`. Inverse reading: SURVIVED = invariant weaker than
  necessary. See DECISIONS.md / EXPERIMENTS.md E7.
- **Task 5 — unit tests** (`1dfa4c417`): first JUnit tests for the mutation subsystem —
  `MutationEngineClassifyTest` (classifier EC→Outcome) + `OracleScopeTest`
  (`OracleScope` + `EquivalentMutantFilter`). 10/10 pass. `classify()` widened to
  package-private.
- **Task 4 — subsuming/redundant analysis** (`424e07569`): `analyze_campaign.py
  --subsume` computes dynamic subsumption over a multi-config kill matrix. E8: the E1
  ladder's 19 killable mutants collapse to **1 subsuming** (94.7% pruned) — the raw
  score over-reports. See DECISIONS.md / EXPERIMENTS.md E8.
- **Task 3 — corpus growth** (`d783ad87c`): corpus **n=10 → 17**. Added Lock, Peterson,
  SimpleAllocator, SchedulingAllocator, AsyncTerminationDetection, SingleLaneBridge,
  SpanTree (tlaplus/Examples test-model), each with a validated clean baseline.
  Remaining path to n≥30 (vendor community modules, more single-file specs) tracked in
  TODO.md "Corpus Expansion"; EXPERIMENTS.md E9.

### Session 6 (2026-09-27) — E6 equivalent-mutant pre-filter + oracle fix (UNCOMMITTED)

> **Key finding — needs your review before building further on it.** While adding
> the equivalent-mutant pre-filter, its safety net uncovered a **pre-existing oracle
> bug**: `MutationEngine` classified *any* non-zero TLC exit as `KILLED`, so TLC
> evaluation errors (e.g. `TLC_INTEGER_TOO_BIG` from `LVR n→n±1` on dead code) were
> counted as false kills. This **inflated every prior score (E1–E5)**.

- **Fixed the classifier** (`MutationEngine.classify`): `KILLED` now requires a
  genuine `VIOLATION_*` TLC status; evaluation/config/parse errors → `ERROR`.
  See DECISIONS.md 2026-09-27.
- **Added `EquivalentMutantFilter`** (`src/tlc2/tool/impl/`) + `--filter-equivalent`
  flag: static dead-code analysis (THEOREMs + definitions unreachable from the
  config oracle) via explicit worklist BFS over reachable definition bodies.
- **Validated** (11-spec corpus, corrected classifier): filter removes 150 dead
  sites, keeps **all 148 genuine kills (0 KILLED removed — gate passes)**, score
  41.9% → 64.3%. See EXPERIMENTS.md "E6". Data (gitignored):
  `results/2026-09-27_e6_baseline/`, `results/2026-09-27_e6_filter/`.
- **Changed source (uncommitted, NOT pushed):**
  - `src/tlc2/tool/impl/EquivalentMutantFilter.java` (new)
  - `src/tlc2/tool/MutationEngine.java` (classifier fix + `--filter-equivalent` wiring)
  - `src/tlc2/tool/TransformingTLC.java` (`--filter-equivalent` flag)
- **Open follow-ups:** (1) `TestArithSeq` is now degenerate (39/39 ERROR) — drop or
  fix it; (2) many ERRORs are uninformative `LVR` numeric overflows — consider
  bounding numeric-literal mutations; (3) re-run E1–E5 under the corrected classifier
  before citing any score; (4) reword the filter report line (counts units vs sites).
- **Tasks 2–5 (invariant-strengthening operators, corpus→n≥30, subsuming analysis,
  unit tests) NOT started** — paused pending your review of the oracle change, since
  they all depend on a trustworthy kill definition.

### Session 6b (2026-09-27) — corrected-oracle re-run of E1–E5 (UNCOMMITTED)

Followed up the E6 oracle fix by **re-running every prior experiment** under the
corrected classifier and resolving follow-ups (1)+(3) above. Two findings:

- **All qualitative conclusions HELD; a second bug was found and fixed.**
- **Dropped `TestArithSeq`** from `configs/corpus.json` (follow-up 1) — canonical
  corpus is now **10 specs / 687 sites**. Corrected corpus baseline: 148 KILLED /
  205 SURVIVED / 334 ERROR·TO = **41.9%** (data reused from
  `results/2026-09-27_e6_baseline/`, TestArithSeq excluded).
- **Second bug (E1 configs) found + fixed.** The E1 L1/L2 configs named
  instance-qualified operators (`TC!TCConsistent`, `TC!TCSpec`) that a TLC `.cfg`
  **cannot resolve** — even the unmutated spec errored (EC 2229), so the prior
  "68.1%→100%→100%" headline was **entirely an artifact** (47 config-errors ×
  old classifier). Fixed by adding local aliases `TCConsistentInv`/`TCSpecProp`
  to `input/TwoPhase.tla` (bare instance refs → **0 new mutation sites**, baseline
  stays 47) and repointing `configs/e1_monotonicity/TwoPhase_L{1,2}.cfg`. See
  DECISIONS.md 2026-09-27.
- **Corrected experiment outcomes:**
  - **E1** genuinely monotone **48.3% → 62.1% → 65.5%**, 0 regressions. Hypothesis holds.
  - **E2** vacuity gap *widened*: bounds **87.5%** vs vacuous **50.0%**; the 3
    bounds-only kills are exactly the ROR mutations of the `Bounds` invariant (L32–33).
  - **E3** per-operator story **rewritten**: `LVR(n→n±1)` (190 mutants) are **100%
    TLC errors**, not the "always-strong 100% killers" — the real killers are
    relational membership/boundary flips (`ROR(\in→\notin)` 83%, `ROR(\geq→>)` 83%,
    `ROR(<→\leq)` 80%, `AOR(+→-)` 100%). `ROR(=→/=)` dropped to 45.5% (was 79.7%).
  - **E4** cost unchanged (classifier-independent); table dropped TestArithSeq.
  - **E5a** model-robustness **holds**: 0 survivors flip to killed across all 7
    scalable specs. E5b/E5c are classifier-invariant (SURVIVED set = `exit==0`).
- **Changed files (uncommitted):** `input/TwoPhase.tla` (+2 alias defs),
  `configs/e1_monotonicity/TwoPhase_L{1,2}.cfg`, `configs/corpus.json`
  (dropped TestArithSeq + corrected baseline notes), `EXPERIMENTS.md`,
  `DECISIONS.md`. New result CSVs (gitignored): `results/e1_monotonicity/`,
  `results/e2_vacuity/`, `results/e5_scale/`.
- **LVR bounding (follow-up 2) still DEFERRED** per your instruction — revisit only
  if the ERROR noise distorts a result we care about.
- **Tasks 2–5 still NOT started** — the corrected oracle is now trustworthy, so
  they are unblocked whenever you want to proceed.

### Session 5 (2026-09-27) — E5 survivor triage

- Answered "why do mutants survive?" by ruling out state-space size as a cause.
  Re-ran every scalable campaign at a **larger finite model** (`configs/e5_scale/`,
  +1 on the size constant) and diffed vs baseline (`analyze_campaign.py --diff`).
  **0 survivors flip to killed across all 7 scalable specs**; EWD840 pushed to
  **N=6 (+2, ~20× state space)** confirms — still 0. Survivors are model-robust.
  - The one DiningPhilosophers score move (+0.7 pp) is a survivor→`TIMEOUT` at
    NP=6 (state explosion shrinks the denominator), not a kill.
  - Results: `results/2026-09-27_e5_scale/<spec>.csv` (gitignored).
- Classified the 205 corpus survivors by operator category: relational 27.8%,
  temporal-weakening 24.4%, logical-connective 19.5%, quantifier-weakening 14.6%
  — the two *weakening* families (temporal+quantifier) = **39%** are
  out-of-oracle-scope for a safety-only campaign.
- Worked TCommit triage (12 survivors): **5 equivalent** (mutate the `THEOREM`
  line, which TLC never evaluates → dead code) + **7 weak-oracle** (relational
  guard mutations that preserve `TCConsistent`; a `committed ⇒ all prepared`
  invariant would kill them).
- Implication: motivates invariant-strengthening operators + a static
  equivalent-mutant pre-filter (skip THEOREM/unused-definition regions).
- Written up in `EXPERIMENTS.md` § "E5 — Survivor triage". Configs committed;
  results are gitignored.

### Session 5 (2026-09-27) — corpus growth (n=5 → n=11)

- Imported 6 externally-authored specs from
  [tlaplus/Examples](https://github.com/tlaplus/Examples) (MIT) under
  `input/external/<Name>/`, wired into `configs/corpus.json` (now 11 specs, 8
  domains, scores 52%–100%). All baselines pass; only ReadersWriters had
  inconclusive mutants (2 `TIMEOUT` from `ROR(=→/=)` state explosion, excluded
  from score), 0 errors.
  - CoffeeCan 67.0%, ReadersWriters 60.2%, CigaretteSmokers 85.7%,
    Chameneos 85.5%, Prisoners 74.4%, DiningPhilosophers 75.2%.
  - Results: `results/2026-09-27_corpus-growth/<spec>.{csv,log}` + `metadata.json`.
  - CoffeeCan/ReadersWriters use the *base* modules (not the `AP*` Apalache
    wrappers that `INSTANCE` the base and expose no root-module sites).
  - Prisoners/DiningPhilosophers cfgs drop liveness props for deterministic
    invariant-oracle campaigns.
  - DieHard dropped (function-valued `Capacity` constant not cfg-expressible;
    AP wrapper exposes no algorithm sites). muratdem/PlusCal-examples deferred
    (self-contained but ship without `.cfg` files).
- Selection criteria for any future import: self-contained (EXTENDS standard
  modules only, root module = the algorithm), config-expressible constants (no
  tuple literals), small state space, **passing** baseline.

### Session 4 (2026-09-27) — evaluation infrastructure + experiments

- **CRITICAL BUILD/RUN REQUIREMENT: use Java 11**, not the default JDK 25.
  Building or running the jar under JDK 25 causes runtime linkage failures
  (`NoClassDefFoundError: FPSetConfiguration`, SANY "Vector cannot be resolved")
  because the code uses `sun.misc.Unsafe`. Set
  `export JAVA_HOME=$(/usr/libexec/java_home -v 11)` (Corretto 11) before building
  and running.
- **`--csv-out path.csv`**: structured per-mutant output
  (`spec,operator,line,index,outcome,details,time_ms`, RFC-4180 quoted).
- **`--timeout <seconds>`**: per-mutant wall-clock budget; a mutant exceeding it is
  recorded as a new `TIMEOUT` outcome (excluded from score) via a watchdog thread +
  `AbstractChecker.stop()`. Prevents one non-terminating mutant from hanging the
  whole in-process campaign.
- **Score denominator fixed**: `killed / (killed + survived)`; TIMEOUT and ERROR
  excluded.
- **`scripts/run_campaign_corpus.sh`**: batch driver over `configs/corpus.json`;
  writes `results/<date>_<sha>/<spec>/{campaign.csv,metadata.json,...}` + `run.json`
  with git/Java provenance. Honors per-spec `timeout_seconds`.
- **`scripts/analyze_campaign.py`**: `--by-operator`, `--cost`, `--diff BASE STRONGER`.
- **Experiments (see `EXPERIMENTS.md`)**: E1 monotonicity (TwoPhase 68.1%→100%→100%
  across an invariant-strengthening ladder, zero regressions), E2 vacuity
  (Bounds 94.7% vs Vacuous 83.3%; invariant-mutants survive under `TRUE`), E3
  per-operator effectiveness, E4 cost + timeout. Tier-1 smoke test on EWD840
  (N=4, `CHECK_DEADLOCK FALSE`): 103 sites, 56.3%.
- **Corpus** (`configs/corpus.json`): TwoPhase, TCommit, TestArithSeq, Counter
  (Tier 0) + EWD840 and 6 imported specs (Tier 1). 11 specs total; full driver
  run: 11/11 baselines pass. See Session 5 for the growth details.

### Session 3 (2026-06-03) and earlier — mutation operators (complete)

- **Per-site mutation campaign** (`--run-campaign`) works end-to-end on TwoPhase.
- **Full mutation architecture**: `Mutation`, `MutationOperator`, `MutationResult`, `MutationEngine`.
- **`LorLandSwapOperator`** — `\lor`↔`\land` (handles `$DisjList`/`$ConjList` AST variants).
- **`GenericOpSwapOperator`** — reusable base for all standard `resetOperator`-style swaps.
  - **Source-module filtering** added: sites in imported standard modules (Integers,
    Sequences, TLC, etc.) are now excluded via `location.source()` == root module name.
  - **Module-context fallback** in `lookupTargetOp(ModuleNode)`: if target not in
    built-in global context, falls back to `rootModule.getContext().getSymbol(...)`.
    This is required for AOR (`+`, `-`, `*`, `\div`, `%`) and SEQ (`Head`, `Tail`)
    operators that are defined in standard modules, not SANY built-ins.
  - Graceful skip: if target operator is not in scope for this spec,
    `enumerate()` returns empty list instead of throwing.
- **`StandardMutationOperators`** factory — produces all standard operator groups:
  - `rorAll()` (11 pairs), `qorAll()` (4), `torAll()` (2), `todAll()` (2), `corAll()` (4),
    `codAll()` (1), `aorAll()` (7: +↔-, *→+, *→\div, \div→*, \div→%, %→\div),
    `seqAll()` (2: Head↔Tail), `sorAll()` (4), `lvrBoolAll()` (2)
  - `all()` → 37 operators total
- **`NumeralOffsetOperator`** — new class for LVR numeric:
  - Uses Java reflection to mutate `NumeralNode.private int value` in-place.
  - Two instances: `increment()` (n→n+1) and `decrement()` (n→n-1, skips 0).
  - Source-module filtering: only mutates literals in the root spec file.
  - Registered as both `MutationOperator` and `SpecTransformer`.
  - Static fields cache the `java.lang.reflect.Field` lookups for performance.
- **`TransformingTLC`** flags: `--ror`, `--qor`, `--tor`, `--tod`, `--cor`, `--cod`,
  `--aor`, `--seq`, `--sor`, `--lvr`, `--lvr-num`, `--all-operators`
  - `--all-operators` now includes 41 operators (37 standard + 2 LVR-num + LorLand if separate)
- **Key trick — TOD / COD via `$Nop`**: `$Nop` (arity 1, level 3) is a transparent
  pass-through in all TLC evaluation contexts. Swapping `[]`/`<>`/`\lnot` to `$Nop`
  effectively drops the operator.
- **Verified `--all-operators` campaign on TwoPhase**:
  - After source-module filtering fix: **47 sites, 32 killed, 15 survived, 68.1% score**
  - Previous (inflated, included standard-module sites): 67 sites, 32 killed, 35 survived, 47.8%
  - The 20-site difference was all "survived" mutations inside imported standard modules.
- **Verified new operators on TestArithSeq** (spec with `EXTENDS Integers, Sequences`):
  - `AOR(+→-)`: 1 site, `AOR(-→+)`: 1 site, `SEQ(Tail→Head)`: 1 site
  - `LVR(n→n+1)`: 10 sites, `LVR(n→n-1)`: 8 sites (skips 0-value literals)
  - All 21 sites killed (100%) — invariant `x >= 0 /\ x <= 5` is tight

**Important**: Run from repo root (not from `tlatools/org.lamport.tlatools/`):
```bash
java -cp tlatools/org.lamport.tlatools/dist/tla2tools.jar:tlatools/org.lamport.tlatools/class \
  tlc2.tool.TransformingTLC --all-operators --run-campaign \
  -config input/TwoPhase.cfg input/TwoPhase
```

## Important Files

| Path | Purpose |
|---|---|
| `TRANSFORM.md` | Build and usage instructions |
| `input/TwoPhase.tla` + `input/TwoPhase.cfg` | Primary test spec (Two-Phase Commit) |
| `input/TCommit.tla` + `input/TCommit.cfg` | Supporting spec imported by TwoPhase |
| `input/TestArithSeq.tla` + `input/TestArithSeq.cfg` | Test spec with arithmetic+sequences |
| `tlatools/.../src/tlc2/tool/impl/SpecTransformer.java` | Core interface; `TextEdit` type; extension point |
| `tlatools/.../src/tlc2/tool/impl/Mutation.java` | Interface for one mutation site |
| `tlatools/.../src/tlc2/tool/impl/MutationOperator.java` | Interface that enumerates `Mutation` sites |
| `tlatools/.../src/tlc2/tool/impl/MutationResult.java` | `KILLED / SURVIVED / ERROR` outcome |
| `tlatools/.../src/tlc2/tool/MutationEngine.java` | Campaign runner |
| `tlatools/.../src/tlc2/tool/impl/LorLandSwapOperator.java` | `\lor`↔`\land` swap |
| `tlatools/.../src/tlc2/tool/impl/GenericOpSwapOperator.java` | Reusable operator-swap base |
| `tlatools/.../src/tlc2/tool/impl/StandardMutationOperators.java` | Factory for 37 standard operators |
| `tlatools/.../src/tlc2/tool/impl/NumeralOffsetOperator.java` | LVR numeric (reflection-based) |
| `tlatools/.../src/tlc2/tool/impl/TlaFileRewriter.java` | File rewriter for `--dump-transformed` |
| `tlatools/.../src/tlc2/tool/TransformingTLC.java` | CLI entry point |
| `tlatools/.../dist/tla2tools.jar` | Built artifact (not committed) |

(prefix `tlatools/org.lamport.tlatools/src` omitted above for brevity)

## Commands That Worked

```bash
# Build — MUST use Java 11; two separate steps to avoid stale jar on macOS
export JAVA_HOME=$(/usr/libexec/java_home -v 11)
cd tlatools/org.lamport.tlatools
ant -f customBuild.xml clean compile && ant -f customBuild.xml dist
cd ../..

# Verify original spec passes
"$JAVA_HOME/bin/java" -cp tlatools/org.lamport.tlatools/dist/tla2tools.jar tlc2.TLC \
  -config input/TwoPhase.cfg input/TwoPhase

# Full --all-operators campaign on TwoPhase (47 sites, 32 killed, 68.1%)
"$JAVA_HOME/bin/java" -cp tlatools/org.lamport.tlatools/dist/tla2tools.jar:tlatools/org.lamport.tlatools/class \
  tlc2.tool.TransformingTLC --all-operators --run-campaign \
  --csv-out results/twophase.csv -config input/TwoPhase.cfg input/TwoPhase

# Batch driver over the frozen corpus (writes results/<date>_<sha>/...)
scripts/run_campaign_corpus.sh configs/corpus.json
```

> **Shell quoting**: always use `'\lor'` (single quotes, one backslash). `'\\lor'` (two
> backslashes) produces a zero-site enumeration because it does not match any UniqueString.

> **Build note**: `ant -f customBuild.xml clean compile dist` (single invocation) produces
> a stale jar on macOS (classes missing). Always use two separate `&&`-chained commands.

## Commands That Failed

```bash
# Test compilation — pre-existing upstream failures in test/tlc2/debug/
ant -f customBuild.xml compile-test
```

Does not affect the mutation pipeline.

## Verified Campaign Output (TwoPhase, 2026-05-21)

```
Parsing spec for enumeration: input/TwoPhase
  LorLandSwap(\lor→\land): 8 site(s)
Total: 8 mutation site(s) across 1 operator(s).

[1/8] LorLandSwap \lor→\land at line 41 [index 0]  → SURVIVED  (exit=0)
[2/8] LorLandSwap \lor→\land at line 34 [index 1]  → SURVIVED  (exit=0)
[3/8] LorLandSwap \lor→\land at line 139 [index 2] → KILLED    (exit=2114)
[4/8] LorLandSwap \lor→\land at line 139 [index 3] → KILLED    (exit=2114)
[5/8] LorLandSwap \lor→\land at line 141 [index 4] → KILLED    (exit=2114)
[6/8] LorLandSwap \lor→\land at line 141 [index 5] → SURVIVED  (exit=0)
[7/8] LorLandSwap \lor→\land at line 141 [index 6] → SURVIVED  (exit=0)
[8/8] LorLandSwap \lor→\land at line 141 [index 7] → SURVIVED  (exit=0)

=== Mutation Testing Summary ===
  Total:    8  |  Killed: 3  |  Survived: 5  |  Error: 0  |  Score: 37.5%
```

Lines 34 and 41 are from `TCommit.tla` (via `INSTANCE`); their mutations survive because
the refinement theorem is stated but not model-checked by TLC. Lines 139–141 are `TPNext`
disjunctions; mutations that create impossible conjunctions cause deadlock → KILLED.
The 5 survivors reflect that `TwoPhase.cfg` checks only `TPTypeOK` (type-correctness),
with no liveness or consistency invariants.

## Architecture of the Mutation Pipeline

```
TransformingTLC.main()
  │
  ├─ --swap-op  → LorLandSwapOperator added to both transformers[] and operators[]
  ├─ --dump-transformed → TlaFileRewriter.rewrite(specFile, dumpFile, transformers)
  │       └─ fresh SANY parse; collectEdits() per transformer; TextEdit in reverse order
  │
  ├─ --run-campaign → MutationEngine(specFile, tlcArgs, operators, verbose).run()
  │       └─ parse once for enumeration
  │          for each Mutation in each MutationOperator.enumerate():
  │            create fresh TLC; wrap Mutation as SpecTransformer adapter; run
  │            record MutationResult(KILLED/SURVIVED/ERROR)
  │          print summary; list survivors
  │
  └─ (default) TLC.setSpecTransformers(transformers)
       └─ SpecProcessor: transformer.transform() after SANY parse → model-check mutated AST
```

## How to Add a New Mutation Operator

1. Create `MyOperator implements MutationOperator` (and optionally `SpecTransformer`):
   - `enumerate(ModuleNode)` → `List<Mutation>`, one per site, stable index-based identity
   - `name()` → e.g. `"NegatePredicates"`
   - Inner class `MyMutation implements Mutation`:
     - `apply(ModuleNode)` — re-enumerate on fresh AST, pick by index, mutate in-place
     - `describe()` — `"MyOp at line 42 [index 3]"`
2. Register in `TransformingTLC.main()`: add to `operators` list (and `transformers` for
   backward-compat single-run mode if desired).
3. No other files change.

## Open Issues

- No automated tests for any mutation class.
- **Overlapping sites in compound mutants** (deferred): applying two `Mutation.apply()`
  calls to the same fresh AST where sites overlap produces unintended double mutations.
- Lines 34 and 41 (TCommit.tla via INSTANCE) survive because `THEOREM TPSpec => TC!TCSpec`
  is not checked by TLC. Adding `PROPERTY TC!TCSpec` to the config would kill them.
- `output/` directory must be created manually before `--dump-transformed`.
- `collectEdits` for `\/`/`/\` n-ary lists still over-edits an explicitly nested
  same-operator sub-list within one site's span (rare; text-dump path only).

## Next Steps

1. **Grow the corpus to n ≥ 30** — import external `tlaplus/examples` specs.
   NOTE: the `general/performance/` harnesses (Bloemen SCC, PaxosCommit, …) are
   blocked — they `EXTENDS stats`→`IOUtils` (CommunityModules), the engine mutates
   only the root module, and `.cfg` cannot express tuple-valued constants. See
   EXPERIMENTS.md “Deferred / future work” for the full analysis.
2. **Invariant-strengthening operators + equivalent-mutant pre-filter** — E5
   shows survivors are weak-oracle or equivalent (not state-space artifacts):
   the research frontier is operators that strengthen invariants, plus a static
   filter that skips mutations in THEOREM/unused-definition/unreachable regions.
3. **Write unit tests** — blocked by pre-existing `test/tlc2/debug/` compile failures;
   assess a standalone test target for `GenericOpSwapOperator.enumerate()`.
4. **Subsuming-operator / redundancy analysis** — needs multi-config data.

## Last Updated

2026-11-02 (session 8) — real-system corpus (n=37), evaluation methodology
(`EVALUATION.md` + `scripts/evaluate.py`/`mstats.py`/`build_engine.sh`), 20 seeded
real-fault ground truth (`configs/seeded_faults.json`), and the full E10 run
(`RESULTS.md`, `evaluation/2026-11-02/`): 13,421 mutants; 1 new upstream bug
(MultiPaxos-SMR replica divergence) + oracle gaps in 10 upstream specs; mutation
testing exposes 2 of 3 seeded oracle faults; corpus invariants catch 7/17 seeded
model faults (coupled to mutants). 10 commits on `agents/repo-status-check-doc-review`,
27 ahead of origin, UNPUSHED. Next: see "Open items" above.

## Last Updated

2026-09-27 (session 5) — corpus grown to 11 specs; E3/E4 refreshed over the
726-mutant corpus; E5 survivor triage done (larger-model re-check rules out
state-space size, 0 survivors flip at +1/+2 across 7 specs; 205 survivors
classified by operator; TCommit worked-triage = 5 equivalent + 7 weak-oracle).
Earlier this session: fresh full evaluation (corpus + E1–E4 reproduced,
per-operator + cost tables), `collectEdits` precise column-targeting fix
(`GenericOpSwapOperator`, `LorLandSwapOperator`), `results/` and `*_TTrace_*`
gitignored.

## Last Updated

2026-06-03 (session 3) — branch `transformer-develop`
