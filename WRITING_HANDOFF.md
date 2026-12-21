# Writing handoff: SpecTransformer manuscript (CAV 2027)

> For the agent session that writes the paper. Written 2026-12-17 at the end of the tool/evaluation
> sessions. Every number below was re-checked against the committed data on that date. If you need a
> number that is not here, compute it from the sources in §3. Do not reuse figures from chat history.

## 0. Read this first

| order | file | why |
|---:|---|---|
| 1 | `~/Documents/Research/Manuscripts/SpecTransformer-CAV2027/SpecTransformer-CAV2027-memory.md` | **The paper outline and section plan** (owned by the user and the intro-drafting agent). Write into this structure. |
| 2 | this file | what is true, what is ready to claim, what is not |
| 3 | `RESULTS.md` | full write-up of the main evaluation (E10) |
| 4 | `EVALUATION.md` | the evaluation method, with citations (becomes §3.3 and §4.1) |
| 5 | `MOTIVATING_EXAMPLE.md` (also in the manuscript folder, with a "Using this in the manuscript" section) | the MongoDB motivating example, all claims TLC-checked |
| 6 | `writing/literature-mutation-testing.md`, `writing/literature-spec-bug-history.md` | verified citations and positioning; source of the seeded bugs |
| 7 | `writing/literature-survivor-triage.md` | survey: can survivor triage (gap vs safe relaxation vs bound artefact) be automated? Related work for §4.4/§6 and a proposed automatic triage pipeline |
| 8 | `writing/discussion-safe-relaxation-paxos.md` | worked safe-relaxation example (Paxos L95) with the severity taxonomy (bug > missing invariant > small bound; safe relaxation = no finding); counterpart to the MongoDB example for §4.4/§5 |

**Where things live.**
- **Tool repository (this checkout):**
  `/Users/berkay/Documents/Research/tlaplus-spec-transformer.worktrees/repo-status-check-doc-review`.
  It is a git worktree on branch `agents/repo-status-check-doc-review`, 28 commits ahead of
  `origin/transformer-develop`, **not pushed**.
- **Main checkout:** the other checkout, `/Users/berkay/Documents/Research/tlaplus-spec-transformer`,
  is an older state *without* any of this work. Do not read results from it.
- **Manuscript folder:** `~/Documents/Research/Manuscripts/SpecTransformer-CAV2027/` (not a git repository).
- **Uncommitted** in the tool repository at hand-off: `MOTIVATING_EXAMPLE.md`, `evaluation/motivating-example/`,
  `writing/`, this file, and two small corrections to `RESULTS.md` / `HANDOFF.md` (timeout accounting
  and the survivor percentage, see §3). Ask the user before committing.

## 1. The paper in one paragraph

TLC tells a TLA⁺ author whether a model satisfies the properties they wrote, not whether those properties
are strong enough. SpecTransformer mutates TLA⁺ models (one syntactic change per mutant), model-checks
every mutant with TLC against the model's own checked properties, and classifies the outcomes. It then
explains *why* each surviving mutant survives, by comparing the mutant's reachable states with the
original's. On 37 specifications (17 of them real systems such as MongoDB, Kafka, CockroachDB,
Elasticsearch, Raft and Paxos variants), most survivors turn out to be mutants no state invariant could
ever kill. The small remainder points to real gaps: SpecTransformer led to one previously unknown bug in
a published spec (MultiPaxos-SMR) and to missing safety properties in 10 upstream specifications.

**Agreed framing** (user, the intro-drafting agent, and the tool sessions):
- **Primary contribution:** mutation-based assessment of how adequate the *checked properties* of a TLA⁺
  model are (mutate the behaviour, ask whether the checks notice).
- **Methodological contribution:** bounded reachable-state comparison to classify survivors and rank
  which ones to investigate. **See the claims ledger (§4): the outline says this must be verified before
  it is claimed.**
- **Practical contribution:** missing properties and one specification defect found in real-world specs.
- **Supporting:** invariant-strengthening mutation, progress-goal checks, larger-bound rechecks,
  kill-vector redundancy analysis, evaluation on historical bugs.
- **Not the story:** "we built a comprehensive mutation engine".

**Central message (agreed wording):**
> Model checking tells us whether a specification satisfies the properties we wrote; mutation testing —
> with an analysis of why mutants survive — tells us whether those properties are strong enough, and
> where they are not.

**Second message worth making explicit:** for specifications, a raw mutation score is misleading. 75% of
survivors are in dead code (38%) or cannot be killed by any state invariant by construction (38%); only
13% point at a possible gap in the checked properties.

## 2. How the method works (for §3)

**Pipeline per specification.**
1. **Baseline.** Model-check the unmodified spec with its own config; abort the spec's campaign if it
   does not pass.
2. **Enumerate sites.** Parse the root module with SANY; every operator application is a candidate site.
   One mutant = one change at one site, applied to the abstract syntax tree (not the text).
3. **Mutation operators** (`--all-operators`):
   - **ROR:** relational (`=`/`#`, `<`/`<=`, `\in`/`\notin`, `\subseteq`→`\in`).
   - **QOR:** quantifier swaps (`\A`/`\E`).
   - **COR:** connective swaps (`\land`, `\lor`, `=>`, `\equiv`).
   - **COD / COI:** negation deletion / insertion.
   - **AOR:** arithmetic.
   - **SOR:** set operators.
   - **SEQ:** `Head`/`Tail`.
   - **LVR:** literals (`TRUE`/`FALSE`, `n±1`).
   - **TOR / TOD:** temporal replacement / deletion.
4. **Check.** Run each mutant in a fresh TLC instance with the spec's config, single worker, 60 s
   budget.
5. **Outcome.** KILLED (property violation, deadlock or `assert`), SURVIVED, ERROR, TIMEOUT. A finer
   `kind` splits ERROR into `stillborn` (parse/level failure), `config`, `runtime` (evaluation error while
   exploring) and `crash`, and separates `assumption` (a mutated `ASSUME` false at start-up). That last one
   is **not** counted as a kill in strict scores.
6. **Site region** (static, definition-level reachability from the config):
   - **behaviour:** reachable from `Init`/`Next`/`Spec`;
   - **oracle:** reachable only from the checked properties;
   - **config:** `ASSUME`, `CONSTRAINT`, `SYMMETRY`, `VIEW`;
   - **dead:** never evaluated.

**Survivor analysis.**
- **Reachable-state comparison** (`--state-diff`). TLC's own state fingerprints for original and
  mutant, collected through TLC's state-writer hook; symmetry-aware; fingerprint polynomial pinned. Each
  survivor falls into one class:
  - **state-equivalent:** no new states, none missing;
  - **restricting:** no new states, some missing. It can never violate a state invariant the original
    satisfies;
  - **expanding:** reaches new states. These are the oracle-gap candidates.
- **Progress goals ("witnesses"):** a goal the protocol must be able to reach (a decision, a commit,
  termination). Checked one at a time; a survivor that can no longer reach it has lost behaviour that
  only liveness or deadlock checks would see.
- **Larger-bound recheck:** a bigger model for survivors, separating "hidden by the small model" from
  real gaps.
- **Kill vectors:** every invariant that kills a mutant (TLC `-continue`), for redundancy and
  subsumption.

**Implementation (§3.4).** Built into TLC (Java):
- **Mutation code:** `tlc2/tool/MutationEngine.java`, `TransformingTLC.java`, operator classes in
  `tlc2/tool/impl/`, `SiteRegions.java`, `StateFingerprintCollector.java`.
- **TLC changes:** a small `Worker.java` change makes `-continue` report every violated invariant of a
  state.
- **Analysis:** in Python, `scripts/evaluate.py` and `scripts/mstats.py` (statistics, validated against
  SciPy).

## 3. Verified numbers (single source of truth)

Sources:
- `evaluation/2026-11-02/report.md` / `report.json` (versioned summary).
- Raw per-mutant data: `results/2026-11-02_eval/` (git-ignored).
- Seeded bugs: `evaluation/2026-11-02/faults.md`.
- Findings: `evaluation/2026-11-02/findings/` and `case-studies/`.

**Setup (E10).**
- **Corpus:** 37 specifications.
  - 17 real-system: StandardRaft, MongoStaticRaft, MongoDynamicRaft, KRaft, RaftMongo, FPaxos, Paxos,
    FastPaxos, MultiPaxos, Percolator (TiDB/TiKV), KVsnap, CrdbStoreLiveness, CrdbParallelCommits
    (CockroachDB), ZenWithTerms (Elasticsearch), SwarmKit (Docker), VSR, KafkaReplication.
  - 20 retained from earlier work, including TwoPhase, TCommit, EWD840/998, Peterson, Huang and the
    Byzantine benchmarks.
- **Mutants:** 13,421.
- **Checking:** `-workers 1`, 60 s per mutant; campaign at commit `f4c6fcd83`.
- **Machine:** Apple M2 Pro (10 cores); shared and loaded (load 9–19).
- **Cost:** 8.6 CPU-hours of TLC time for the campaign; median 152 ms per mutant; slowest spec VSR
  (669 mutants, about 3 h).

**Outcomes.**

| kind | count | share |
|---|---:|---:|
| killed (safety 1,529 + deadlock 71 + assert 99) | 1,699 | 12.7% |
| `assumption` (excluded from strict scores) | 139 | 1.0% |
| survived | 3,707 | 27.6% |
| timeout (222 at 60 s; 147 re-run at 300 s within budget; 102 resolved) | 120 | 0.9% |
| runtime error | 7,582 | 56.5% |
| config error | 174 | 1.3% |

61% of runtime errors (4,617 mutants) come from numeric literal mutation `LVR(n±1)`; 3,665 of those are
in dead code. Treat this as an engineering finding (filter that operator), not a result.

**Scores (pooled / median over specs).**

| score | pooled | median |
|---|---:|---:|
| strict (violations / violations + survived) | 31.4% | 34.7% |
| covered (excluding dead and config sites) | 44.2% | 47.9% |
| lenient (runtime errors counted as kills) | 72.1% | 71.9% |
| timeout bounds (covered) | 43.1–45.5% | – |
| behaviour region only | 26.7% | 30.8% |
| behaviour, excluding state-equivalent and restricting survivors | 55.6% | 62.2% |

**Survivors (3,707).**

| class | count | share |
|---|---:|---:|
| dead | 1,405 | 37.9% |
| state-equivalent | 670 | 18.1% |
| restricting | 719 | 19.4% |
| expanding | 496 | 13.4% |
| oracle slack (mutated invariant still holds) | 185 | 5.0% |
| config | 157 | 4.2% |
| unclassified (follow-up timed out) | 59 | 1.6% |
| small-scope (killed at the larger bound) | 16 | 0.4% |

- **Progress goals:** defined for 35 specs. 505 survivors lose at least one goal; 383 lose all.
- **Redundancy:** kill vectors computed for 1,619 of 1,699 killed mutants → 147 distinct kill vectors →
  95 subsuming mutants.

**Statistics** (37 specs; `scripts/evaluate.py stats`).
- Strict vs covered score: Wilcoxon signed-rank, n = 35, p = 2.6·10⁻⁷.
- Covered score vs number of checked invariants: Spearman ρ = 0.42, p = 0.012 (behaviour-region score:
  ρ = 0.40, p = 0.016).
- Type-invariant-only specs score lower: Vargha–Delaney Â12 = 0.68 (medium), p = 0.11. **Not
  significant.**
- No association with state-space size (ρ = −0.19, p = 0.27); no difference between real-system and
  retained specs (Â12 = 0.51, p = 0.96).

**Seeded historical bugs (20: 17 behaviour, 3 in a checked property).** Use these exact phrasings:
- **Corpus invariants catch 7 of 17 behaviour bugs.** 8 at a larger bound (MongoDynamicRaft): that was
  an ad-hoc check, not in `faults.json`.
- **4 more are caught only under the bug's discovery config.** These need a larger message bound,
  deadlock checking, or a liveness property.
- **6 are not caught.** One has no observable effect (ZenWithTerms #32); one was skipped as expensive
  (AbaAsynByz fairness, liveness).
- **Coupling:** every behaviour bug the corpus invariants catch is coupled to many mutants of the same
  spec (e.g. 48 of 48 for each Kafka bug).
- **Mutation testing itself exposes 2 of the 3 property bugs:**
  - FPaxos `Decided`: score 37.5% → 26.0%, 10 mutants killed only by the fixed property;
  - Huang vacuous `Safe`: 42.6% → 34.0%, 5 such mutants;
  - the third (Huang `Terminated`) is *not* exposed: its score rises.
- **So "seeded bugs detected because of mutation testing" = 2.** Do not write that mutation testing
  found the 11 behaviour bugs; TLC found those with the existing properties.

**Findings from survivors** (each confirmed with TLC: original passes the new property, mutant violates).
- **One new specification bug.** tlaplus/Examples **MultiPaxos-SMR** at current HEAD violates replica
  agreement on committed slots with its own 3-replica model (14-state trace). Evidence in
  `evaluation/2026-11-02/findings/multipaxos-agreement/`. **Not yet reported upstream.**
- **Missing properties in 10 upstream specs** (about 16 properties), 4 of high importance: MultiPaxos,
  TwoPhase, AcpSb, VSR. Table in `RESULTS.md` §6.5.
- **3 more are gaps only in our corpus configs:** NbacgGuer01, SwarmKit, CrdbParallelCommits. Upstream
  already checks them with temporal properties that our invariant-only configs drop.
- These counts are **lower bounds**: only a sample of the strongest survivors was studied.

**Motivating example (MongoDB RaftMongo)**, `MOTIVATING_EXAMPLE.md`:
- **The change:** one token, `=`→`#`, in `AppendOplog`'s guard.
- **The checks miss it:** the mutant passes the spec's checked properties at every bound, including the
  unmodified upstream HEAD file.
- **The consequence:** two replicas commit different entries (9-state trace on our copy, 13 on upstream
  HEAD).
- **The missing properties:** `LogMatching` and state-machine safety. The original satisfies both
  exhaustively at three bounds.
- **How it was found:** it is one of 8 *expanding* survivors (out of 71 for this spec).

## 4. Claims ledger

**Ready to state** (evidence is in the repository):
- All numbers in §3.
- **Motivating example** (all of `MOTIVATING_EXAMPLE.md` §1–9).
- **Upstream status:** the MultiPaxos bug and the 10 upstream gaps are present at current upstream HEADs
  (checked 2026-11-02; RaftMongo re-checked 2026-12-17).
- **Monotonicity on oracle faults:** a genuinely weaker checked property lowers the mutation score (2 of 2).

**Check first** (do not state until resolved):
- **Reachable-state comparison as a contribution.** The outline requires verification before claiming it.
  - *What exists:* the implementation (`--state-diff`), used across all of E10 (3,707 survivors
    classified); consistency checks (state counts match TLC's distinct-state counts; the motivating
    example's 720 new and 37,500 missing states are reproducible).
  - *Missing for the paper:* a precise definition; the guarantees and limits (bounded; symmetry and VIEW
    canonicalisation; 64-bit fingerprint collisions); a small validation (e.g. survivors re-checked by
    hand or by refinement).
  - Decide with the user how much of it is a contribution vs. a supporting analysis.
- **E1 oracle-strength ladder** (TwoPhase L0 → L1 → L2: 48.3% → 62.1% → 65.5%, no kill → survive
  regressions; `EXPERIMENTS.md` E1). Real, but run with the *older* operator set (47 sites; E10 has 99
  for TwoPhase) and before the current scoring method. **Re-run with the current pipeline before using
  it in §4.2.**
- **Determinism.** 110 of 111 re-run mutants reproduced. The one mismatch was an `assumption`-kind
  result caused by TLC state left over inside the same JVM; strict scores exclude that kind. Disclose it.
- **"Expanding survivors point at gaps."** True on the sample studied (two case studies, 22 specs), but
  the per-spec shares are estimates from samples, and the 2-rater equivalence study is not done
  (`evaluation/2026-11-02/equivalence_sample.csv`, 200 survivors). Phrase it as "in a sample".

**Do not claim:**
- **"First mutation tool / first mutation analysis for formal specifications".** Closest prior work:
  - Cordy et al. (ESEC/FSE 2023) do mutation model checking to strengthen specifications (Promela/SPIN).
  - MutDafny (ICSE 2026) assesses Dafny specifications by mutation.
  - Our earlier literature search found no TLA⁺ mutation work, but Google Scholar and DBLP were blocked
    during it. At most say "to our knowledge, the first for TLA⁺/TLC" after a proper search.
- **That the method "preserves the checked properties despite shared definitions"** (outline, §1). **Not
  implemented.**
  - The engine mutates a definition in place. If a definition is used by both `Next` and an invariant,
    the mutation changes both, and the site is tagged *behaviour*.
  - E.g. `IsCommitted` in RaftMongo is shared by the commit action and `NeverRollbackCommitted`.
  - Either implement it (duplicate shared definitions before mutating), or describe the current
    behaviour honestly and list it as a limitation.
- **That the static dead-code filter was used in the evaluation.** It exists (`--filter-equivalent`),
  but E10 ran with it **off** for all 37 specs. Dead sites were *classified* after the run, which is how
  we can report that 38% of survivors are dead.
- **That liveness or deadlock were part of the main campaigns.** E10 is invariant-only; liveness and
  deadlock were used only for some seeded bugs.
- **That the state comparison checks refinement or behaviour inclusion.** It compares reachable *state
  sets* within the bound.
- **That the MultiPaxos bug has been reported or acknowledged upstream.**
- **That our ERROR rate is a property of TLA⁺.** It is mostly numeric `LVR`.

## 5. Section-by-section notes (against the outline)

- **§1 Introduction.**
  - The outline's flow (validation need → TLA⁺/TLC → passing checks leave adequacy open → prior work
    Cordy/MutDafny → our approach) fits the evidence.
  - Use the central message above.
  - Contributions: pick from §1 of this file, respecting the claims ledger.
  - Fonseca et al. (EuroSys 2017) and TLA⁺-Bench (arXiv 2607.23425) are verified sources for "gaps in
    checked properties matter".
- **§2.1–2.2 Background and motivating example.**
  - The outline plans Two-Phase Commit for §2.2. The manuscript copy of `MOTIVATING_EXAMPLE.md` compares
    the two options and recommends RaftMongo: real system, non-trivial checked properties that still
    miss a severe fault.
  - It also has a ~150-word draft paragraph and a figure idea. The user has not decided yet.
  - TwoPhase works well in §2.1 to introduce TLA⁺/TLC.
- **§2.3 Problem definition.**
  - Define a mutant, killed/survived, and the strict and covered scores.
  - Define the reachable-state classes (state-equivalent / restricting / expanding).
  - State the key logical fact:
    > If a mutant reaches no state the original cannot (its reachable states are a subset of the
    > original's), no state invariant satisfied by the original can kill it.
  - This is behaviour inclusion at the level of states, so it holds within the explored bound.
- **§3 Method.**
  - Use §2 of this file and `EVALUATION.md` §2–4.
  - Be explicit about outcome kinds and why `assumption`/`config`/`runtime` are not kills.
- **§4.1 Corpus and setup.**
  - Selection criteria: real systems; single root module checked directly by TLC; standard or vendored
    modules; an invariant-only oracle; baseline ≤ ~30 s.
  - Provenance: every imported spec has a `SOURCE.md` (upstream URL and commit, licence, every
    modification). Model sizes were reduced on import; say so.
- **§4.2 Sensitivity to the choice of checked properties.** Evidence:
  - the number-of-invariants correlation;
  - the oracle-fault score drops (FPaxos, Huang);
  - the four gaps that exist only because we dropped temporal properties;
  - E1 (re-run it first, see the ledger).
  - A stronger experiment: add the discovered missing properties as a stronger oracle level and re-run
    (not done; `TODO.md`).
- **§4.3 Operators and cost.**
  - Per-operator table: `evaluation/2026-11-02/report.md` §5. COI is the most productive (669 kills,
    48 subsuming); `ROR(\in→\notin)` has the highest strict score among frequent operators (66.8%).
  - Temporal TOR/TOD: 0%, because the oracles are invariant-only and most of their sites are dead.
  - Numeric LVR: errors only.
  - Cost: §3 above.
- **§4.4 Survivors.** The taxonomy table, the progress-goal numbers, small scope, the MultiPaxos bug, the
  upstream-gap table, and two worked examples:
  - MongoDB (motivating);
  - Kafka KIP-320: "expanding" the ISR with `\intersect` empties it, and the ISR invariants hold
    vacuously; missing `LeaderInIsr`, guarded. Details in
    `evaluation/2026-11-02/case-studies/raft-replication.md`.
- **§5.3 Threats.**
  - Template in `EVALUATION.md` §8 and `RESULTS.md` §7.
  - Load-induced timeouts and per-spec budgets.
  - Bounded models (small scope).
  - The in-JVM liveness state issue (temporal configs need one JVM per mutant).
  - Sampled case studies; equivalence study not yet done.
  - Operator-set dependence; transfer from program mutation (Just et al. 2014).
- **§6 Related work.** `writing/literature-mutation-testing.md` has Crossref-checked citations for:
  - surveys: Jia & Harman; Papadakis et al.;
  - redundant and subsumed mutants: Papadakis et al. ISSTA'16; Ammann et al.;
  - mutants vs real faults: Just et al.;
  - specification mutation: Black, Okun & Yesha; Fraser & Wotawa;
  - coverage and vacuity for model checking: Hoskote et al.; Chockler, Kupferman & Vardi; Beer et al.;
    Kupferman 2006;
  - MuAlloy (Alloy).
  - Add Cordy et al. 2023 and MutDafny 2026 (verified, see below). They were *not* in that report.
- **Data availability.**
  - Artifact: the tool repository (engine, `scripts/`, `configs/corpus.json`,
    `configs/seeded_faults.json`, `evaluation/`).
  - Raw data in `results/` is git-ignored; it needs packaging (e.g. a Zenodo archive).
  - The two MongoDB specs have no licence file upstream, and CockroachDB's is not open source: check
    redistribution before publishing those copies.
- **AI declaration.** Facts to disclose accurately:
  - AI agents did these tasks: importing and adapting specs, seeding the historical bugs, running and
    triaging the evaluation, the survivor case studies, and literature searches.
  - Every finding was confirmed with TLC runs whose outputs are in the repository.

## 6. Verified citations from the outline

| reference | verified via | details |
|---|---|---|
| Newcombe et al., "How Amazon Web Services uses formal methods" | Crossref | CACM 2015, doi:10.1145/2699417 |
| Fonseca et al., "An Empirical Study on the Correctness of Formally Verified Distributed Systems" | Crossref | EuroSys 2017, doi:10.1145/3064176.3064183 |
| Cordy, Lazreg, Legay, Schobbens, "Towards Strengthening Formal Specifications with Mutation Model Checking" | Crossref | ESEC/FSE 2023, doi:10.1145/3611643.3613080 |
| Amaral, Mendes, Campos, "MutDafny: A Mutation-Based Approach to Assess Dafny Specifications" | Crossref | ICSE 2026, doi:10.1145/3744916.3787816 |
| Bisharat et al., "TLA+-Bench: An Execution-Grounded Benchmark and Dataset for Natural-Language to TLA Specification Generation" | arXiv | arXiv:2607.23425 (v2, 2026-12-07) |

## 7. Open items that affect the paper

1. **Decide:** motivating example in §2.2 (TwoPhase vs. RaftMongo, or both).
2. **Decide and verify:** how to present the reachable-state comparison (contribution vs. analysis);
   write its definition and limits.
3. **Shared definitions:** implement or describe as a limitation (§4 ledger).
4. **Re-run E1** (oracle ladder) with the current operator set and pipeline for §4.2.
5. **2-rater equivalence study** on `equivalence_sample.csv`, then `scripts/evaluate.py agreement` for
   Cohen's κ and an equivalent-adjusted score.
6. **Optional, strengthens §4.2:** add the discovered missing properties as an "L1" oracle and re-run;
   add a liveness/deadlock oracle level for specs that define liveness properties.
7. **Publication numbers:** re-run E10 on an idle machine (fewer timeouts); consider dropping numeric LVR.
8. **Report the MultiPaxos bug upstream** (the user decides).
9. **Proper related-work search** (Scholar, DBLP) before any novelty claim.

## 8. Reproducing numbers

```bash
REPO=/Users/berkay/Documents/Research/tlaplus-spec-transformer.worktrees/repo-status-check-doc-review
cd $REPO
scripts/build_engine.sh                                   # always build with this; never use class/ directly
python3 scripts/evaluate.py report results/2026-11-02_eval --print     # E10 tables (needs the raw data)
python3 scripts/evaluate.py stats evaluation/2026-11-02/report.scores.augmented.csv \
    --corr n_invariants "covered (excl. dead + config regions)"
# full re-run (hours): scripts/run_campaign_corpus.sh configs/corpus.json --jobs 5 --follow-up
```

The motivating example has its own reproduce block (`MOTIVATING_EXAMPLE.md` §11).
