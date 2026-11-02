# Experiments

Human-readable ledger for the TLA+ specification mutation-testing evaluation.
Raw per-mutant data lives in `results/`; regenerate any table from the CSVs with
`scripts/analyze_campaign.py`.

Tooling: Java 11 (Corretto), `tla2tools.jar` built from this tree. Campaign
entry point `tlc2.tool.TransformingTLC --run-campaign`. Score = killed /
(killed + survived); TIMEOUT and ERROR are excluded from the denominator.

Git commit at time of runs: `610b42085` (working tree dirty — evaluation code
changes not yet committed).

> **Corrected-oracle re-run (2026-09-27, E6).** All tables below have been
> re-run under the fixed outcome classifier (see E6 / DECISIONS.md): `KILLED`
> now requires a genuine `VIOLATION_*` TLC status; evaluation/config/parse
> errors are `ERROR`, not kills. `TestArithSeq` was **dropped** from the corpus
> (all 39 of its "kills" were TLC `GENERAL` errors — a degenerate spec). The
> canonical corpus is now **30 specs** (grown from 10; see "Corpus growth").
> Pre-2026-09-27 scores in the git history were inflated by false kills and must
> not be cited.

> **30-spec refresh (2026-09-28).** The corpus-baseline (below) and per-operator
> (E3) tables were re-run across all 30 specs and now include the **COI**
> (negation-insertion `P`→`~P`) operator, which was added after the initial
> all-operator run. Data: `results/2026-09-27_b63624258/` (ROR…LVR) merged with
> `results/2026-09-27_coi/` (COI); a single `--all-operators` run on the
> COI-enabled jar reproduces the same totals.

> **Raft added (2026-10-16).** The corpus grew to **31 specs** with a simplified
> Raft/MongoDB-replication consensus spec (`input/external/Raft/`, safety oracle
> `NeverRollbackCommitted`). Data: `results/2026-10-16_raft/campaign.csv`, merged
> into `results/2026-09-27_merged/Raft/`. The E6 and E3 tables below are the
> 31-spec refresh.

> **Real-system corpus + new methodology (2026-11-02).** The corpus is now
> **37 specs**: 11 toy/puzzle/demo specs removed (Counter, CoffeeCan, Prisoners,
> Queens, CigaretteSmokers, Chameneos, DiningPhilosophers, ReadersWriters,
> SingleLaneBridge, Lock, ABCorrectness — files kept for E1/E2) and 17 real-system
> specs added (StandardRaft, MongoStaticRaft, MongoDynamicRaft, KRaft, FPaxos,
> Paxos, FastPaxos, MultiPaxos, Percolator, KVsnap, CrdbStoreLiveness,
> CrdbParallelCommits, ZenWithTerms, SwarmKit, VSR, KafkaReplication, RaftMongo;
> provenance and every modification in each `input/external/<Name>/SOURCE.md`).
> FPaxos's upstream `Decided` (`\A b`, which makes `Safety` nearly vacuous) was
> corrected to `\E b`. **20 historical specification bugs** are re-introduced as
> `<Module>_seeded*.tla` copies and listed in `configs/seeded_faults.json`
> (17 model / 3 oracle faults; evidence A 9, B 8, C 3). From now on results are
> produced and scored as in **`EVALUATION.md`** (baseline check, outcome kinds,
> site regions, score ladder, survivor taxonomy via state diffing, witnesses,
> kill vectors / subsumption, real-fault coupling). The tables below predate
> this and use the old corpus and raw scores; they must be regenerated with
> `scripts/run_campaign_corpus.sh --follow-up` before being cited.

---

## Corpus baseline (all operators) — 31 specs

Data: `results/2026-09-27_b63624258/<spec>/campaign.csv` (`--all-operators`)
merged with `results/2026-09-27_coi/` (COI) and `results/2026-10-16_raft/`
(Raft). Regenerate with
`scripts/gen_corpus_tables.py results/2026-09-27_merged --exclude-op-specs Ewd998ChanID`.
`ERR·TO` = evaluation/config errors + timeouts (excluded from the score
denominator).

| Spec | Tier | Domain | Sites | Killed | Survived | ERR·TO | Score |
|------|------|--------|-------|--------|----------|--------|-------|
| TwoPhase | 0 | distributed-commit | 99 | 21 | 25 | 53 | 45.7% |
| TCommit | 0 | distributed-commit | 45 | 10 | 19 | 16 | 34.5% |
| Counter | 0 | vacuity-demo | 29 | 11 | 1 | 17 | 91.7% |
| EWD840 | 1 | termination-detection | 167 | 37 | 67 | 63 | 35.6% |
| CoffeeCan | 1 | reduction-puzzle | 131 | 24 | 46 | 61 | 34.3% |
| ReadersWriters | 1 | concurrency-safety | 136 | 20 | 46 | 70 | 30.3% |
| CigaretteSmokers | 1 | synchronization | 59 | 18 | 7 | 34 | 72.0% |
| Chameneos | 1 | rendezvous | 98 | 28 | 13 | 57 | 68.3% |
| Prisoners | 1 | coordination-puzzle | 126 | 27 | 32 | 67 | 45.8% |
| DiningPhilosophers | 1 | concurrency-deadlock | 161 | 39 | 36 | 86 | 52.0% |
| Lock | 1 | mutual-exclusion | 94 | 36 | 4 | 54 | 90.0% |
| Peterson | 1 | mutual-exclusion | 141 | 55 | 15 | 71 | 78.6% |
| SimpleAllocator | 1 | resource-allocation | 273 | 24 | 83 | 166 | 22.4% |
| SchedulingAllocator | 1 | resource-scheduling | 255 | 63 | 75 | 117 | 45.7% |
| AsyncTerminationDetection | 1 | termination-detection | 300 | 23 | 83 | 194 | 21.7% |
| SingleLaneBridge | 1 | traffic-mutual-exclusion | 211 | 70 | 69 | 72 | 50.4% |
| SpanTree | 1 | spanning-tree | 100 | 15 | 51 | 34 | 22.7% |
| Queens | 1 | backtracking-search | 94 | 30 | 20 | 44 | 60.0% |
| DijkstraMutex | 1 | mutual-exclusion | 192 | 28 | 47 | 117 | 37.3% |
| AbaAsynByz | 1 | byzantine-agreement | 613 | 42 | 144 | 427 | 22.6% |
| BcastFolklore | 1 | reliable-broadcast | 215 | 29 | 115 | 71 | 20.1% |
| Cf1sFolklore | 1 | condition-based-consensus | 309 | 44 | 152 | 113 | 22.4% |
| NbacgGuer01 | 1 | non-blocking-atomic-commit | 318 | 32 | 176 | 110 | 15.4% |
| AcpSb | 1 | atomic-commitment | 308 | 8 | 230 | 70 | 3.4% |
| ABCorrectness | 1 | protocol-refinement | 75 | 18 | 9 | 48 | 66.7% |
| Ewd998 | 1 | termination-detection | 456 | 71 | 65 | 320 | 52.2% |
| Ewd998Chan | 1 | termination-detection | 193 | 36 | 49 | 108 | 42.4% |
| Ewd998ChanID | 1 | termination-detection | 3119 | 12 | 311 | 2796 | 3.7% |
| BcastByz | 1 | byzantine-broadcast | 235 | 40 | 152 | 43 | 20.8% |
| Huang | 1 | termination-detection | 116 | 10 | 44 | 62 | 18.5% |
| Raft | 1 | consensus-replication | 122 | 9 | 49 | 64 | 15.5% |
| **Corpus** | | | 8790 | 930 | 2235 | 5625 | 29.4% |

The corpus mutation score across all 31 specs is **29.4%** (930 killed /
(930 + 2235 survived); 5625 `ERR·TO` excluded). Scores span **3.4%–91.7%**:
demo/mutex specs (Counter 91.7%, Lock 90.0%, Peterson 78.6%) sit at the top,
while type-only oracles on large protocols (AcpSb 3.4%, Ewd998ChanID 3.7%,
NbacgGuer01 15.4%, Raft 15.5%) sit at the bottom — their invariants observe too
little of the state to detect most mutations. The large `ERR·TO` column is
dominated by numeric-literal mutations (`LVR(n→n±1)`, ~1518 mutants that overflow
with `TLC_INTEGER_TOO_BIG`) and by COI/ROR mutations that leave the next-state
relation unspecified — all correctly `ERROR`, not kills (see E3). Outcomes are
deterministic across runs. **Ewd998ChanID** (3119 sites, deep INSTANCE stack,
~90% eval-errors) is included here but excluded from the per-operator error rates
in E3.

> Adding the **COI** operator raised the 30-spec corpus score from **25.8%**
> (ROR…LVR only: 6865 sites, 537/1546) to **29.6%**. Across the current 31-spec
> corpus COI contributes **384 kills at a 38.2% kill rate** — above the corpus
> average (see E3).

### Corpus growth (2026-09-27)

Added six externally-authored specs from
[tlaplus/Examples](https://github.com/tlaplus/Examples) (MIT), imported under
`input/external/<Name>/`, to widen domain variance (n=5 → n=11, scores now span
52%–100%). All baselines pass; across the six campaigns only ReadersWriters had
any inconclusive mutants (2 `TIMEOUT`, see E4), 0 errors. Selection criteria (all
must hold): self-contained (EXTENDS standard
modules only, so the mutable root module *is* the algorithm), config-expressible
constants (model values / sets / numbers — no tuple literals), small state space,
and a **passing** baseline so mutants can newly break it.

- **CoffeeCan** / **ReadersWriters**: imported the *base* modules (not the `AP*`
  Apalache wrappers, which `INSTANCE` the base and expose no algorithm sites in
  the root). Hand-written invariant-only cfgs.
- **Prisoners** / **DiningPhilosophers**: original liveness properties dropped
  from the cfg so campaigns stay deterministic and invariant-oracle-consistent
  with the rest of the corpus.
- **DieHard** was surveyed but **dropped**: its base `DieHarder` needs a
  function-valued `Capacity` constant that a `.cfg` cannot express, and its AP
  wrapper exposes no algorithm sites.

muratdem/PlusCal-examples was also surveyed; its specs are self-contained but
ship without `.cfg` files, so they would each need a config authored and a
baseline validated — deferred.

---

## E1 — Score monotonicity under invariant strengthening (headline)

Research question: does strengthening the checked properties monotonically
increase the mutation score?

Subject: TwoPhase, three configs of increasing strength
(`configs/e1_monotonicity/`):

- **L0** `INVARIANT TPTypeOK` (type only)
- **L1** `INVARIANTS TPTypeOK TC!TCConsistent` (+ refinement consistency)
- **L2** L1 `+ PROPERTY TC!TCSpec` (+ full refinement)

Command:
```bash
for L in L0 L1 L2; do
  java -cp <cp> tlc2.tool.TransformingTLC --all-operators --run-campaign \
    --csv-out results/e1_monotonicity/TwoPhase_$L.csv \
    -config configs/e1_monotonicity/TwoPhase_$L.cfg input/TwoPhase
done
```

> **Config-syntax bug fixed (2026-09-27).** The original L1/L2 configs named the
> instance-qualified operators `TC!TCConsistent` / `TC!TCSpec` directly, which a
> TLC `.cfg` **cannot resolve** ("invariant TC not defined") — so the pre-fix L1/L2
> runs were 47 config-errors each, miscounted as 100% kills by the old classifier.
> The prior "68.1% → 100% → 100%" headline was therefore an artifact. Fix: added
> local aliases `TCConsistentInv == TC!TCConsistent` and `TCSpecProp == TC!TCSpec`
> to `input/TwoPhase.tla` (both are bare instance references → **0 new mutation
> sites**, corpus baseline stays 47) and pointed the L1/L2 cfgs at the aliases.

| Level | Checked properties            | Killed | Survived | Score  |
|-------|-------------------------------|--------|----------|--------|
| L0    | TPTypeOK                      | 14     | 15       | 48.3%  |
| L1    | + TCConsistentInv             | 18     | 11       | 62.1%  |
| L2    | + TCSpecProp (property)       | 19     | 10       | 65.5%  |

Result: **monotone non-decreasing (48.3% → 62.1% → 65.5%)** with **0
killed→survived regressions** (verified via `analyze_campaign.py --diff`). L1
newly kills 4 mutants over L0; L2 newly kills 1 more over L1. Adding stronger
properties strictly raises the mutation score — the core hypothesis holds, now
on a genuine oracle. (Site count is preserved at 47, so L0 equals the corrected
corpus-baseline TwoPhase row, 14/15.) Data: `results/e1_monotonicity/TwoPhase_{L0,L1,L2}.csv`.

Status: Completed (re-run under corrected oracle + fixed configs).

---

## E2 — Vacuity / invariant-sensitivity detection

Research question: does mutation testing flag a vacuous (tautological) invariant
as providing no real coverage?

Subject: `input/Counter.tla` (bounded counter) with two invariants
(`configs/e2_vacuity/`): `Bounds` (genuine `0 <= x <= N`) vs `Vacuous` (`TRUE`).
Run with `--timeout 15` (a mutant makes the counter unbounded under the vacuous
invariant → non-terminating; recorded as TIMEOUT).

| Config  | Invariant   | Killed | Survived | ERR·TO | Score  |
|---------|-------------|--------|----------|--------|--------|
| bounds  | 0 <= x <= N | 7      | 1        | 11     | 87.5%  |
| vacuous | TRUE        | 3      | 3        | 12     | 50.0%  |

Corrected oracle: the qualitative finding is **stronger** — bounds (87.5%) vs
vacuous (50.0%), a 37.5 pp gap. Key finding (`analyze_campaign.py --diff vacuous
bounds`): the 3 mutants killed only under `Bounds` are exactly the relational
mutations **of the `Bounds` invariant itself** (`ROR(\geq→>)` L32, `ROR(\leq→<)`
and `ROR(\leq→\geq)` L33). I.e., the invariant is
mutation-sensitive — mutating it produces a detectable difference only when it is
actually checked. Under the vacuous config those same mutations of the intended
safety property go undetected. This mirrors the "Diamond tier" (invariant
mutation-sensitivity) concept from TLA-Prover.

Caveat: bounds↔vacuous is *not* a strengthening ladder (the two configs check
different invariants), so the one `LVR(TRUE→FALSE)` flip is expected — it mutates
the `Vacuous` definition, which is only checked in the vacuous config. Also note
that even a vacuous invariant still kills mutants that break the spec's structural
consistency (TLC runtime errors, e.g. `x-1` leaving the Naturals), so the score
does not fall to zero; the signal is the score *drop* plus the specific
invariant-mutants that survive.

Status: Completed.

---

## E3 — Per-operator effectiveness

Research question: which mutation operators are most/least effective at
producing killable mutants?

Command:
```bash
scripts/analyze_campaign.py --by-operator results/tier1/EWD840.csv
```

### Corpus-wide per-operator table (31 specs, 8790 mutants)

```bash
scripts/gen_corpus_tables.py results/2026-09-27_merged --exclude-op-specs Ewd998ChanID
```

`ERR·TO` = TLC evaluation/config errors + timeouts (excluded from kill%). Sorted
by kill% then volume; `nan%` rows produce *only* errors (no killable or
survivable outcome). **Ewd998ChanID is excluded** (its deep INSTANCE stack yields
a ~90%-error profile that skews per-operator error rates).

| Operator | Killed | Surv | ERR·TO | Kill% |
|----------|--------|------|--------|-------|
| ROR(\subseteq→\in) | 10 | 0 | 11 | 100.0% |
| SOR(\intersect→\) | 7 | 1 | 0 | 87.5% |
| ROR(\in→\notin) | 129 | 41 | 32 | 75.9% |
| SOR(\intersect→\union) | 6 | 2 | 0 | 75.0% |
| AOR(+→-) | 45 | 21 | 7 | 68.2% |
| SOR(\union→\intersect) | 15 | 16 | 2 | 48.4% |
| COD(~→drop) | 20 | 23 | 0 | 46.5% |
| SOR(\union→\) | 13 | 18 | 2 | 41.9% |
| AOR(*→+) | 4 | 6 | 0 | 40.0% |
| AOR(-→+) | 19 | 30 | 8 | 38.8% |
| **COI(P→~P)** | **384** | **621** | **768** | **38.2%** |
| ROR(\leq→<) | 7 | 12 | 0 | 36.8% |
| ROR(<→\leq) | 11 | 19 | 1 | 36.7% |
| ROR(/=→=) | 22 | 44 | 3 | 33.3% |
| ROR(\leq→\geq) | 6 | 12 | 1 | 33.3% |
| ROR(\geq→>) | 10 | 25 | 0 | 28.6% |
| ROR(=→/=) | 100 | 252 | 331 | 28.4% |
| ROR(<→>) | 7 | 23 | 1 | 23.3% |
| COR(\land→=>) | 17 | 66 | 51 | 20.5% |
| AOR(*→\div) | 2 | 8 | 0 | 20.0% |
| COR(=>→\land) | 15 | 62 | 1 | 19.5% |
| COR(=>→\lor) | 15 | 62 | 1 | 19.5% |
| LVR(TRUE→FALSE) | 8 | 34 | 4 | 19.0% |
| ROR(\notin→\in) | 2 | 10 | 0 | 16.7% |
| QOR(\E→\A, bounded) | 15 | 78 | 8 | 16.1% |
| QOR(\A→\E, bounded) | 20 | 125 | 5 | 13.8% |
| LVR(FALSE→TRUE) | 7 | 66 | 2 | 9.6% |
| ROR(>→\geq) | 2 | 20 | 0 | 9.1% |
| TOR([]→<>) | 0 | 72 | 30 | 0.0% |
| TOD([]→drop) | 0 | 72 | 30 | 0.0% |
| TOR(<>→[]) | 0 | 37 | 0 | 0.0% |
| TOD(<>→drop) | 0 | 37 | 0 | 0.0% |
| COR(\equiv→=>) | 0 | 4 | 0 | 0.0% |
| AOR(%→\div) | 0 | 3 | 0 | 0.0% |
| AOR(\div→*) | 0 | 1 | 0 | 0.0% |
| AOR(\div→%) | 0 | 1 | 0 | 0.0% |
| LVR(n→n+1) | 0 | 0 | 985 | nan% |
| LVR(n→n-1) | 0 | 0 | 533 | nan% |
| SEQ(Head→Tail) | 0 | 0 | 8 | nan% |
| SEQ(Tail→Head) | 0 | 0 | 4 | nan% |

Corpus-wide patterns (31 specs):

- **COI (negation insertion) is a strong, high-volume operator:** 384 killed /
  621 survived / 768 `ERR·TO`, **38.2% kill%** — above the corpus average (29.4%)
  and the third-largest kill *count* after `ROR(=→/=)` and `ROR(\in→\notin)`.
  Wrapping a boolean-connective operand in `~` produces genuinely killable
  mutants where relational flips don't reach; its errors come from negating
  action conjuncts (primed-variable equalities) that leave the next-state
  relation unspecified (`TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT`) — correctly
  `ERROR`, not kills.
- **The genuinely strong killers are relational/set tightenings:**
  `ROR(\subseteq→\in)` (100%), `ROR(\in→\notin)` (75.9%),
  `SOR(\intersect→\)/(\intersect→\union)` (75–88%), `AOR(+→-)` (68.2%). These flip
  a membership/boundary guard that a safety invariant observes.
- **Numeric-literal offsets are pure noise:** `LVR(n→n+1)`/`LVR(n→n-1)` (1518
  mutants) produce **0 kills / 0 survivors — all errors** (`TLC_INTEGER_TOO_BIG`
  overflow); `SEQ(Head↔Tail)` is likewise all-error (type mismatch). Prime
  candidates for **selective-mutation exclusion**.
- **`ROR(=→/=)` is the largest bucket** (683 outcomes): 100 killed, 252 survived,
  **331 errors** — 28.4% kill. Many `=→/=` flips make the guard unsatisfiable or
  overflow rather than expose a bug.
- **Consistently weak (≤17%):** temporal-*weakening* `TOR`/`TOD` (0% — 218
  survivors, zero kills), quantifier-*weakening* `QOR(\A→\E)` (13.8%), boolean
  `LVR` (9.6–19%). These weaken an obligation a safety oracle structurally cannot
  observe — motivation for the invariant-strengthening operators (E1/E7).
- **Direction still matters:** `ROR(/=→=)` (33.8%) > `ROR(=→/=)` (28.6%);
  `QOR(\E→\A)` (strengthening, 17.0%) > `QOR(\A→\E)` (weakening, 14.1%).

EWD840 (N=4) highlights (full table in the CSV):

- **Strong killers (100%)**: `AOR(-→+)`, `LVR(n→n+1)`, `LVR(n→n-1)`,
  `ROR(\in→\notin)`, `ROR(<→>)`.
- **Weak killers (0%)**: `QOR(\A→\E)`, `TOR(<>→[])`, `TOD(<>→drop)`,
  `LVR(TRUE→FALSE)/(FALSE→TRUE)` — many survive, flagging spec regions not
  discriminated by the current invariants.
- Temporal/quantifier-weakening operators survive most often, consistent with
  EWD840's invariants being safety-oriented (little liveness coverage under the
  smoke config).

TwoPhase L0 shows the complementary pattern: `COR(=>→…)` operators are 0% under
the type-only invariant but all become killable once the consistency invariant is
added (see E1).

Status: Completed (single-config kill rates). True subsuming-operator analysis
needs multiple configs and is future work.

---

## E4 — Cost / scalability + per-mutant timeout

Research question: what is the per-mutant model-checking cost, and how do we
bound non-terminating mutants?

Per-mutant TLC wall-clock (`analyze_campaign.py --cost`), corrected 10-spec
corpus, `results/2026-09-27_e6_baseline/`:

| Spec               | n   | total    | mean | median | p95 | max     |
|--------------------|-----|----------|------|--------|-----|---------|
| TwoPhase           | 47  | 1787 ms  | 38   | 25     | 84  | 263     |
| TCommit            | 25  | 912 ms   | 36   | 25     | 119 | 229     |
| Counter            | 19  | 616 ms   | 32   | 20     | 224 | 224     |
| EWD840             | 103 | 3126 ms  | 30   | 24     | 64  | 344     |
| CoffeeCan          | 97  | 1779 ms  | 18   | 14     | 45  | 214     |
| ReadersWriters     | 90  | 68632 ms | 763  | 27     | 230 | 30409   |
| CigaretteSmokers   | 35  | 1182 ms  | 34   | 22     | 77  | 225     |
| Chameneos          | 76  | 4992 ms  | 66   | 17     | 267 | 369     |
| Prisoners          | 86  | 2023 ms  | 24   | 18     | 57  | 248     |
| DiningPhilosophers | 109 | 7562 ms  | 69   | 17     | 79  | 4968    |
| **Corpus**         | 687 | 92611 ms | 135  | 19     | 207 | 30409   |

Cost is classifier-independent (timings unaffected by the outcome fix). Cost is
dominated by a small tail; the **corpus median is 19 ms** and p75 is 31 ms, so
the mean (135 ms) is skewed almost entirely by the two ReadersWriters timeout
mutants (30 s each) and DiningPhilosophers' 5.0 s tail. Excluding the 2 timeouts,
the whole 685-mutant corpus checks in ~32 s of TLC time. Absolute timings vary a
few ms run-to-run (JIT warm-up, GC, machine load); the distribution shape and
kill/survive outcomes are stable.

**Timeouts observed (`--timeout 30`)**: only **ReadersWriters**, 2 mutants —
both `ROR(=→/=)` at lines 22–23. Flipping equality to inequality in the
reader/writer-count guards removes the bound on concurrent actors, so the state
space becomes intractable and the mutant is stopped at the budget and recorded
as `TIMEOUT` (excluded from the 60.2% score denominator). This is the timeout
mechanism working as intended; all other 9 specs had 0 timeouts / 0 errors.

Infrastructure: a per-mutant wall-clock budget (`--timeout <seconds>`).
A mutant exceeding the budget is stopped (via `AbstractChecker.stop()` on the
in-process checker) and recorded as a distinct `TIMEOUT` outcome, excluded from
the score denominator (outcome is inconclusive). Without this, a single mutant
that makes the state space unbounded (e.g. E2 vacuous counter) hangs the whole
campaign. Verified: the E2 vacuous run records 1 TIMEOUT and completes.

Status: Completed.

---

## E5 — Survivor triage (why do mutants survive?)

Research question: a surviving mutant is a diagnostic signal, but survival has
three possible causes — (a) **state-space too small** (the finite model never
reaches a state that exposes the mutation), (b) **weak oracle** (the mutation
changes reachable behavior, but no checked invariant observes it), or
(c) **equivalent mutant** (the mutation cannot change any checked behavior).
Only (b) and (c) are informative about the *spec*; (a) is an artifact of the
checking budget. E5 separates these.

### E5a — Model-size discriminator (rules out cause (a))

Method: for every scalable spec, re-run the full campaign at a **larger finite
model** (+1 on the size constant) and diff the outcomes against the baseline
(`analyze_campaign.py --diff BASE LARGER`, key = `(operator, line, index)`).
Any survivor that flips to `KILLED` at the larger model was a cause-(a) artifact.
Configs in `configs/e5_scale/`.

| Spec               | model change       | base score | larger score | newly-killed survivors |
|--------------------|--------------------|------------|--------------|------------------------|
| TwoPhase           | RM 3 → 4           | 48.3%      | 48.3%        | 0                      |
| TCommit            | RM 3 → 4           | 33.3%      | 33.3%        | 0                      |
| EWD840             | N 4 → 5            | 31.8%      | 31.8%        | 0                      |
| Counter            | N 3 → 5            | 87.5%      | 87.5%        | 0                      |
| CoffeeCan          | MaxBeanCount 5 → 7 | 30.4%      | 30.4%        | 0                      |
| DiningPhilosophers | NP 5 → 6           | 46.0%      | 46.9%*       | 0                      |
| Prisoners          | 4 → 5 prisoners    | 47.6%      | 47.6%        | 0                      |

`*` DiningPhilosophers' score moved +0.9 pp only because one survivor became a
`TIMEOUT` at NP=6 (state explosion), shrinking the denominator — it was **not**
killed (killed=23 both). Every diff was also monotone (no killed→survived
regression). Corrected oracle: identical conclusion to the pre-fix run.

**Headline result: 0 survivors flip to killed across all 7 scalable specs.**
To rule out a +1 fluke, EWD840 (the largest survivor bucket, 45) was pushed a
further step to **N = 6** (`configs/e5_scale/EWD840_N6.cfg`, ~20× the N=4 state
space): still **0 newly-killed**, identical 45 survivors. Survivors are
**model-robust** — they are not state-space-too-small artifacts. Cause (a) is
ruled out; the remaining survivors are weak-oracle (b) or equivalent (c).

### E5b — Operator-category breakdown of the 205 corpus survivors

> The SURVIVED set is **classifier-invariant** (survival = TLC `exit==0`, which
> the oracle fix does not touch), so the E5b/E5c survivor analysis below is
> unchanged by the 2026-09-27 correction. Only the *kill/error* split moved.

With cause (a) excluded, classify the 205 corpus-wide survivors by the category
of the mutation operator that produced them:

| Category                                    | survivors | share |
|---------------------------------------------|-----------|-------|
| relational (ROR)                            | 57        | 27.8% |
| temporal-weakening (TOR/TOD)                | 50        | 24.4% |
| logical-connective (COR/COD)                | 40        | 19.5% |
| quantifier-weakening (QOR)                  | 30        | 14.6% |
| boolean-literal flip (LVR TRUE/FALSE)       | 12        | 5.9%  |
| set-operator (SOR)                          | 9         | 4.4%  |
| arithmetic (AOR)                            | 7         | 3.4%  |

The two *weakening* families — temporal (TOR/TOD) and quantifier (QOR) — account
for **39% (80/205)** of all survivors. A safety-invariant oracle *structurally
cannot* observe a temporal-operator swap (`[]`→`<>`) or a universal→existential
weakening unless the property being weakened is itself a checked invariant; in a
safety-only campaign these are **out-of-oracle-scope by construction**, not spec
bugs. This is the tool measuring *oracle coverage*, and it correctly flags that
the corpus configs check safety only.

### E5c — Worked triage: TCommit (12 survivors)

Manual inspection of the smallest survivor set makes the (b)/(c) split concrete.
TCommit's cfg checks `INVARIANTS TCTypeOK TCConsistent` / `SPECIFICATION TCSpec`
(`TCSpec == TCInit /\ [][TCNext]_rmState`).

- **5 equivalent (cause c)** — all 5 survivors on line 62 mutate the
  `THEOREM TCSpec => [](TCTypeOK /\ TCConsistent)` statement (TOR([]→<>),
  TOD([]→drop), COR(=>→\land), COR(=>→\lor), COR(\land→=>)). TLC evaluates the
  cfg's `INVARIANTS`/`SPECIFICATION`, **never the `THEOREM`**, so these mutate
  dead code w.r.t. the oracle and are **provably equivalent**. (Note: this means
  some "temporal-weakening" survivors in the E5b table are dead-code equivalents
  on THEOREM lines, not liveness-scope survivors — the categories overlap.)
- **7 weak-oracle (cause b)** — relational guard mutations in `canCommit`,
  `notCommitted`, `Prepare`, and `Decide` (L16/L21/L31/L34/L37, e.g.
  ROR(=→/=), ROR(\in→\notin)). These change reachable behavior but never
  violate `TCConsistent` (which only forbids a simultaneous abort+commit).
  A stronger invariant — e.g. `committed ⇒ all RMs prepared` — would kill them.

### Interpretation & research implication

Survivors are dominated by (c) dead-code/equivalent mutants and (b) weak-oracle
mutants that a *stronger invariant* would catch; state-space size is **not** the
cause. This directly motivates the flagged frontier of **invariant-strengthening
mutation operators** and an **equivalent-mutant pre-filter** (skip mutations in
THEOREM/unused-definition regions and provably-unreachable code) to raise the
signal-to-noise of the survivor set.

Reproduce:

```bash
# larger-model campaigns (per spec) then diff vs baseline
java -cp "$CP" tlc2.tool.TransformingTLC --all-operators --run-campaign \
  --timeout 45 --csv-out results/.../<Spec>.csv \
  -config configs/e5_scale/<Spec>_<larger>.cfg <specModuleNoTla>
python3 scripts/analyze_campaign.py --diff <baseline>.csv results/.../<Spec>.csv
```

Status: Completed.

---

## E6 — Equivalent-mutant pre-filter + oracle classifier correction (2026-09-27)

Research question: can a cheap static pre-filter remove *provably-dead-code*
mutation sites (so they stop polluting the survivor set as false "weak-oracle"
signals), and does doing so leave every genuine kill intact?

### Two coupled changes

1. **`EquivalentMutantFilter`** (`src/tlc2/tool/impl/`): a static, over-approximate
   dead-code analysis over the SANY AST. It marks a mutation site *dead* when it
   falls in (a) a `THEOREM` TLC never evaluates, or (b) a definition **unreachable**
   from the config oracle (SPECIFICATION/INIT/NEXT, INVARIANTS, PROPERTIES,
   CONSTRAINTS, ASSUME, …). Reachability is an explicit **worklist BFS** over each
   reachable definition's body (walk-graph does *not* auto-descend from an operator
   application into the applied operator's body, so a single-pass walk under-
   approximates and wrongly kills live helpers — that bug was caught by the safety
   net below). Enabled with `--filter-equivalent`.

2. **Outcome classifier fix** (`MutationEngine`): see DECISIONS.md 2026-09-27.
   `KILLED` now requires a genuine `VIOLATION_*` TLC status; evaluation/config/parse
   errors (`TLC_INTEGER_TOO_BIG`, `TLC_NESTED_EXPRESSION`, config-binding, `GENERAL`)
   are `ERROR`, not kills.

### How the classifier bug surfaced

The filter ships with a mandatory safety net: *no genuine KILLED mutant may be
removed* (a killed mutant is by definition reachable). The first corpus validation
reported **27 KILLED removed** — all with `exit=2265` (`TLC_INTEGER_TOO_BIG`). A
dead-code mutant cannot be a real kill, so this exposed the pre-existing classifier
defect (any non-zero exit → KILLED). After the classifier fix those 27 became
`ERROR`, and the safety net passes.

### Result (11-spec corpus, corrected classifier)

| set      | sites | KILLED | SURVIVED | ERROR·TO | score |
|----------|------:|-------:|---------:|---------:|------:|
| baseline |   726 |    148 |      205 |      373 | 41.9% |
| filtered |   576 |    148 |       82 |      346 | 64.3% |

- **Genuine KILLED removed: 0** (validation gate passes for all 11 specs).
- Filter removes **150 provably-dead sites** (123 spurious SURVIVED + 27 ERROR),
  raising the score 41.9% → 64.3% purely by deleting dead code, not by hiding
  weak-oracle survivors.
- Data: baseline `results/2026-09-27_e6_baseline/`, filtered
  `results/2026-09-27_e6_filter/` (both gitignored).

Reproduce:

```bash
export JAVA_HOME=$(/usr/libexec/java_home -v 11)
CP="$PWD/tlatools/org.lamport.tlatools/class:$PWD/tlatools/org.lamport.tlatools/dist/tla2tools.jar"
# baseline vs filtered for one spec
java -cp "$CP" tlc2.tool.TransformingTLC --all-operators --run-campaign \
  --timeout 30 --csv-out out_base.csv -config <cfg> <specModuleNoTla>
java -cp "$CP" tlc2.tool.TransformingTLC --all-operators --run-campaign \
  --filter-equivalent --timeout 30 --csv-out out_filt.csv -config <cfg> <specModuleNoTla>
```

Status: Completed and validated. **Caveat:** this invalidated the pre-2026-09-27
E1–E5 scores (inflated by false kills). They have since been **re-run under the
corrected classifier** (see the E1–E5 tables above, all dated 2026-09-27); the
canonical corpus is now **10 specs** (`TestArithSeq` dropped). Every qualitative
conclusion held (E1 monotonicity, E2 vacuity gap, E5a model-robustness); only the
absolute scores dropped and the E3 per-operator story changed materially
(numeric-literal mutations are errors, not kills).

---

## Deferred / future work

- **n ≥ 30 corpus**: corpus grown to 11 specs on 2026-09-27 (see "Corpus growth"
  above). Reaching n ≥ 30 needs ~19 more self-contained, config-expressible,
  passing-baseline specs — e.g. authoring configs for muratdem/PlusCal-examples
  (diningRound, BenOr, Streamlet) or more `tlaplus/Examples` single-file specs.
- **Additional Tier-1 specs** (Bloemen SCC, PaxosCommit, MongoRepl, …): the
  `general/performance/` harnesses are **blocked** for this evaluation by three
  concrete issues, discovered 2026-09-27:
  1. Their `MC.tla` wrappers `EXTENDS stats`, which transitively needs
     `IOUtils` (CommunityModules) — not on the module path.
  2. The engine mutates **only the root module** (`MutationEngine.parseSpec` →
     `op.enumerate(rootModule)`), so a thin `MC` wrapper that supplies constants
     exposes no mutation sites in the underlying algorithm module.
  3. TLC `.cfg` files cannot express tuple-valued constants (e.g. a concrete
     `Edges` set `{<<1,2>>,…}`), so the algorithm module cannot be model-checked
     directly from a config without a wrapper — which conflicts with (2).
  Adding these needs either root-module mutation of an `EXTENDS`-free copy or
  engine support for mutating imported modules. Recorded, not attempted.
- **E5 survivor classification** — done (see E5 above): model-size ruled out as a
  cause (0 survivors flip at +1/+2 model size across 7 specs), survivors are
  weak-oracle or equivalent. Remaining automation gap: a static equivalent-mutant
  pre-filter (THEOREM/unused-definition/unreachable regions) — equivalence is
  undecidable in general, but the dead-code subset is cheap to detect.
- **Subsuming-operator / redundancy analysis**: needs multi-config data.
- **Invariant-strengthening & state-pruning operators**: open research frontier
  flagged by TLA-Prover; novel-contribution opportunity.

## Tooling change — `collectEdits` precise column targeting (2026-09-27)

Fixed the text-dump path (`--dump-transformed`) so a mutation edits the correct
operator token. Previously `collectEditsForNode` scanned the whole node location
with `indexOf`, which could edit an inner operator of a nested same-operator
expression (e.g. the outer `+` in `x + 1 + 2`). Now the search is bounded to the
operator-token window — for a binary infix application, the gap between the two
operands (`OpApplNode.getArgs()` operand locations); for other nodes, the node's
own `[beginColumn, endColumn]` span (`GenericOpSwapOperator`, `LorLandSwapOperator`).
Verified via dump on a nested-operator spec: `x + 1 + 2` → `x - 1 - 2` and
`x = 1 /\ x = 2 /\ x = 3` → `x = 1 \/ x = 2 \/ x = 3`, with variables, numerals,
and `=` untouched. This path does not affect campaign scores (the campaign uses
the AST `apply` path, not text edits).

## E7 — Invariant-strengthening operators (oracle-scoped strengthening mutation)

**Research question:** can the tool detect when a specification's stated
invariant is *weaker than necessary* — i.e. the spec obeys a strictly stronger
invariant it does not claim? Ordinary mutation testing cannot see this: it
perturbs the system model and asks whether the oracle notices. E7 inverts the
target and perturbs the *oracle* instead.

**Method.** Restrict the campaign to the checked oracle (`--target-oracle`,
definitions reachable from `INVARIANT`/`PROPERTY` via `OracleScope`) and apply
only strictly-strengthening swaps (`--strengthen`: `\leq→<`, `\geq→>`,
`\subseteq→\in`, `\E→\A`, `\lor→\land`, `<>→[]`). Each mutant strengthens the
invariant and re-checks the **unmodified** spec. Reading (inverse of ordinary
mutation testing, see DECISIONS.md):

- **SURVIVED** ⇒ the strengthened invariant still holds ⇒ the stated invariant
  is *strengthenable* (weaker than necessary).
- **KILLED** ⇒ the strengthened invariant is violated ⇒ already *tight* here.

Report with `scripts/analyze_campaign.py --oracle` (strengthenable rate =
SURVIVED / (SURVIVED + KILLED)).

**Subject.** `input/OracleDemo.tla` — a bounded counter (0…N, reset) with two
candidate invariants: `Tight == 0 <= x <= N` and `Weak == 0 <= x <= N + 1`.
Configs `configs/e7_oracle/OracleDemo_{tight,weak}.cfg` (N=3). Both baselines
model-check clean.

Run:
```bash
export JAVA_HOME=$(/usr/libexec/java_home -v 11)
CP=tlatools/org.lamport.tlatools/dist/tla2tools.jar
for lvl in tight weak; do
  cp configs/e7_oracle/OracleDemo_$lvl.cfg input/
  "$JAVA_HOME/bin/java" -cp "$CP" tlc2.tool.TransformingTLC \
    --strengthen --run-campaign --target-oracle --timeout 30 \
    --csv-out results/e7_oracle/OracleDemo_$lvl.csv \
    -config input/OracleDemo_$lvl.cfg input/OracleDemo
done
python3 scripts/analyze_campaign.py --oracle results/e7_oracle/OracleDemo_weak.csv
```

**Result.** Oracle scope kept the 2 invariant sites and dropped the 3
system-model sites in both runs.

| invariant | oracle sites | tight (KILLED) | strengthenable (SURVIVED) | strengthenable rate |
|-----------|:---:|:---:|:---:|:---:|
| `Tight` (`x <= N`)     | 2 | 2 | 0 | **0.0%** |
| `Weak`  (`x <= N + 1`) | 2 | 1 | 1 | **50.0%** |

For `Weak`, the flagged candidate is `ROR(\leq→<)` at the upper-bound line: the
tightened bound `x < N + 1` (= `x <= N`) still holds, so the tool reports the
stated invariant as strengthenable and points at exactly the slack conjunct. For
`Tight`, every strengthening is a genuine violation, so nothing is flagged.

**Status:** Completed (mechanism validated on a purpose-built subject).

**Caveat.** The strengthening direction is guaranteed only in positive position
(see DECISIONS.md); SURVIVED sites under negation/implication antecedents are not
valid strengthenings. `OracleDemo`'s invariants are positive-position
conjunctions, so the demonstration is unaffected. Applying E7 across the full
corpus (and polarity-aware enumeration) is future work.

## E8 — Subsuming/redundant mutant analysis (dynamic subsumption)

**Research question.** How much does the *raw* mutation score over-report kill
strength once redundant mutants are collapsed? Report the subsuming (minimal)
mutant set instead of the raw kill count.

**Method.** New `--subsume` mode in `scripts/analyze_campaign.py` treats each
config CSV as one "test", builds the kill matrix over the shared
`(operator,line,index)` mutant keys, and computes dynamic subsumption (Ammann
et al. 2014; Papadakis et al. 2016): kill-vectors, redundancy classes (equal
vectors), and the minimal set (kill-vectors with no proper-subset among the
distinct vectors). See DECISIONS.md for exact definitions.

**Command.**

```bash
python3 scripts/analyze_campaign.py --subsume \
  results/e1_monotonicity/TwoPhase_L0.csv \
  results/e1_monotonicity/TwoPhase_L1.csv \
  results/e1_monotonicity/TwoPhase_L2.csv
```

**Result (E1 ladder, TwoPhase, L0⊂L1⊂L2, same 47 sites).**

| quantity | value |
| --- | --- |
| mutants | 47 |
| always-ERROR (excluded) | 18 |
| always-SURVIVED | 10 |
| killable | 19 |
| distinct kill-vectors | 3 |
| redundant mutants | 16 |
| **subsuming set** | **1** |
| redundancy pruned | **94.7%** |

Kill-vectors are nested because the oracles are a refinement chain:
`{L2} ⊂ {L1,L2} ⊂ {L0,L1,L2}`. The single subsuming mutant is `ROR(=→/=)` at
line 108 (killable only under the strongest oracle L2); killing it guarantees
killing the other 18. So the raw "19 killed" collapses to **1** non-redundant
mutant.

**Status:** Completed (tool validated on E1).

**Caveat.** The near-total collapse is specific to chain-structured oracles;
suites of incomparable configs yield several incomparable subsuming mutants. The
`--subsume` implementation is general and handles arbitrary kill matrices —
richer corpora with independent configs are future work.

## E9 — Corpus growth toward n>=30

**Goal.** Grow the frozen evaluation corpus (was n=10) toward the n>=30 target so
per-operator and subsumption statistics generalize beyond the original specs.

**Method.** Mined self-contained single-root specs from the bundled
`tlatools/org.lamport.tlatools/test-model/examples` tree (tlaplus/Examples, MIT).
Import rule (unchanged): EXTENDS standard/bundled modules only (Naturals,
Integers, Sequences, FiniteSets, TLC, TLCExt), config-expressible constants,
small state space, and a **passing clean baseline** validated with `tlc2.TLC`
before import. Liveness properties / POSTCONDITION dropped (invariant-oracle
campaigns); state-space CONSTRAINTs kept where needed to stay finite.

**Imported this round (7 specs, corpus 10 -> 17).**

| spec | domain | states | sites | killed | surv | err | score |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Lock | mutual-exclusion | 12 | 59 | 19 | 4 | 36 | 82.6% |
| Peterson | mutual-exclusion | 42 | 84 | 29 | 14 | 41 | 67.4% |
| SimpleAllocator | resource-allocation | 400 | 222 | 15 | 57 | 150 | 20.8% |
| SchedulingAllocator | resource-scheduling | 1690 | 190 | 44 | 52 | 94 | 45.8% |
| AsyncTerminationDetection | termination-detection | 4097 | 251 | 13 | 65 | 172 | 16.7% |
| SingleLaneBridge | traffic-mutual-exclusion | 3605 | 144 | 41 | 54 | 43 | 43.2% |
| SpanTree | spanning-tree | 1236 | 68 | 7 | 35 | 25 | 16.7% |

All seven baselines model-check clean ("No error has been found") under the pared
invariant-oracle configs; the campaigns above use `--all-operators`. Metadata
pinned in `configs/corpus.json`; modules + configs under `input/external/<name>/`
(Peterson bundles its `Lock` dependency).

**Rejected candidates (this round).** `BlockingQueuePoisonApple` — the plain
safety `Spec` deadlocks without its bespoke `SF` fairness (baseline not clean);
`Huang`, `YoYo`, `FiniteMonotonic` — EXTEND community modules
(DyadicRationals/SequencesExt/UndirectedGraphs/FiniteSetsExt) not bundled here;
`EWD998`/`EWD998Chan`/`braf`/`detector_chan96` — multi-module / non-standard
EXTENDS; `LockHS` — prophecy/history variables (multi-module).

**Imported second batch (8 specs, corpus 17 -> 25).**

| spec | domain | states | sites | killed | surv | err | score |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Queens | backtracking-search | 785 | 71 | 20 | 16 | 35 | 55.6% |
| DijkstraMutex | mutual-exclusion | 660 | 89 | 17 | 34 | 38 | 33.3% |
| AbaAsynByz | byzantine-agreement | 13633 | 510 | 21 | 92 | 397 | 18.6% |
| BcastFolklore | reliable-broadcast | 2632 | 136 | 14 | 80 | 42 | 14.9% |
| Cf1sFolklore | condition-based-consensus | 10016 | 191 | 22 | 94 | 75 | 19.0% |
| NbacgGuer01 | non-blocking-atomic-commit | 24922 | 186 | 20 | 100 | 66 | 16.7% |
| AcpSb | atomic-commitment | 54944 | 167 | 4 | 144 | 19 | 2.7% |
| ABCorrectness | protocol-refinement | 20 | 44 | 10 | 6 | 28 | 62.5% |

Sources: `Queens`/`DijkstraMutex` from the TLA+ Toolbox standalone examples
(`Queens.zip`, `DijkstraMutex.zip`); the four Byzantine/broadcast/consensus specs
from the Konnov et al. benchmark set under `test-model/examples`
(`aba-asyn-byz`, `bcastFolklore`, `cf1s-folklore`, `nbacg_guer01`); `AcpSb` from
`acp/ACP_SB` (Charron-Bost & Merz); `ABCorrectness` from
`SpecifyingSystems/TLC/ABCorrectness` (Lamport). All baselines model-check clean
under the pared invariant-oracle configs. `Queens` needs `CHECK_DEADLOCK FALSE`
(search terminates) and `N=4`; `DijkstraMutex` uses `Proc={p1,p2}` to bound the
state space; the Byzantine/broadcast/consensus specs keep their `StateConstraint`.

**Two-spec-family caveat (AcpSb).** The mutation engine mutates only the **root**
module's AST. `ACP_SB` ships with a thin `ACP_SB_TLC` wrapper (`EXTENDS ACP_SB,
TLC`); campaigning the wrapper yielded a degenerate 16 sites / 0 kills because the
protocol logic lives in the extended base. Retargeting the campaign directly at
`ACP_SB` (model values declared in the cfg — no `EXTENDS TLC` needed) restored
167 real mutation sites. The resulting 2.7% score is a genuine, informative
result: a pure type invariant is a very weak oracle for a commit protocol. The
sibling `ACP_NB` (which `EXTENDS ACP_SB`) was **dropped** — as a root it would
only mutate the NB-specific additions and miss the inherited base logic.

**Rejected this batch.** `bcastByz` — `EXTENDS ...Functions` (community module,
not bundled); `AlternatingBit` — its bounding `SeqConstraint`/`msgQLen` live in
the MC wrapper, so the base module is unbounded as a root campaign;
`MissionariesAndCannibals` — no named `Spec` formula (puzzle run via a
goal-negation invariant in the Toolbox); the memory family
(`InternalMemory`/`WriteThroughCache`) — interface constants supplied via
`INSTANCE` substitution (not cfg-expressible).

**Status:** In progress. 25/30. Remaining candidate pool documented in TODO.md
(vendor the community modules to unlock `Huang`/`YoYo`/`FiniteMonotonic`/`EWD998`/
`bcastByz`, or mine more single-file specs).

**Imported third batch (5 community-module specs, corpus 25 -> 30 — target reached).**

The remaining high-value specs EXTEND CommunityModules that are not bundled in
`tla2tools.jar`. Resolved by vendoring the required modules (+ their transitive
`Folds`/`Functions`/`FiniteSetsExt`/`SequencesExt`/`DyadicRationals` closure) from
the official `tlaplus/CommunityModules` repo (MIT) **into each spec's own
directory** (same self-contained pattern as `Peterson` bundling `Lock`).

| spec | domain | states | sites | killed | surv | err | score |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ewd998 | termination-detection | 2278 | 381 | 43 | 50 | 286 | 46.2% |
| Ewd998Chan | termination-detection | 7150 | 131 | 23 | 35 | 70 | 39.7% |
| Ewd998ChanID | termination-detection | 14 | 3044 | 8 | 275 | 2760 | 2.8% |
| BcastByz | byzantine-broadcast | 45 | 142 | 13 | 105 | 23 | 11.0% |
| Huang | termination-detection | 308 | 68 | 6 | 29 | 32 | 17.1% |

Vendored modules (per spec dir): `Functions`, `Folds` (EWD998, bcastByz);
`+ SequencesExt`, `FiniteSetsExt` (EWD998Chan/ChanID via `Utils`); `+ DyadicRationals`
(Huang). Local dependencies bundled: `AsyncTerminationDetection` (EWD998 family),
`Utils`/`EWD998`/`EWD998Chan` (the channel refinements). `EWD998Chan` reduced to
`N=2` (`N=3` blows up to ~1.4M states).

**EWD998ChanID caveat.** Its deep `INSTANCE`/`EXTENDS` stack produces an outlier
3044 mutation sites of which ~90% are TLC evaluation errors (mutations landing in
the heavily-abstracted refinement layer / instance machinery). The baseline is
clean and the 2.8% score is real, but the spec is flagged in `corpus.json` to be
excluded when reporting per-operator error rates so it does not skew the
aggregate.

**Rejected batch 3.** `YoYo/YoYoNoPruning` and `FiniteMonotonic/DistributedReplicatedLog`
are MC-wrapper specs whose graph/log constants are supplied as *operators* in the
`MC*` module (not cfg model values), so a direct base-module campaign would need
those constants reconstructed — deferred.

**Status:** DONE. 30/30 — target reached. Next: re-run the full-corpus baseline
table (E6) and per-operator table (E3) across all 30 specs; refresh
`docs/module-coverage-statistics.md`.

## E10 — Real-system corpus evaluation under the new methodology (2026-11-02)

**Goal.** First full evaluation of the 37-spec real-system corpus following `EVALUATION.md`: mutation
statistics with the score ladder and survivor taxonomy, detection of the 20 seeded historical bugs, and
discovery of specification weaknesses from survivors.

**Run.** `results/2026-11-02_eval/` (campaign at `f4c6fcd83`, 13,421 mutants, `-workers 1`, 60 s/mutant,
5 specs in parallel) + follow-up passes (timeouts, state diff, witnesses, larger bounds, kill vectors) +
`evaluate.py faults --campaigns`. Write-up: **`RESULTS.md`**; versioned tables: `evaluation/2026-11-02/`.

**Headline numbers.** Pooled strict score 31.4%, covered (excl. dead/config) 44.2% (median 47.9%);
56.5% runtime errors, 61% of them from numeric LVR. Of 3,707 survivors only 13% are oracle-gap
candidates (`expanding`); 38% are in dead code and 38% are state-equivalent or behaviour-restricting
(invariant-blind by construction); 505 survivors lose a protocol goal. 1,619 killed mutants → 147
distinct kill vectors, 95 subsuming. Covered score correlates with the number of invariants
(Spearman ρ = 0.42, p = 0.012). 7/17 seeded model faults are caught by the corpus oracle (all coupled
to mutants), 4 more under their discovery config; the 2 genuinely weaker oracle faults (FPaxos `Decided`,
Huang vacuous `Safe`) lower the score by 9–11 points.

**Findings.** The unmodified tlaplus/Examples MultiPaxos-SMR spec violates replica agreement on
committed slots with its own 3-replica model (stale ex-leader commits on a ballot-less `CommitNotice`);
oracle gaps with TLC-confirmed missing properties in 13 specs (TwoPhase, AcpSb, NbacgGuer01, MultiPaxos,
CrdbParallelCommits, SwarmKit, Raft, RaftMongo, MongoStaticRaft, MongoDynamicRaft, KRaft,
KafkaReplication, VSR; `RESULTS.md` §6).

## Last Updated

2026-09-28 — **E9 corpus growth (batch 3)**: +5 community-module specs (Ewd998,
Ewd998Chan, Ewd998ChanID, BcastByz, Huang) with CommunityModules
(Functions/Folds/SequencesExt/FiniteSetsExt/DyadicRationals, MIT) vendored
per-spec-dir. **Corpus n=25 -> 30 — target reached.**

2026-09-28 — **E9 corpus growth (batch 2)**: +8 specs (Queens, DijkstraMutex,
AbaAsynByz, BcastFolklore, Cf1sFolklore, NbacgGuer01, AcpSb, ABCorrectness),
corpus n=17 -> 25. Notable: the AcpSb root-module retarget (2.7% weak-oracle
result) and ABCorrectness (62.5%, strongest new oracle).

2026-09-28 — **E9 corpus growth**: +7 specs (Lock, Peterson, SimpleAllocator,
SchedulingAllocator, AsyncTerminationDetection, SingleLaneBridge, SpanTree),
corpus n=10 -> 17. Prior: E8 subsuming/redundant analysis (`--subsume`).

2026-09-27 — **corrected-oracle re-run (E6).** Fixed the outcome classifier
(genuine `VIOLATION_*` = KILLED; eval/config/parse errors = ERROR), dropped the
degenerate `TestArithSeq` (canonical corpus now 10 specs), and fixed the E1
config-syntax bug (instance-qualified `TC!Name` in a `.cfg` → local aliases
`TCConsistentInv`/`TCSpecProp` in `input/TwoPhase.tla`, 0 new sites). Re-ran
E1–E5 under the corrected oracle: corpus baseline 41.9%; E1 genuinely monotone
48.3→62.1→65.5%; E2 vacuity gap widened (87.5% vs 50.0%); E3 per-operator story
rewritten (numeric-literal `LVR(n→n±1)` are 100% *errors*, not kills; the real
killers are relational membership/boundary flips); E4 cost unchanged; E5a
model-robustness holds (0 survivors flip across 7 specs). E5b/E5c survivor
analysis is classifier-invariant and unchanged.

### Older notes

