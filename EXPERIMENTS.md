# Experiments

Human-readable ledger for the TLA+ specification mutation-testing evaluation.
Raw per-mutant data lives in `results/`; regenerate any table from the CSVs with
`scripts/analyze_campaign.py`.

Tooling: Java 11 (Corretto), `tla2tools.jar` built from this tree. Campaign
entry point `tlc2.tool.TransformingTLC --run-campaign`. Score = killed /
(killed + survived); TIMEOUT and ERROR are excluded from the denominator.

Git commit at time of runs: `610b42085` (working tree dirty — evaluation code
changes not yet committed).

---

## Corpus baseline (all operators)

Command:
```bash
scripts/run_campaign_corpus.sh configs/corpus.json
```

| Spec               | Tier | Domain               | Sites | Killed | Survived | Timeout | Score  |
|--------------------|------|----------------------|-------|--------|----------|---------|--------|
| TwoPhase           | 0    | distributed-commit   | 47    | 32     | 15       | 0       | 68.1%  |
| TCommit            | 0    | distributed-commit   | 25    | 13     | 12       | 0       | 52.0%  |
| TestArithSeq       | 0    | arithmetic-sequences | 39    | 39     | 0        | 0       | 100.0% |
| Counter            | 0    | vacuity-demo         | 19    | 18     | 1        | 0       | 94.7%  |
| EWD840             | 1    | termination-detection| 103   | 58     | 45       | 0       | 56.3%  |
| CoffeeCan          | 1    | reduction-puzzle     | 97    | 65     | 32       | 0       | 67.0%  |
| ReadersWriters     | 1    | concurrency-safety   | 90    | 53     | 35       | 2       | 60.2%  |
| CigaretteSmokers   | 1    | synchronization      | 35    | 30     | 5        | 0       | 85.7%  |
| Chameneos          | 1    | rendezvous           | 76    | 65     | 11       | 0       | 85.5%  |
| Prisoners          | 1    | coordination-puzzle  | 86    | 64     | 22       | 0       | 74.4%  |
| DiningPhilosophers | 1    | concurrency-deadlock | 109   | 82     | 27       | 0       | 75.2%  |

Output (Tier-0 + EWD840): `results/2026-09-27_610b42085/<spec>/{campaign.csv,metadata.json,stdout.log}`.
Output (corpus growth): `results/2026-09-27_corpus-growth/<spec>.{csv,log}` + `metadata.json`.

The original five specs re-run fresh on 2026-09-27 reproduced their scores
exactly (deterministic outcomes — the AST mutation path is stable across runs).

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

| Level | Checked properties            | Killed | Survived | Score  |
|-------|-------------------------------|--------|----------|--------|
| L0    | TPTypeOK                      | 32     | 15       | 68.1%  |
| L1    | + TC!TCConsistent             | 47     | 0        | 100.0% |
| L2    | + TC!TCSpec (property)        | 47     | 0        | 100.0% |

Result: **monotone non-decreasing (68.1% → 100% → 100%)**. The exact 15 mutants
that survive under L0 are all killed at L1 (verified via
`analyze_campaign.py --diff`); zero killed→survived regressions. The surviving
mutants under a type-only invariant are therefore genuine spec-weakness signals,
not tool noise. L2 adds no kills over L1 here (the consistency invariant already
subsumes the refinement property's discriminating power at this config).

Status: Completed.

---

## E2 — Vacuity / invariant-sensitivity detection

Research question: does mutation testing flag a vacuous (tautological) invariant
as providing no real coverage?

Subject: `input/Counter.tla` (bounded counter) with two invariants
(`configs/e2_vacuity/`): `Bounds` (genuine `0 <= x <= N`) vs `Vacuous` (`TRUE`).
Run with `--timeout 15` (a mutant makes the counter unbounded under the vacuous
invariant → non-terminating; recorded as TIMEOUT).

| Config  | Invariant   | Killed | Survived | Timeout | Score  |
|---------|-------------|--------|----------|---------|--------|
| bounds  | 0 <= x <= N | 18     | 1        | 0       | 94.7%  |
| vacuous | TRUE        | 15     | 3        | 1       | 83.3%  |

Key finding (`analyze_campaign.py --diff vacuous bounds`): the 3 mutants killed
only under `Bounds` are exactly the relational mutations **of the `Bounds`
invariant itself** (`ROR` on lines 32–33). I.e., the invariant is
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

### Corpus-wide per-operator table (all 11 specs, 726 mutants)

```bash
scripts/analyze_campaign.py --by-operator \
  results/2026-09-27_610b42085/*/campaign.csv \
  results/2026-09-27_corpus-growth/*.csv
```

| Operator            | Killed | Surv | Kill% | | Operator            | Killed | Surv | Kill% |
|---------------------|--------|------|-------|-|---------------------|--------|------|-------|
| LVR(n→n+1)          | 123    | 0    | 100%  | | ROR(=→/=)           | 118    | 30   | 79.7% |
| LVR(n→n-1)          | 85     | 0    | 100%  | | ROR(\in→\notin)     | 38     | 6    | 86.4% |
| AOR(+→-)            | 15     | 0    | 100%  | | ROR(\geq→>)          | 6      | 1    | 85.7% |
| ROR(\leq→<)          | 4      | 0    | 100%  | | ROR(<→\leq)          | 5      | 1    | 83.3% |
| ROR(\leq→\geq)       | 4      | 0    | 100%  | | AOR(-→+)            | 11     | 2    | 84.6% |
| ROR(\subseteq→\in)  | 5      | 0    | 100%  | | SOR(\union→\intersect)| 8   | 3    | 72.7% |
| SEQ(Head→Tail)      | 1      | 0    | 100%  | | COR(\land→=>)        | 25     | 10   | 71.4% |
| SEQ(Tail→Head)      | 3      | 0    | 100%  | | AOR(*→+), AOR(*→\div)| 2+2   | 1+1  | 66.7% |
| —                   |        |      |       | | SOR(\union→\)        | 7      | 4    | 63.6% |
| **Weak / survivors**|        |      |       | | ROR(/=→=)           | 6      | 4    | 60.0% |
| ROR(>→\geq)          | 0      | 6    | 0%    | | ROR(<→>)            | 3      | 3    | 50.0% |
| ROR(\notin→\in)     | 0      | 6    | 0%    | | LVR(TRUE→FALSE)     | 5      | 6    | 45.5% |
| TOR(<>→[])          | 0      | 11   | 0%    | | COD(~→drop)         | 7      | 9    | 43.8% |
| TOD(<>→drop)        | 0      | 11   | 0%    | | TOR([]→<>), TOD([]→drop)| 10 | 14   | 41.7% |
| AOR(%→\div)         | 0      | 3    | 0%    | | COR(=>→\land/\lor)   | 4      | 10   | 28.6% |
| SOR(\intersect→…)   | 0      | 1+1  | 0%    | | QOR(\E→\A)          | 4      | 10   | 28.6% |
| COR(\equiv→=>)      | 0      | 1    | 0%    | | LVR(FALSE→TRUE)     | 2      | 6    | 25.0% |
| —                   |        |      |       | | QOR(\A→\E)          | 2      | 20   | 9.1%  |

Stable corpus-wide patterns:

- **Always-strong (100%)**: literal/numeric offsets `LVR(n→n±1)` (208 mutants,
  0 survivors), `AOR(+→-)`, tightening/`Seq` ROR variants. These change a
  reachable value or guard boundary that essentially every invariant observes.
- **Strong (~80–86%)**: `ROR(=→/=)` (the single largest bucket, 148 mutants),
  `ROR(\in→\notin)`, `ROR(\geq→>)` — membership/equality flips in guards.
- **Consistently weak (≤10%)**: quantifier-*weakening* `QOR(\A→\E)` (2/22),
  temporal-*weakening* `TOR(<>→[])` / `TOD(<>→drop)` (0/11 each), and
  boolean-literal flips `LVR(FALSE→TRUE)`. These weaken an obligation, so a
  safety-invariant oracle rarely detects them — candidate **selective-mutation
  exclusions** and a motivation for invariant-strengthening operators.
- Direction matters: `ROR(=→/=)` kills 79.7% but its inverse `ROR(/=→=)` only
  60%; `QOR(\E→\A)` (strengthening, 28.6%) beats `QOR(\A→\E)` (weakening, 9.1%).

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

Per-mutant TLC wall-clock (`analyze_campaign.py --cost`), full 11-spec corpus,
refreshed 2026-09-27:

| Spec               | n   | total    | mean | median | p95 | max     |
|--------------------|-----|----------|------|--------|-----|---------|
| TwoPhase           | 47  | 1905 ms  | 41   | 26     | 77  | 276     |
| TCommit            | 25  | 940 ms   | 38   | 24     | 123 | 238     |
| TestArithSeq       | 39  | 122 ms   | 3    | 1      | 2   | 98      |
| Counter            | 19  | 703 ms   | 37   | 24     | 242 | 242     |
| EWD840             | 103 | 3556 ms  | 35   | 28     | 77  | 353     |
| CoffeeCan          | 97  | 1950 ms  | 20   | 15     | 40  | 266     |
| ReadersWriters     | 90  | 68532 ms | 761  | 24     | 229 | 30417   |
| CigaretteSmokers   | 35  | 1183 ms  | 34   | 22     | 73  | 241     |
| Chameneos          | 76  | 5082 ms  | 67   | 15     | 303 | 394     |
| Prisoners          | 86  | 2185 ms  | 25   | 19     | 64  | 277     |
| DiningPhilosophers | 109 | 7606 ms  | 70   | 17     | 81  | 4864    |
| **Corpus**         | 726 | 93764 ms | 129  | 19     | 205 | 30417   |

Cost is dominated by a small tail; the **corpus median is 19 ms** and p75 is
32 ms, so the mean (129 ms) is skewed almost entirely by the two ReadersWriters
timeout mutants (30 s each) and DiningPhilosophers' 4.9 s tail. Excluding the
2 timeouts, the whole 724-mutant corpus checks in ~33 s of TLC time. Absolute
timings vary a few ms run-to-run (JIT warm-up, GC, machine load); the
distribution shape and kill/survive outcomes are stable.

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
| TwoPhase           | RM 3 → 4           | 68.1%      | 68.1%        | 0                      |
| TCommit            | RM 3 → 4           | 52.0%      | 52.0%        | 0                      |
| EWD840             | N 4 → 5            | 56.3%      | 56.3%        | 0                      |
| Counter            | N 3 → 5            | 94.7%      | 94.7%        | 0                      |
| CoffeeCan          | MaxBeanCount 5 → 7 | 67.0%      | 67.0%        | 0                      |
| DiningPhilosophers | NP 5 → 6           | 75.2%      | 75.9%*       | 0                      |
| Prisoners          | 4 → 5 prisoners    | 74.4%      | 74.4%        | 0                      |

`*` DiningPhilosophers' score moved +0.7 pp only because one survivor became a
`TIMEOUT` at NP=6 (state explosion), shrinking the denominator — it was **not**
killed (killed=82 both). Every diff was also monotone (no killed→survived
regression).

**Headline result: 0 survivors flip to killed across all 7 scalable specs.**
To rule out a +1 fluke, EWD840 (the largest survivor bucket, 45) was pushed a
further step to **N = 6** (`configs/e5_scale/EWD840_N6.cfg`, ~20× the N=4 state
space): still **0 newly-killed**, identical 45 survivors. Survivors are
**model-robust** — they are not state-space-too-small artifacts. Cause (a) is
ruled out; the remaining survivors are weak-oracle (b) or equivalent (c).

### E5b — Operator-category breakdown of the 205 corpus survivors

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

## Last Updated

2026-09-27 — fresh initial full evaluation: corpus campaign (5 specs), E1–E4
re-run and reproduced, full-corpus per-operator + cost tables, `collectEdits`
column-targeting fix, and corpus-growth blocker documented. Then grew the corpus
to 11 specs (+6 from tlaplus/Examples: CoffeeCan, ReadersWriters, CigaretteSmokers,
Chameneos, Prisoners, DiningPhilosophers), scores now span 52%–100% across 8 domains.
Finally re-ran E3 (corpus-wide per-operator, 726 mutants) and E4 (per-spec + corpus
cost) over all 11 specs; `analyze_campaign.py --by-operator/--cost` now aggregate
multiple CSVs. Corrected the record: ReadersWriters has 2 `ROR(=→/=)` TIMEOUT
mutants (state explosion), not 0. Then ran E5 (survivor triage): larger-model
re-check (`configs/e5_scale/`, `--diff`) rules out state-space size as a cause
(0 survivors flip to killed at +1 across 7 specs; EWD840 at N=6 confirms at +2),
classified the 205 corpus survivors by operator category (39% temporal/quantifier
weakening = out-of-oracle-scope), and worked the TCommit triage (5 equivalent
THEOREM dead-code + 7 weak-oracle guard mutations).
