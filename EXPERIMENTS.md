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
| ReadersWriters     | 1    | concurrency-safety   | 90    | 53     | 35       | 0       | 60.2%  |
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
52%–100%). Selection criteria (all must hold): self-contained (EXTENDS standard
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

Per-mutant TLC wall-clock (`analyze_campaign.py --cost`), full corpus, fresh
initial-evaluation run 2026-09-27:

| Spec         | n   | total   | mean | median | p95  | max   |
|--------------|-----|---------|------|--------|------|-------|
| TwoPhase     | 47  | 1905 ms | 41   | 26     | 77   | 276   |
| EWD840       | 103 | 3556 ms | 35   | 28     | 77   | 353   |
| TCommit      | 25  | 940 ms  | 38   | 24     | 123  | 238   |
| Counter      | 19  | 703 ms  | 37   | 24     | 242  | 242   |
| TestArithSeq | 39  | 122 ms  | 3    | 1      | 2    | 98    |

Cost is dominated by a small tail; medians are ~25–30 ms even for the Tier-1
spec, and the whole 233-mutant corpus runs in ~7 s of TLC time. Absolute timings
vary a few ms run-to-run (JIT war-up, GC, machine load); the distribution shape
is stable. Kill/survive outcomes are unaffected by timing.

Infrastructure added: a per-mutant wall-clock budget (`--timeout <seconds>`).
A mutant exceeding the budget is stopped (via `AbstractChecker.stop()` on the
in-process checker) and recorded as a distinct `TIMEOUT` outcome, excluded from
the score denominator (outcome is inconclusive). Without this, a single mutant
that makes the state space unbounded (e.g. E2 vacuous counter) hangs the whole
campaign. Verified: the E2 vacuous run records 1 TIMEOUT and completes.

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
- **E5 survivor classification** (equivalent vs weak-spec): manual triage, not
  automated (equivalence is undecidable in general).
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
