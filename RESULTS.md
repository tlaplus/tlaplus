# Evaluation results — 2026-11-02

Full mutation-testing evaluation of the 37-spec real-system corpus, following
`EVALUATION.md`. Versioned summaries are in `evaluation/2026-11-02/`: `report.md` (+ `report.json`,
`report.scores*.csv`), `survivors_inspection.md`, `faults.md` (+ `faults.json`),
`equivalence_sample.csv`, `findings/` (upstream bug with evidence) and `case-studies/`. Raw per-mutant
data, logs and metadata: `results/2026-11-02_eval/` (git-ignored, regenerate the tables with
`scripts/evaluate.py report|inspect|faults`).

## 1. Setup

| item | value |
|---|---|
| corpus | 37 specs (`configs/corpus.json`): 17 real-system specs + 20 retained specs; 35 with progress witnesses, 28 with a larger-bound config |
| seeded faults | 20 historical spec bugs (`configs/seeded_faults.json`; 17 model, 3 oracle) |
| operators | `--all-operators` (ROR, QOR, TOR, TOD, COR, COD, COI, AOR, SEQ, SOR, LVR bool/numeric) |
| TLC | `-workers 1`, per-mutant timeout 60 s, baseline checked before every campaign (all 37 clean) |
| campaign | commit `f4c6fcd83`, 5 specs in parallel, 2026-11-02 04:13–08:39 UTC, Apple M2 Pro (10 cores), 16 GB, load avg 9–19 |
| follow-up passes | commits `14fbe5c30`…`6bb18801c` (witnesses / larger bounds / budgets added after the campaign started; the engine code used for mutation was unchanged) |
| budgets | timeout re-runs 300 s/mutant within 30 min/spec; larger-bound recheck 45 min/spec; kill vectors 30 min/spec (seeded random sample) |

## 2. Outcomes (13,421 mutants)

| kind | count | share |
|---|---:|---:|
| killed (safety 1,529 + deadlock 71 + assert 99) | 1,699 | 12.7% |
| ASSUME false at start-up (`assumption`, excluded from strict scores) | 139 | 1.0% |
| survived | 3,707 | 27.6% |
| timeout (222 at 60 s; 147 re-run at 300 s within the per-spec budget, 102 resolved) | 120 | 0.9% |
| runtime evaluation error | 7,582 | 56.5% |
| config error | 174 | 1.3% |
| stillborn / crash | 0 / 0 | 0% |

**ERROR is dominated by two operators.** Numeric literal mutation `LVR(n→n±1)` produced 4,617 mutants,
**all** runtime errors (mostly out-of-domain function application / `TLC_INTEGER_TOO_BIG`), 3,665 of
them in dead code (largely Ewd998ChanID's embedded trace constant, 2,788 runtime errors on its own).
`COI(P→~P)` contributes another 1,909 runtime errors (negating a conjunct that defines a primed variable
leaves it undefined). Excluding numeric LVR, ERROR (runtime + config) falls from 57.8% to 35.7% of mutants. Recommendation: drop numeric
LVR from the default operator set (or restrict it to non-dead, non-index positions), as selective
mutation (Offutt et al. 1996) and Google's arid-node filtering suggest.

## 3. Scores

| rung | pooled | median over specs |
|---|---:|---:|
| raw (engine, assumption kills counted) | 33.1% | 35.2% |
| strict (violations only) | 31.4% | 34.7% |
| covered (excl. dead + config regions) | **44.2%** | **47.9%** |
| lenient covered (runtime errors as kills) | 72.1% | 71.9% |
| timeout bounds (covered) | 43.1% – 45.5% | 47.4% – 48.2% |
| behaviour region only | 26.7% | 30.8% |
| behaviour, invariant-reachable (excl. state-equivalent + restricting survivors) | 55.6% | 62.2% |

Per spec (covered): Peterson 90.2, Ewd998 73.7, AsyncTerminationDetection 71.0, Paxos 70.8,
SchedulingAllocator 70.8, Percolator 68.7, … , StandardRaft 32.9, KRaft 29.7, SwarmKit 26.3,
Raft 19.1, Ewd998ChanID 12.7, VSR 10.7, AcpSb 9.5 (full table in `report.md` §2).

**Statistics** (`evaluate.py stats` on `report.scores.augmented.csv`, 37 specs):

- Excluding dead/config mutants changes scores significantly (Wilcoxon signed-rank strict vs covered,
  n = 35, p = 2.6·10⁻⁷) — raw scores understate oracle strength because unreachable code is mutated.
- Oracle size matters: covered score correlates with the number of checked invariants
  (Spearman ρ = 0.42, p = 0.012; behaviour-region score ρ = 0.40, p = 0.016).
- Specs checking only a type invariant score lower (Mann-Whitney, Â12 = 0.68 "medium", p = 0.11, n = 9 vs 28).
- No association with state-space size (ρ = −0.19, p = 0.27) and no difference between the
  real-system and the retained specs (Â12 = 0.51, p = 0.96).

## 4. Survivors (3,707)

| class | count | share | meaning |
|---|---:|---:|---|
| dead | 1,405 | 37.9% | mutation in code TLC never evaluates under the config (excluded) |
| config | 157 | 4.2% | ASSUME / constraint / symmetry |
| oracle_slack | 185 | 5.0% | mutated invariant still holds → the invariant is looser than it could be |
| state_equivalent | 670 | 18.1% | identical reachable state set: no state invariant can ever kill it |
| restricting | 719 | 19.4% | strict subset of the original's states: invariant-blind by construction |
| small_scope | 16 | 0.4% | killed by the existing invariants at the larger bound |
| expanding | 496 | 13.4% | reaches new states without violating an invariant → oracle-gap candidates |
| unclassified | 59 | 1.6% | follow-up run timed out |

- **Only 13% of survivors are genuine oracle-gap candidates.** 75% are dead code (38%) or state-equivalent
  and restricting (38%): survivors that no state invariant could kill, which a raw mutation score silently
  counts against the specification (80% with the config-region survivors).
- **Progress witnesses** (35 specs): 505 survivors cannot reach at least one protocol goal (decision,
  commit, termination, …) and 383 cannot reach any. These mutants disable the protocol; safety-only
  oracles cannot observe it (Hoskote et al. 1999; Kupferman 2006).
- **Small scope:** 16 survivors are killed at the larger bound, 8 of them in MultiPaxos, where the corpus
  model (2 replicas: every majority is all replicas) hides quorum bugs.

### Redundancy

Kill vectors (all invariants violated by a killed mutant, TLC `-continue`) were computed for 1,619 of the
1,699 killed mutants: they collapse to **147 distinct kill vectors and 95 subsuming mutants** — the raw kill
count over-represents distinct fault-detection capability by a factor of ~11–18 (Papadakis et al. 2016;
Ammann et al. 2014). Per-spec subsumption is in `report.md` §4.

### Per operator

Strongest (strict score, ≥ 20 scored mutants): `ROR(\in→\notin)` 66.8%, `AOR(+→-)` 47.7%,
`SOR(\union→\intersect)` 43.8%, `COD(~→drop)` 41.2%. Weakest: temporal `TOR`/`TOD` 0% (invariant-only
oracles cannot observe them; 214 of 284 are in dead code), `LVR(FALSE→TRUE)` 5.8% (258 of 332 in dead
code), `QOR(\E→\A)` 15.1%. COI is the most productive operator (669 kills, 48 subsuming). Full table:
`report.md` §5.

## 5. Seeded real faults (20)

"Corpus oracle" = the invariants in the spec's corpus config (`configs/corpus.json` → `.cfg`), i.e. what
every mutation campaign checks. It is invariant-only and often smaller than upstream's checked set
(temporal/liveness properties were dropped on import). "Discovery config" = the per-fault config that
reproduces how the bug was originally found (may add deadlock checking, temporal properties, wider bounds).

| result | faults |
|---|---|
| detected by the corpus oracle (7/17 model faults) | CrdbParallelCommits #37866 (assert), Raft SERVER-22136, RaftMongo SERVER-39367, KafkaReplication KIP-320 first try / truncate-to-HW / KIP-101 / KIP-279 |
| detected only under the discovery config (4) | ZenWithTerms #34 (needs ~13 messages > corpus bound 8), MongoDynamicRaft config-term (needs MaxTerm 4), SimpleAllocator fairness (liveness), Huang IdleLdr (hidden deadlock) |
| not detected (6 model faults) | AbaAsynByz guard (no property states it), AbaAsynByz / BcastByz fairness (the buggy fairness is *stronger*; AbaAsynByz discovery run skipped as expensive), KVsnap empty write set (only state counts change), CrdbParallelCommits #54130 (shows only in the reporter's set-up), ZenWithTerms #32 (no observable difference) |

**Coupling.** Every detected model fault is coupled to mutants of its fixed spec (a corpus invariant
detects both): CrdbParallelCommits 87/107 kill vectors, Raft 9/9, RaftMongo 34/37, KafkaReplication 48/48
for each of its four faults (`evaluation/2026-11-02/faults.md`).

**Oracle faults** (the bug is in the checked property). Under the corpus config the property is not
checked for Huang, so the comparison uses each fault's discovery config:

| fault | score with fixed oracle | with seeded (buggy) oracle | mutants killed only by the fixed oracle |
|---|---:|---:|---:|
| FPaxos `Decided` (`\A` instead of `\E`) | 37.5% | 26.0% | 10 |
| Huang vacuous `Safe` | 42.6% | 34.0% | 5 |
| Huang too-weak `Terminated` | 42.6% | 57.4% | 0 (weaker `Terminated` makes `Live` *stronger*) |

Mutation analysis exposes both genuinely weaker oracles by a 9–11 point score drop and concrete
distinguishing mutants; the Huang-terminated case shows a weaker definition can strengthen another
property that uses it.

## 6. Discovered specification weaknesses

Two case studies (`evaluation/2026-11-02/case-studies/`) classified the strongest `expanding` survivors
of 22 specs, rebuilding each mutant and checking a candidate property against both the original (must
pass) and the mutant (must fail) with TLC. In total they confirmed oracle gaps in 13 specs (safety: TwoPhase,
AcpSb, NbacgGuer01, MultiPaxos, CrdbParallelCommits, SwarmKit, Raft, RaftMongo, MongoStaticRaft,
MongoDynamicRaft, KRaft, KafkaReplication, VSR) plus liveness-only gaps in DijkstraMutex, and one upstream
specification bug.

### 6.1 Upstream bug: MultiPaxos-SMR violates replica agreement (`evaluation/2026-11-02/findings/multipaxos-agreement/`)

The **unmodified** tlaplus/Examples `MultiPaxos-SMR` spec (@ `0e32a03`) with its **own** small model
(`MultiPaxos_MC_small.cfg`, 3 replicas) violates
`CommittedAgreement` (two replicas never commit different commands to the same slot) in a 14-state trace:
a stale ex-leader commits its never-chosen ballot-1 entry `r1` for slot 1 on receiving
`CommitNotice(upto = 1)` — which carries neither ballot nor command — while the ballot-2 leader committed
`w1`. The spec's own `Linearizability` oracle only checks the client-visible history and misses it. Found
via a surviving `CommitNotice` mutant; our corpus's 2-replica model hides the bug.

### 6.2 Oracle gaps (property the real system needs, absent from the corpus oracle; original passes, mutant violates)

| spec | missing property | killed survivors (examples) |
|---|---|---|
| TwoPhase | `TCConsistent` (no RM commits while another aborts) | TM commits without all Prepared (L80, L90), commit after abort (L89), prepared RM aborts (L118) |
| AcpSb | atomic-commit `AC1`/`AC2`/`AC3_1` as invariants | commit despite a NO vote (L165), abort with no failure (L143, L167), yes-voter aborts on its own (L231, L248, L249) |
| NbacgGuer01 | `Agreement` (+ the module's own validity/termination properties) | crash counted as phantom YES/NO (L74, L77), abort after commit (L119), commit without N YES (L134) |
| MultiPaxos | `AckedChosen` (an acked command is chosen by a quorum) | leader acks after a majority acknowledged *any* slot (L542) |
| CrdbParallelCommits | intents resolved only after the record is finalized; committed stays committed | pipelined intent born resolved (L570), preventer resolves intents of an undecided txn (L805/809/818) |
| SwarmKit | slot exclusivity (+ the module's own `TransitionsOK`) | replacement while the slot's task is still runnable (L317, L376), illegal task-state transition (L433) |
| Raft family, Kafka, VSR | `LogMatching`, `ElectionSafety`, `ViewOpUnique`, ... | see §6.4 (12 genuine weaknesses in 8 specs) |

Liveness gaps (the module's own liveness property, dropped by the invariant-only corpus config, kills
them): DijkstraMutex `DeadlockFree` (8 sites), SwarmKit `EventuallyAsDesired` (6), NbacgGuer01
`TerminationLtl` (3).

### 6.3 No safety gap found

Paxos, FPaxos, FastPaxos, ZenWithTerms, Percolator, KVsnap, CrdbStoreLiveness: their dangerous
`expanding` survivors are either safe relaxations (e.g. re-sending a promise for the current ballot,
re-accepting an identical value) or small-scope artefacts that the *existing* agreement invariants kill
with one more ballot / term / replica (e.g. Paxos phase-2a quorum check weakened to 2 of 4 acceptors —
still a valid flexible quorum at N = 4, unsafe at N = 5).

### 6.4 Raft family and replication

Full report: `evaluation/2026-11-02/case-studies/raft-replication.md`. Original passes / mutant
violates the missing property in every row:

| spec | site(s) | mutant | missing property |
|---|---|---|---|
| Raft (simplified) | L79, L139 | follower appends onto a mismatching prefix; non-leaders write | `LogMatching` |
| Raft (simplified) | L133 | every server except the winner becomes Leader | `ElectionSafety` |
| Raft (simplified) | L94 | committed entries can be rolled back | `CommittedNeverRemoved` (action property) |
| RaftMongo | L87 | append onto a mismatching prefix | `LogMatching` |
| RaftMongo | L159, L166, L168 | commit point moves backwards (low severity) | `CommitPointMonotonic` |
| MongoStaticRaft | L93 | log terms decrease | `TermsOfEntriesGrowMonotonically` |
| MongoDynamicRaft | L109 | primary reconfigures to an empty / self-excluding config (low) | `ConfigsNonempty` |
| KRaft | L310 | leader accepts fetches from a divergent log position (needs ≥ 3 elections) | epoch-based `LogMatching` |
| KafkaReplication | L385 | ISR "expansion" empties the ISR; HW advances with no replica | `LeaderInIsr` (guarded for no leader) |
| VSR | L372 | backups accept client requests → two ops at the same (view, op-number) | `ViewOpUnique` |
| VSR | L729 | op-number 0 with a non-empty log after a view change (low) | `OpNumberMatchesLog` |

Class shares of the sampled `expanding` survivors range from 100% genuine (simplified Raft, whose
oracle is only `NeverRollbackCommitted`) to none in StandardRaft (56% model artefacts of its message
bound, 25% safe relaxations). KRaft is ~5% genuine once the reasoning-only classifications of its 78
survivors are included. Conservative calls: KRaft L697 (inverted "Figure 8" current-term commit rule)
is very likely unsafe but was not confirmed by TLC within the budget; VSR L412/L703 and MongoDynamicRaft
L65/L117 break protocol rules without a safety violation being found.

Side findings: the original VSR spec violates upstream's (commented-out) `AcknowledgedWritesExistOnMajority`
(a stale StartView makes a replica overwrite its log) — consistent with our import note; the original
Kafka spec can reach an empty ISR when there is no leader, so an unguarded "ISR never empty" invariant
does not hold there.

### 6.5 Status against the current upstream versions (checked 2026-11-02)

All imported specs were pinned to the then-current upstream HEAD, which is still HEAD (tlaplus/Examples
`0e32a03`, cockroach `d30c905`, swarmkit `074508b`, logless-reconfig `05178a7`, raft-tlaplus `69ad9d6`,
kafka-specification `d68782b`, vsr-tlaplus `7566e8a`). Exceptions: RaftMongo is pinned at `f40449bb`
(SERVER-39367 fix) while mongo-repl-tla HEAD is `7ea53f7` (2019) — the `AppendOplog` logic and the two
checked rollback properties are unchanged there; the four retained specs (TwoPhase, AcpSb, NbacgGuer01,
DijkstraMutex) match current tlaplus/Examples up to comments, line endings and our alias definitions.

| finding | in current upstream? | upstream already checks a property that catches it? | importance |
|---|---|---|---|
| MultiPaxos agreement violation (§6.1) | **yes** (HEAD = `0e32a03`; no issue filed — only #121 addition, #224 lease PR) | no (only `Linearizability`) | **high** — replicas' state machines diverge |
| MultiPaxos `AckedChosen` gap | yes | no | high |
| TwoPhase `TCConsistent` | yes | **no** — stated as `THEOREM TPSpec => TC!TCSpec`, but `TwoPhase.cfg` checks only `TPTypeOK` | high (2PC consistency) |
| AcpSb `AC1`/`AC2`/`AC3_1` | yes | **no** — defined as properties, but `ACP_SB_TLC.cfg` lists **none** (only the NB variant checks them) | high (atomic-commit agreement/validity) |
| VSR `ViewOpUnique` (+ `OpNumberMatchesLog`) | yes | no (only `AcknowledgedWriteNotLost`; spec marked work-in-progress) | high / low |
| RaftMongo `LogMatching` (+ `CommitPointMonotonic`) | yes (HEAD unchanged logic) | no (only the rollback properties) | medium / low |
| Raft (simplified) `ElectionSafety`, `LogMatching`, `CommittedNeverRemoved` | yes for upstream RaftMongo's abstraction | no (only `NeverRollbackCommitted`) | medium — the model is deliberately abstract (`BecomePrimaryByMagic`) |
| KRaft epoch-based log matching | yes | no (same invariants as ours) | medium (needs ≥ 3 elections) |
| KafkaReplication `LeaderInIsr` (guarded) | yes | defined upstream but not usable as written (false initially), no upstream config | medium |
| MongoStaticRaft `TermsOfEntriesGrowMonotonically` | yes | no | low–medium |
| MongoDynamicRaft `ConfigsNonempty` | yes | no | low |
| CrdbParallelCommits intent resolution | yes | **yes** — upstream's `TemporalTxnRecordProperties` catches both mutants (verified: original passes, L570 and L805 mutants violate; `evaluation/2026-11-02/findings/crdb-upstream-oracle/`) | gap only in our corpus oracle |
| NbacgGuer01 agreement / validity | yes | **yes** — `AgrrLtl`, `AbortValidityLtl`, `CommitValidityLtl` in `nbacg_guer01.cfg` | gap only in our corpus oracle |
| SwarmKit slot exclusivity / transitions | yes | **yes** — `TransitionsOK` and `EventuallyAsDesired` | gap only in our corpus oracle |
| DijkstraMutex liveness | yes | **yes** — `DeadlockFreedom` (LSpec model) | gap only in our corpus oracle |

So the genuine upstream oracle gaps are the first eleven rows; the last four are artefacts of our
invariant-only corpus configs (EVALUATION.md: invariant-only oracle), and are themselves a measurable
cost of that choice.

### 6.6 Side observation

The original SwarmKit allows two `running` tasks in one slot after `RemoveService` marks both for
removal, so a slot-exclusivity invariant must exempt tasks being removed.

## 7. Threats and limitations

- **Machine load.** Five campaigns plus follow-ups ran in parallel (load 9–19 on 10 cores), so 60 s
  timeouts fired more often than on an idle machine; of 222 timeouts, 147 were re-run at 300 s (75 were
  not reached within the 30-min per-spec budget) and 102 resolved, and
  the remaining 120 are reported as score bounds.
- **Budgets.** Kill vectors cover 1,619/1,699 killed mutants (random sample under a 30-min/spec budget);
  larger-bound rechecks and timeout re-runs were budgeted per spec (`*.budget.json`).
- **In-process TLC state.** A determinism re-run of 111 random mutants reproduced 110 verdicts; the one
  mismatch was an ASSUME-evaluation error caused by state left behind by an earlier mutant in the same
  JVM (the mutant survives when run alone). It falls in the `assumption` category, which strict scores
  exclude. Temporal-property configs are always run one mutant per JVM.
- **Follow-up provenance.** Witnesses and larger-bound configs were added (and committed) after the
  campaign started; they affect only the follow-up classification, not the campaign verdicts.
- **Case studies** were done by analysis agents with TLC evidence for every "genuine weakness" claim;
  the per-spec class shares in §6 are estimates from samples. The two-rater equivalent-mutant study is
  still to be done by humans: `equivalence_sample.csv` holds a stratified sample of 200 of the 555
  expanding/unclassified survivors (`evaluate.py agreement` computes κ and the equivalent-adjusted score).
- **Bounds.** All results are for the corpus bounds (small scope); 16 survivors were shown to be
  bound-hidden, and several case-study artefacts need one more ballot/term/replica.

## 8. Recommended next steps

1. Report the MultiPaxos agreement violation upstream (tlaplus/Examples), with `evaluation/2026-11-02/findings/multipaxos-agreement/`.
2. Strengthen the corpus oracles with the properties in §6.2 as an "L1" oracle level and re-run: this is a
   direct test of the main hypothesis (stronger oracle → higher score) on real systems.
3. Drop numeric LVR from the default operator set (halves ERROR).
4. Run the two-rater equivalent-mutant study on `equivalence_sample.csv`.
5. Re-run the evaluation on an otherwise idle machine to remove load-induced timeouts.
