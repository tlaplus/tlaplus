# Literature notes: documented bugs in TLA+ specifications

> Research-agent report, 2026-11-02 (copied from the session that produced it). Source of the 20 seeded faults in configs/seeded_faults.json. Items marked UNVERIFIED were not fetched.

I found 12 usable buggy-vs-fixed cases. Nine have both versions retrievable and verified; three more depend on reconstruction or unmerged fixes, and they are flagged as such in the shortlist. All commit diffs, files and pages cited were fetched in this session or an earlier part of it, unless marked **UNVERIFIED**. Nothing was run under TLC: whether each shipped config actually catches the pre-fix version is untested.

Three findings matter most:
- **Huang is the best vacuity case.** The `Safe` property was first stated so it held trivially, then strengthened in a later commit.
- **Six corpus specs have real spec bugs with commit pairs:** Huang, AbaAsynByz, BcastByz, CrdbParallelCommits, ZenWithTerms and KVsnap.
- **hachikuji/kafka-specification ships buggy designs next to their fixes** (`Kip320FirstTry.tla` vs `Kip320.tla`, and a truncation chain). Its module header says Apache-2.0.

The FPaxos `Decided` ∀/∃ bug was never reported or fixed upstream: `main` still has `\A`, and the repo has no issues.

## (1) Per-corpus-spec table

| Spec | Found? | Evidence |
|---|---|---|
| TwoPhase, TCommit | Not found | `transaction_commit` history has comment typo fixes only (b64d4d57 changes `TSpec`→`TCSpec` in a comment; 5d59ce38) and proofs. |
| EWD840 | Not found | Only configs, animation and proofs. |
| Ewd998, Ewd998Chan, Ewd998ChanID, AsyncTerminationDetection | Not found (spec) | bfcdea6 fixes a model config: variable `passes` was added in 71e47b9 but left uninitialised in the export/shiviz MCInit. Not a spec bug. |
| **Huang** | **FOUND (A)**, three bugs, all by Merz, 26 Jan 2022 | **77aae4d2c84b** "Deadlock upon termination": adds the missing guard `/\ active[Leader]` to `IdleLdr`. Without it the action is always enabled, so deadlock at termination is never reported. **fb420b8fdc62**: `Terminated` used to quantify over `Procs \ {Leader}`, which is too weak; it now covers all `Procs`. `Safe` was `(weight[Leader]=One) => Terminated`, checked as an invariant. **5ef47ac84064** "Strengthen Safe": `[]TerminationDetected => []Terminated` becomes `[](TerminationDetected => []Terminated)`. The old form is vacuous because `TerminationDetected` is false initially. |
| Peterson | Not found | Single commit 11c7cd8 (PR #177, 2025) under `specifications/locks_auxiliary_vars/`. |
| DijkstraMutex | Not found | Only typo, line-ending and CI commits; 4cae481 removed a broken cfg. |
| **SimpleAllocator / SchedulingAllocator** | **B (documented in the file)** | `SimpleAllocator.tla` ships `SimpleAllocator2`, which has weaker client fairness. The file says `SimpleAllocator2 => ClientsWillObtain` and `=> InfOftenSatisfied` "do not hold". `SchedulingAllocator` is Merz's fix. No git fix history (single import 73525b9). |
| SpanTree | Not found | Only proof and CI commits in the feed. |
| **AbaAsynByz** | **FOUND (A)** | **c02f4ca10e51** (PR #81 / issue #80): adds the `pc[i]="V1" \/ pc[i]="V0"` guard to `BecomeByzantine`, fixing double counting. **d6466cad0361**: weak fairness wrongly included Byzantine receives; fixed with `Receive(self, FALSE)`. Follow-up **7a6aa9c2** fixes a missing parameter. |
| **BcastByz** | **FOUND (A, liveness)** | **a8c5a9e20c29**: same fairness bug, fixed with `ReceiveFromCorrectSender`. |
| BcastFolklore, Cf1sFolklore, NbacgGuer01 | Not found | Only 2018 import, typo and cfg commits. |
| AcpSb | Not found in Examples | Only the import (789a653, PR #116). Upstream history not checked. |
| Paxos | Weak A | **91c5fc0c9ecd** (Konnov): `None == CHOOSE v : v \notin Ballot` → `v \notin Value`. Low semantic impact under TLC. |
| FastPaxos (SimplifiedFastPaxos) | Not found | Maintenance and typo commits only. |
| MultiPaxos (MultiPaxos-SMR) | Not found | Only the initial add (cf8313d, PR #121). Upstream josehu07 repo not checked. |
| **KVsnap** | **FOUND (A, low severity)** | **897c904e03cc** / a73562a: `wk \in SUBSET Key \ {}` (a no-op) → `SUBSET Key \ { {} }`. Also moves `ops` to a process-local variable. Mild relaxation; no invariant violated. `Serialization` is a documented known-false property (write skew). |
| **Raft** (from visualzhou/mongo-repl-tla) | **FOUND (B)** | **SERVER-39367**: 1b2f2b03 adds `LearnCommitPoint` with no term check; **f40449bb** adds `LearnCommitPointWithTermCheck` and keeps the buggy action commented out of `Next`. The match to the Jira text is partly unverified. **SERVER-22136**: the README says commenting out "Line 112" (the current-term commit condition) makes TLC violate `NeverRollbackCommitted`; 3 nodes, 7778 states. |
| StandardRaft, KRaft | Spec-modelling fixes; meaning UNVERIFIED | Vanlightly/raft-tlaplus: bdc72ae "fixed bug in truncate" (joint consensus), 4ee1965 "Fix infinite state space and liveness", 2f5feea, f8da7f4, 69ad9d6 "Leader must resign on restart". The `standard-raft/README.md` documents a design hazard: re-adding a wiped node under the same ID causes split brain, with a 6-step trace for both reconfig variants (C). |
| MongoStaticRaft, MongoDynamicRaft | C, reconstructable | `notes/raft_reconfig_bug/raft_reconfig_bug.tex` covers Ongaro's single-server reconfig bug and says the fix in MongoDB is "rewriting config term on primary election". That is the line `configTerm' = [configTerm EXCEPT ![i] = newTerm]` in `BecomeLeader` (MongoLoglessDynamicRaft.tla @5b1d0f3). Deleting it gives the bug variant. No buggy commit exists. The research log has no bug history. |
| **FPaxos** | Never reported or fixed upstream | `Decided(v) == \A b \in Ballot: Agreed(v,b)` is still on `main`; 0 issues. Our own finding. |
| Percolator | Not found | pingcap/tla-plus: about 10 commits in 2018, none mention fixes. PingCAP blog not checked. |
| **CrdbParallelCommits** | **FOUND (A + B)** | **A, abc7f04791315c949bcd4fc13248ef41630eada3** (issue #54130): `to_check \union {key}` → `to_check \ {key}`. **B**: **74c36e51a5b3** models the #37866 hazard and the assertion fails; **8dc06b6a49fb** fixes it. Also 50e10374 found an overly strict assertion. |
| CrdbStoreLiveness | Weak A | c2df2db adds the Support Disjointness invariant and clock propagation, "now needed for correctness". 0318e55 changes the interval-end condition but says "not a correctness issue". |
| **ZenWithTerms** | **FOUND (A/B)** | **3a21f92d6882** (#34): TLC counterexample; fix stops the leader handling Commit between its PublishRequest and own PublishResponse. **1a46507b** (#32): guard "only HandlePublishResponse when electionWon". |
| SwarmKit | C only | design/tla has a single squashed commit 33108cbe (PR #2613). The bugs talex5 found were in the implementation. Blog not fetched (**UNVERIFIED**). |
| VSR | B (expensive) | `VSR.tla` reproduces the paper's state-transfer defect (ReplicaCount=3, ClientCount=1, Values={v1,v2,v3}, StartViewOnTimerLimit=3). README says exhaustive checking needs ~500 GB; it ships `state_transfer_violation_trace.txt`. Variants are under `analysis/01..06`. Which variant is the "fixed" one is **UNVERIFIED** (blog does not render). |

## (2) Additional candidates

| System | Bug (one line) | Buggy / fixed | Cat. | License | Tractability |
|---|---|---|---|---|---|
| **Kafka replication** (hachikuji/kafka-specification) | Truncating to the high watermark on becoming follower loses committed data; KIP-320's first try breaks `StrongIsr` (follower on an old epoch truncates committed data) | `KafkaTruncateToHighWatermark.tla` → `Kip101.tla` → `Kip279.tla`; `Kip320FirstTry.tla` (the header explains the counterexample) → `Kip320.tla`. All share `KafkaReplication.tla`; HEAD d68782b | B | Apache-2.0 (file headers) | Small modules, but **no .cfg shipped**, so we would write our own |
| **etcd raft** (etcd-io/raft `tla/`) | Missing `hasUnappliedConfChanges` guard in `Timeout` violates `MoreThanOneLeaderInv` | Issue #456; fixes in PRs #458 and #469 (adds a SplitBrain456 regression), both **unmerged**. Issues #515 and #549 report invariants that are themselves false | A | Apache-2.0 (**UNVERIFIED** fetch) | Counterexample depth ~80, so not BFS-friendly |
| **ZooKeeper Zab protocol spec** (Disalg-ICS-NJU/zookeeper-tla-spec) | TLC found three spec design errors: PROPOSE sent to the wrong set (`ackldRecv` vs `ackeRecv`); a redundant-PROPOSE guard; the wrong zxid in COMMIT-LD | `high-level-spec/issues.md` describes each fix; buggy commits **UNVERIFIED** (history not walked) | A/B | None declared (API `license:null`); apache/zookeeper copy is Apache-2.0 | Moderate |
| **ZooKeeper implementation** (same repo, `low-level-spec/mixed-spec`) | ZK-3911, 2845, 4643, 4646, 4685, 4712 and 3023 reproduced by `mixed_v1.tla`, `MSPEC_2.tla` and `MSPEC_3.tla` | Buggy specs model the buggy code; fixed variants **UNVERIFIED** | B | none declared | More than 10 steps; costly |
| **Microsoft CCF** (Smart Casual Verification, arXiv 2406.17455 / NSDI'25) | Six consensus bugs: election quorum tallied over the union of configs; commit advance for a previous term (and the first fix itself broke an invariant); commit on AE-NACK (34-state counterexample); truncation from an early AE; inaccurate AE-ACK; premature retirement (liveness). Plus a `ObservedRoInv` counterexample (12 steps) in the consistency spec | Paper verified; specific `ccfraft.tla` commits **not pinpointed** | B/C | Apache-2.0 (**UNVERIFIED**) | Raft-sized; one bug needed 48 h on 128 cores |
| Raft single-server membership (Ongaro raft-dev 2015) | Sibling configs with no quorum overlap after log divergence | No buggy+fixed TLA+ pair found; Vanlightly `RaftWithReconfigAddRemove.tla` exists, but whether it models the bug is unverified. Use the logless-reconfig reconstruction above | C | — | — |
| Xen vchan (talex5) | Missing wakeup event; implementation bugs found with TLA+ | Blog verified (roscidus.com 2019); spec repo not checked | C | — | — |
| AWS (Newcombe et al. CACM 2015), Azure Cosmos DB, TiKV, Disk Paxos errata, Bakery variants, ByMC buggy thresholds, academic datasets of spec faults | — | **Not verified / not searched to completion.** AWS specs are not public, so C at best | — | — | — |
| specula-org / Qian-Cheng-nju AI-generated PRs (Examples #239, #241, #245; s3-wal-collection) | Mostly CASE overlap and assumption fixes | Mostly unmerged; #241 Sailfish quorum is merged | A (weak) | various | — |

## (3) Ranked shortlist

| # | Case | Fault type | Buggy → fixed |
|---|---|---|---|
| 1 | **Huang** (corpus) | Vacuous `Safe` (5ef47ac), too-weak `Terminated` (fb420b8), missing guard in `IdleLdr` (77aae4d) | Parent of each commit → the commit; tiny, A |
| 2 | **AbaAsynByz guard** (corpus) | Missing conjunct in `BecomeByzantine` | c02f4ca^ → c02f4ca; A |
| 3 | **AbaAsynByz / BcastByz fairness** (corpus) | Wrong action inside WF | d6466ca^ / a8c5a9e^ → the fix; A, liveness |
| 4 | **CrdbParallelCommits #54130** (corpus) | `\union` ↔ `\` operator swap | abc7f04^ → abc7f04; A, seemingly not caught by the existing properties |
| 5 | **RaftMongo SERVER-39367** (upstream of corpus Raft) | Missing term-check guard | 1b2f2b03 → f40449bb; B |
| 6 | **RaftMongo SERVER-22136** | Deleted current-term commit conjunct | Reconstruct per README; documented 3-step counterexample |
| 7 | **CrdbParallelCommits #37866** | Design bug | 74c36e5 → 8dc06b6; B |
| 8 | **ZenWithTerms #34 / #32** | Design bug and missing guard | 3a21f92^ → 3a21f92; 1a46507^ → 1a46507; A/B |
| 9 | **Kafka KIP-320 first try; truncate-to-HW → KIP-101 / KIP-279** | Shipped buggy/fixed modules | B; Apache-2.0; needs our own cfg |
| 10 | **SimpleAllocator2 vs SimpleAllocator** (corpus) | Fairness weakening | B, documented in the file |
| 11 | **MongoLoglessDynamicRaft config-term rewrite** (corpus) | Deletion reproduces Ongaro's reconfig bug | C, reconstructed, but documented by the author |
| 12 | **KVsnap `\ {}` → `\ { {} }`** (corpus) | Constant/operator fault, likely no violation | 897c904; a good equivalent-ish real-fault probe |

Next candidates if needed: etcd #456 (unmerged fix, deep counterexample), VSR state transfer (very expensive), and FPaxos `Decided` (our own finding, unreported upstream).

**Gaps:**
- No TLC runs were done for any case.
- Licenses for CockroachDB, mongo-repl-tla, elastic, tlaplus/Examples (believed MIT), CCF and etcd were not checked.
- Not walked: git history for the Zab issue fixes, CCF spec commits, the PingCAP blog, the SwarmKit blog, the VSR blog, and upstream histories for AcpSb and MultiPaxos.
- The ByMC buggy-threshold variants, the Disk Paxos errata, Cosmos DB, TiKV and spec-fault datasets were not searched.