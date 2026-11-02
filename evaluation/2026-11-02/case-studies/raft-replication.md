# Survivor case study: consensus/replication family

Specs covered: Raft, RaftMongo, MongoStaticRaft, MongoDynamicRaft, StandardRaft, KRaft, KafkaReplication (Kip320) and VSR.

## Method

- **Mutant reconstruction.** Each mutant was rebuilt by hand in `files/casework/<Spec>/m<line>`, using a copy of the original with the candidate properties appended after the last definition (so line numbers are unchanged). For every hand mutant, the TLC distinct-state count was checked against `orig + states_new − states_missing` from the listing, and every one matched.
- **TLC settings.** All runs used `-workers 1`, the corpus cfg bounds and ≤ 200 s per run.
  - "Larger bound" means extra exhaustive runs or `-simulate -seed 1` runs (no SYMMETRY) with more elections, values or messages.
  - In every case the original was also re-checked at that bound and found clean.
- **Classification rules.**
  - **GENUINE-WEAKNESS:** a protocol property (from the paper, the upstream spec or the real system) passes on the original and is violated by the mutant, while the corpus oracle stays silent.
  - **MODEL-ARTEFACT:** the spec's own oracle kills the mutant at a larger bound.
  - Mutants that are vacuous or make no progress are classed SAFE-RELAXATION, with a note that the witnesses catch them.
- **Duplicates.** COI and ROR mutants at the same site with the same effect are reported in one row.
- **VSR.** VSR's `survivors.csv` had appeared by the time I worked on it. It lists 49 expanding survivors; the original has 79,879 distinct states.

## Per-spec tables

### Raft (6 expanding; all covered; original 2,041 states)
| operator | line | source | class | justification | evidence (orig / mutant) |
|---|---:|---|---|---|---|
| ROR(=→/=) +COI | 79 | `/\ LastTerm(log[i]) = LogTerm(j, Len(log[i]))` | GENUINE-WEAKNESS | follower appends onto a mismatching prefix | LogMatching PASS / VIOLATED |
| COI | 94 | `/\ CanRollbackOplog(i, j)` | GENUINE-WEAKNESS | rollback when not justified; committed entries truncated (NeverRollbackCommitted only inspects the predicate) | CommittedNeverRemoved PASS / VIOLATED; LogMatching VIOLATED |
| ROR(=→/=) | 133 | `IF index = i THEN Leader ELSE Follower` | GENUINE-WEAKNESS | every server except the winner becomes Leader | ElectionSafety PASS / VIOLATED |
| ROR(=→/=) +COI | 139 | `/\ state[i] = Leader` (ClientWrite) | GENUINE-WEAKNESS | non-leaders write entries | LogMatching PASS / VIOLATED |

### RaftMongo (8 expanding; all covered; original 38,107 states)
| operator | line | source | class | justification | evidence |
|---|---:|---|---|---|---|
| ROR +COI | 87 | `/\ LastTerm(log[i]) = LogTerm(j, Len(log[i]))` | GENUINE-WEAKNESS | append onto mismatching prefix | LogMatching PASS / VIOLATED |
| ROR +COI | 159 | `/\ state[leader] = Leader` | GENUINE-WEAKNESS (low) | non-leader's commit point regresses | CommitPointMonotonic PASS / VIOLATED; CommitPointOnMajority, LogMatching PASS |
| ROR(<→≤) | 166 | `commitPoint[i].term < commitPoint[j].term` | GENUINE-WEAKNESS (low) | commit point moves backwards | CommitPointMonotonic PASS / VIOLATED |
| COI | 167 | `commitPoint[i].term = commitPoint[j].term` | SAFE-RELAXATION | same-term learning dropped (commit point only lags) | all 4 candidate properties PASS |
| ROR(<→>) / COI | 168 | `commitPoint[i].index < commitPoint[j].index` | GENUINE-WEAKNESS (low) | commit point regresses | CommitPointMonotonic PASS / VIOLATED |

### MongoStaticRaft (7 expanding; all covered)
| operator | line | source | class | justification | evidence |
|---|---:|---|---|---|---|
| ROR(>→≥) | 74 | `currentTerm[i] > currentTerm[j]` | SAFE-RELAXATION | extra equal-term step-downs only | all IndInv lemmas + LeaderAppendOnly PASS |
| ROR +COI | 93 | `/\ state[i] = Secondary` | GENUINE-WEAKNESS | only primaries pull, so a stale primary's log terms decrease (oplog must be ordered) | TermsOfEntriesGrowMonotonically PASS / VIOLATED (also CurrentTermAtLeastAsLargeAsLogTermsForPrimary) |
| ROR(∈→∉) +COI | 123 | `/\ i \in voteQuorum` | SAFE-RELAXATION | winner keeps its old term, so the primary is powerless; quorum counting still gives one primary per term | OnePrimaryPerTerm (5 servers) PASS / PASS; witnesses lost |
| ROR +COI | 165 | `/\ initConfig # {}` | SAFE-RELAXATION | vacuous (empty config) | caught by witnesses |

### MongoDynamicRaft (14 expanding; all covered; original 66,259 states)
| operator | line | source | class | justification | evidence |
|---|---:|---|---|---|---|
| ROR +COI | 37 | `configTerm[i] = configTerm[j]` (NewerConfig) | MODEL-ARTEFACT | stale config overwrites newer one | 5 servers, simulated: spec's own OnePrimaryPerTerm VIOLATED (orig clean); 3 servers: lemmas PASS |
| ROR +COI | 65 | `configTerm[t] = configTerm[i]` | UNCLEAR | ConfigQuorumCheck weakened (P1 rule); no violation found | lemmas PASS (3 servers); 5-server simulation clean |
| ROR | 69 | `currentTerm[t] = currentTerm[i]` (TermQuorumCheck) | MODEL-ARTEFACT | P2 rule inverted | 5-server simulation: OnePrimaryPerTerm VIOLATED |
| ROR(>→≥) | 79 | `currentTerm[i] > currentTerm[j]` | SAFE-RELAXATION | extra step-downs | lemmas PASS |
| ROR +COI | 91 | `i \in voteQuorum` | SAFE-RELAXATION | powerless primary; only a proof lemma breaks | PrimaryConfigTermEqualToCurrentTerm VIOLATED (lemma only) |
| ROR +COI | 109 | `i \in newConfig` | GENUINE-WEAKNESS (low) | reconfig to an empty or self-excluding config (MongoDB rejects both) | ConfigsNonempty PASS / VIOLATED |
| ROR +COI | 117 | `state[j] = Secondary` | UNCLEAR | configs pushed only to primaries; two proof lemmas break, no top-level violation | lemmas VIOLATED; OnePrimaryPerTerm PASS (5-server simulation) |
| ROR +COI | 130 | `initConfig # {}` | SAFE-RELAXATION | vacuous | witnesses |

### StandardRaft (51 expanding; 8 sites / 16 mutants sampled; original 86,637 states)
| operator | line | source | class | justification | evidence |
|---|---:|---|---|---|---|
| ROR +COI | 184–185 | `m.mterm = currentTerm[m.mdest]` (EqualTerm) | MODEL-ARTEFACT | handlers accept only other-term messages | simulation (3 values, 4 elections): original CommittedEntriesReachMajority VIOLATED |
| LVR | 208 | Init `pendingResponse … FALSE` | EQUIVALENT | dead bookkeeping (reset on BecomeLeader) | all invariants PASS |
| COI | 350 | `m.mterm > currentTerm[m.mdest]` (UpdateTerm) | MODEL-ARTEFACT | terms move down; double voting | simulation (3 elections): original LeaderHasAllAckedValues VIOLATED |
| ROR(>→≥) | 365 | `m.mlastLogTerm > LastTerm(log[i])` | MODEL-ARTEFACT | up-to-date check broken | simulation: LeaderHasAllAckedValues VIOLATED |
| ROR +2 COI | 366 | `m.mlastLogTerm = LastTerm(log[i])` | SAFE-RELAXATION | vacuous: no vote is ever granted | properties PASS |
| ROR +COI | 368 | `grant == m.mterm = currentTerm[i]` | UNCLEAR | votes go only to stale-term requests | properties PASS (exhaustive and simulation) |
| COI | 372 | `\/ grant /\ votedFor' = …` | SAFE-RELAXATION | vacuous | properties PASS |
| ROR +COI | 408–410 | `m.mprevLogTerm = log[i][m.mprevLogIndex].term` | MODEL-ARTEFACT | consistency check inverted | simulation (3 values, 4 elections): original NoLogDivergence VIOLATED |

### KRaft (78 expanding; 8 sites / 12 mutants TLC-checked; original 49,535 states)
| operator | line | source | class | justification | evidence |
|---|---:|---|---|---|---|
| ROR(=→/=) +COI | 310 | `m.mlastFetchedEpoch = endOffsetAndEpoch.epoch` | GENUINE-WEAKNESS (bound-dependent) | leader accepts fetches from a divergent position and appends after it; NoLogDivergence only looks below HWM | LogMatching: orig PASS (exhaustive; simulation with 3 elections, 3 values, 40 messages) / mutant PASS at corpus bound, VIOLATED in simulation at MaxElections 3. Original oracle silent (6.3M simulated states + 200 s exhaustive at MaxElections 3) |
| ROR(≤→≥) (+COI) | 309 | `m.mfetchOffset <= endOffsetAndEpoch.offset` | MODEL-ARTEFACT | fetch beyond the leader's matching end accepted | simulation (3 elections): original CommittedEntriesReachMajority VIOLATED |
| ROR +COI | 697 | `log[i][Max(agreeOffsets)].epoch = currentEpoch[i]` | MODEL-ARTEFACT (argued) | HWM can advance only over OLD-epoch entries (Raft Fig. 8 rule inverted); the losing trace needs ≥4 elections and ~24 messages | all properties PASS up to MaxElections 4 (exhaustive with 12 messages, simulations); not TLC-confirmed |
| LVR(TRUE→FALSE) | 375 | `handled \|-> TRUE]` | MODEL-ARTEFACT | stale vote responses are counted | simulation (MaxElections 4): original NeverTwoLeadersInSameEpoch VIOLATED |
| ROR(>→≥) | 248 | `CASE epoch1 > epoch2 -> 1` | MODEL-ARTEFACT | CompareEntries ignores the offset on equal epochs | simulation (3 elections): original NoLogDivergence evaluation error (HWM > LEO); HwmWithinLog VIOLATED |
| ROR(=→/=) | 287 | `CASE log[i] = <<>> ->` | SAFE-RELAXATION | every fetch diverges and followers truncate to empty; HWM never advances (vacuous) | all 4 properties PASS (exhaustive + simulation) |
| COD +COI | 666 | `/\ ~valid` | SAFE-RELAXATION | Diverging reply sent for valid positions (the truncation is a no-op); invalid positions get no reply (liveness only) | all properties PASS incl. NoTruncateBelowHwm |
| LVR(FALSE→TRUE) | 508 | `mvoteGranted \|-> FALSE` (error reply) | EQUIVALENT | field never read | same 49,535 states; all properties PASS |

KRaft sites classified by reasoning only (no TLC):
- **SAFE:** 172/173 (message loss), 225 (duplicate fetch responses), 469, 610, 636–640 (spurious fetch errors), 568, 691, 793/794.
- **Lost witnesses (no progress, so SAFE by my rule):** 250, 370, 376, 380, 392, 443, 451, 475, 491, 535, 690.
- **EQUIVALENT-like:** 493 (the Voted state still prevents double voting).
- **Ghost-only:** 722 (`acked`).

### KafkaReplication / Kip320 (18 expanding; 8 sites / 14 mutants TLC-checked; original 123,311 states)
| operator | line | source | class | justification | evidence |
|---|---:|---|---|---|---|
| SOR(∪→∩) | 385 | `QuorumUpdateLeaderAndIsr(leader, isr \union {follower})` | GENUINE-WEAKNESS | "expanding" the ISR empties it, so the active leader leaves its own ISR and advances HW with no replica acknowledging; StrongIsr/WeakIsr become vacuous | LeaderInIsrG PASS / VIOLATED; other properties PASS |
| ROR +COI | 412 | `replicaState[leader].leaderEpoch = leaderAndIsrRequest.leaderEpoch` | MODEL-ARTEFACT | truncation against a stale leader (the KIP-279 bug) | MaxLeaderEpoch 4: original WeakIsr VIOLATED (<1M states); orig clean for 2.9M states |
| AOR(+→−) | 321 | `GetEndOffset(follower) + 1` | SAFE-RELAXATION (type-only) | follower HW = min(leaderHW, LEO−2): lags and can be −1 (out of type; TypeOk is excluded from the oracle) | HwWithinLog: orig PASS / mutant VIOLATED on `0 <= hw` only; all safety properties PASS |
| ROR +COI | 311 | `follower.leaderEpoch = leader.leaderEpoch` | SAFE-RELAXATION | HW never advances (vacuous) | properties PASS; witness HighWatermarkAdvanced lost |
| ROR +COI | 187 | `quorumState.isr = {replica}` | SAFE-RELAXATION | failed leader kept in ISR (conservative) | PASS; MaxLeaderEpoch 4: 3.0M states clean (partial) |
| ROR +COI | 189 | `quorumState.leader = replica` | SAFE-RELAXATION | follower removal also clears the leader (unavailability only) | PASS; MaxLeaderEpoch 4: 2.9M states clean (partial) |
| ROR +COI | 190 | `quorumState.isr # {replica}` | SAFE-RELAXATION | sole-ISR leader removed, so the ISR is empty (liveness); the original also reaches empty ISRs | PASS; IsrNonempty fails on the ORIGINAL |
| ROR +COI | 193 | `replica \in quorumState.isr` | SAFE-RELAXATION | controller "removes" only non-members | PASS; MaxLeaderEpoch 4: 3.0M states clean (partial) |

Reasoning only: 172 (`leaderAndIsrRequests` never grows, so vacuous; witness lost) and 186 (an extra no-op epoch bump) are SAFE-RELAXATION.

### VSR (49 expanding; 8 sites / 10 mutants TLC-checked; original 79,879 states; 735,266 at StartViewOnTimerLimit 2)
| operator | line | source | class | justification | evidence |
|---|---:|---|---|---|---|
| COI | 372 | `/\ IsPrimary(r)` (ReceiveClientRequest) | GENUINE-WEAKNESS | backups accept requests and assign op-numbers, so two different ops sit at the same (view, op) | ViewOpUnique PASS / VIOLATED (3-step trace); AcknowledgedWriteNotLost silent even at timer limit 2 |
| ROR(=→/=) | 729 | `IF HighestLog(r) = <<>>` | GENUINE-WEAKNESS (low) | after a view change op-number is 0 with a non-empty log; replication stalls | OpNumberMatchesLog PASS / VIOLATED; safety properties PASS at timer limit 2 |
| ROR +COI | 412 | `rep_status[r] = Normal` (ReceivePrepareMsg) | UNCLEAR | only replicas in ViewChange accept Prepares; harm not demonstrated | all properties PASS at timer limits 1 and 2 |
| ROR +COI | 413 | `m.view_number = View(r)` (ReceivePrepareMsg) | SAFE-RELAXATION | only other-view prepares accepted; stale PrepareOks are not counted | PASS at timer limits 1 and 2 |
| COI | 703 | `View(r) = m.view_number` (ReceiveMatchingDVC) | UNCLEAR | other-view DVCs counted toward the quorum; no violation found | PASS at timer limits 1 and 2 |
| LVR | 388 | `executed \|-> FALSE` (ReceiveClientRequest) | SAFE-RELAXATION | client pipelining | PASS (timer limit 2: 842k states, partial) |
| ROR(≤→≥) | 423 | `executed \|-> m.op_number <= m.commit_number` | SAFE-RELAXATION | backup client-table bookkeeping | PASS at timer limits 1 and 2 |
| AOR(%→÷) | 288 | `1 + ((v-1) % ReplicaCount)` | SAFE-RELAXATION | a different but agreed deterministic primary mapping | PASS at timer limits 1 and 2 |

VSR sites classified by reasoning only:
- **477 (`aux_client_acked` TRUE→FALSE):** ghost-only. Protocol-EQUIVALENT, but it blinds the oracle.
- **476, 585, 304/305/343/344:** liveness bookkeeping, SAFE.

## GENUINE-WEAKNESS findings and the missing invariant

Each finding below gives the invariant TLA+ text exactly as added and checked.

**1. Raft L79 / L139 and RaftMongo L87** (and **Raft L133** via ElectionSafety):
```tla
LogMatching == \A i, j \in Server : \A n \in 1..Len(log[i]) :
    (n <= Len(log[j]) /\ log[i][n].term = log[j][n].term) =>
        SubSeq(log[i], 1, n) = SubSeq(log[j], 1, n)
ElectionSafety == Cardinality({i \in Server : state[i] = Leader}) <= 1
```

**2. Raft L94:**
```tla
CommittedAt(me, n) ==
    /\ {node \in Server : Len(log[node]) >= n /\ LogTerm(me, n) = LogTerm(node, n)} \in Quorum
    /\ LogTerm(me, n) = globalCurrentTerm
CommittedNeverRemoved == [][\A i \in Server : \A n \in 1..Len(log[i]) :
    CommittedAt(i, n) => (Len(log'[i]) >= n /\ log'[i][n] = log[i][n])]_vars   \* PROPERTY
```

**3. RaftMongo L159 / L166 / L168:**
```tla
CommitPointMonotonic == [][\A i \in Server :
    \/ commitPoint'[i] = commitPoint[i]
    \/ commitPoint'[i].term > commitPoint[i].term
    \/ /\ commitPoint'[i].term = commitPoint[i].term
       /\ commitPoint'[i].index > commitPoint[i].index]_vars                   \* PROPERTY
```

**4. MongoStaticRaft L93:**
```tla
TermsOfEntriesGrowMonotonically ==
    \A s \in Server : \A i,j \in DOMAIN log[s] : (i <= j) => (log[s][i] <= log[s][j])
```

**5. MongoDynamicRaft L109:**
```tla
ConfigsNonempty == \A s \in Server : config[s] # {}
```

**6. KRaft L310** (bound-dependent: it needs MaxElections ≥ 3 to be killed):
```tla
LogMatching == \A i, j \in Server : \A n \in 1..Len(log[i]) :
    (n <= Len(log[j]) /\ log[i][n].epoch = log[j][n].epoch) =>
        SubSeq(log[i], 1, n) = SubSeq(log[j], 1, n)
```

**7. KafkaReplication L385.** This is upstream `LeaderInIsr`, guarded for the initial `leader = None`:
```tla
LeaderInIsrG == quorumState.leader # None => quorumState.leader \in quorumState.isr
```

**8. VSR L372:**
```tla
ViewOpUnique == \A r1, r2 \in replicas : \A n \in DOMAIN rep_log[r1] :
    (n \in DOMAIN rep_log[r2] /\ rep_log[r1][n].view_number = rep_log[r2][n].view_number)
        => rep_log[r1][n] = rep_log[r2][n]
```

**9. VSR L729:**
```tla
OpNumberMatchesLog == \A r \in replicas : rep_status[r] = Normal => rep_op_number[r] = Len(rep_log[r])
```

## Estimated class shares among expanding survivors

Shares are weighted by mutants and computed over the sampled mutants; n is sampled / total expanding.

| spec | n | GENUINE | SAFE-RELAX | EQUIV | MODEL-ART | UNCLEAR |
|---|---|---:|---:|---:|---:|---:|
| Raft | 6/6 | 100% | – | – | – | – |
| RaftMongo | 8/8 | 88% | 12% | – | – | – |
| MongoStaticRaft | 7/7 | 29% | 71% | – | – | – |
| MongoDynamicRaft | 14/14 | 14% | 36% | – | 21% | 29% |
| StandardRaft | 16/51 | 0% | 25% | 6% | 56% | 12% |
| KRaft | 12/78 | 17% | 25% | 8% | 50% | – |
| KafkaReplication | 18/18 (4 by reasoning) | 6% | 83% | – | 11% | – |
| VSR | 10/49 | 20% | 50% | – | – | 30% |

The KRaft and VSR samples were deliberately weighted toward the sites most likely to matter. If the reasoning-only KRaft sites are included (about 30 more mutants, almost all SAFE: lost witnesses or spurious-error paths), KRaft's overall split is roughly 5% GENUINE, 70% SAFE, 15% MODEL-ARTEFACT and 10% other.

## Side observations

- **Raft and RaftMongo** are the clearest oracle gaps. Their oracles have no log-matching or monotonicity property, so every survivor that changes behaviour is genuine.
- **StandardRaft, KRaft and Kafka:** most survivors are bound artefacts. The spec's own invariants catch them once there are 3–4 elections or 4 epochs.
- **VSR.** The original violates upstream's own `AcknowledgedWritesExistOnMajority`: a stale StartView makes a replica replace its log (the spec's comment at L773–775 notes the missing view check). That is presumably why only the weaker `AcknowledgedWriteNotLost` is in the oracle.
- **Kafka.** The original reaches an empty ISR when there is no leader (third branch of ControllerShrinkIsr), so `IsrNonempty` cannot be used as an oracle there.
- **Conservative calls.**
  - KRaft L697 (Figure-8 commit rule) is very likely unsafe, but I could not confirm it with TLC within budget, so it is labelled MODEL-ARTEFACT (argued).
  - VSR L412 and L703 and MongoDynamicRaft L65 and L117 are UNCLEAR rather than GENUINE.
