# Mutation-testing evaluation report

Run: `results/2026-11-02_eval`  
Specs: 37

Methodology and definitions: `EVALUATION.md`. Scores are killed / (killed + survived) unless stated; ERROR and TIMEOUT are never counted as kills except in the explicitly lenient / bound rows.

## 1. Outcome breakdown

| spec | mutants | safety | liveness | deadlock | assert | assumption | survived | timeout | stillborn | config | runtime | crash | baseline states |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| AbaAsynByz | 613 | 27 | 0 | 0 | 0 | 15 | 144 | 0 | 0 | 6 | 421 | 0 | 13633 |
| AcpSb | 308 | 8 | 0 | 0 | 0 | 0 | 230 | 0 | 0 | 6 | 64 | 0 | 54944 |
| AsyncTerminationDetection | 300 | 17 | 0 | 5 | 0 | 1 | 83 | 1 | 0 | 5 | 188 | 0 | 4097 |
| BcastByz | 235 | 27 | 0 | 0 | 0 | 13 | 152 | 4 | 0 | 4 | 35 | 0 | 45 |
| BcastFolklore | 215 | 11 | 0 | 6 | 0 | 12 | 116 | 0 | 0 | 6 | 64 | 0 | 2632 |
| Cf1sFolklore | 309 | 29 | 0 | 0 | 0 | 15 | 152 | 0 | 0 | 6 | 107 | 0 | 10016 |
| CrdbParallelCommits | 571 | 40 | 0 | 0 | 67 | 0 | 118 | 0 | 0 | 5 | 341 | 0 | 645391 |
| CrdbStoreLiveness | 336 | 31 | 0 | 0 | 19 | 1 | 94 | 10 | 0 | 4 | 177 | 0 | 11134 |
| DijkstraMutex | 192 | 13 | 0 | 15 | 0 | 0 | 47 | 0 | 0 | 6 | 111 | 0 | 660 |
| EWD840 | 167 | 36 | 0 | 0 | 0 | 1 | 67 | 0 | 0 | 6 | 57 | 0 | 1054 |
| Ewd998 | 456 | 70 | 0 | 0 | 0 | 1 | 65 | 2 | 0 | 6 | 312 | 0 | 2278 |
| Ewd998Chan | 193 | 35 | 0 | 0 | 0 | 1 | 49 | 3 | 0 | 6 | 99 | 0 | 7150 |
| Ewd998ChanID | 3119 | 9 | 0 | 0 | 0 | 3 | 311 | 2 | 0 | 6 | 2788 | 0 | 14 |
| FPaxos | 178 | 56 | 0 | 0 | 0 | 6 | 48 | 0 | 0 | 4 | 64 | 0 | 39937 |
| FastPaxos | 222 | 78 | 0 | 0 | 0 | 14 | 76 | 0 | 0 | 3 | 51 | 0 | 1597 |
| Huang | 116 | 9 | 0 | 0 | 0 | 1 | 44 | 2 | 0 | 3 | 57 | 0 | 308 |
| KRaft | 669 | 100 | 0 | 0 | 0 | 0 | 248 | 5 | 0 | 4 | 312 | 0 | 49535 |
| KVsnap | 106 | 18 | 0 | 0 | 0 | 0 | 18 | 2 | 0 | 5 | 63 | 0 | 2098 |
| KafkaReplication | 256 | 48 | 0 | 0 | 0 | 4 | 89 | 1 | 0 | 14 | 100 | 0 | 123311 |
| MongoDynamicRaft | 162 | 34 | 0 | 0 | 0 | 0 | 58 | 1 | 0 | 4 | 65 | 0 | 66259 |
| MongoStaticRaft | 226 | 66 | 0 | 0 | 0 | 0 | 57 | 1 | 0 | 4 | 98 | 0 | 31084 |
| MultiPaxos | 451 | 104 | 0 | 0 | 0 | 18 | 125 | 1 | 0 | 4 | 199 | 0 | 6332 |
| NbacgGuer01 | 318 | 32 | 0 | 0 | 0 | 0 | 176 | 0 | 0 | 6 | 104 | 0 | 24922 |
| Paxos | 210 | 80 | 0 | 0 | 0 | 18 | 50 | 0 | 0 | 3 | 59 | 0 | 1207 |
| Percolator | 295 | 103 | 0 | 0 | 0 | 3 | 47 | 0 | 0 | 4 | 138 | 0 | 60818 |
| Peterson | 141 | 46 | 0 | 9 | 0 | 0 | 15 | 0 | 0 | 4 | 67 | 0 | 42 |
| Raft | 122 | 9 | 0 | 0 | 0 | 0 | 49 | 1 | 0 | 4 | 59 | 0 | 2041 |
| RaftMongo | 183 | 37 | 0 | 0 | 0 | 0 | 71 | 1 | 0 | 4 | 70 | 0 | 38107 |
| SchedulingAllocator | 255 | 48 | 0 | 15 | 0 | 0 | 75 | 0 | 0 | 6 | 111 | 0 | 1690 |
| SimpleAllocator | 273 | 15 | 0 | 9 | 0 | 0 | 83 | 0 | 0 | 5 | 161 | 0 | 400 |
| SpanTree | 100 | 5 | 0 | 0 | 0 | 10 | 51 | 1 | 0 | 6 | 27 | 0 | 1236 |
| StandardRaft | 522 | 77 | 0 | 0 | 0 | 0 | 168 | 3 | 0 | 4 | 270 | 0 | 86637 |
| SwarmKit | 318 | 30 | 0 | 0 | 0 | 2 | 147 | 5 | 0 | 3 | 131 | 0 | 5190 |
| TCommit | 45 | 10 | 0 | 0 | 0 | 0 | 19 | 0 | 0 | 4 | 12 | 0 | 34 |
| TwoPhase | 99 | 9 | 0 | 12 | 0 | 0 | 25 | 0 | 0 | 4 | 49 | 0 | 288 |
| VSR | 669 | 23 | 0 | 0 | 0 | 0 | 221 | 74 | 0 | 0 | 351 | 0 | 79879 |
| ZenWithTerms | 471 | 139 | 0 | 0 | 13 | 0 | 119 | 0 | 0 | 0 | 200 | 0 | 128831 |
| **total** | 13421 | 1529 | 0 | 71 | 99 | 139 | 3707 | 120 | 0 | 174 | 7582 | 0 | |

## 2. Score ladder (%)

| spec | raw (engine; assumption kills counted) | strict (violations only) | covered (excl. dead + config regions) | lenient covered (runtime errors as kills) | timeout lower bound (covered) | timeout upper bound (covered) | behaviour region | behaviour, invariant-reachable (excl. state-equivalent + restricting) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| AbaAsynByz | 22.6 | 15.8 | 32.9 | 64.7 | 32.9 | 32.9 | 19.1 | 52.0 |
| AcpSb | 3.4 | 3.4 | 9.5 | 48.6 | 9.5 | 9.5 | 5.1 | 10.0 |
| AsyncTerminationDetection | 21.7 | 21.0 | 71.0 | 87.1 | 71.0 | 71.0 | 57.1 | 92.3 |
| BcastByz | 20.8 | 15.1 | 31.0 | 49.6 | 29.7 | 34.1 | 3.4 | 100.0 |
| BcastFolklore | 20.0 | 12.8 | 38.6 | 71.9 | 38.6 | 38.6 | 20.6 | 53.8 |
| Cf1sFolklore | 22.4 | 16.0 | 29.3 | 62.6 | 29.3 | 29.3 | 15.7 | 81.2 |
| CrdbParallelCommits | 47.6 | 47.6 | 48.9 | 79.9 | 48.9 | 48.9 | 45.7 | 78.4 |
| CrdbStoreLiveness | 35.2 | 34.7 | 35.7 | 71.4 | 33.3 | 40.0 | 27.1 | 64.4 |
| DijkstraMutex | 37.3 | 37.3 | 54.9 | 85.8 | 54.9 | 54.9 | 45.0 | 50.0 |
| EWD840 | 35.6 | 35.0 | 65.5 | 82.1 | 65.5 | 65.5 | 45.5 | 100.0 |
| Ewd998 | 52.2 | 51.9 | 73.7 | 86.7 | 73.7 | 73.7 | 45.5 | 93.8 |
| Ewd998Chan | 42.4 | 41.7 | 56.5 | 82.2 | 54.7 | 57.8 | 16.7 | 38.5 |
| Ewd998ChanID | 3.7 | 2.8 | 12.7 | 66.5 | 12.3 | 15.1 | 9.1 | 40.0 |
| FPaxos | 56.4 | 53.8 | 57.1 | 74.1 | 57.1 | 57.1 | 25.0 | 58.8 |
| FastPaxos | 54.8 | 50.6 | 55.3 | 66.5 | 55.3 | 55.3 | 33.3 | 77.1 |
| Huang | 18.5 | 17.0 | 37.5 | 80.5 | 36.0 | 40.0 | 7.1 | 50.0 |
| KRaft | 28.7 | 28.7 | 29.7 | 63.4 | 29.2 | 30.7 | 20.4 | 39.9 |
| KVsnap | 50.0 | 50.0 | 50.0 | 81.8 | 47.4 | 52.6 | 35.7 | 71.4 |
| KafkaReplication | 36.9 | 35.0 | 39.3 | 66.7 | 39.0 | 39.8 | 33.7 | 63.5 |
| MongoDynamicRaft | 37.0 | 37.0 | 44.7 | 67.4 | 44.7 | 44.7 | 35.9 | 62.2 |
| MongoStaticRaft | 53.7 | 53.7 | 56.9 | 76.4 | 56.9 | 56.9 | 40.3 | 81.6 |
| MultiPaxos | 49.4 | 45.4 | 47.9 | 72.2 | 47.7 | 48.2 | 19.2 | 34.2 |
| NbacgGuer01 | 15.4 | 15.4 | 37.6 | 70.1 | 37.6 | 37.6 | 20.9 | 37.8 |
| Paxos | 66.2 | 61.5 | 70.8 | 80.5 | 70.8 | 70.8 | 36.4 | 84.2 |
| Percolator | 69.3 | 68.7 | 68.7 | 83.7 | 68.7 | 68.7 | 45.6 | 89.7 |
| Peterson | 78.6 | 78.6 | 90.2 | 95.0 | 90.2 | 90.2 | 92.3 | 92.3 |
| Raft | 15.5 | 15.5 | 19.1 | 62.7 | 19.1 | 19.1 | 11.4 | 40.0 |
| RaftMongo | 34.3 | 34.3 | 46.8 | 70.6 | 46.8 | 46.8 | 40.7 | 75.0 |
| SchedulingAllocator | 45.7 | 45.7 | 70.8 | 81.9 | 70.8 | 70.8 | 52.8 | 100.0 |
| SimpleAllocator | 22.4 | 22.4 | 55.8 | 70.3 | 55.8 | 55.8 | 40.0 | 92.3 |
| SpanTree | 22.7 | 8.9 | 35.7 | 71.9 | 33.3 | 40.0 | 10.0 | 33.3 |
| StandardRaft | 31.4 | 31.4 | 32.9 | 68.7 | 32.5 | 33.8 | 20.4 | 39.8 |
| SwarmKit | 17.9 | 16.9 | 26.3 | 65.4 | 25.2 | 29.4 | 5.8 | 16.7 |
| TCommit | 34.5 | 34.5 | 50.0 | 68.8 | 50.0 | 50.0 | 30.8 | 100.0 |
| TwoPhase | 45.7 | 45.7 | 58.3 | 82.4 | 58.3 | 58.3 | 44.4 | 57.1 |
| VSR | 9.4 | 9.4 | 10.7 | 65.7 | 8.5 | 29.8 | 5.5 | 14.1 |
| ZenWithTerms | 56.1 | 56.1 | 58.9 | 75.9 | 58.9 | 58.9 | 38.6 | 56.0 |
| **pooled** | 33.1 | 31.4 | 44.2 | 72.1 | 43.1 | 45.5 | 26.7 | 55.6 |
| **median of specs** | 35.2 | 34.7 | 47.9 | 71.9 | 47.4 | 48.2 | 30.8 | 62.2 |

## 3. Survivor taxonomy

| spec | survived | dead | config | oracle_slack | state_equivalent | restricting | small_scope | expanding | unclassified | lost ≥1 goal | lost all goals |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| AbaAsynByz | 144 | 79 | 10 | 0 | 35 | 8 | 0 | 12 | 0 | 4 | 4 |
| AcpSb | 230 | 154 | 0 | 1 | 4 | 35 | 0 | 36 | 0 | 17 | 1 |
| AsyncTerminationDetection | 83 | 72 | 2 | 0 | 4 | 4 | 0 | 1 | 0 | 1 | 1 |
| BcastByz | 152 | 82 | 10 | 4 | 53 | 3 | 0 | 0 | 0 | n/a | n/a |
| BcastFolklore | 116 | 79 | 10 | 0 | 16 | 5 | 0 | 5 | 1 | 2 | 2 |
| Cf1sFolklore | 152 | 72 | 10 | 0 | 59 | 8 | 0 | 3 | 0 | n/a | n/a |
| CrdbParallelCommits | 118 | 3 | 3 | 4 | 42 | 41 | 0 | 25 | 0 | 10 | 0 |
| CrdbStoreLiveness | 94 | 0 | 4 | 12 | 35 | 27 | 0 | 16 | 0 | 22 | 10 |
| DijkstraMutex | 47 | 24 | 0 | 1 | 2 | 2 | 1 | 17 | 0 | 0 | 0 |
| EWD840 | 67 | 48 | 0 | 1 | 9 | 9 | 0 | 0 | 0 | 6 | 6 |
| Ewd998 | 65 | 30 | 10 | 7 | 10 | 7 | 1 | 0 | 0 | 8 | 8 |
| Ewd998Chan | 49 | 14 | 8 | 2 | 11 | 6 | 0 | 8 | 0 | 2 | 2 |
| Ewd998ChanID | 311 | 248 | 1 | 2 | 39 | 12 | 0 | 9 | 0 | 15 | 15 |
| FPaxos | 48 | 0 | 6 | 12 | 3 | 20 | 0 | 7 | 0 | 16 | 16 |
| FastPaxos | 76 | 0 | 13 | 9 | 9 | 37 | 2 | 6 | 0 | 13 | 13 |
| Huang | 44 | 27 | 2 | 2 | 6 | 6 | 0 | 1 | 0 | 8 | 1 |
| KRaft | 248 | 9 | 2 | 22 | 76 | 56 | 3 | 78 | 2 | 53 | 49 |
| KVsnap | 18 | 0 | 0 | 0 | 7 | 7 | 0 | 4 | 0 | 2 | 0 |
| KafkaReplication | 89 | 15 | 0 | 9 | 13 | 33 | 0 | 18 | 1 | 14 | 14 |
| MongoDynamicRaft | 58 | 10 | 6 | 1 | 1 | 26 | 0 | 14 | 0 | 25 | 25 |
| MongoStaticRaft | 57 | 1 | 6 | 4 | 1 | 38 | 0 | 7 | 0 | 31 | 31 |
| MultiPaxos | 125 | 4 | 8 | 8 | 15 | 42 | 8 | 40 | 0 | 51 | 44 |
| NbacgGuer01 | 176 | 123 | 0 | 0 | 20 | 10 | 0 | 23 | 0 | 4 | 0 |
| Paxos | 50 | 4 | 13 | 5 | 2 | 23 | 0 | 3 | 0 | 21 | 21 |
| Percolator | 47 | 0 | 0 | 16 | 10 | 18 | 0 | 3 | 0 | 12 | 8 |
| Peterson | 15 | 9 | 0 | 4 | 0 | 0 | 0 | 2 | 0 | 0 | 0 |
| Raft | 49 | 5 | 6 | 7 | 13 | 12 | 0 | 6 | 0 | 12 | 12 |
| RaftMongo | 71 | 23 | 6 | 7 | 7 | 20 | 0 | 8 | 0 | 11 | 11 |
| SchedulingAllocator | 75 | 49 | 0 | 1 | 17 | 8 | 0 | 0 | 0 | 7 | 7 |
| SimpleAllocator | 83 | 64 | 0 | 1 | 11 | 6 | 0 | 1 | 0 | 6 | 6 |
| SpanTree | 51 | 39 | 3 | 0 | 2 | 5 | 0 | 2 | 0 | 6 | 6 |
| StandardRaft | 168 | 9 | 2 | 13 | 36 | 52 | 1 | 50 | 5 | 40 | 39 |
| SwarmKit | 147 | 62 | 1 | 3 | 36 | 20 | 0 | 24 | 1 | 9 | 9 |
| TCommit | 19 | 9 | 0 | 1 | 2 | 7 | 0 | 0 | 0 | 5 | 0 |
| TwoPhase | 25 | 10 | 0 | 0 | 2 | 4 | 0 | 9 | 0 | 4 | 0 |
| VSR | 221 | 28 | 2 | 1 | 62 | 61 | 0 | 49 | 18 | 44 | 3 |
| ZenWithTerms | 119 | 0 | 13 | 25 | 0 | 41 | 0 | 9 | 31 | 24 | 19 |
| **total** | 3707 | 1405 | 157 | 185 | 670 | 719 | 16 | 496 | 59 | 505 | 383 |

Progress witnesses (corpus `witnesses`) are goals reachable in the unmutated spec; a survivor that can no longer reach one has lost protocol behaviour that no safety invariant can observe.

`state_equivalent` and `restricting` survivors cannot be killed by any state invariant (their reachable states are a subset of the original's); `expanding` survivors reach new states without violating an invariant and are the candidates for manual equivalence classification (`sample`). `unclassified` = follow-up pass not run or timed out.

## 4. Deduplication and subsumption (per-invariant kill vectors)

| spec | killed | kill vectors computed | killable | distinct kill vectors | subsuming | per-invariant subsuming score |
|---|---:|---:|---:|---:|---:|---|
| AbaAsynByz | 27 | 27 | 27 | 1 | 1 | TypeOK 100% |
| AcpSb | 8 | 8 | 8 | 1 | 1 | TypeInv 100% |
| AsyncTerminationDetection | 22 | 22 | 22 | 5 | 3 | <deadlock> 33%, Safe 33%, TypeOK 33% |
| BcastByz | 27 | 27 | 27 | 2 | 2 | FCConstraints 50%, TypeOK 50% |
| BcastFolklore | 17 | 17 | 17 | 2 | 2 | <deadlock> 50%, TypeOK 50% |
| Cf1sFolklore | 29 | 29 | 29 | 1 | 1 | TypeOK 100% |
| CrdbParallelCommits | 107 | 107 | 107 | 5 | 3 | <assert> 33%, AckImpliesCommit 33%, TypeInvariants 33% |
| CrdbStoreLiveness | 50 | 50 | 50 | 8 | 5 | <assert> 20%, CurrentEpochLeadsSupportedEpochsInvariant 20%, DurableSupportInvariant 20%, SupportProvidedLeadsSupportAssumedInvariant 20%, WithdrawnSupportMinimumEpochInvariant 20% |
| DijkstraMutex | 28 | 28 | 28 | 2 | 2 | <deadlock> 50%, MutualExclusion 50% |
| EWD840 | 36 | 36 | 36 | 2 | 2 | Inv 50%, TypeOK 50% |
| Ewd998 | 70 | 70 | 70 | 6 | 3 | Inv 33%, TerminationDetection 33%, TypeOK 33% |
| Ewd998Chan | 35 | 35 | 35 | 1 | 1 | TypeOK 100% |
| Ewd998ChanID | 9 | 9 | 9 | 1 | 1 | Max3TokenRounds 100% |
| FPaxos | 56 | 56 | 56 | 4 | 3 | SafeValue 33%, Safety 33%, TypeOK 33% |
| FastPaxos | 78 | 78 | 78 | 4 | 3 | FastConsistencyInv 33%, FastNontriviality 33%, FastTypeOK 33% |
| Huang | 9 | 9 | 9 | 1 | 1 | TypeOK 100% |
| KRaft | 100 | 100 | 100 | 11 | 5 | CommittedEntriesReachMajority 20%, LeaderHasAllAckedValues 20%, NeverTwoLeadersInSameEpoch 20%, NoIllegalState 20%, NoLogDivergence 20% |
| KVsnap | 18 | 18 | 18 | 2 | 2 | SnapshotIsolation 50%, TypeOK 50% |
| KafkaReplication | 48 | 48 | 48 | 3 | 2 | StrongIsr 50%, WeakIsr 50% |
| MongoDynamicRaft | 34 | 34 | 34 | 1 | 1 | OnePrimaryPerTerm 100% |
| MongoStaticRaft | 66 | 66 | 66 | 9 | 4 | LeaderCompleteness 25%, LogMatching 25%, OnePrimaryPerTerm 25%, StateMachineSafety 25% |
| MultiPaxos | 104 | 104 | 104 | 3 | 2 | Linearizability 50%, TypeOK 50% |
| NbacgGuer01 | 32 | 32 | 32 | 1 | 1 | TypeOK 100% |
| Paxos | 80 | 80 | 80 | 4 | 3 | PaxosConsistencyInv 33%, PaxosNontriviality 33%, PaxosTypeOK 33% |
| Percolator | 103 | 103 | 103 | 14 | 6 | AbortedConsistency 17%, CommittedConsistency 17%, LockConsistency 17%, SnapshotIsolation 17%, TypeInvariant 17%, WriteConsistency 17% |
| Peterson | 55 | 55 | 55 | 4 | 3 | <deadlock> 33%, Inv 33%, TypeOK 33% |
| Raft | 9 | 9 | 9 | 1 | 1 | NeverRollbackCommitted 100% |
| RaftMongo | 37 | 37 | 37 | 3 | 2 | NeverRollbackBeforeCommitPoint 50%, NeverRollbackCommitted 50% |
| SchedulingAllocator | 63 | 63 | 63 | 6 | 4 | <deadlock> 25%, AllocatorInvariant 25%, ResourceMutex 25%, TypeInvariant 25% |
| SimpleAllocator | 24 | 24 | 24 | 4 | 3 | <deadlock> 33%, ResourceMutex 33%, TypeInvariant 33% |
| SpanTree | 5 | 5 | 5 | 1 | 1 | TypeOK 100% |
| StandardRaft | 77 | 77 | 77 | 6 | 3 | CommittedEntriesReachMajority 33%, LeaderHasAllAckedValues 33%, NoLogDivergence 33% |
| SwarmKit | 30 | 30 | 30 | 2 | 2 | Inv 50%, TypeOK 50% |
| TCommit | 10 | 10 | 10 | 2 | 2 | TCConsistent 50%, TCTypeOK 50% |
| TwoPhase | 21 | 21 | 21 | 2 | 2 | <deadlock> 50%, TPTypeOK 50% |
| VSR | 23 | 23 | 23 | 1 | 1 | AcknowledgedWriteNotLost 100% |
| ZenWithTerms | 152 | 72 | 72 | 21 | 11 | <assert> 9%, CommitHasQuorumVsPreviousCommittedConfiguration 9%, CommittedValuesDescendantsFromCommittedValues 9%, CommittedValuesDescendantsFromInitialValue 9%, DescendantRelationIsStrictlyOrdered 9%, DescendantRelationIsTransitive 9%, LogMatching 9%, NewerOpsBasedOnOlderCommittedOps 9%, OneMasterPerTerm 9%, P2bInvariant 9%, SingleNodeInvariant 9% |

Kill vectors come from one TLC `-continue` run per killed mutant (every violated invariant is recorded); under a per-spec budget they are computed for a seeded random sample of the killed mutants (`kill vectors computed`). `killable` excludes vectors that stayed empty (e.g. the -continue run timed out before a violation).

## 5. Per-operator (all specs)

| operator | generated | stillborn | runtime | config | assumption | timeout | dead_region | killed | survived | subsuming | strict score |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| COI(P→~P) | 3944 | 0 | 1909 | 56 | 80 | 24 | 391 | 669 | 1206 | 48 | 35.7 |
| LVR(n→n+1) | 2929 | 0 | 2929 | 0 | 0 | 0 | 2308 | 0 | 0 | 0 | n/a |
| LVR(n→n-1) | 1688 | 0 | 1688 | 0 | 0 | 0 | 1357 | 0 | 0 | 0 | n/a |
| ROR(=→/=) | 1662 | 0 | 826 | 0 | 1 | 25 | 167 | 287 | 523 | 1 | 35.4 |
| LVR(FALSE→TRUE) | 332 | 0 | 2 | 0 | 0 | 1 | 258 | 19 | 310 | 1 | 5.8 |
| QOR(\E→\A, bounded) | 328 | 0 | 73 | 0 | 0 | 3 | 34 | 38 | 214 | 0 | 15.1 |
| ROR(\in→\notin) | 264 | 0 | 33 | 0 | 25 | 4 | 31 | 135 | 67 | 1 | 66.8 |
| QOR(\A→\E, bounded) | 261 | 0 | 2 | 0 | 0 | 10 | 82 | 53 | 196 | 1 | 21.3 |
| COR(\land→=>) | 166 | 0 | 17 | 48 | 0 | 3 | 30 | 26 | 72 | 0 | 26.5 |
| AOR(+→-) | 138 | 0 | 17 | 0 | 0 | 10 | 6 | 53 | 58 | 16 | 47.7 |
| ROR(/=→=) | 126 | 0 | 6 | 0 | 6 | 2 | 25 | 37 | 75 | 0 | 33.0 |
| SOR(\union→\intersect) | 108 | 0 | 1 | 0 | 0 | 2 | 7 | 46 | 59 | 0 | 43.8 |
| SOR(\union→\) | 108 | 0 | 1 | 0 | 0 | 2 | 7 | 44 | 61 | 0 | 41.9 |
| TOR([]→<>) | 107 | 0 | 0 | 35 | 0 | 2 | 72 | 0 | 70 | 0 | 0.0 |
| TOD([]→drop) | 107 | 0 | 0 | 35 | 0 | 1 | 72 | 0 | 71 | 0 | 0.0 |
| ROR(>→\geq) | 106 | 0 | 12 | 0 | 0 | 6 | 3 | 20 | 68 | 0 | 22.7 |
| COR(=>→\land) | 105 | 0 | 0 | 0 | 0 | 0 | 57 | 44 | 61 | 0 | 41.9 |
| COR(=>→\lor) | 105 | 0 | 12 | 0 | 0 | 0 | 57 | 32 | 61 | 0 | 34.4 |
| LVR(TRUE→FALSE) | 94 | 0 | 2 | 0 | 0 | 2 | 9 | 19 | 71 | 2 | 21.1 |
| COD(~→drop) | 87 | 0 | 4 | 0 | 0 | 3 | 17 | 33 | 47 | 13 | 41.2 |
| ROR(<→\leq) | 84 | 0 | 2 | 0 | 0 | 1 | 3 | 17 | 64 | 0 | 21.0 |
| ROR(<→>) | 84 | 0 | 4 | 0 | 2 | 3 | 3 | 25 | 50 | 1 | 33.3 |
| ROR(\leq→<) | 71 | 0 | 7 | 0 | 1 | 2 | 3 | 14 | 47 | 0 | 23.0 |
| ROR(\leq→\geq) | 71 | 0 | 9 | 0 | 0 | 2 | 3 | 21 | 39 | 0 | 35.0 |
| ROR(\geq→>) | 70 | 0 | 3 | 0 | 5 | 0 | 5 | 9 | 53 | 0 | 14.5 |
| AOR(-→+) | 68 | 0 | 15 | 0 | 0 | 7 | 2 | 17 | 29 | 7 | 37.0 |
| TOR(<>→[]) | 35 | 0 | 0 | 0 | 0 | 0 | 35 | 0 | 35 | 0 | 0.0 |
| TOD(<>→drop) | 35 | 0 | 0 | 0 | 0 | 1 | 35 | 0 | 34 | 0 | 0.0 |
| ROR(\subseteq→\in) | 25 | 0 | 8 | 0 | 6 | 0 | 1 | 10 | 1 | 0 | 90.9 |
| ROR(\notin→\in) | 21 | 0 | 0 | 0 | 5 | 1 | 2 | 2 | 13 | 0 | 13.3 |
| AOR(*→+) | 16 | 0 | 0 | 0 | 2 | 0 | 0 | 5 | 9 | 3 | 35.7 |
| AOR(*→\div) | 16 | 0 | 0 | 0 | 0 | 0 | 0 | 3 | 13 | 0 | 18.8 |
| SOR(\intersect→\union) | 14 | 0 | 0 | 0 | 0 | 0 | 0 | 7 | 7 | 0 | 50.0 |
| SOR(\intersect→\) | 14 | 0 | 0 | 0 | 4 | 0 | 0 | 9 | 1 | 0 | 90.0 |
| AOR(\div→*) | 12 | 0 | 0 | 0 | 2 | 1 | 1 | 3 | 6 | 1 | 33.3 |
| AOR(\div→%) | 12 | 0 | 0 | 0 | 0 | 2 | 1 | 1 | 9 | 0 | 10.0 |
| COR(\equiv→=>) | 4 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 4 | 0 | 0.0 |
| SEQ(Head→Tail) | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 | 50.0 |
| SEQ(Tail→Head) | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0.0 |
| AOR(%→\div) | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0.0 |

(`killed` = violation kills only; `dead_region` mutants are also counted in their outcome column.)

## 6. Follow-up passes present

| spec | state diff | witness | larger bound | kill vectors | symmetry |
|---|---|---|---|---|---|
| AbaAsynByz | True | True | True | True | False |
| AcpSb | True | True | True | True | False |
| AsyncTerminationDetection | True | True | True | True | False |
| BcastByz | True | False | False | True | False |
| BcastFolklore | True | True | True | True | False |
| Cf1sFolklore | True | False | True | True | False |
| CrdbParallelCommits | True | True | False | True | True |
| CrdbStoreLiveness | True | True | True | True | True |
| DijkstraMutex | True | True | True | True | False |
| EWD840 | True | True | True | True | False |
| Ewd998 | True | True | True | True | False |
| Ewd998Chan | True | True | False | True | False |
| Ewd998ChanID | True | True | False | True | False |
| FPaxos | True | True | True | True | False |
| FastPaxos | True | True | True | True | True |
| Huang | True | True | True | True | False |
| KRaft | True | True | True | True | True |
| KVsnap | True | True | True | True | False |
| KafkaReplication | True | True | True | True | True |
| MongoDynamicRaft | True | True | True | True | False |
| MongoStaticRaft | True | True | True | True | False |
| MultiPaxos | True | True | True | True | True |
| NbacgGuer01 | True | True | True | True | False |
| Paxos | True | True | False | True | True |
| Percolator | True | True | True | True | True |
| Peterson | True | True | False | True | False |
| Raft | True | True | True | True | False |
| RaftMongo | True | True | False | True | False |
| SchedulingAllocator | True | True | True | True | False |
| SimpleAllocator | True | True | True | True | False |
| SpanTree | True | True | True | True | False |
| StandardRaft | True | True | True | True | True |
| SwarmKit | True | True | True | True | False |
| TCommit | True | True | True | True | False |
| TwoPhase | True | True | True | True | False |
| VSR | True | True | False | True | True |
| ZenWithTerms | True | True | False | True | True |
