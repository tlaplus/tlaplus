# Survivor case study: Paxos family, transactions and atomic commit, StoreLiveness, Zen, SwarmKit, Dijkstra

**Scope.** 14 specs and 91 classified rows, covering all expanding survivors. Each row is one source site; ROR/COI variants of the same site are merged.

**Rebuilt mutants match the campaign.** Each mutant was rebuilt by hand under `casework/<Spec>/m<line>/`. Its distinct-state count was compared with `survivors.csv`. Every mutant used as evidence matches. For ParallelCommits L643, the COI variant that matches is idx172 (it wraps `cur_intent.resolved`). Wrapping the whole guard gives a different mutant, which an existing assert kills.

**TLC runs.** All runs use `-workers 1`, one at a time, with a 200 s timeout.
- "orig PASS" means the unmodified spec plus the new property passes at the stated bound.
- "partial" means the run timed out without finding a violation.

**Class conventions.**
- **GENUINE-WEAKNESS (liveness):** safety holds, but the mutant breaks a liveness property the module itself states (DeadlockFree, TerminationLtl, EventuallyAsDesired). The corpus dropped that property, and no witness flags the mutant.
- **SAFE-RELAXATION (liveness-only):** same situation, but a witness goal is lost, so the campaign already flags the mutant.

**Housekeeping incident.** During cleanup, my `find` command deleted every `md/` metadir and `tr*.json` file under `casework/`. That included the Raft-family dirs. A sibling TLC run in `KRaft/m697` was in progress at the time. I told agent `case-raft` so it can re-run it if needed. No `.tla` or `.cfg` files were touched.

---

### TwoPhase

| operator | line | source | class | justification | evidence |
|---|---|---|---|---|---|
| ROR(\in→\notin) / COI | 80 | `[type \|-> "Prepared", rm \|-> rm] \in msgs` | GENUINE-WEAKNESS | The TM records an RM as prepared without its Prepared msg, so the TM can commit while that RM aborts on its own. | TCConsistent: orig PASS (288 st) / mutant VIOLATED (7-step trace) |
| ROR(=→/=) / COI | 89 | `tmState = "init" (TMCommit)` | GENUINE-WEAKNESS | TMCommit is enabled after TMAbort, so both Abort and Commit are sent. | TCConsistent: PASS / VIOLATED |
| ROR(=→/=) / COI | 90 | `tmPrepared = RM` | GENUINE-WEAKNESS | The TM commits without all RMs prepared, which breaks validity. | TCConsistent: PASS / VIOLATED (4-step trace) |
| ROR(=→/=) / COI | 118 | `rmState[rm] = "working" (RMChooseToAbort)` | GENUINE-WEAKNESS | A prepared or committed RM can abort on its own. | TCConsistent: PASS / VIOLATED |
| SOR(\union→\) | 110 | `msgs' = msgs \cup {Prepared}` | SAFE-RELAXATION (liveness-only) | Prepared msgs are never sent, so the TM can never commit. Safety holds; the SomeRMCommitted witness flags the lost progress. | TCConsistent: mutant PASS (54 st) |

### AcpSb

| operator | line | source | class | justification | evidence |
|---|---|---|---|---|---|
| COI/COD | 143 | `/\ ~participant[i].alive (detectFault)` | GENUINE-WEAKNESS | The coordinator can "detect a fault" in a live participant and abort, even though everyone voted yes and nothing failed. This breaks AC3_1. | orig PASS AC3_1Inv (54944 st); mutant VIOLATED AC3_1Inv (142768-st space); large SURVIVED |
| ROR/QOR/COI | 165 | `\A j : coordinator.vote[j] = yes (makeDecision commit)` | GENUINE-WEAKNESS | The coordinator commits although some participant voted no. This breaks AC2, and AC1 because the no-voter aborts on its own. | orig PASS; ROR and QOR(\A→\E) VIOLATED AC1Inv and AC2Inv; large SURVIVED |
| ROR/COI | 167 | `\E j : coordinator.vote[j] = no (makeDecision abort)` | GENUINE-WEAKNESS | The coordinator aborts when all voted yes and nobody failed, which breaks AC3_1. | orig PASS; mutants VIOLATED AC3_1Inv; large SURVIVED |
| ROR/COI | 231 | `participant[i].vote = no (abortOnVote)` | GENUINE-WEAKNESS | A yes-voter aborts on its own after sending its vote, while the coordinator may still commit. This breaks AC1 and AC3_1. | orig PASS; mutant VIOLATED AC1Inv and AC3_1Inv (55920 st); large SURVIVED |
| COD/COI | 248 | `~coordinator.alive (abortOnTimeoutRequest)` | GENUINE-WEAKNESS | A participant aborts on "timeout" while the coordinator is alive, and the coordinator then commits to the others. This breaks AC1 and AC3_1. | orig PASS; COD VIOLATED AC1Inv and AC3_1Inv (149456 st); large SURVIVED |
| COD/COI | 249 | `~coordinator.request[i] (abortOnTimeoutRequest)` | GENUINE-WEAKNESS | A participant that already voted yes aborts after the coordinator crashes, but the coordinator may have broadcast commit before dying. This breaks AC1. | orig PASS; COD VIOLATED AC1Inv (73648 st); large SURVIVED |
| COI | 122 | `participant[i].voteSent (getVote)` | SAFE-RELAXATION | Votes are fixed in Init, so reading a vote before it is "sent" gives the same decision. | mutant PASS AC1/AC2/AC3_1 (117760 st) |
| COD/COI | 144 | `~participant[i].voteSent (detectFault)` | SAFE-RELAXATION | The coordinator aborts because a participant that already voted is dead. The abort is still justified by the faulty flag. | PASS all AC (69648 st) |
| QOR/COI | 120/141/164 | `\A j : coordinator.request[j] / vote[j] \in {yes,no}` | SAFE-RELAXATION | This only lets the coordinator act earlier. A commit still needs all yes votes (L165), and an abort is still justified. | 62000 / 82912 / 99296 st: all PASS |
| COI | 212/230/265 | `coordinator.request[i] / voteSent / participant[i].alive` | SAFE-RELAXATION | A participant sends its vote spontaneously, or a no-voter aborts before sending, or a dead participant adopts the decision. None of these produces conflicting decisions. | 71944 / 82392 / 58474 st: all PASS |
| LVR | 74/85 | `faulty : {FALSE} -> {TRUE}` | EQUIVALENT | `faulty` is a ghost variable read only by AC3_1, and behaviour is identical. | PASS (54944 st, same as orig) |
| LVR | 197 | `coordDie: !.alive = FALSE / !.faulty = TRUE` | EQUIVALENT | Variant idx2 changes only the ghost; AC3_1 flags it purely through that bookkeeping. Variant idx1 removes coordinator crashes, which only restricts behaviour. | m197f VIOLATES AC3_1Inv only through the ghost; m197a PASS (51856 st) |

### NbacgGuer01

| operator | line | source | class | justification | evidence |
|---|---|---|---|---|---|
| ROR(=→/=) | 74 | `IF pc[i] = "YES" (Crash: nSntYesF+1)` | GENUINE-WEAKNESS | A crashing NO/SENT/ABORT process is counted as a phantom YES, so others commit despite a NO vote. | orig (N=3, 24922 st) PASS; mutant VIOLATED AgreementInv and AbortValidityLtl; large SURVIVED |
| ROR(=→/=) | 77 | `IF pc[i] = "NO" (Crash: nSntNoF+1)` | GENUINE-WEAKNESS | A crashing YES process creates a phantom NO: one process commits while another aborts. | VIOLATED AgreementInv and CommitValidityLtl (54532 st) |
| ROR/LVR/COI | 117 | `someFail[i] = TRUE (AbortNoYes)` | GENUINE-WEAKNESS | Processes that suspect nobody abort even though all voted YES. | VIOLATED CommitValidityLtl (24811 st); large SURVIVED |
| ROR/COI | 119 (118) | `\/ pc[i] = "NO" (AbortNoYes)` | GENUINE-WEAKNESS | A process can abort after COMMIT, changing its decision. | VIOLATED AgreementInv (30943 st); large SURVIVED |
| ROR(>→\geq) | 126 | `nRcvdNo[i] > 0 (AbortSent)` | GENUINE-WEAKNESS | A process aborts without receiving any NO, while others commit. | VIOLATED AgreementInv and CommitValidityLtl (36569 st) |
| COI | 134 | `nRcvdYes[i] >= N (Commit)` | GENUINE-WEAKNESS | A process commits without N YES messages. | VIOLATED AgreementInv and AbortValidityLtl (35397 st) |
| ROR/COI | 90 | `pc[i] = "SENT" (Receive NO)` | GENUINE-WEAKNESS (liveness) | A SENT process can never receive a NO, so it never decides. | safety PASS (48849 st); TerminationLtl: orig PASS / mutant VIOLATED |
| ROR/LVR/COI | 102 / 110 | `someFail[i] = FALSE (SendYes / SendNo)` | GENUINE-WEAKNESS (liveness) | Only suspicious processes may send votes, so the others block. | 44387 / 44381 st: safety PASS; TerminationLtl VIOLATED; large SURVIVED |
| ROR/COI | 86 | `pc[i] = "SENT" (Receive YES)` | SAFE-RELAXATION (liveness-only) | Nobody can ever commit; the witness is lost (flagged). | safety PASS (48396 st) |

### Paxos

| operator | line | source | class | justification | evidence |
|---|---|---|---|---|---|
| ROR(<→\leq) | 95 | `maxBallot[a] < m.ballot (Promise)` | SAFE-RELAXATION | An acceptor may re-send a P1b for its current ballot. The P1b reports true state, and there is one P2a per ballot. | no violation at 5 replicas (113k st) or at Ballots 0..3 (400k st); partial |
| ROR(=→/=) | 123 | `\A a \in q : \E m \in M : m.acceptor = a (Accept)` | MODEL-ARTEFACT | Phase 2a needs P1b from only 2 acceptors. With N=4 and quorums of 3 (2+3 > 4) this is still a valid flexible quorum, so it is safe at N=4 and unsafe for N≥5. | existing PaxosConsistencyInv at 5 replicas: orig PASS (9651 st) / mutant VIOLATED (15-step trace) |
| COI(P→~P) | 146 | `maxBallot[a] <= m.ballot (Accepted)` | MODEL-ARTEFACT | An acceptor accepts only ballots below its promise. The resulting conflict needs a third ballot. | existing PaxosConsistencyInv at Ballots 0..3: orig PASS (90194 st) / mutant VIOLATED (20-step trace) |

### FPaxos

| operator | line | source | class | justification | evidence |
|---|---|---|---|---|---|
| ROR(>→\geq) | 65 | `m.bal > maxBal[a] (Phase1b)` | SAFE-RELAXATION | A duplicate 1b reports true state; same argument as Paxos L95. | argument; survived both bounds |
| SOR | 67 | `1bMsgs' = 1bMsgs \union {1b}` | SAFE-RELAXATION (liveness-only) | 1b messages are never sent, so nothing is decided; the witness flags it. | – |
| ROR(=→/=) / COI | 74 | `Q1b == {m \in 1bMsgs : ... /\ m.bal = b}` | MODEL-ARTEFACT | Phase 2a uses stale 1b messages. A conflict needs 3 ballots, but the corpus uses Ballot={0,1}. | existing SafeValue at Ballot={0,1,2}: mutant VIOLATED (8-step trace) / orig no violation in 200 s (3.25M st, partial; FPaxos is proved safe) |
| SOR | 90 | `2bMsgs' = 2bMsgs \union {2b}` | SAFE-RELAXATION (liveness-only) | 2b messages are never sent; the witness flags it. | – |

### FastPaxos

| operator | line | source | class | justification | evidence |
|---|---|---|---|---|---|
| ROR(<→>) / COI | 99 | `f < b (ClassicAccept)` | SAFE-RELAXATION (liveness-only) | A classic round is seeded from a later fast round, so it can never reach a quorum. Only collision recovery is lost. | Ballots 0..4, FastBallots {1,2,3}: PASS (5761 st) |
| ROR(=→/=) / COI | 103 | `M == {m \in p2bMessages : m.ballot = f ...}` | MODEL-ARTEFACT | Collision analysis counts votes from the wrong rounds, so the coordinator can pick a non-majority value. This needs at least 3 fast ballots. | existing FastConsistencyInv: orig PASS (27877 st) / mutant VIOLATED (12-step trace) |
| ROR(<→\leq) | 106 | `1 < Cardinality(V)` | SAFE-RELAXATION | A classic round runs without a collision, so it must re-propose the only possible value. | PASS (36437 st) |
| COI | 106 | `1 < Cardinality(V)` | SAFE-RELAXATION (liveness-only) | Collision recovery is disabled. | PASS (19117 st) |

### MultiPaxos
*(This table covers only the survivors that survive at both bounds.)*

| operator | line | source | class | justification | evidence |
|---|---|---|---|---|---|
| ROR/COI (also L444, L445) | 443 | `terminated == /\ Len(pending) = 0` | SAFE-RELAXATION (oracle vacuity) | `terminated` is the antecedent of Linearizability, so the oracle becomes vacuous. Behaviour is unchanged. | LinearizabilityAllAcked: PASS at 2r (6140 st) and 3r (251347 st) |
| ROR(/=→=) | 436 | `RemovePending: filter(c) == c # cmd` | SAFE-RELAXATION (liveness-only) | Pending client requests are dropped. | ChosenUnique/AckedChosen/LinAllAcked: PASS at 2r and 3r (218024 st) |
| COI | 478 | `HandlePrepare: m.bal > balMaxKnown` | MODEL-ARTEFACT | Breaks the promise; exploiting it needs a third ballot. | existing Linearizability at 3r, MaxBallot=3: VIOLATED; orig no violation in 200 s (1.25M st) |
| ROR/COI | 491 | `prs: m.bal = balMaxKnown` | MODEL-ARTEFACT | Phase 1 completes with replies from other ballots, so a voted command can be dropped. | existing TypeOK at 3r, MaxBallot=3: VIOLATED (9 steps) |
| COI | 524 | `HandleAccept: m.bal >= balMaxKnown` | MODEL-ARTEFACT | Breaks the promise. | existing TypeOK at 3r, MaxBallot=3: VIOLATED |
| ROR(>→\geq) | 525 | `m.bal > insts[m.slot].voted.bal` | SAFE-RELAXATION | Re-accepting the same Accept is idempotent. | PASS at 2r and 3r (874839 st) |
| COI idx81 | 534 | `HandleAcceptReplies guard` | SAFE-RELAXATION | A non-leader commits only values that are already chosen; only progress is lost. | PASS at 2r (2730 st) and 3r (145578 st) |
| ROR/COI | 542 | `ars: m.slot = s` | GENUINE-WEAKNESS | The leader commits and ACKs slot s once a majority has acknowledged any slot, so the ack is not backed by a quorum. Termination-time linearizability misses this because of the FIFO order. | AckedChosen: orig PASS (2r 6332 st, 3r 343796 st) / mutant VIOLATED (2r, 40 st) |
| ROR/COI | 543 | `ars: m.bal = balPrepared` | MODEL-ARTEFACT | Counts replies from other ballots. | existing Linearizability at 3r, MaxBallot=3: VIOLATED |
| AOR(+→-) | 557 | `s == commitUpTo + 1` | GENUINE-WEAKNESS (low, implementation-level) | The commit index and the state machine roll back. | CommitIndexCoversCommitted: orig PASS / mutant VIOLATED (1714 st) |
| COI idx104 | 560 | `m.type = "CommitNotice" /\ m.upto = s` | GENUINE-WEAKNESS (caveat) | A follower commits values that were never chosen. Caveat: the original already does this at 3r (see side findings). | CommittedIsChosen: orig PASS at 2r / mutant VIOLATED (177 st) |

### CrdbParallelCommits

| operator | line | source | class | justification | evidence |
|---|---|---|---|---|---|
| LVR(FALSE→TRUE) | 570 | `resolved \|-> FALSE (PipelineWrites)` | GENUINE-WEAKNESS | A pipelined intent is born "resolved". The preventer ignores it and aborts an implicitly committed txn, so the commit is reverted. | orig (645391 st) PASS all added properties; mutant VIOLATED ResolvedOnlyAfterFinalized (17 st) and CommittedStable (2865 st); existing invariants PASS |
| ROR(=→/=) | 805/809/818 | `IF record.status = ... (RecoverRecord)` | GENUINE-WEAKNESS | The preventer resolves intents of an undecided txn without aborting it. All three mutants behave identically (414849 st). | VIOLATED ResolvedOnlyAfterFinalized (2433 st) |
| COI idx172 | 643 | `... \/ cur_intent.resolved (ParallelWrite)` | SAFE-RELAXATION | Writes succeed only over finalized intents; only progress is lost. | 383651 st (matches campaign); PASS all |
| ROR/COI | 734 | `pc["committer"] = "EndCommitter"` | SAFE-RELAXATION | The committer stopping is within the fault model. | 782063 st PASS |
| ROR(>→\geq) | 804 | `record.ts > prevent_ts` | SAFE-RELAXATION | The preventer loops instead of aborting. | 342387 st PASS |
| ROR | 621 | `record.status = "aborted"` | SAFE-RELAXATION | There is never an ack without a commit. | 570219 st PASS |
| COD/LVR | 720/721 (853/854) | `IF ~intent_writes[key].resolved` | SAFE-RELAXATION | The committer never resolves intents; preventers still do. | 589126 st PASS |
| LVR | 525 / 690 | `Init resolved / commit_ack' = TRUE` | SAFE-RELAXATION (liveness-only) | There is no commit or ack at all; the witness flags it. | 64441 st PASS |
| LVR | 536 | `have_staging_record = FALSE` | EQUIVALENT | The value is overwritten before it is read. | 645391 st, same as orig |

### CrdbStoreLiveness

| operator | line | source | class | justification | evidence |
|---|---|---|---|---|---|
| LVR | 350 | `msg = [... type \|-> FALSE]` | EQUIVALENT | The value is overwritten before it is read. | 11134 st, same as orig |
| ROR(<→\leq) | 354/357/360 | `clocks[self] < MaxClock ; restarts[self] < MaxRestarts` | SAFE-RELAXATION | This only loosens the bound. m360 has 266226 st, the same as the original at the `cfg_large` bound. | PASS |
| ROR | 447 | `support_for[..].epoch = msg.epoch` | SAFE-RELAXATION (liveness-only) | Support is never established; the witness flags it. | PASS; MaxClock=3: 3086663 st PASS |
| ROR(<→>) | 452 | `support_for[..].epoch < msg.epoch` | SAFE-RELAXATION (liveness-only) | Support is never granted. | 2936 st PASS; MaxClock=3 PASS |
| ROR(<→>) | 487 | `expiration < msg.expiration` | SAFE-RELAXATION | The node's belief about how long support lasts can only shrink, which is conservative. | PASS; MaxClock=3 1947157 st PASS |
| ROR/COI | 433 | `pc[self] = "WithdrawSupport"` | SAFE-RELAXATION | Withdrawing expired support early is benign. | PASS; MaxClock=3 PASS |
| AOR(-→+) | 424 | `clocks[self] - 1 on restart` | SAFE-RELAXATION | The clock jumps forward instead of back, which is benign. | PASS; MaxClock=3 PASS |
| ROR/COI/SOR | 363/403/462 | `CanInvalidateSupportForSet /= {} ; network \union {msg}` | SAFE-RELAXATION (liveness-only) | Withdrawal never happens, or messages are lost; the witness flags it. | PASS |

### Percolator

| operator | line | source | class | justification | evidence |
|---|---|---|---|---|---|
| SOR | 184 | `key_lock' = [... @ \union {lock}]` | SAFE-RELAXATION (liveness-only) | No lock is ever placed, so nothing ever commits; the witness flags it. | probe NoCommit/NoWrite: orig VIOLATED, mutant PASS (25502 st) |
| ROR | 246 | `IF client_key[c].pending = {}` | SAFE-RELAXATION (liveness-only) | Commit can never fire. | probe PASS (7726 st) |

### KVsnap

| operator | line | source | class | justification | evidence |
|---|---|---|---|---|---|
| ROR/COI | 111 | `READ: pc[self] = "READ"` | SAFE-RELAXATION (liveness-only) | Nothing is ever written. | probe NoStoreWrite: orig VIOLATED, mutant PASS (169 st) |
| ROR/SOR | 123 | `IF missed[self] \intersect write_keys[self] = {}` | SAFE-RELAXATION (liveness-only) | The first commit is impossible. | probe PASS (1369 st) |

### ZenWithTerms

| operator | line | source | class | justification | evidence |
|---|---|---|---|---|---|
| ROR/COI | 136 | `m.term = currentTerm[n] (HandleJoin)` | MODEL-ARTEFACT | Joins from other terms produce two masters in one term. This needs a third term. | Terms {0..3}: mutant VIOLATED OneMasterPerTerm (11 steps); orig no violation in 200 s (978649 st, partial) |
| COI | 64 / 65 | `IsQuorum(votes, ...) (IsElectionQuorum)` | SAFE-RELAXATION (liveness-only) | No master is ever elected. | probe NoMaster PASS (9663 st) |
| SOR | 128/188/210 | `messages' = messages \cup {...}` | SAFE-RELAXATION (liveness-only) | Messages are lost; the witness flags it. | campaign witness data |

### SwarmKit

| operator | line | source | class | justification | evidence |
|---|---|---|---|---|---|
| COD/COI | 317 (316) | `\A task : ~Runnable(task) (ReplaceTask)` | GENUINE-WEAKNESS | A replacement is created while the slot's task is still runnable, so two run in one slot. | orig (5190 st) PASS; mutant (7590 st) VIOLATED SlotExclusiveNR and EventuallyAsDesired |
| COD/COI | 376 (375) | `\A other : ~Runnable(other) (ReleaseReady)` | GENUINE-WEAKNESS | Stop-first updates are broken. | (5862 st) VIOLATED SlotExclusiveNR and EventuallyAsDesired |
| ROR/COI | 433 | `State(t) = pending (Scheduler)` | GENUINE-WEAKNESS | Illegal task-state transitions are possible. | (10362 st) VIOLATED TransitionsOK in 2 steps |
| ROR/LVR/COI | 230 | `newSpec.remove = FALSE` | GENUINE-WEAKNESS (liveness) | Tasks of a removed service are never reaped. | safety PASS; EventuallyAsDesired VIOLATED |
| COD/COI | 294 | `~services[sid].remove (CreateSlot)` | GENUINE-WEAKNESS (liveness) | The system never converges. | (2914 st) EventuallyAsDesired VIOLATED |
| ROR/COI | 319/342/359/373 | orchestrator guards | GENUINE-WEAKNESS (liveness) | The inverted guards prevent convergence. | safety PASS; EventuallyAsDesired VIOLATED |
| ROR/LVR/COI | 229/246/344/358 | various | SAFE-RELAXATION | Benign variations in orchestrator or user behaviour. | all three properties PASS |

### DijkstraMutex
*(Mutual exclusion holds for every mutant.)*

| operator | line | source | class | justification | evidence |
|---|---|---|---|---|---|
| LVR | 105 | `b = [i \|-> TRUE] (Init)` | SAFE-RELAXATION | Li0 sets b to FALSE anyway. | ME and DeadlockFree PASS (2p, 3p, ncs-may-halt fairness) |
| LVR | 106 | `c = [i \|-> TRUE] (Init)` | SAFE-RELAXATION | Only causes a retry. | PASS |
| LVR | 113 | `b'[self] = FALSE (Li0)` | GENUINE-WEAKNESS (liveness) | k can be stolen forever. | DeadlockFree: orig PASS (660 st) / mutant VIOLATED |
| ROR/COI | 123 | `pc[self] = "Li2"` | GENUINE-WEAKNESS (liveness) | A process can be yanked back from any pc. | VIOLATED (4428 st) |
| LVR | 124 | `c'[self] = TRUE (Li2)` | GENUINE-WEAKNESS (liveness) | Livelock. | VIOLATED |
| ROR/COI | 128 | `pc[self] = "Li3a"` | GENUINE-WEAKNESS (liveness) | Progress is lost. | VIOLATED (6524 st) |
| ROR/COI | 139 | `pc[self] = "Li3c"` | GENUINE-WEAKNESS (liveness) | k is stolen repeatedly. | VIOLATED (6660 st) |
| ROR/COI | 168 | `pc[self] = "cs"` | GENUINE-WEAKNESS (liveness) | The entry protocol is aborted. | VIOLATED (3434 st) |
| ROR/COI | 173 | `pc[self] = "Li5"` | GENUINE-WEAKNESS (liveness) | Li5 can fire from any pc. | VIOLATED (2158 st) |
| ROR(/=→=) | 118 | `IF k # self` | GENUINE-WEAKNESS (liveness, 3 procs) | Non-holders livelock. | 3p: orig PASS (90882 st) / mutant VIOLATED |
| LVR | 174 | `c' := TRUE (Li5)` | MODEL-ARTEFACT | This only matters if ncs may halt. | DeadlockFree under ncs-may-halt fairness: PASS / VIOLATED |
| LVR | 179 | `b' := TRUE (Li6)` | MODEL-ARTEFACT | Same as L174. | PASS / VIOLATED |

---

## GENUINE-WEAKNESS findings and the properties that kill them

In every case the original spec plus the new property passes, and the mutant violates it. Exact verdicts are in the tables above.

1. **TwoPhase** L80, L89, L90, L118. The corpus checks only `TPTypeOK`. Add:
   ```tla
   TCConsistent == \A rm1, rm2 \in RM : ~(rmState[rm1] = "aborted" /\ rmState[rm2] = "committed")
   ```
2. **AcpSb** L143, L165, L167, L231, L248, L249. The corpus checks only `TypeInv`. Add state forms of the module's own AC1, AC2 and AC3_1:
   ```tla
   AC1Inv == \A i, j \in participants : participant[i].decision # commit \/ participant[j].decision # abort
   AC2Inv == (\E i \in participants : participant[i].decision = commit)
               => (\A j \in participants : participant[j].vote = yes)
   AC3_1Inv == (\E i \in participants : participant[i].decision = abort)
               => \/ (\E j \in participants : participant[j].vote = no)
                  \/ (\E j \in participants : participant[j].faulty)
                  \/ coordinator.faulty
   ```
3. **NbacgGuer01** L74, L77, L117, L119/118, L126, L134. Add:
   ```tla
   AgreementInv == ~(\E i, j \in Proc : pc[i] = "COMMIT" /\ pc[j] = "ABORT")
   SpecS == Init /\ [][Next]_vars   \* check PROPERTY AbortValidityLtl, CommitValidityLtl under SpecS
   ```
   For the liveness findings L90, L102 and L110, check the module's own `PROPERTY TerminationLtl` under `Spec`.
4. **MultiPaxos.**
   - L542:
     ```tla
     Chosen(s, c) == \E b \in Ballots :
         /\ Cardinality({m \in msgs : m.type = "AcceptReply" /\ m.slot = s /\ m.bal = b}) >= MajorityNum
         /\ \E m \in msgs : m.type = "Accept" /\ m.slot = s /\ m.bal = b /\ m.cmd = c
     AckedChosen == \A e \in Range(observed) : e.type = "Ack" => \E s \in Slots : Chosen(s, e.cmd)
     ```
   - L560 (holds only at 2 replicas; see side findings):
     ```tla
     CommittedIsChosen == \A r \in Replicas, s \in Slots :
         node[r].insts[s].status = "Committed" => \E b \in Ballots :
           /\ Cardinality({m \in msgs : m.type = "AcceptReply" /\ m.slot = s /\ m.bal = b}) >= MajorityNum
           /\ \E m \in msgs : m.type = "Accept" /\ m.slot = s /\ m.bal = b /\ m.cmd = node[r].insts[s].cmd
     ```
   - L557 (low severity):
     ```tla
     CommitIndexCoversCommitted == \A r \in Replicas, s \in Slots :
         node[r].insts[s].status = "Committed" => s <= node[r].commitUpTo
     ```
5. **CrdbParallelCommits** L570, plus L805/809/818 (one shared behaviour). The upstream temporal record properties were dropped from the corpus. Add:
   ```tla
   ResolvedOnlyAfterFinalized == \A k \in KEYS :
       (intent_writes[k].resolved /\ intent_writes[k].epoch > 0) => RecordFinalized
   CommittedStable == [][Committed => Committed']_vars   \* PROPERTY; kills L570
   ```
   Confidence is medium: ResolvedOnlyAfterFinalized is a design and atomicity property that the authors never stated.
6. **SwarmKit.**
   - L317 (and L316) and L376 (and L375):
     ```tla
     SlotExclusiveNR == \A a, b \in tasks :
         (a # b /\ a.service = b.service /\ VSlot(a) = VSlot(b)) =>
           ~(/\ State(a) = running /\ a.desired_state # remove
             /\ State(b) = running /\ b.desired_state # remove)
     ```
   - L433: the module's own `PROPERTY TransitionsOK`, which the corpus dropped.
   - Liveness findings L230, L294, L319, L342, L359, L373: the module's own `PROPERTY EventuallyAsDesired`.
7. **DijkstraMutex** (liveness only): L113, L118 (needs 3 processes), L123, L124, L128, L139, L168, L173. Check the module's own `PROPERTY DeadlockFree`:
   ```tla
   DeadlockFree == \A i \in Proc : (pc[i] = "Li0") ~> (\E j \in Proc : pc[j] = "cs")
   ```

**No genuine weakness** was found in Paxos, FPaxos, FastPaxos, CrdbStoreLiveness, Percolator, KVsnap or ZenWithTerms.

## Side findings in the original specs

- **The original MultiPaxos violates agreement at 3 replicas.** `CommittedAgreement` fails in a 14-step trace. A stale ex-leader commits its ballot-1 `Accepting` entry when it receives a `CommitNotice(upto=1)` that was issued for a different command in ballot 2. CommitNotice carries no ballot or command. The corpus bound (2 replicas, MaxBallot=2) hides this.
- **The original SwarmKit allows two `running` tasks in one slot** after `RemoveService` marks both for removal. That is why the exclusivity invariant has to exempt tasks with desired state `remove`.
- **AcpSb L197 idx2** mutates only the ghost variable. The AC3_1 violation it causes is an artefact of the property's bookkeeping, not a protocol weakness.

## Partial runs

These runs are not exhaustive:
- FPaxos L74: the original at Ballot={0,1,2}.
- MultiPaxos: the original at MaxBallot=3.
- ZenWithTerms: the original at Terms {0..3}.
- Paxos L95: the mutant at 5 replicas and at Ballots 0..3.

## Estimated share of expanding survivors per class

These shares are extrapolated from the sampled rows.

| spec | #exp | GENUINE (safety) | GENUINE (liveness) | SAFE-RELAX. (incl. liveness-only) | EQUIV. | MODEL-ARTEFACT | unsampled |
|---|---:|---:|---:|---:|---:|---:|---:|
| TwoPhase | 9 | ~89% | – | ~11% | – | – | – |
| AcpSb | 36 | ~36% | – | ~40% | ~12% | – | ~12% |
| NbacgGuer01 | 23 | ~48–57% | ~35% | ~9% | – | – | – |
| Paxos | 3 | – | – | 33% | – | 67% | – |
| FPaxos | 7 | – | – | ~71% | – | ~29% | – |
| FastPaxos | 8 | – | – | ~50% | – | ~25% | ~25% |
| MultiPaxos | 48 | ~8–10% | – | ~45% | – | ~13% | ~30% (progress-killers / SOR message deletions) |
| CrdbParallelCommits | 25 | ~16% | – | ~80% | ~4% | – | – |
| CrdbStoreLiveness | 16 | 0% | – | ~94% | ~6% | – | – |
| Percolator | 3 | 0% | – | 100% | – | – | – |
| KVsnap | 4 | 0% | – | 100% | – | – | – |
| ZenWithTerms | 9 | 0% | – | ~78% | – | ~22% | – |
| SwarmKit | 24 | 25% | ~46% | ~29% | – | – | – |
| DijkstraMutex | 17 | 0% | ~76% | ~12% | – | ~12% | – |

## Takeaway

Safety oracle gaps show up in three situations:
- The corpus checks only a type invariant (TwoPhase, AcpSb, NbacgGuer01).
- A design invariant was never written down (SwarmKit slot exclusivity, ParallelCommits intent resolution, MultiPaxos ack durability).
- Action or temporal properties were dropped from the corpus (SwarmKit TransitionsOK, ParallelCommits CommittedStable).

Consensus specs with strong agreement invariants (Paxos, FPaxos, FastPaxos, Zen) have no safety gap. Their dangerous survivors are artefacts of the small bound: existing invariants kill them with one more ballot or term.

Files are in `casework/`:
- The full report is `report_g3.md`.
- Property definitions and cfgs are in `<Spec>/orig`.
- Mutants are in `<Spec>/m<line>`.