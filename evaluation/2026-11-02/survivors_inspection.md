# Survivor inspection (expanding, small_scope, oracle_slack)

Run: `results/2026-11-02_eval`

Total listed: 697


## AbaAsynByz (12)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `AOR(+→-)` | 31 | `guardE == (N + T + 2) \div 2` | 1864 / 0 | all reached | SURVIVED |
| expanding | `AOR(+→-)` | 31 | `guardE == (N + T + 2) \div 2` | 96 / 0 | all reached | SURVIVED |
| expanding | `AOR(\div→%)` | 31 | `guardE == (N + T + 2) \div 2` | 1864 / 0 | all reached | SURVIVED |
| expanding | `AOR(+→-)` | 32 | `guardR1 == T + 1` | 8032 / 0 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 67 | `/\ \/ pc[i] = "V1"` | 6188 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 67 | `/\ \/ pc[i] = "V1"` | 6188 / 12236 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 67 | `/\ \/ pc[i] = "V1"` | 6188 / 0 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 68 | `\/ pc[i] = "V0"` | 6188 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 68 | `\/ pc[i] = "V0"` | 6188 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 103 | `/\ \/ nRcvdE[i] >= guardE` | 8032 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 103 | `/\ \/ nRcvdE[i] >= guardE` | 8032 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 104 | `\/ nRcvdR[i] >= guardR1` | 8032 / 0 | all reached | SURVIVED |

## AcpSb (37)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `LVR(TRUE→FALSE)` | 72 | `alive    : {TRUE},` | 256 / 54944 | lost: SomeParticipantAborted, SomeParticipantCommitted | SURVIVED |
| expanding | `LVR(FALSE→TRUE)` | 74 | `faulty   : {FALSE},` | 44604 / 44604 | all reached | SURVIVED |
| expanding | `LVR(FALSE→TRUE)` | 75 | `voteSent : {FALSE}` | 4040 / 46000 | all reached | SURVIVED |
| expanding | `LVR(TRUE→FALSE)` | 82 | `alive     : {TRUE},` | 512 / 54944 | lost: SomeParticipantCommitted | SURVIVED |
| expanding | `LVR(FALSE→TRUE)` | 85 | `faulty    : {FALSE}` | 25928 / 25928 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 100 | `request(i) == /\ coordinator.alive` | 7992 / 49048 | lost: SomeParticipantCommitted | SURVIVED |
| expanding | `QOR(\A→\E, bounded)` | 120 | `/\ \A j \in participants : coordinator.request[j]` | 7056 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 120 | `/\ \A j \in participants : coordinator.request[j]` | 7056 / 5920 | lost: SomeParticipantCommitted | SURVIVED |
| expanding | `COI(P→~P)` | 122 | `/\ participant[i].voteSent` | 62816 / 0 | all reached | SURVIVED |
| expanding | `QOR(\A→\E, bounded)` | 141 | `/\ \A j \in participants : coordinator.request[j]` | 45216 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 141 | `/\ \A j \in participants : coordinator.request[j]` | 48800 / 20832 | all reached | SURVIVED |
| expanding | `COD(~→drop)` | 143 | `/\ ~participant[i].alive` | 87824 / 0 | n/a | n/a |
| expanding | `COI(P→~P)` | 143 | `/\ ~participant[i].alive` | 87824 / 0 | all reached | SURVIVED |
| expanding | `COD(~→drop)` | 144 | `/\ ~participant[i].voteSent` | 39312 / 24608 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 144 | `/\ ~participant[i].voteSent` | 39312 / 24608 | all reached | n/a |
| expanding | `QOR(\A→\E, bounded)` | 164 | `/\ \A j \in participants : coordinator.vote[j] \in {yes, no}` | 44352 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 164 | `/\ \A j \in participants : coordinator.vote[j] \in {yes, no}` | 44352 / 5488 | lost: SomeParticipantCommitted | SURVIVED |
| expanding | `ROR(=→/=)` | 165 | `/\ \/ /\ \A j \in participants : coordinator.vote[j] = yes` | 2000 / 432 | n/a | SURVIVED |
| expanding | `QOR(\A→\E, bounded)` | 165 | `/\ \/ /\ \A j \in participants : coordinator.vote[j] = yes` | 5760 / 0 | all reached | n/a |
| expanding | `COI(P→~P)` | 165 | `/\ \/ /\ \A j \in participants : coordinator.vote[j] = yes` | 7760 / 432 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 167 | `\/ /\ \E j \in participants : coordinator.vote[j] = no` | 432 / 1024 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 167 | `\/ /\ \E j \in participants : coordinator.vote[j] = no` | 432 / 5056 | all reached | SURVIVED |
| expanding | `LVR(TRUE→FALSE)` | 197 | `/\ coordinator' = [coordinator EXCEPT !.alive = FALSE, !.faulty = TRUE]` | 29016 / 29016 | all reached | SURVIVED |
| expanding | `LVR(FALSE→TRUE)` | 197 | `/\ coordinator' = [coordinator EXCEPT !.alive = FALSE, !.faulty = TRUE]` | 25928 / 29016 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 211 | `sendVote(i) == /\ participant[i].alive` | 6176 / 40848 | lost: SomeParticipantCommitted | SURVIVED |
| expanding | `COI(P→~P)` | 212 | `/\ coordinator.request[i]` | 17000 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 230 | `/\ participant[i].voteSent` | 27448 / 0 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 231 | `/\ participant[i].vote = no` | 16432 / 15456 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 231 | `/\ participant[i].vote = no` | 16432 / 15456 | all reached | n/a |
| expanding | `COD(~→drop)` | 248 | `/\ ~coordinator.alive` | 94512 / 0 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 248 | `/\ ~coordinator.alive` | 94512 / 0 | all reached | SURVIVED |
| expanding | `COD(~→drop)` | 249 | `/\ ~coordinator.request[i]` | 21792 / 3088 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 249 | `/\ ~coordinator.request[i]` | 21792 / 3088 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 265 | `decide(i) == /\ participant[i].alive` | 11536 / 8006 | all reached | SURVIVED |
| expanding | `LVR(TRUE→FALSE)` | 282 | `[@ EXCEPT !.alive = FALSE, !.faulty = TRUE]` | 52412 / 52412 | all reached | SURVIVED |
| expanding | `LVR(FALSE→TRUE)` | 282 | `[@ EXCEPT !.alive = FALSE, !.faulty = TRUE]` | 17724 / 52412 | all reached | SURVIVED |
| oracle_slack | `COR(\land→=>)` | 51 | `TypeInv == TypeInvParticipant /\ TypeInvCoordinator` | 0 / 0 | all reached | n/a |

## AsyncTerminationDetection (1)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `AOR(-→+)` | 12 | `Node == 0 .. N-1` | 262145 / 4097 | all reached | SURVIVED |

## BcastByz (4)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| oracle_slack | `SOR(\union→\intersect)` | 183 | `/\ rcvd \in [ Proc -> SUBSET ( sent \cup ByzMsgs ) ]` | 0 / 0 | n/a | n/a |
| oracle_slack | `SOR(\union→\)` | 183 | `/\ rcvd \in [ Proc -> SUBSET ( sent \cup ByzMsgs ) ]` | 0 / 0 | n/a | n/a |
| oracle_slack | `ROR(\geq→>)` | 197 | `/\ Cardinality(Corr) >= N - T` | 0 / 0 | n/a | n/a |
| oracle_slack | `ROR(\leq→<)` | 198 | `/\ Cardinality(Faulty) <= T` | 0 / 0 | n/a | n/a |

## BcastFolklore (5)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `SOR(\union→\intersect)` | 72 | `/\ sent' = sent \cup { <<self, "ECHO">> }` | 136 / 2584 | all reached | SURVIVED |
| expanding | `SOR(\union→\)` | 72 | `/\ sent' = sent \cup { <<self, "ECHO">> }` | 136 / 2584 | all reached | SURVIVED |
| expanding | `SOR(\union→\intersect)` | 82 | `/\ sent' = sent \cup { <<self, "ECHO">> }` | 624 / 0 | all reached | SURVIVED |
| expanding | `SOR(\union→\)` | 82 | `/\ sent' = sent \cup { <<self, "ECHO">> }` | 624 / 0 | all reached | SURVIVED |
| expanding | `ROR(<→\leq)` | 88 | `/\ nCrashed < F` | 312 / 0 | all reached | SURVIVED |

## Cf1sFolklore (3)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(<→\leq)` | 68 | `\/ /\ nRcvd0[i] < nSnt0 + nSnt0F` | 5952 / 0 | n/a | SURVIVED |
| expanding | `ROR(<→\leq)` | 71 | `\/ /\ nRcvd1[i] < nSnt1 + nSnt1F` | 9280 / 0 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 81 | `/\ nRcvd0[i] + nRcvd1[i] >= N - T` | 3392 / 0 | n/a | SURVIVED |

## CrdbParallelCommits (29)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `LVR(FALSE→TRUE)` | 525 | `/\ intent_writes = [k \in KEYS \|-> [epoch \|-> 0, ts \|-> 0, resolved \|-> FALSE]]` | 33371 / 614321 | lost: ClientAcked | n/a |
| expanding | `LVR(FALSE→TRUE)` | 536 | `/\ have_staging_record = FALSE` | 812 / 812 | all reached | n/a |
| expanding | `ROR(>→\geq)` | 549 | `/\ IF attempt > MAX_ATTEMPTS` | 7128 / 449786 | all reached | n/a |
| expanding | `ROR(/=→=)` | 558 | `/\ IF to_write /= {}` | 1127 / 562300 | lost: ClientAcked | n/a |
| expanding | `LVR(FALSE→TRUE)` | 570 | `resolved \|-> FALSE` | 128450 / 347766 | all reached | n/a |
| expanding | `ROR(>→\geq)` | 586 | `/\ IF attempt > MAX_ATTEMPTS` | 4222 / 563901 | all reached | n/a |
| expanding | `ROR(/=→=)` | 597 | `THEN /\ \/ /\ to_check /= {}` | 13611 / 414867 | all reached | n/a |
| expanding | `COI(P→~P)` | 597 | `THEN /\ \/ /\ to_check /= {}` | 13611 / 414867 | all reached | n/a |
| expanding | `ROR(/=→=)` | 599 | `\/ /\ to_write /= {}` | 17890 / 449701 | all reached | n/a |
| expanding | `COI(P→~P)` | 599 | `\/ /\ to_write /= {}` | 17890 / 449701 | all reached | n/a |
| expanding | `ROR(=→/=)` | 621 | `ELSE /\ IF record.status = "aborted"` | 7680 / 82852 | all reached | n/a |
| expanding | `COI(P→~P)` | 643 | `ELSE /\ IF tscache[key] >= txn_ts \/ cur_intent.resolved` | 68970 / 330710 | all reached | n/a |
| expanding | `LVR(TRUE→FALSE)` | 690 | `/\ commit_ack' = TRUE` | 181721 / 181721 | lost: ClientAcked | n/a |
| expanding | `ROR(/=→=)` | 718 | `/\ IF to_write /= {}` | 38324 / 152075 | all reached | n/a |
| expanding | `COD(~→drop)` | 720 | `/\ IF ~intent_writes[key].resolved` | 32886 / 89151 | n/a | n/a |
| expanding | `LVR(TRUE→FALSE)` | 721 | `THEN /\ intent_writes' = [intent_writes EXCEPT ![key].resolved = TRUE]` | 32886 / 89151 | all reached | n/a |
| expanding | `ROR(=→/=)` | 734 | `EndCommitter == /\ pc["committer"] = "EndCommitter"` | 206222 / 69550 | all reached | n/a |
| expanding | `COI(P→~P)` | 734 | `EndCommitter == /\ pc["committer"] = "EndCommitter"` | 206222 / 69550 | all reached | n/a |
| expanding | `ROR(>→\geq)` | 804 | `/\ record.ts    >  prevent_ts[self] IN` | 74194 / 377198 | all reached | n/a |
| expanding | `ROR(=→/=)` | 805 | `IF record.status = "aborted"` | 273714 / 504256 | all reached | n/a |
| expanding | `ROR(=→/=)` | 809 | `ELSE /\ IF record.status = "committed"` | 273714 / 504256 | all reached | n/a |
| expanding | `ROR(=→/=)` | 818 | `ELSE /\ IF record.status = "staging"` | 273714 / 504256 | all reached | n/a |
| expanding | `ROR(/=→=)` | 851 | `/\ IF to_resolve[self] /= {}` | 70338 / 535216 | all reached | n/a |
| expanding | `COD(~→drop)` | 853 | `/\ IF ~intent_writes[key].resolved` | 331086 / 460738 | n/a | n/a |
| expanding | `LVR(TRUE→FALSE)` | 854 | `THEN /\ intent_writes' = [intent_writes EXCEPT ![key].resolved = TRUE]` | 331086 / 460738 | all reached | n/a |
| oracle_slack | `COR(\land→=>)` | 494 | `/\ DOMAIN intent_writes = KEYS` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 495 | `/\ \A k \in KEYS:` | 0 / 0 | all reached | n/a |
| oracle_slack | `COR(\land→=>)` | 501 | `/\ DOMAIN tscache = KEYS` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 502 | `/\ \A k \in KEYS: tscache[k] \in 0..MAX_ATTEMPTS` | 0 / 0 | all reached | n/a |

## CrdbStoreLiveness (28)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `LVR(FALSE→TRUE)` | 350 | `/\ msg = [self \in Nodes \|-> [type \|-> FALSE]]` | 908 / 908 | all reached | SURVIVED |
| expanding | `ROR(<→\leq)` | 354 | `/\ \/ /\ clocks[self] < MaxClock` | 131477 / 0 | all reached | SURVIVED |
| expanding | `ROR(<→\leq)` | 357 | `\/ /\ clocks[self] < MaxClock` | 1835398 / 0 | all reached | TIMEOUT |
| expanding | `ROR(<→\leq)` | 360 | `\/ /\ restarts[self] < MaxRestarts` | 255092 / 0 | all reached | SURVIVED |
| expanding | `ROR(/=→=)` | 363 | `\/ /\ CanInvalidateSupportForSet(self) /= {}` | 3368 / 7300 | lost: SupportWithdrawn | SURVIVED |
| expanding | `COI(P→~P)` | 363 | `\/ /\ CanInvalidateSupportForSet(self) /= {}` | 3368 / 7300 | lost: SupportWithdrawn | SURVIVED |
| expanding | `SOR(\union→\intersect)` | 403 | `THEN /\ network' = [network EXCEPT ![i] = network[i] \union {(             [` | 140 / 11043 | lost: SupportEstablished, SupportWithdrawn | SURVIVED |
| expanding | `SOR(\union→\)` | 403 | `THEN /\ network' = [network EXCEPT ![i] = network[i] \union {(             [` | 140 / 11043 | lost: SupportEstablished, SupportWithdrawn | SURVIVED |
| expanding | `AOR(-→+)` | 424 | `THEN /\ clocks' = [clocks EXCEPT ![self] = Max({max_withdrawn[self], max_requested[self], ` | 174 / 10539 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 433 | `WithdrawSupport(self) == /\ pc[self] = "WithdrawSupport"` | 2315 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 433 | `WithdrawSupport(self) == /\ pc[self] = "WithdrawSupport"` | 2315 / 0 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 447 | `/\ IF support_for[self][msg[self].from].epoch = msg[self].epoch` | 11364 / 10772 | lost: SupportEstablished | SURVIVED |
| expanding | `ROR(<→>)` | 452 | `ELSE /\ IF support_for[self][msg[self].from].epoch < msg[self].epoch` | 2574 / 10772 | lost: SupportEstablished, SupportWithdrawn | SURVIVED |
| expanding | `SOR(\union→\intersect)` | 462 | `THEN /\ network' = [network EXCEPT ![(msg[self].from)] = network[(msg[self].from)] \union ` | 735 / 10765 | lost: SupportEstablished | SURVIVED |
| expanding | `SOR(\union→\)` | 462 | `THEN /\ network' = [network EXCEPT ![(msg[self].from)] = network[(msg[self].from)] \union ` | 606 / 10763 | lost: SupportEstablished | SURVIVED |
| expanding | `ROR(<→>)` | 487 | `THEN /\ IF (support_from[self][msg[self].from].expiration) < (msg[self].expiration)` | 5793 / 6373 | lost: SupportEstablished | SURVIVED |
| oracle_slack | `QOR(\A→\E, bounded)` | 298 | `\A i \in Nodes:` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 299 | `\A j \in Nodes \ {i}:` | 0 / 0 | all reached | n/a |
| oracle_slack | `COR(=>→\lor)` | 300 | `SupportFromEpochValid(i, j) =>` | 0 / 0 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 300 | `SupportFromEpochValid(i, j) =>` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 309 | `\A i \in Nodes:` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 310 | `\A j \in Nodes \ {i}:` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 318 | `\A i \in Nodes:` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 319 | `\A j \in Nodes \ {i}:` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 328 | `\A i \in Nodes:` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 329 | `\A j \in Nodes \ {i}:` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(=→/=)` | 330 | `(support_for[i][j].epoch > support_from[j][i].epoch /\ support_for[i][j].expiration = 0) =` | 0 / 0 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 330 | `(support_for[i][j].epoch > support_from[j][i].epoch /\ support_for[i][j].expiration = 0) =` | 0 / 0 | all reached | n/a |

## DijkstraMutex (19)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `LVR(TRUE→FALSE)` | 105 | `/\ b = [i \in Proc \|-> TRUE]` | 40 / 86 | all reached | SURVIVED |
| expanding | `LVR(TRUE→FALSE)` | 106 | `/\ c = [i \in Proc \|-> TRUE]` | 104 / 148 | all reached | SURVIVED |
| expanding | `LVR(FALSE→TRUE)` | 113 | `/\ b' = [b EXCEPT ![self] = FALSE]` | 672 / 646 | all reached | SURVIVED |
| expanding | `ROR(/=→=)` | 118 | `/\ IF k # self` | 208 / 652 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 123 | `Li2(self) == /\ pc[self] = "Li2"` | 3768 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 123 | `Li2(self) == /\ pc[self] = "Li2"` | 3768 / 0 | all reached | SURVIVED |
| expanding | `LVR(TRUE→FALSE)` | 124 | `/\ c' = [c EXCEPT ![self] = TRUE]` | 328 / 328 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 128 | `Li3a(self) == /\ pc[self] = "Li3a"` | 5864 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 128 | `Li3a(self) == /\ pc[self] = "Li3a"` | 5864 / 0 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 139 | `Li3c(self) == /\ pc[self] = "Li3c"` | 6000 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 139 | `Li3c(self) == /\ pc[self] = "Li3c"` | 6000 / 0 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 168 | `cs(self) == /\ pc[self] = "cs"` | 2774 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 168 | `cs(self) == /\ pc[self] = "cs"` | 2774 / 0 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 173 | `Li5(self) == /\ pc[self] = "Li5"` | 1498 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 173 | `Li5(self) == /\ pc[self] = "Li5"` | 1498 / 0 | all reached | SURVIVED |
| expanding | `LVR(TRUE→FALSE)` | 174 | `/\ c' = [c EXCEPT ![self] = TRUE]` | 174 / 344 | all reached | SURVIVED |
| expanding | `LVR(TRUE→FALSE)` | 179 | `/\ b' = [b EXCEPT ![self] = TRUE]` | 144 / 144 | all reached | SURVIVED |
| oracle_slack | `QOR(\A→\E, bounded)` | 205 | `MutualExclusion == \A i, j \in Proc :` | 0 / 0 | all reached | n/a |
| small_scope | `QOR(\E→\A, bounded)` | 156 | `THEN /\ \E j \in temp[self]:` | 0 / 0 | all reached | KILLED (<deadlock>) |

## EWD840 (1)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| oracle_slack | `QOR(\A→\E, bounded)` | 134 | `\/ P0:: \A i \in Nodes : tpos < i => ~ active[i]` | 0 / 0 | all reached | n/a |

## Ewd998 (8)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| oracle_slack | `QOR(\A→\E, bounded)` | 152 | `/\ \A i \in Node : ~ active[i]` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(\leq→\geq)` | 162 | `Rng(a,b) == { i \in Node: a <= i /\ i <= b }` | 0 / 0 | all reached | n/a |
| oracle_slack | `AOR(-→+)` | 173 | `/\ \/ P1:: /\ \A i \in Rng(token.pos+1, N-1): active[i] = FALSE \* machine nr.i is passive` | 0 / 0 | all reached | n/a |
| oracle_slack | `AOR(-→+)` | 174 | `/\ IF token.pos = N-1` | 0 / 0 | all reached | n/a |
| oracle_slack | `AOR(-→+)` | 176 | `ELSE token.q = Sum(counter, Rng(token.pos+1,N-1))` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(>→\geq)` | 178 | `\/ P2:: Sum(counter, Rng(0, token.pos)) + token.q > 0` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 180 | `\/ P3:: \E i \in Rng(0, token.pos) : color[i] = "black"` | 0 / 0 | all reached | n/a |
| small_scope | `ROR(=→/=)` | 68 | `color \|-> IF color[i] = "black" THEN "black" ELSE token.color]` | 16 / 0 | all reached | KILLED (TerminationDetection) |

## Ewd998Chan (10)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `COD(~→drop)` | 79 | `/\ ~ active[i] \* If machine i is active, keep the token.` | 3294 / 0 | n/a | n/a |
| expanding | `COI(P→~P)` | 79 | `/\ ~ active[i] \* If machine i is active, keep the token.` | 3294 / 0 | n/a | n/a |
| expanding | `ROR(=→/=)` | 81 | `/\ inbox[i][j].type = "tok"` | 148 / 5156 | n/a | n/a |
| expanding | `COI(P→~P)` | 81 | `/\ inbox[i][j].type = "tok"` | 148 / 5156 | n/a | n/a |
| expanding | `AOR(+→-)` | 85 | `Append(@, [tkn EXCEPT !.q = tkn.q + counter[i],` | 2482 / 2482 | n/a | n/a |
| expanding | `ROR(=→/=)` | 86 | `!.color = IF color[i] = "black"` | 62 / 0 | n/a | n/a |
| expanding | `COI(P→~P)` | 102 | `/\ active[i]` | 1532 / 2081 | n/a | n/a |
| expanding | `AOR(-→+)` | 115 | `/\ counter' = [counter EXCEPT ![i] = @ - 1]` | 1192 / 6676 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 35 | `/\ \A i,j \in Node : \A k \in 1 .. Len(inbox[i]) : \A l \in 1 .. Len(inbox[j]) :` | 0 / 0 | all reached | n/a |
| oracle_slack | `COR(\land→=>)` | 37 | `=> i = j /\ k = l` | 0 / 0 | n/a | n/a |

## Ewd998ChanID (11)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `COD(~→drop)` | 59 | `/\ ~ active[n]` | 14 / 14 | all reached | n/a |
| expanding | `COI(P→~P)` | 59 | `/\ ~ active[n]` | 14 / 14 | all reached | n/a |
| expanding | `ROR(=→/=)` | 65 | `/\ [m \in Node \|->` | 14 / 14 | all reached | n/a |
| expanding | `COI(P→~P)` | 65 | `/\ [m \in Node \|->` | 14 / 14 | all reached | n/a |
| expanding | `ROR(=→/=)` | 67 | `LAMBDA msg: msg.type = "pl")) ][n] = 0` | 14 / 14 | all reached | n/a |
| expanding | `AOR(+→-)` | 126 | `/\ passes' = IF passes >= 0 THEN passes + 1 ELSE passes` | 10 / 10 | all reached | n/a |
| expanding | `ROR(\geq→>)` | 148 | `/\ passes' = IF passes >= 0 THEN passes + 1 ELSE passes` | 13 / 13 | all reached | n/a |
| expanding | `AOR(+→-)` | 148 | `/\ passes' = IF passes >= 0 THEN passes + 1 ELSE passes` | 13 / 13 | all reached | n/a |
| expanding | `COI(P→~P)` | 185 | `/\ active[n]` | 91 / 0 | all reached | n/a |
| oracle_slack | `ROR(\leq→<)` | 208 | `passes <= 3 * N` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(=→/=)` | 243 | `ELSE IF m.type = "tok"` | 14 / 14 | all reached | n/a |

## FPaxos (19)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(>→\geq)` | 65 | `/\ m.bal > maxBal[a]` | 722400 / 0 | all reached | SURVIVED |
| expanding | `SOR(\union→\intersect)` | 67 | `/\ 1bMsgs' = 1bMsgs \union {[acc \|-> a, bal \|-> m.bal, mbal \|-> maxVBal[a], mval \|-> m` | 110 / 39933 | lost: SomeValueDecided | SURVIVED |
| expanding | `SOR(\union→\)` | 67 | `/\ 1bMsgs' = 1bMsgs \union {[acc \|-> a, bal \|-> m.bal, mbal \|-> maxVBal[a], mval \|-> m` | 110 / 39933 | lost: SomeValueDecided | SURVIVED |
| expanding | `ROR(=→/=)` | 74 | `/\ m.bal = b}` | 2860 / 23758 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 74 | `/\ m.bal = b}` | 2860 / 23758 | all reached | SURVIVED |
| expanding | `SOR(\union→\intersect)` | 90 | `/\ 2bMsgs' = 2bMsgs \union {[acc \|-> a, bal \|-> m.bal, val \|-> m.val]}` | 30576 / 38976 | lost: SomeValueDecided | SURVIVED |
| expanding | `SOR(\union→\)` | 90 | `/\ 2bMsgs' = 2bMsgs \union {[acc \|-> a, bal \|-> m.bal, val \|-> m.val]}` | 30576 / 38976 | lost: SomeValueDecided | SURVIVED |
| oracle_slack | `ROR(=→/=)` | 104 | `/\ m.bal = b` | 0 / 0 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 104 | `/\ m.bal = b` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 107 | `\E m \in 2aMsgs:` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(=→/=)` | 109 | `/\ m.bal = b` | 0 / 0 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 109 | `/\ m.bal = b` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 112 | `\E Q \in Quorum2:` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 116 | `\E b \in Ballot: Agreed(v,b)` | 0 / 0 | n/a | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 119 | `\A v2 \in Value:` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(>→\geq)` | 120 | `\A b2 \in Ballot: (b2 > b /\ Sent2a(v2,b2)) => v=v2` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 120 | `\A b2 \in Ballot: (b2 > b /\ Sent2a(v2,b2)) => v=v2` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 123 | `\A v \in Value:` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 124 | `\A b \in Ballot: Agreed(v,b) => NoFutureProposal(v,b)` | 0 / 0 | all reached | n/a |

## FastPaxos (17)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(<→>)` | 99 | `/\ f < b \* There was a fast round before this classic round.` | 826 / 1307 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 99 | `/\ f < b \* There was a fast round before this classic round.` | 826 / 1307 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 103 | `/\ LET M == {m \in p2bMessages : m.ballot = f /\ m.acceptor \in q}` | 155 / 1307 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 103 | `/\ LET M == {m \in p2bMessages : m.ballot = f /\ m.acceptor \in q}` | 155 / 1307 | all reached | SURVIVED |
| expanding | `ROR(<→\leq)` | 106 | `/\ 1 < Cardinality(V) \* Collision occurred.` | 296 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 106 | `/\ 1 < Cardinality(V) \* Collision occurred.` | 296 / 1194 | all reached | SURVIVED |
| oracle_slack | `COR(\land→=>)` | 156 | `\/ \E m \in p2bMessages : m.value = decision /\ m.ballot \in FastBallots` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(=→/=)` | 168 | `LET M == {m \in p2bMessages : m.ballot = b /\ m.acceptor \in q}` | 0 / 0 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 168 | `LET M == {m \in p2bMessages : m.ballot = b /\ m.acceptor \in q}` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 169 | `V == {w \in Values : \E m \in M : w = m.value}` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 172 | `/\ \E m \in M : m.value = v` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(=→/=)` | 175 | `IN /\ \A a \in q : \E m \in M : m.acceptor = a` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 175 | `IN /\ \A a \in q : \E m \in M : m.acceptor = a` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 176 | `/\ \E m \in M : m.value = v` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 179 | `/\ \A v, w \in Values : FastDecidable(v) /\ FastDecidable(w) => v = w` | 0 / 0 | all reached | n/a |
| small_scope | `ROR(=→/=)` | 100 | `/\ cValue = none \/ cValue = v` | 0 / 0 | all reached | KILLED (FastConsistencyInv) |
| small_scope | `COI(P→~P)` | 100 | `/\ cValue = none \/ cValue = v` | 0 / 0 | all reached | KILLED (FastConsistencyInv) |

## Huang (3)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `LVR(TRUE→FALSE)` | 55 | `/\ active' = [active EXCEPT ![p] = TRUE]` | 78 / 258 | lost: SomeWorkerActive | SURVIVED |
| oracle_slack | `QOR(\A→\E, bounded)` | 26 | `/\ \A p \in Procs :` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 29 | `/\ \A p \in Procs : IsDyadicRational(weight[p])` | 0 / 0 | all reached | n/a |

## KRaft (103)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(\in→\notin)` | 172 | `\/ /\ m \in DOMAIN messages` | 21836 / 11618 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 172 | `\/ /\ m \in DOMAIN messages` | 21836 / 11618 | n/a | SURVIVED |
| expanding | `AOR(+→-)` | 173 | `/\ messages' = [messages EXCEPT ![m] = @ + 1]` | 6944 / 11618 | all reached | SURVIVED |
| expanding | `ROR(/=→=)` | 225 | `/\ response.mtype # FetchResponse` | 1056 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 225 | `/\ response.mtype # FetchResponse` | 1056 / 0 | n/a | SURVIVED |
| expanding | `QOR(\A→\E, bounded)` | 240 | `Max(s) == CHOOSE x \in s : \A y \in s : x >= y` | 72 / 72 | all reached | SURVIVED |
| expanding | `ROR(>→\geq)` | 248 | `CASE epoch1 > epoch2 -> 1` | 428 / 424 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 249 | `[] epoch1 = epoch2 /\ offset1 > offset2 -> 1` | 428 / 424 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 250 | `[] epoch1 = epoch2 /\ offset1 = offset2 -> 0` | 212 / 49526 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `ROR(=→/=)` | 250 | `[] epoch1 = epoch2 /\ offset1 = offset2 -> 0` | 212 / 49526 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `COI(P→~P)` | 250 | `[] epoch1 = epoch2 /\ offset1 = offset2 -> 0` | 212 / 49526 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `COI(P→~P)` | 250 | `[] epoch1 = epoch2 /\ offset1 = offset2 -> 0` | 212 / 49526 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `ROR(=→/=)` | 287 | `CASE log[i] = <<>> ->` | 1552 / 2406 | n/a | SURVIVED |
| expanding | `ROR(\leq→<)` | 291 | `log[i][offset].epoch <= lastFetchedEpoch ->` | 1552 / 2406 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `QOR(\E→\A, bounded)` | 298 | `/\ ~\E offset2 \in DOMAIN log[i] :` | 72 / 72 | n/a | SURVIVED |
| expanding | `ROR(\leq→<)` | 299 | `/\ log[i][offset2].epoch <= lastFetchedEpoch` | 72 / 72 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 299 | `/\ log[i][offset2].epoch <= lastFetchedEpoch` | 72 / 72 | n/a | SURVIVED |
| expanding | `ROR(\leq→<)` | 309 | `IN /\ m.mfetchOffset <= endOffsetAndEpoch.offset` | 1764 / 1812 | all reached | SURVIVED |
| expanding | `ROR(\leq→\geq)` | 309 | `IN /\ m.mfetchOffset <= endOffsetAndEpoch.offset` | 956 / 806 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 309 | `IN /\ m.mfetchOffset <= endOffsetAndEpoch.offset` | 2508 / 2406 | n/a | SURVIVED |
| expanding | `ROR(=→/=)` | 310 | `/\ m.mlastFetchedEpoch = endOffsetAndEpoch.epoch` | 2508 / 2406 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 310 | `/\ m.mlastFetchedEpoch = endOffsetAndEpoch.epoch` | 2508 / 2406 | n/a | SURVIVED |
| expanding | `ROR(<→\leq)` | 370 | `CASE epoch < currentEpoch[i] ->` | 85 / 49462 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `ROR(<→>)` | 370 | `CASE epoch < currentEpoch[i] ->` | 9832 / 3282 | all reached | SURVIVED |
| expanding | `LVR(TRUE→FALSE)` | 375 | `handled \|-> TRUE]` | 8568 / 1988 | all reached | SURVIVED |
| expanding | `ROR(/=→=)` | 376 | `[] epoch > currentEpoch[i] \/ errors # Nil ->` | 85 / 49462 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `ROR(>→\geq)` | 376 | `[] epoch > currentEpoch[i] \/ errors # Nil ->` | 85 / 49462 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `COI(P→~P)` | 376 | `[] epoch > currentEpoch[i] \/ errors # Nil ->` | 85 / 49462 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `COI(P→~P)` | 376 | `[] epoch > currentEpoch[i] \/ errors # Nil ->` | 85 / 49462 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `ROR(=→/=)` | 379 | `[] /\ epoch = currentEpoch[i]` | 1243 / 5998 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 379 | `[] /\ epoch = currentEpoch[i]` | 1243 / 5998 | all reached | SURVIVED |
| expanding | `ROR(/=→=)` | 380 | `/\ leaderId # Nil` | 107 / 49484 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `COI(P→~P)` | 380 | `/\ leaderId # Nil` | 107 / 49484 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `LVR(TRUE→FALSE)` | 386 | `handled \|-> TRUE]` | 1243 / 5998 | all reached | SURVIVED |
| expanding | `LVR(FALSE→TRUE)` | 392 | `handled \|-> FALSE]` | 85 / 49462 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `AOR(+→-)` | 443 | `/\ currentEpoch' = [currentEpoch EXCEPT ![i] = currentEpoch[i] + 1]` | 152 / 49534 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `AOR(+→-)` | 451 | `mepoch         \|-> currentEpoch[i] + 1,` | 150 / 49534 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `ROR(<→\leq)` | 469 | `error    == IF m.mepoch < currentEpoch[i]` | 29507 / 20848 | all reached | SURVIVED |
| expanding | `ROR(<→>)` | 469 | `error    == IF m.mepoch < currentEpoch[i]` | 133 / 49526 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `ROR(\geq→>)` | 475 | `logOk == CompareEntries(m.mlastLogOffset,` | 212 / 49526 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `ROR(=→/=)` | 480 | `\/ /\ state0.state = Voted` | 666 / 602 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 480 | `\/ /\ state0.state = Voted` | 666 / 602 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 482 | `/\ logOk` | 212 / 49526 | n/a | SURVIVED |
| expanding | `ROR(=→/=)` | 486 | `IN /\ IF error = Nil` | 133 / 49526 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 491 | `/\ \/ /\ grant` | 9 / 49526 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `COD(~→drop)` | 493 | `\/ /\ ~grant` | 50178 / 26434 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 493 | `\/ /\ ~grant` | 50178 / 26434 | n/a | SURVIVED |
| expanding | `ROR(/=→=)` | 495 | `/\ IF state # state'` | 13781 / 1154 | all reached | SURVIVED |
| expanding | `LVR(FALSE→TRUE)` | 508 | `mvoteGranted  \|-> FALSE,` | 13353 / 13353 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 526 | `/\ IF newState.handled = TRUE` | 11342 / 47893 | n/a | SURVIVED |
| expanding | `LVR(TRUE→FALSE)` | 526 | `/\ IF newState.handled = TRUE` | 11342 / 47893 | all reached | SURVIVED |
| expanding | `SOR(\union→\intersect)` | 535 | `votesGranted[i] \cup {j}]` | 85 / 49462 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `SOR(\union→\)` | 535 | `votesGranted[i] \cup {j}]` | 85 / 49462 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `COD(~→drop)` | 536 | `\/ /\ ~m.mvoteGranted` | 10673 / 10544 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 536 | `\/ /\ ~m.mvoteGranted` | 10673 / 10544 | n/a | SURVIVED |
| expanding | `ROR(<→\leq)` | 568 | `error    == IF m.mepoch < currentEpoch[i]` | 5706 / 42183 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 572 | `IN IF error = Nil` | 3312 / 47737 | n/a | SURVIVED |
| expanding | `ROR(=→/=)` | 610 | `/\ leader[i] = j` | 42494 / 42727 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 610 | `/\ leader[i] = j` | 42494 / 42727 | n/a | SURVIVED |
| expanding | `ROR(/=→=)` | 636 | `error               == CASE state[i] # Leader -> NotLeader` | 37636 / 1405 | all reached | SURVIVED |
| expanding | `ROR(<→\leq)` | 637 | `[] m.mepoch < currentEpoch[i] -> FencedLeaderEpoch` | 36231 / 0 | all reached | SURVIVED |
| expanding | `ROR(>→\geq)` | 638 | `[] m.mepoch > currentEpoch[i] -> UnknownLeader` | 36231 / 0 | n/a | SURVIVED |
| expanding | `ROR(/=→=)` | 640 | `IN  /\ error # Nil` | 8867 / 1405 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 640 | `IN  /\ error # Nil` | 8867 / 1405 | n/a | SURVIVED |
| expanding | `COD(~→drop)` | 666 | `/\ ~valid` | 38187 / 0 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 666 | `/\ ~valid` | 38187 / 0 | n/a | SURVIVED |
| expanding | `SOR(\union→\intersect)` | 690 | `LET Agree(offset) == {i} \cup {k \in Server :` | 2342 / 2406 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `SOR(\union→\)` | 690 | `LET Agree(offset) == {i} \cup {k \in Server :` | 2342 / 2406 | lost: FollowerHighWatermark, SomeValueAcked | SURVIVED |
| expanding | `ROR(\geq→>)` | 691 | `/\ newEndOffset[k] >= offset }` | 2342 / 2406 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 697 | `/\ log[i][Max(agreeOffsets)].epoch = currentEpoch[i]` | 2342 / 2406 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 697 | `/\ log[i][Max(agreeOffsets)].epoch = currentEpoch[i]` | 2342 / 2406 | n/a | SURVIVED |
| expanding | `ROR(=→/=)` | 722 | `IF acked[v] = FALSE` | 9433 / 28085 | n/a | SURVIVED |
| expanding | `LVR(FALSE→TRUE)` | 722 | `IF acked[v] = FALSE` | 2406 / 2406 | lost: SomeValueAcked | SURVIVED |
| expanding | `ROR(=→/=)` | 793 | `/\ newState.handled = TRUE` | 15204 / 255 | n/a | SURVIVED |
| expanding | `LVR(TRUE→FALSE)` | 793 | `/\ newState.handled = TRUE` | 15204 / 255 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 793 | `/\ newState.handled = TRUE` | 15204 / 255 | n/a | SURVIVED |
| expanding | `ROR(=→/=)` | 794 | `/\ pendingFetch[i] = m.correlation` | 2415 / 205 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 794 | `/\ pendingFetch[i] = m.correlation` | 2415 / 205 | n/a | SURVIVED |
| oracle_slack | `QOR(\E→\A, bounded)` | 854 | `~\E i \in Server :` | 0 / 0 | n/a | n/a |
| oracle_slack | `ROR(<→\leq)` | 861 | `IF highWatermark[s1] < highWatermark[s2]` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 866 | `\A s1, s2 \in Server :` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(=→/=)` | 867 | `IF s1 = s2` | 0 / 0 | n/a | n/a |
| oracle_slack | `ROR(>→\geq)` | 871 | `IN IF lowestCommonHWM > 0` | 0 / 0 | n/a | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 872 | `THEN \A offset \in 1..lowestCommonHWM : log[s1][offset] = log[s2][offset]` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 879 | `~\E i, j \in Server :` | 0 / 0 | n/a | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 889 | `\A v \in Value :` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 893 | `~\E i \in Server :` | 0 / 0 | n/a | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 897 | `/\ ~\E l \in Server :` | 0 / 0 | n/a | n/a |
| oracle_slack | `COD(~→drop)` | 897 | `/\ ~\E l \in Server :` | 0 / 0 | n/a | n/a |
| oracle_slack | `COI(P→~P)` | 897 | `/\ ~\E l \in Server :` | 0 / 0 | n/a | n/a |
| oracle_slack | `ROR(/=→=)` | 898 | `/\ l # i` | 0 / 0 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 898 | `/\ l # i` | 0 / 0 | n/a | n/a |
| oracle_slack | `ROR(>→\geq)` | 899 | `/\ currentEpoch[l] > currentEpoch[i]` | 0 / 0 | n/a | n/a |
| oracle_slack | `COI(P→~P)` | 899 | `/\ currentEpoch[l] > currentEpoch[i]` | 0 / 0 | n/a | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 909 | `IF \E i \in Server : state[i] = Leader /\ highWatermark[i] > 0` | 0 / 0 | n/a | n/a |
| oracle_slack | `ROR(>→\geq)` | 912 | `/\ highWatermark[i] > 0` | 0 / 0 | n/a | n/a |
| oracle_slack | `ROR(=→/=)` | 914 | `/\ Cardinality(quorum) = (Cardinality(Server) \div 2) + 1` | 0 / 0 | n/a | n/a |
| oracle_slack | `AOR(\div→%)` | 914 | `/\ Cardinality(quorum) = (Cardinality(Server) \div 2) + 1` | 0 / 0 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 914 | `/\ Cardinality(quorum) = (Cardinality(Server) \div 2) + 1` | 0 / 0 | n/a | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 916 | `/\ \A j \in quorum :` | 0 / 0 | all reached | n/a |
| small_scope | `COR(\land→=>)` | 249 | `[] epoch1 = epoch2 /\ offset1 > offset2 -> 1` | 7206 / 6444 | all reached | KILLED (LeaderHasAllAckedValues) |
| small_scope | `COR(\land→=>)` | 250 | `[] epoch1 = epoch2 /\ offset1 = offset2 -> 0` | 7206 / 6444 | all reached | KILLED (LeaderHasAllAckedValues) |
| small_scope | `ROR(<→>)` | 568 | `error    == IF m.mepoch < currentEpoch[i]` | 7890 / 19005 | all reached | KILLED (LeaderHasAllAckedValues) |

## KVsnap (4)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(=→/=)` | 111 | `READ(self) == /\ pc[self] = "READ"` | 69 / 1998 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 111 | `READ(self) == /\ pc[self] = "READ"` | 69 / 1998 | n/a | SURVIVED |
| expanding | `ROR(=→/=)` | 123 | `/\ IF missed[self] \intersect write_keys[self] = {}` | 585 / 1314 | n/a | SURVIVED |
| expanding | `SOR(\intersect→\union)` | 123 | `/\ IF missed[self] \intersect write_keys[self] = {}` | 585 / 1314 | lost: SomeTxnCommitted | SURVIVED |

## KafkaReplication (27)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `SOR(\union→\intersect)` | 172 | `/\ leaderAndIsrRequests' = leaderAndIsrRequests \union {newControllerState}` | 12 / 123310 | lost: HighWatermarkAdvanced | SURVIVED |
| expanding | `SOR(\union→\)` | 172 | `/\ leaderAndIsrRequests' = leaderAndIsrRequests \union {newControllerState}` | 12 / 123310 | lost: HighWatermarkAdvanced | SURVIVED |
| expanding | `ROR(=→/=)` | 186 | `/\  \/  /\ quorumState.leader = replica` | 83 / 3737 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 186 | `/\  \/  /\ quorumState.leader = replica` | 83 / 3737 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 187 | `/\ quorumState.isr = {replica}` | 10308 / 3737 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 187 | `/\ quorumState.isr = {replica}` | 10308 / 3737 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 189 | `\/  /\ quorumState.leader = replica` | 12257 / 6667 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 189 | `\/  /\ quorumState.leader = replica` | 12257 / 6667 | all reached | SURVIVED |
| expanding | `ROR(/=→=)` | 190 | `/\ quorumState.isr # {replica}` | 2865 / 6667 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 190 | `/\ quorumState.isr # {replica}` | 2865 / 6667 | all reached | SURVIVED |
| expanding | `ROR(\in→\notin)` | 193 | `/\ replica \in quorumState.isr` | 14550 / 17244 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 193 | `/\ replica \in quorumState.isr` | 14550 / 17244 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 311 | `/\ replicaState[follower].leaderEpoch = replicaState[leader].leaderEpoch` | 6727 / 110375 | lost: HighWatermarkAdvanced | SURVIVED |
| expanding | `COI(P→~P)` | 311 | `/\ replicaState[follower].leaderEpoch = replicaState[leader].leaderEpoch` | 6727 / 110375 | lost: HighWatermarkAdvanced | SURVIVED |
| expanding | `AOR(+→-)` | 321 | `/\ LET  newEndOffset == ReplicaLog!GetEndOffset(follower) + 1` | 50643 / 85187 | all reached | SURVIVED |
| expanding | `SOR(\union→\intersect)` | 385 | `/\ QuorumUpdateLeaderAndIsr(leader, isr \union {follower})` | 14451 / 67027 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 412 | `/\ replicaState[leader].leaderEpoch = leaderAndIsrRequest.leaderEpoch` | 2510 / 93029 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 412 | `/\ replicaState[leader].leaderEpoch = leaderAndIsrRequest.leaderEpoch` | 2510 / 93029 | all reached | SURVIVED |
| oracle_slack | `QOR(\A→\E, bounded)` | 254 | `WeakIsr == \A r1 \in Replicas :` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(=→/=)` | 257 | `IN   \/ hw = 0` | 0 / 0 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 257 | `IN   \/ hw = 0` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 258 | `\/ \A r2 \in replicaState[r1].isr, offset \in 0 .. (hw - 1) : \E record \in LogRecords :` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 268 | `StrongIsr == \A r1 \in Replicas :` | 0 / 0 | all reached | n/a |
| oracle_slack | `COD(~→drop)` | 269 | `\/ ~ ReplicaPresumesLeadership(r1)` | 0 / 0 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 269 | `\/ ~ ReplicaPresumesLeadership(r1)` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(=→/=)` | 271 | `IN   \/ hw = 0` | 0 / 0 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 271 | `IN   \/ hw = 0` | 0 / 0 | all reached | n/a |

## MongoDynamicRaft (15)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(=→/=)` | 37 | `\/ /\ configTerm[i] = configTerm[j]` | 480 / 18489 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 37 | `\/ /\ configTerm[i] = configTerm[j]` | 480 / 18489 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 65 | `/\ configTerm[t] = configTerm[i]` | 549 / 60117 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 65 | `/\ configTerm[t] = configTerm[i]` | 549 / 60117 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 69 | `\E Q \in Quorums(config[i]) : \A t \in Q : currentTerm[t] = currentTerm[i]` | 1056 / 62790 | all reached | SURVIVED |
| expanding | `ROR(>→\geq)` | 79 | `/\ currentTerm[i] > currentTerm[j]` | 70920 / 0 | all reached | SURVIVED |
| expanding | `ROR(\in→\notin)` | 91 | `/\ i \in voteQuorum` | 150 / 66252 | lost: ReconfigCommitted, SecondReconfig | SURVIVED |
| expanding | `COI(P→~P)` | 91 | `/\ i \in voteQuorum` | 150 / 66252 | lost: ReconfigCommitted, SecondReconfig | SURVIVED |
| expanding | `ROR(\in→\notin)` | 109 | `/\ i \in newConfig` | 18825 / 61050 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 109 | `/\ i \in newConfig` | 18825 / 61050 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 117 | `/\ state[j] = Secondary` | 288 / 64962 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 117 | `/\ state[j] = Secondary` | 288 / 64962 | all reached | SURVIVED |
| expanding | `ROR(/=→=)` | 130 | `/\ initConfig # {}` | 1 / 66259 | lost: ReconfigCommitted, SecondReconfig | SURVIVED |
| expanding | `COI(P→~P)` | 130 | `/\ initConfig # {}` | 1 / 66259 | lost: ReconfigCommitted, SecondReconfig | SURVIVED |
| oracle_slack | `QOR(\A→\E, bounded)` | 154 | `\A s,t \in Server :` | 0 / 0 | all reached | n/a |

## MongoStaticRaft (11)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(>→\geq)` | 74 | `/\ currentTerm[i] > currentTerm[j]` | 30298 / 0 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 93 | `/\ state[i] = Secondary` | 510 / 26997 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 93 | `/\ state[i] = Secondary` | 510 / 26997 | all reached | SURVIVED |
| expanding | `ROR(\in→\notin)` | 123 | `/\ i \in voteQuorum \* The new leader should vote for itself.` | 15952 / 31077 | lost: CommitInLaterTerm, SomeEntryCommitted | SURVIVED |
| expanding | `COI(P→~P)` | 123 | `/\ i \in voteQuorum \* The new leader should vote for itself.` | 15952 / 31077 | lost: CommitInLaterTerm, SomeEntryCommitted | SURVIVED |
| expanding | `ROR(/=→=)` | 165 | `/\ initConfig # {} \* configs should be non-empty.` | 1 / 31084 | lost: CommitInLaterTerm, SomeEntryCommitted | SURVIVED |
| expanding | `COI(P→~P)` | 165 | `/\ initConfig # {} \* configs should be non-empty.` | 1 / 31084 | lost: CommitInLaterTerm, SomeEntryCommitted | SURVIVED |
| oracle_slack | `QOR(\A→\E, bounded)` | 186 | `\A s,t \in Server :` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 193 | `\A s,t \in Server :` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 200 | `\A s \in Server : (state[s] = Primary) =>` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(<→\leq)` | 201 | `\A c \in committed : (c.term < currentTerm[s] => InLog(c.entry, s))` | 0 / 0 | all reached | n/a |

## MultiPaxos (56)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(/=→=)` | 436 | `LET filter(c) == c # cmd` | 1444 / 5130 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 443 | `terminated == /\ Len(pending) = 0` | 720 / 912 | lost: AllCommandsAcked | SURVIVED |
| expanding | `COI(P→~P)` | 443 | `terminated == /\ Len(pending) = 0` | 720 / 912 | lost: AllCommandsAcked | SURVIVED |
| expanding | `ROR(=→/=)` | 444 | `/\ Cardinality(reqsMade) = NumCommands` | 720 / 912 | lost: AllCommandsAcked | SURVIVED |
| expanding | `COI(P→~P)` | 444 | `/\ Cardinality(reqsMade) = NumCommands` | 720 / 912 | lost: AllCommandsAcked | SURVIVED |
| expanding | `ROR(=→/=)` | 445 | `/\ Cardinality(acksRecv) = NumCommands` | 720 / 912 | lost: AllCommandsAcked | SURVIVED |
| expanding | `COI(P→~P)` | 445 | `/\ Cardinality(acksRecv) = NumCommands` | 720 / 912 | lost: AllCommandsAcked | SURVIVED |
| expanding | `COD(~→drop)` | 460 | `/\ IF ~terminated` | 2 / 6331 | lost: AllCommandsAcked, SomeCommandAcked | SURVIVED |
| expanding | `SOR(\union→\intersect)` | 473 | `/\ msgs' = (msgs \cup ({PrepareMsg(self, b),` | 5 / 6331 | lost: AllCommandsAcked, SomeCommandAcked | SURVIVED |
| expanding | `SOR(\union→\)` | 473 | `/\ msgs' = (msgs \cup ({PrepareMsg(self, b),` | 5 / 6331 | lost: AllCommandsAcked, SomeCommandAcked | SURVIVED |
| expanding | `COI(P→~P)` | 478 | `/\ m.bal > node[self].balMaxKnown` | 3700 / 6328 | all reached | SURVIVED |
| expanding | `SOR(\union→\intersect)` | 486 | `/\ msgs' = (msgs \cup ({PrepareReplyMsg(self, m.bal, VotesByNode(node'[self]))}))` | 3 / 6328 | lost: AllCommandsAcked, SomeCommandAcked | SURVIVED |
| expanding | `SOR(\union→\)` | 486 | `/\ msgs' = (msgs \cup ({PrepareReplyMsg(self, m.bal, VotesByNode(node'[self]))}))` | 3 / 6328 | lost: AllCommandsAcked, SomeCommandAcked | SURVIVED |
| expanding | `ROR(=→/=)` | 488 | `\/ /\ /\ node[self].leader = self` | 4 / 6323 | lost: AllCommandsAcked, SomeCommandAcked | SURVIVED |
| expanding | `COI(P→~P)` | 488 | `\/ /\ /\ node[self].leader = self` | 4 / 6323 | lost: AllCommandsAcked, SomeCommandAcked | SURVIVED |
| expanding | `COI(P→~P)` | 488 | `\/ /\ /\ node[self].leader = self` | 4 / 6323 | lost: AllCommandsAcked, SomeCommandAcked | SURVIVED |
| expanding | `ROR(=→/=)` | 491 | `/\ m.bal = node[self].balMaxKnown} IN` | 145 / 6178 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 491 | `/\ m.bal = node[self].balMaxKnown} IN` | 145 / 6178 | all reached | SURVIVED |
| expanding | `SOR(\union→\intersect)` | 502 | `/\ msgs' = (msgs \cup ({AcceptMsg(self, node'[self].balPrepared, s, node'[self].insts[s].c` | 847 / 6323 | all reached | SURVIVED |
| expanding | `SOR(\union→\)` | 502 | `/\ msgs' = (msgs \cup ({AcceptMsg(self, node'[self].balPrepared, s, node'[self].insts[s].c` | 131 / 5321 | all reached | SURVIVED |
| expanding | `SOR(\union→\intersect)` | 515 | `/\ msgs' = (msgs \cup ({AcceptMsg(self, node'[self].balPrepared, s, c),` | 210 / 6316 | all reached | SURVIVED |
| expanding | `SOR(\union→\)` | 515 | `/\ msgs' = (msgs \cup ({AcceptMsg(self, node'[self].balPrepared, s, c),` | 233 / 6316 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 524 | `/\ m.bal >= node[self].balMaxKnown` | 4145 / 6289 | all reached | SURVIVED |
| expanding | `ROR(>→\geq)` | 525 | `/\ m.bal > node[self].insts[m.slot].voted.bal` | 29469 / 0 | all reached | SURVIVED |
| expanding | `SOR(\union→\intersect)` | 532 | `/\ msgs' = (msgs \cup ({AcceptReplyMsg(self, m.bal, m.slot)}))` | 233 / 6289 | lost: AllCommandsAcked, SomeCommandAcked | SURVIVED |
| expanding | `SOR(\union→\)` | 532 | `/\ msgs' = (msgs \cup ({AcceptReplyMsg(self, m.bal, m.slot)}))` | 831 / 6289 | lost: AllCommandsAcked, SomeCommandAcked | SURVIVED |
| expanding | `COI(P→~P)` | 534 | `\/ /\ /\ node[self].leader = self` | 1290 / 4892 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 542 | `/\ m.slot = s` | 26488 / 2642 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 542 | `/\ m.slot = s` | 26488 / 2642 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 543 | `/\ m.bal = node[self].balPrepared} IN` | 2743 / 5159 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 543 | `/\ m.bal = node[self].balPrepared} IN` | 2743 / 5159 | all reached | SURVIVED |
| expanding | `ROR(\notin→\in)` | 548 | `/\ IF (AckEvent(c, v)) \notin Range(observed)` | 1914 / 5458 | lost: AllCommandsAcked, SomeCommandAcked | SURVIVED |
| expanding | `SOR(\union→\intersect)` | 553 | `/\ msgs' = (msgs \cup ({CommitNoticeMsg(s)}))` | 1729 / 5458 | all reached | SURVIVED |
| expanding | `SOR(\union→\)` | 553 | `/\ msgs' = (msgs \cup ({CommitNoticeMsg(s)}))` | 3179 / 5458 | all reached | SURVIVED |
| expanding | `ROR(/=→=)` | 554 | `\/ /\ /\ node[self].leader # self` | 6250 / 2279 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 554 | `\/ /\ /\ node[self].leader # self` | 6250 / 2279 | all reached | SURVIVED |
| expanding | `AOR(+→-)` | 557 | `/\ LET s == node[self].commitUpTo + 1 IN` | 781 / 2262 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 560 | `/\ /\ m.type = "CommitNotice"` | 3552 / 0 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 561 | `/\ m.upto = s` | 2078 / 930 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 561 | `/\ m.upto = s` | 2078 / 930 | all reached | SURVIVED |
| oracle_slack | `QOR(\A→\E, bounded)` | 610 | `/\ \A s \in Replicas: node[s] \in NodeStates` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(=→/=)` | 625 | `/\ observed[i].type = "Req"` | 0 / 0 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 625 | `/\ observed[i].type = "Req"` | 0 / 0 | all reached | n/a |
| oracle_slack | `AOR(-→+)` | 637 | `LET k == CHOOSE k \in 0..(j-1):` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 644 | `/\ \A j \in 1..Len(order):` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 648 | `\A c1, c2 \in Commands:` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(<→\leq)` | 649 | `(AckPosOfCmd(c1) < ReqPosOfCmd(c2))` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(<→\leq)` | 650 | `=> (OrderIdxOfCmd(order, c1) < OrderIdxOfCmd(order, c2))` | 0 / 0 | all reached | n/a |
| small_scope | `QOR(\A→\E, bounded)` | 142 | `IF \A pr \in prs: pr.votes[s].bal = 0` | 532 / 1464 | all reached | KILLED (TypeOK) |
| small_scope | `ROR(=→/=)` | 464 | `/\ ~\E m \in msgs: (m.type = "Prepare") /\ (m.bal = b)` | 1334 / 6037 | all reached | KILLED (Linearizability) |
| small_scope | `COI(P→~P)` | 464 | `/\ ~\E m \in msgs: (m.type = "Prepare") /\ (m.bal = b)` | 1334 / 6037 | all reached | KILLED (Linearizability) |
| small_scope | `COI(P→~P)` | 492 | `/\ Cardinality(prs) >= MajorityNum` | 16997 / 1464 | all reached | KILLED (Linearizability) |
| small_scope | `ROR(=→/=)` | 497 | `\/ /\ @ = "Empty"` | 3535 / 3850 | all reached | KILLED (Linearizability) |
| small_scope | `COI(P→~P)` | 497 | `\/ /\ @ = "Empty"` | 3535 / 3850 | all reached | KILLED (Linearizability) |
| small_scope | `COI(P→~P)` | 544 | `/\ Cardinality(ars) >= MajorityNum` | 83205 / 1216 | all reached | KILLED (Linearizability) |
| small_scope | `COI(P→~P)` | 554 | `\/ /\ /\ node[self].leader # self` | 6720 / 1377 | all reached | KILLED (Linearizability) |

## NbacgGuer01 (23)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(=→/=)` | 74 | `/\ IF pc[i] = "YES"` | 46162 / 18055 | n/a | SURVIVED |
| expanding | `ROR(=→/=)` | 77 | `/\ IF pc[i] = "NO"` | 47428 / 17818 | n/a | n/a |
| expanding | `ROR(=→/=)` | 86 | `\/ /\ pc[i] = "SENT"` | 25417 / 1943 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 86 | `\/ /\ pc[i] = "SENT"` | 25417 / 1943 | lost: SomeCommitted | SURVIVED |
| expanding | `ROR(=→/=)` | 90 | `\/ /\ pc[i] = "SENT"` | 27550 / 3623 | n/a | n/a |
| expanding | `COI(P→~P)` | 90 | `\/ /\ pc[i] = "SENT"` | 27550 / 3623 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 102 | `/\ someFail[i] = FALSE` | 36375 / 16910 | all reached | SURVIVED |
| expanding | `LVR(FALSE→TRUE)` | 102 | `/\ someFail[i] = FALSE` | 36375 / 16910 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 102 | `/\ someFail[i] = FALSE` | 36375 / 16910 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 110 | `/\ someFail[i] = FALSE` | 38162 / 18703 | n/a | SURVIVED |
| expanding | `LVR(FALSE→TRUE)` | 110 | `/\ someFail[i] = FALSE` | 38162 / 18703 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 110 | `/\ someFail[i] = FALSE` | 38162 / 18703 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 117 | `/\ someFail[i] = TRUE` | 2476 / 2587 | n/a | SURVIVED |
| expanding | `LVR(TRUE→FALSE)` | 117 | `/\ someFail[i] = TRUE` | 2476 / 2587 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 117 | `/\ someFail[i] = TRUE` | 2476 / 2587 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 118 | `/\ \/ pc[i] = "YES"` | 6021 / 0 | n/a | n/a |
| expanding | `COI(P→~P)` | 118 | `/\ \/ pc[i] = "YES"` | 5872 / 2845 | all reached | n/a |
| expanding | `COI(P→~P)` | 118 | `/\ \/ pc[i] = "YES"` | 6021 / 0 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 119 | `\/ pc[i] = "NO"` | 6021 / 0 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 119 | `\/ pc[i] = "NO"` | 6021 / 0 | all reached | SURVIVED |
| expanding | `ROR(>→\geq)` | 126 | `/\ nRcvdNo[i] > 0` | 11647 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 126 | `/\ nRcvdNo[i] > 0` | 9277 / 9319 | all reached | n/a |
| expanding | `COI(P→~P)` | 134 | `/\ nRcvdYes[i] >= N` | 10803 / 328 | all reached | SURVIVED |

## Paxos (8)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(<→\leq)` | 95 | `/\ maxBallot[a] < m.ballot` | 17207 / 0 | all reached | n/a |
| expanding | `ROR(=→/=)` | 123 | `IN /\ \A a \in q : \E m \in M : m.acceptor = a` | 3093 / 0 | all reached | n/a |
| expanding | `COI(P→~P)` | 146 | `/\ maxBallot[a] <= m.ballot` | 975 / 1121 | all reached | n/a |
| oracle_slack | `SOR(\union→\)` | 26 | `value : Values \union {any}]` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(<→\leq)` | 198 | `/\ m.maxValue = none \/ 0 < m.maxVBallot` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(=→/=)` | 213 | `IN /\ \A a \in q : \E m \in M : m.acceptor = a` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 214 | `/\ \E m \in M : m.value = v` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 217 | `/\ \A v, w \in Values : PaxosDecidable(v) /\ PaxosDecidable(w) => v = w` | 0 / 0 | all reached | n/a |

## Percolator (19)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `SOR(\union→\intersect)` | 184 | `/\ key_lock' = [key_lock EXCEPT ![k] = @ \union {[ts \|-> start_ts, primary \|-> primary]}` | 24868 / 60184 | lost: SecondaryKeyCommitted, SomeTxnCommitted | SURVIVED |
| expanding | `SOR(\union→\)` | 184 | `/\ key_lock' = [key_lock EXCEPT ![k] = @ \union {[ts \|-> start_ts, primary \|-> primary]}` | 24868 / 60184 | lost: SecondaryKeyCommitted, SomeTxnCommitted | SURVIVED |
| expanding | `ROR(=→/=)` | 246 | `/\ IF client_key[c].pending = {}` | 7092 / 60184 | n/a | SURVIVED |
| oracle_slack | `ROR(\leq→<)` | 74 | `\E l \in key_lock[k] : l.ts <= ts` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 351 | `/\ \A k \in KEY :` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(<→\leq)` | 353 | `key_write[k][n].ts < key_write[k][n + 1].start_ts` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 354 | `/\ \A k \in KEY :` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(<→\leq)` | 356 | `key_write[k][n].start_ts < key_write[k][n].ts` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 360 | `/\ \A k \in KEY :` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 364 | `/\ \A c \in CLIENT :` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 368 | `\A k \in client_key[c].secondary :` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 372 | `\A c \in CLIENT :` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 385 | `/\ \A k \in secondary :` | 0 / 0 | all reached | n/a |
| oracle_slack | `AOR(-→+)` | 389 | `/\ ~hasLockLE(k, start_ts - 1)` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(<→\leq)` | 396 | `key_write[k][Len(key_write[k])].ts < start_ts)` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 401 | `\A c \in CLIENT :` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(/=→=)` | 403 | `/\ client_ts[c].commit_ts # 0` | 0 / 0 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 403 | `/\ client_ts[c].commit_ts # 0` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 409 | `\A k \in KEY :` | 0 / 0 | all reached | n/a |

## Peterson (6)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(=→/=)` | 71 | `a4(self) == /\ pc[self] = "a4"` | 18 / 0 | all reached | n/a |
| expanding | `COI(P→~P)` | 71 | `a4(self) == /\ pc[self] = "a4"` | 18 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 93 | `/\ \A p \in ProcSet : c[p] <=> pc[p] \in {"a2", "a3", "cs", "a4"}` | 0 / 0 | all reached | n/a |
| oracle_slack | `COR(\equiv→=>)` | 93 | `/\ \A p \in ProcSet : c[p] <=> pc[p] \in {"a2", "a3", "cs", "a4"}` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 94 | `/\ \A p \in ProcSet : pc[p] \in {"cs", "a4"}` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 96 | `/\ \A i, j \in ProcSet: (i # j) => ~(lockcs(i) /\ lockcs(j))` | 0 / 0 | all reached | n/a |

## Raft (13)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(=→/=)` | 79 | `/\ LastTerm(log[i]) = LogTerm(j, Len(log[i]))` | 132 / 1860 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 79 | `/\ LastTerm(log[i]) = LogTerm(j, Len(log[i]))` | 132 / 1860 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 94 | `/\ CanRollbackOplog(i, j)` | 7722 / 0 | n/a | TIMEOUT |
| expanding | `ROR(=→/=)` | 133 | `/\ state' = [index \in Server \|-> IF index = i THEN Leader ELSE Follower]` | 5382 / 2040 | all reached | TIMEOUT |
| expanding | `ROR(=→/=)` | 139 | `/\ state[i] = Leader` | 62407 / 1200 | all reached | TIMEOUT |
| expanding | `COI(P→~P)` | 139 | `/\ state[i] = Leader` | 62407 / 1200 | all reached | TIMEOUT |
| oracle_slack | `ROR(\geq→>)` | 108 | `/\ Len(log[node]) >= logIndex` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(=→/=)` | 109 | `/\ LogTerm(me, logIndex) = LogTerm(node, logIndex) }` | 0 / 0 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 109 | `/\ LogTerm(me, logIndex) = LogTerm(node, logIndex) }` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(\in→\notin)` | 111 | `/\ Agree(me, logIndex) \in Quorum` | 0 / 0 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 111 | `/\ Agree(me, logIndex) \in Quorum` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 117 | `IN  \E j \in Server:` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 122 | `\A i \in Server: ~RollbackCommitted(i)` | 0 / 0 | all reached | n/a |

## RaftMongo (15)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(=→/=)` | 87 | `/\ LastTerm(log[i]) = LogTerm(j, Len(log[i]))` | 720 / 37500 | all reached | n/a |
| expanding | `COI(P→~P)` | 87 | `/\ LastTerm(log[i]) = LogTerm(j, Len(log[i]))` | 720 / 37500 | all reached | n/a |
| expanding | `ROR(=→/=)` | 159 | `/\ state[leader] = Leader` | 10365 / 7488 | all reached | n/a |
| expanding | `COI(P→~P)` | 159 | `/\ state[leader] = Leader` | 10365 / 7488 | n/a | n/a |
| expanding | `ROR(<→\leq)` | 166 | `\/ commitPoint[i].term < commitPoint[j].term` | 1191 / 0 | all reached | n/a |
| expanding | `COI(P→~P)` | 167 | `\/ /\ commitPoint[i].term = commitPoint[j].term` | 882 / 0 | all reached | n/a |
| expanding | `ROR(<→>)` | 168 | `/\ commitPoint[i].index < commitPoint[j].index` | 882 / 0 | all reached | n/a |
| expanding | `COI(P→~P)` | 168 | `/\ commitPoint[i].index < commitPoint[j].index` | 882 / 0 | all reached | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 125 | `\E j \in Server:` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 130 | `\A i \in Server: ~RollbackCommitted(i)` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 201 | `/\ \E j \in Server:` | 0 / 0 | n/a | n/a |
| oracle_slack | `ROR(=→/=)` | 204 | `\/ /\ LastTerm(log[i]) = commitPoint[i].term` | 0 / 0 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 204 | `\/ /\ LastTerm(log[i]) = commitPoint[i].term` | 0 / 0 | n/a | n/a |
| oracle_slack | `ROR(\leq→<)` | 205 | `/\ Len(log[i]) <= commitPoint[i].index` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 207 | `NeverRollbackBeforeCommitPoint == \A i \in Server: ~RollbackBeforeCommitPoint(i)` | 0 / 0 | all reached | n/a |

## SchedulingAllocator (1)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| oracle_slack | `QOR(\A→\E, bounded)` | 129 | `\A c1,c2 \in Clients : c1 # c2 => alloc[c1] \cap alloc[c2] = {}` | 0 / 0 | all reached | n/a |

## SimpleAllocator (2)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `COR(\land→=>)` | 43 | `/\ unsat[c] = {} /\ alloc[c] = {}` | 624 / 0 | all reached | SURVIVED |
| oracle_slack | `QOR(\A→\E, bounded)` | 79 | `\A c1,c2 \in Clients : c1 # c2 => alloc[c1] \cap alloc[c2] = {}` | 0 / 0 | all reached | n/a |

## SpanTree (2)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(\in→\notin)` | 54 | `Nbrs(n) == {m \in Nodes : {m, n} \in Edges}` | 95 / 1235 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 67 | `/\ dist = [n \in Nodes \|-> IF n = Root THEN 0 ELSE MaxCardinality]` | 11 / 1236 | lost: TreeComplete | SURVIVED |

## StandardRaft (64)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(\in→\notin)` | 130 | `IF m \in DOMAIN messages` | 40442 / 59986 | lost: FollowerLearnsCommit, SomeValueAcked | SURVIVED |
| expanding | `ROR(=→/=)` | 146 | `IF /\ m.mtype = AppendEntriesRequest` | 11152 / 0 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 146 | `IF /\ m.mtype = AppendEntriesRequest` | 11152 / 0 | n/a | SURVIVED |
| expanding | `ROR(=→/=)` | 147 | `/\ m.mentries = <<>>` | 11152 / 0 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 147 | `/\ m.mentries = <<>>` | 11152 / 0 | n/a | SURVIVED |
| expanding | `AOR(+→-)` | 176 | `![response] = @ + 1]` | 5552 / 13406 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 184 | `/\ \/ /\ term_match = EqualTerm` | 13444 / 86404 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 185 | `/\ m.mterm = currentTerm[m.mdest]` | 13444 / 86404 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 185 | `/\ m.mterm = currentTerm[m.mdest]` | 13444 / 86404 | all reached | SURVIVED |
| expanding | `QOR(\A→\E, bounded)` | 192 | `Max(s) == CHOOSE x \in s : \A y \in s : x >= y` | 3599 / 4575 | all reached | SURVIVED |
| expanding | `LVR(FALSE→TRUE)` | 208 | `/\ pendingResponse = [i \in Server \|-> [j \in Server \|-> FALSE]]` | 90845 / 86637 | all reached | SURVIVED |
| expanding | `AOR(+→-)` | 246 | `/\ currentTerm' = [currentTerm EXCEPT ![i] = currentTerm[i] + 1]` | 1277 / 86636 | lost: FollowerLearnsCommit, SomeValueAcked | SURVIVED |
| expanding | `AOR(+→-)` | 252 | `mterm         \|-> currentTerm[i] + 1,` | 46 / 86636 | lost: FollowerLearnsCommit, SomeValueAcked | SURVIVED |
| expanding | `ROR(/=→=)` | 264 | `/\ i /= j` | 7612 / 83837 | lost: FollowerLearnsCommit, SomeValueAcked | SURVIVED |
| expanding | `COI(P→~P)` | 264 | `/\ i /= j` | 7612 / 83837 | n/a | SURVIVED |
| expanding | `LVR(FALSE→TRUE)` | 298 | `[j \in Server \|-> FALSE]]` | 2554 / 86021 | lost: FollowerLearnsCommit, SomeValueAcked | SURVIVED |
| expanding | `ROR(\geq→>)` | 324 | `/\ matchIndex[i][k] >= index }` | 138 / 23892 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 340 | `IF acked[v] = FALSE` | 20272 / 24202 | n/a | SURVIVED |
| expanding | `LVR(FALSE→TRUE)` | 340 | `IF acked[v] = FALSE` | 24202 / 24202 | lost: SomeValueAcked | SURVIVED |
| expanding | `COI(P→~P)` | 350 | `/\ m.mterm > currentTerm[m.mdest]` | 2619 / 86628 | n/a | SURVIVED |
| expanding | `ROR(>→\geq)` | 365 | `logOk == \/ m.mlastLogTerm > LastTerm(log[i])` | 1092 / 704 | n/a | SURVIVED |
| expanding | `ROR(=→/=)` | 366 | `\/ /\ m.mlastLogTerm = LastTerm(log[i])` | 528 / 86583 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 366 | `\/ /\ m.mlastLogTerm = LastTerm(log[i])` | 528 / 86583 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 366 | `\/ /\ m.mlastLogTerm = LastTerm(log[i])` | 528 / 86583 | n/a | SURVIVED |
| expanding | `ROR(\geq→>)` | 367 | `/\ m.mlastLogIndex >= Len(log[i])` | 528 / 86583 | lost: FollowerLearnsCommit, SomeValueAcked | SURVIVED |
| expanding | `COI(P→~P)` | 367 | `/\ m.mlastLogIndex >= Len(log[i])` | 528 / 86583 | n/a | SURVIVED |
| expanding | `ROR(=→/=)` | 368 | `grant == /\ m.mterm = currentTerm[i]` | 5997 / 85115 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 368 | `grant == /\ m.mterm = currentTerm[i]` | 5997 / 85115 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 369 | `/\ logOk` | 528 / 86583 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 372 | `/\ \/ grant  /\ votedFor' = [votedFor EXCEPT ![i] = j]` | 110 / 86583 | lost: FollowerLearnsCommit, SomeValueAcked | SURVIVED |
| expanding | `SOR(\union→\intersect)` | 396 | `votesGranted[i] \cup {j}]` | 350 / 86371 | lost: FollowerLearnsCommit, SomeValueAcked | SURVIVED |
| expanding | `SOR(\union→\)` | 396 | `votesGranted[i] \cup {j}]` | 350 / 86371 | lost: FollowerLearnsCommit, SomeValueAcked | SURVIVED |
| expanding | `COD(~→drop)` | 397 | `\/ /\ ~m.mvoteGranted` | 20773 / 18055 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 397 | `\/ /\ ~m.mvoteGranted` | 20773 / 18055 | n/a | SURVIVED |
| expanding | `ROR(=→/=)` | 407 | `\/ m.mprevLogIndex = 0` | 32525 / 56931 | lost: FollowerLearnsCommit, SomeValueAcked | SURVIVED |
| expanding | `COI(P→~P)` | 407 | `\/ m.mprevLogIndex = 0` | 32525 / 56931 | lost: FollowerLearnsCommit, SomeValueAcked | SURVIVED |
| expanding | `ROR(\leq→<)` | 409 | `/\ m.mprevLogIndex <= Len(log[i])` | 7376 / 14672 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 410 | `/\ m.mprevLogTerm = log[i][m.mprevLogIndex].term` | 7376 / 14672 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 410 | `/\ m.mprevLogTerm = log[i][m.mprevLogIndex].term` | 7376 / 14672 | all reached | SURVIVED |
| expanding | `LVR(FALSE→TRUE)` | 424 | `msuccess        \|-> FALSE,` | 9058 / 9058 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 448 | `\/ /\ m.mentries = <<>>` | 288 / 290 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 448 | `\/ /\ m.mentries = <<>>` | 288 / 290 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 448 | `\/ /\ m.mentries = <<>>` | 288 / 290 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 449 | `/\ Len(log[i]) > m.mprevLogIndex` | 288 / 290 | n/a | SURVIVED |
| expanding | `ROR(=→/=)` | 468 | `[] NeedsTruncation(m, i , index) /\ m.mentries = <<>> ->` | 288 / 290 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 468 | `[] NeedsTruncation(m, i , index) /\ m.mentries = <<>> ->` | 288 / 290 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 468 | `[] NeedsTruncation(m, i , index) /\ m.mentries = <<>> ->` | 288 / 290 | n/a | SURVIVED |
| expanding | `LVR(TRUE→FALSE)` | 478 | `msuccess        \|-> TRUE,` | 33807 / 56931 | lost: FollowerLearnsCommit, SomeValueAcked | SURVIVED |
| expanding | `AOR(-→+)` | 501 | `Max({nextIndex[i][j] - 1, 1})]` | 3587 / 3587 | all reached | ERROR |
| expanding | `LVR(FALSE→TRUE)` | 503 | `/\ pendingResponse' = [pendingResponse EXCEPT ![i][j] = FALSE]` | 23104 / 48024 | all reached | SURVIVED |
| oracle_slack | `ROR(<→\leq)` | 549 | `IF commitIndex[s1] < commitIndex[s2]` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 557 | `\A s1, s2 \in Server :` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(=→/=)` | 558 | `IF s1 = s2` | 0 / 0 | all reached | n/a |
| oracle_slack | `ROR(>→\geq)` | 562 | `IN IF lowest_common_ci > 0` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 563 | `THEN \A index \in 1..lowest_common_ci : log[s1][index] = log[s2][index]` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 570 | `\A v \in Value :` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 574 | `~\E i \in Server :` | 0 / 0 | n/a | n/a |
| oracle_slack | `ROR(>→\geq)` | 580 | `/\ currentTerm[l] > currentTerm[i]` | 0 / 0 | n/a | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 590 | `IF \E i \in Server : state[i] = Leader /\ commitIndex[i] > 0` | 0 / 0 | n/a | n/a |
| oracle_slack | `ROR(=→/=)` | 595 | `/\ Cardinality(quorum) = (Cardinality(Server) \div 2) + 1` | 0 / 0 | n/a | n/a |
| oracle_slack | `AOR(\div→%)` | 595 | `/\ Cardinality(quorum) = (Cardinality(Server) \div 2) + 1` | 0 / 0 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 595 | `/\ Cardinality(quorum) = (Cardinality(Server) \div 2) + 1` | 0 / 0 | n/a | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 597 | `/\ \A j \in quorum :` | 0 / 0 | all reached | n/a |
| small_scope | `COI(P→~P)` | 408 | `\/ /\ m.mprevLogIndex > 0` | 7376 / 14672 | all reached | KILLED (CommittedEntriesReachMajority) |

## SwarmKit (27)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(=→/=)` | 229 | `/\ services[sid].remove = FALSE \* We weren't trying to remove sid` | 344 / 1060 | all reached | SURVIVED |
| expanding | `LVR(FALSE→TRUE)` | 229 | `/\ services[sid].remove = FALSE \* We weren't trying to remove sid` | 344 / 1060 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 229 | `/\ services[sid].remove = FALSE \* We weren't trying to remove sid` | 344 / 1060 | all reached | n/a |
| expanding | `ROR(=→/=)` | 230 | `/\ newSpec.remove = FALSE       \* and we still aren't.` | 3180 / 1794 | all reached | SURVIVED |
| expanding | `LVR(FALSE→TRUE)` | 230 | `/\ newSpec.remove = FALSE       \* and we still aren't.` | 3180 / 1794 | all reached | n/a |
| expanding | `COI(P→~P)` | 230 | `/\ newSpec.remove = FALSE       \* and we still aren't.` | 3180 / 1794 | all reached | SURVIVED |
| expanding | `LVR(TRUE→FALSE)` | 246 | `/\ services' = [services EXCEPT ![sid].remove = TRUE]` | 344 / 1176 | all reached | n/a |
| expanding | `COD(~→drop)` | 294 | `/\ ~services[sid].remove              \* that we're not trying to remove` | 2120 / 4396 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 294 | `/\ ~services[sid].remove              \* that we're not trying to remove` | 2120 / 4396 | all reached | n/a |
| expanding | `COI(P→~P)` | 316 | `/\ \A task \in TasksOfVSlot(sid, slot) :    \* If all tasks in `slot' are` | 2400 / 0 | all reached | n/a |
| expanding | `COD(~→drop)` | 317 | `~Runnable(task)                       \* dead (not runnable) and` | 2400 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 318 | `/\ \E task \in TasksOfVSlot(sid, slot) :    \* there is some task that` | 3264 / 1020 | all reached | n/a |
| expanding | `ROR(/=→=)` | 319 | `task.desired_state # remove           \* we're not trying to remove,` | 3264 / 1020 | all reached | SURVIVED |
| expanding | `ROR(\in→\notin)` | 342 | `State(t) \in { complete, shutdown, failed, rejected } }` | 3740 / 0 | all reached | SURVIVED |
| expanding | `ROR(>→\geq)` | 344 | `/\ Cardinality(termTasksInSlot) > maxTerminated    \* Too many tasks for slot` | 828 / 0 | all reached | n/a |
| expanding | `COI(P→~P)` | 344 | `/\ Cardinality(termTasksInSlot) > maxTerminated    \* Too many tasks for slot` | 828 / 114 | all reached | n/a |
| expanding | `COI(P→~P)` | 358 | `/\ Runnable(oldT)                           \* Victim must be runnable` | 288 / 2026 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 359 | `/\ oldT.desired_state \prec shutdown        \* and we're not trying to kill it` | 3180 / 832 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 373 | `/\ t.desired_state = ready         \* (and not e.g. `remove')` | 3640 / 0 | all reached | n/a |
| expanding | `COI(P→~P)` | 373 | `/\ t.desired_state = ready         \* (and not e.g. `remove')` | 3640 / 0 | all reached | n/a |
| expanding | `COI(P→~P)` | 375 | `/\ \A other \in TasksOfVSlot(t.service, VSlot(t)) \ {t} :` | 672 / 0 | all reached | n/a |
| expanding | `COD(~→drop)` | 376 | `~Runnable(other)             \* All other tasks have finished` | 672 / 0 | all reached | n/a |
| expanding | `ROR(=→/=)` | 433 | `/\ State(t) = pending` | 5172 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 433 | `/\ State(t) = pending` | 5172 / 0 | all reached | SURVIVED |
| oracle_slack | `ROR(=→/=)` | 554 | `/\ assigned \preceq State(t) => t.node \in Node \/ State(t) = rejected` | 0 / 0 | n/a | n/a |
| oracle_slack | `COI(P→~P)` | 554 | `/\ assigned \preceq State(t) => t.node \in Node \/ State(t) = rejected` | 0 / 0 | all reached | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 558 | `/\ \A t2 \in tasks : Id(t) = Id(t2) => t = t2` | 0 / 0 | all reached | n/a |

## TCommit (1)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| oracle_slack | `QOR(\A→\E, bounded)` | 59 | `\A rm1, rm2 \in RM : ~ /\ rmState[rm1] = "aborted"` | 0 / 0 | all reached | n/a |

## TwoPhase (9)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(\in→\notin)` | 80 | `/\ [type \|-> "Prepared", rm \|-> rm] \in msgs` | 565 / 0 | all reached | SURVIVED |
| expanding | `COI(P→~P)` | 80 | `/\ [type \|-> "Prepared", rm \|-> rm] \in msgs` | 565 / 0 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 89 | `/\ tmState = "init"` | 27 / 8 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 89 | `/\ tmState = "init"` | 27 / 8 | all reached | SURVIVED |
| expanding | `ROR(=→/=)` | 90 | `/\ tmPrepared = RM` | 335 / 8 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 90 | `/\ tmPrepared = RM` | 335 / 8 | all reached | SURVIVED |
| expanding | `SOR(\union→\)` | 110 | `/\ msgs' = msgs \cup {[type \|-> "Prepared", rm \|-> rm]}` | 38 / 272 | lost: SomeRMCommitted | SURVIVED |
| expanding | `ROR(=→/=)` | 118 | `/\ rmState[rm] = "working"` | 117 / 37 | n/a | SURVIVED |
| expanding | `COI(P→~P)` | 118 | `/\ rmState[rm] = "working"` | 117 / 37 | all reached | SURVIVED |

## VSR (50)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `ROR(\in→\notin)` | 229 | `IF m \in DOMAIN msgs` | 1333 / 79697 | lost: ViewChangeCompleted, WriteAcknowledged | n/a |
| expanding | `ROR(=→/=)` | 274 | `/\ m.dest = r` | 83873 / 79870 | lost: WriteAcknowledged | n/a |
| expanding | `COI(P→~P)` | 274 | `/\ m.dest = r` | 83873 / 79870 | lost: WriteAcknowledged | n/a |
| expanding | `AOR(+→-)` | 288 | `1 + ((v-1) % ReplicaCount)` | 13160 / 76434 | lost: ViewChangeCompleted | n/a |
| expanding | `AOR(%→\div)` | 288 | `1 + ((v-1) % ReplicaCount)` | 74126 / 76434 | all reached | n/a |
| expanding | `LVR(FALSE→TRUE)` | 304 | `/\ rep_sent_dvc' = [rep_sent_dvc EXCEPT ![r] = FALSE]` | 3380 / 79814 | lost: ViewChangeCompleted | n/a |
| expanding | `LVR(FALSE→TRUE)` | 305 | `/\ rep_sent_sv' = [rep_sent_sv EXCEPT ![r] = FALSE]` | 36394 / 79814 | lost: ViewChangeCompleted | n/a |
| expanding | `LVR(TRUE→FALSE)` | 325 | `executed       \|-> TRUE]` | 1366 / 79879 | lost: WriteAcknowledged | n/a |
| expanding | `LVR(FALSE→TRUE)` | 343 | `/\ rep_sent_dvc = [r \in replica_ids \|-> FALSE]` | 2695 / 2695 | all reached | n/a |
| expanding | `LVR(FALSE→TRUE)` | 344 | `/\ rep_sent_sv = [r \in replica_ids \|-> FALSE]` | 2695 / 2695 | all reached | n/a |
| expanding | `COI(P→~P)` | 372 | `/\ IsPrimary(r)` | 35237 / 78513 | all reached | n/a |
| expanding | `ROR(=→/=)` | 373 | `/\ rep_status[r] = Normal` | 5834 / 78513 | n/a | n/a |
| expanding | `COI(P→~P)` | 373 | `/\ rep_status[r] = Normal` | 5834 / 78513 | all reached | n/a |
| expanding | `AOR(+→-)` | 377 | `op_number  == Len(rep_log[r]) + 1` | 2814 / 78513 | lost: WriteAcknowledged | n/a |
| expanding | `LVR(FALSE→TRUE)` | 388 | `executed       \|-> FALSE]]` | 134410 / 56667 | all reached | n/a |
| expanding | `ROR(=→/=)` | 412 | `/\ rep_status[r] = Normal` | 20410 / 73131 | n/a | n/a |
| expanding | `COI(P→~P)` | 412 | `/\ rep_status[r] = Normal` | 20410 / 73131 | all reached | n/a |
| expanding | `ROR(=→/=)` | 413 | `/\ m.view_number = View(r)` | 1020 / 73131 | n/a | n/a |
| expanding | `COI(P→~P)` | 413 | `/\ m.view_number = View(r)` | 1020 / 73131 | all reached | n/a |
| expanding | `ROR(=→/=)` | 414 | `/\ m.op_number = rep_op_number[r] + 1` | 187 / 73131 | n/a | n/a |
| expanding | `COI(P→~P)` | 414 | `/\ m.op_number = rep_op_number[r] + 1` | 187 / 73131 | all reached | n/a |
| expanding | `ROR(\leq→\geq)` | 423 | `executed       \|-> m.op_number <= m.commit_number]` | 74416 / 70660 | all reached | n/a |
| expanding | `COI(P→~P)` | 468 | `/\ IsPrimary(r)` | 4226 / 53909 | all reached | n/a |
| expanding | `LVR(TRUE→FALSE)` | 476 | `/\ rep_client_table' = [rep_client_table EXCEPT ![r][op.client_id].executed = TRUE]` | 20622 / 53757 | n/a | n/a |
| expanding | `LVR(TRUE→FALSE)` | 477 | `/\ aux_client_acked' = [aux_client_acked EXCEPT ![op.operation] = TRUE]` | 53909 / 53909 | n/a | n/a |
| expanding | `COI(P→~P)` | 502 | `/\ ~IsPrimary(r)` | 187 / 591 | all reached | n/a |
| expanding | `COI(P→~P)` | 503 | `/\ r # rDest` | 188 / 591 | all reached | n/a |
| expanding | `ROR(>→\geq)` | 507 | `/\ m.op_number > rep_op_number[r] + 1` | 851 / 0 | all reached | n/a |
| expanding | `COI(P→~P)` | 507 | `/\ m.op_number > rep_op_number[r] + 1` | 851 / 404 | all reached | n/a |
| expanding | `ROR(=→/=)` | 534 | `/\ rep_status[r] = Normal` | 39 / 244 | n/a | n/a |
| expanding | `COI(P→~P)` | 534 | `/\ rep_status[r] = Normal` | 39 / 244 | all reached | n/a |
| expanding | `AOR(+→-)` | 541 | `first_op      \|-> m.op_number + 1,` | 135 / 291 | all reached | n/a |
| expanding | `COI(P→~P)` | 560 | `/\ rep_op_number[r] = m.first_op - 1` | 31 / 134 | all reached | n/a |
| expanding | `COD(~→drop)` | 585 | `/\ ~IsPrimary(r)` | 5919 / 18334 | n/a | n/a |
| expanding | `COI(P→~P)` | 585 | `/\ ~IsPrimary(r)` | 5919 / 18334 | all reached | n/a |
| expanding | `AOR(+→-)` | 591 | `/\ Broadcast(NewSVCMessage(r, View(r) + 1), r)` | 130 / 79814 | lost: ViewChangeCompleted | n/a |
| expanding | `ROR(=→/=)` | 634 | `/\ rep_status[r] = ViewChange` | 8792 / 72703 | n/a | n/a |
| expanding | `COI(P→~P)` | 634 | `/\ rep_status[r] = ViewChange` | 8792 / 72703 | all reached | n/a |
| expanding | `SOR(\union→\intersect)` | 635 | `/\ rep_svc_recv' = [rep_svc_recv EXCEPT ![r] = @ \union {m}]` | 37529 / 71616 | all reached | n/a |
| expanding | `SOR(\union→\)` | 635 | `/\ rep_svc_recv' = [rep_svc_recv EXCEPT ![r] = @ \union {m}]` | 57648 / 71616 | all reached | n/a |
| expanding | `COI(P→~P)` | 656 | `/\ Cardinality(rep_svc_recv[r]) >= ReplicaCount \div 2` | 12954 / 59886 | all reached | n/a |
| expanding | `ROR(=→/=)` | 666 | `IN \/ /\ Primary(View(r)) = r` | 17225 / 52698 | all reached | n/a |
| expanding | `COI(P→~P)` | 666 | `IN \/ /\ Primary(View(r)) = r` | 17225 / 52698 | all reached | n/a |
| expanding | `SOR(\union→\)` | 667 | `/\ rep_dvc_recv' = [rep_dvc_recv EXCEPT ![r] = @ \union {msg}]` | 20240 / 52698 | all reached | n/a |
| expanding | `ROR(/=→=)` | 669 | `\/ /\ Primary(View(r)) # r` | 4940 / 73964 | lost: ViewChangeCompleted | n/a |
| expanding | `COI(P→~P)` | 669 | `\/ /\ Primary(View(r)) # r` | 4940 / 73964 | lost: ViewChangeCompleted | n/a |
| expanding | `COI(P→~P)` | 703 | `/\ View(r) = m.view_number` | 15514 / 36878 | all reached | n/a |
| expanding | `SOR(\union→\intersect)` | 704 | `/\ rep_dvc_recv' = [rep_dvc_recv EXCEPT ![r] = @ \union {m}]` | 29366 / 36878 | all reached | n/a |
| expanding | `ROR(=→/=)` | 729 | `IF HighestLog(r) = <<>>` | 17538 / 34748 | n/a | n/a |
| oracle_slack | `COI(P→~P)` | 951 | `\/ v \notin DOMAIN aux_client_acked` | 0 / 0 | all reached | n/a |

## ZenWithTerms (34)

| class | operator | line | source | states new / missing | witness goals | larger bound |
|---|---|---:|---|---|---|---|
| expanding | `COI(P→~P)` | 64 | `/\ IsQuorum(votes, lastCommittedConfiguration[n])` | 1628 / 120796 | n/a | n/a |
| expanding | `COI(P→~P)` | 65 | `/\ IsQuorum(votes, lastAcceptedConfiguration[n])` | 1628 / 120796 | n/a | n/a |
| expanding | `SOR(\union→\intersect)` | 128 | `/\ messages' = messages \cup { joinRequest }` | 512 / 128808 | lost: ReconfigCommitted, ValueCommitted | n/a |
| expanding | `SOR(\union→\)` | 128 | `/\ messages' = messages \cup { joinRequest }` | 512 / 128808 | lost: ReconfigCommitted, ValueCommitted | n/a |
| expanding | `ROR(=→/=)` | 136 | `/\ m.term = currentTerm[n]` | 27246 / 112058 | lost: ReconfigCommitted | n/a |
| expanding | `COI(P→~P)` | 136 | `/\ m.term = currentTerm[n]` | 27246 / 112058 | n/a | n/a |
| expanding | `SOR(\union→\intersect)` | 188 | `/\ messages' = messages \cup publishRequests` | 5234 / 119168 | lost: ReconfigCommitted, ValueCommitted | n/a |
| expanding | `SOR(\union→\)` | 188 | `/\ messages' = messages \cup publishRequests` | 7992 / 119168 | lost: ReconfigCommitted, ValueCommitted | n/a |
| expanding | `SOR(\union→\intersect)` | 210 | `/\ messages' = messages \cup {response}` | 104468 / 82416 | lost: ReconfigCommitted, ValueCommitted | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 280 | `\A n \in Nodes :` | n/a | n/a | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 304 | `/\ \E mc \in messages:` | n/a | n/a | n/a |
| oracle_slack | `ROR(=→/=)` | 306 | `/\ mp.term = mc.term` | -1 / -1 | n/a | n/a |
| oracle_slack | `COI(P→~P)` | 306 | `/\ mp.term = mc.term` | n/a | n/a | n/a |
| oracle_slack | `ROR(=→/=)` | 307 | `/\ mp.version = mc.version` | -1 / -1 | n/a | n/a |
| oracle_slack | `COI(P→~P)` | 307 | `/\ mp.version = mc.version` | n/a | n/a | n/a |
| oracle_slack | `ROR(<→\leq)` | 312 | `/\ d.prevV < d.nextV` | -1 / -1 | all reached | n/a |
| oracle_slack | `ROR(=→/=)` | 316 | `d1.nextT = d2.prevT /\ d1.nextV = d2.prevV` | -1 / -1 | all reached | n/a |
| oracle_slack | `ROR(=→/=)` | 316 | `d1.nextT = d2.prevT /\ d1.nextV = d2.prevV` | 0 / 0 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 316 | `d1.nextT = d2.prevT /\ d1.nextV = d2.prevV` | n/a | n/a | n/a |
| oracle_slack | `COI(P→~P)` | 316 | `d1.nextT = d2.prevT /\ d1.nextV = d2.prevV` | n/a | n/a | n/a |
| oracle_slack | `ROR(\geq→>)` | 323 | `/\ m2.term >= m1.term` | n/a | n/a | n/a |
| oracle_slack | `ROR(\in→\notin)` | 335 | `\/ [prevT \|-> m1.term, prevV \|-> m1.version, nextT \|-> m2.term, nextV \|-> m2.version] ` | n/a | n/a | n/a |
| oracle_slack | `COI(P→~P)` | 335 | `\/ [prevT \|-> m1.term, prevV \|-> m1.version, nextT \|-> m2.term, nextV \|-> m2.version] ` | n/a | n/a | n/a |
| oracle_slack | `COI(P→~P)` | 335 | `\/ [prevT \|-> m1.term, prevV \|-> m1.version, nextT \|-> m2.term, nextV \|-> m2.version] ` | n/a | n/a | n/a |
| oracle_slack | `ROR(\in→\notin)` | 336 | `\/ [prevT \|-> m2.term, prevV \|-> m2.version, nextT \|-> m1.term, nextV \|-> m1.version] ` | -1 / -1 | all reached | n/a |
| oracle_slack | `COI(P→~P)` | 336 | `\/ [prevT \|-> m2.term, prevV \|-> m2.version, nextT \|-> m1.term, nextV \|-> m1.version] ` | n/a | n/a | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 339 | `\E v \in InitialVersions :` | n/a | n/a | n/a |
| oracle_slack | `QOR(\E→\A, bounded)` | 340 | `/\ \E n \in Nodes : v = initialAcceptedVersion[n]` | n/a | n/a | n/a |
| oracle_slack | `COI(P→~P)` | 342 | `/\ IsQuorum(votes, initialConfiguration)` | n/a | n/a | n/a |
| oracle_slack | `ROR(\leq→\geq)` | 343 | `/\ \A n \in votes : initialAcceptedVersion[n] <= v` | n/a | n/a | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 343 | `/\ \A n \in votes : initialAcceptedVersion[n] <= v` | n/a | n/a | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 351 | `=> (\A mprq \in messages: (/\ mprq.method  = PublishRequest` | n/a | n/a | n/a |
| oracle_slack | `QOR(\A→\E, bounded)` | 362 | `=> (\A mprq \in messages: mprq.method = PublishRequest` | n/a | n/a | n/a |
| oracle_slack | `ROR(>→\geq)` | 363 | `=> (mprq.term > mc.term => mprq.version > mc.version))` | -1 / -1 | all reached | n/a |
