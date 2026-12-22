# Seeded historical bugs: catalogue

Recorded 2026-12-21, before the seeded copies (`*_seeded*.tla/.cfg`) were deleted and the corpus specs
were updated to their latest upstream versions. Each entry keeps the bug's provenance and the **exact**
seeded-vs-fixed diff against the spec version it was originally seeded into. Use this file to re-seed
the bugs into the updated specs. The machine-readable catalogue is `configs/seeded_faults.json`.

Catalogue description: Real-fault ground truth: historical TLA+ specification bugs re-introduced into copies of the current corpus specs (<Module>_seeded[_tag].tla, one fault per file, otherwise identical to the fixed spec). 'fixed' = the corpus spec + corpus cfg; 'seeded' = the buggy copy + a discovery cfg that reproduces how the bug was found (module-agnostic, so it also runs against the fixed spec). fault_class 'model' = bug in the system behaviour, 'oracle' = bug in the checked property. evidence A = buggy and fixing commits retrievable; B = buggy design shipped/documented upstream; C = reconstructed from a description. 'expected' overrides the default expected discovery verdicts (fixed: pass). 'expensive' = discovery run exceeds the default budget. Evaluated by scripts/evaluate.py faults (EVALUATION.md section 6).

| id | spec | class | property kind | origin | issue |
|---|---|---|---|---|---|
| `Huang-idleldr` | Huang | model | deadlock | https://github.com/tlaplus/Examples | – |
| `Huang-terminated` | Huang | oracle | safety | https://github.com/tlaplus/Examples | – |
| `Huang-vacuous` | Huang | oracle | safety | https://github.com/tlaplus/Examples | – |
| `AbaAsynByz-guard` | AbaAsynByz | model | safety | https://github.com/tlaplus/Examples | https://github.com/tlaplus/Examples/issues/80 |
| `AbaAsynByz-fairness` | AbaAsynByz | model | liveness | https://github.com/tlaplus/Examples | – |
| `BcastByz-fairness` | BcastByz | model | liveness | https://github.com/tlaplus/Examples | – |
| `KVsnap-emptywk` | KVsnap | model | safety | https://github.com/tlaplus/Examples | – |
| `SimpleAllocator-fairness` | SimpleAllocator | model | liveness | https://github.com/tlaplus/Examples | – |
| `CrdbParallelCommits-54130` | CrdbParallelCommits | model | liveness | https://github.com/cockroachdb/cockroach | https://github.com/cockroachdb/cockroach/issues/54130 |
| `CrdbParallelCommits-37866` | CrdbParallelCommits | model | assertion | https://github.com/cockroachdb/cockroach | https://github.com/cockroachdb/cockroach/issues/37866 |
| `ZenWithTerms-34` | ZenWithTerms | model | safety | https://github.com/elastic/elasticsearch-formal-models | https://github.com/elastic/elasticsearch-formal-models/pull/34 |
| `ZenWithTerms-32` | ZenWithTerms | model | safety | https://github.com/elastic/elasticsearch-formal-models | https://github.com/elastic/elasticsearch-formal-models/pull/32 |
| `FPaxos-decided` | FPaxos | oracle | safety | https://github.com/fpaxos/fpaxos-tlaplus | – |
| `Raft-22136` | Raft | model | safety | https://github.com/visualzhou/mongo-repl-tla | https://jira.mongodb.org/browse/SERVER-22136 |
| `RaftMongo-39367` | RaftMongo | model | safety | https://github.com/visualzhou/mongo-repl-tla | https://jira.mongodb.org/browse/SERVER-39367 |
| `MongoDynamicRaft-cfgterm` | MongoDynamicRaft | model | safety | https://github.com/will62794/logless-reconfig | https://groups.google.com/g/raft-dev/c/t4xj6dJTP6E/m/d2D9LrWRza8J |
| `KafkaReplication-kip320firsttry` | KafkaReplication | model | safety | https://github.com/hachikuji/kafka-specification | https://cwiki.apache.org/confluence/display/KAFKA/KIP-320%3A+Allow+fetchers+to+detect+and+handle+log+truncation |
| `KafkaReplication-truncatehw` | KafkaReplication | model | safety | https://github.com/hachikuji/kafka-specification | https://cwiki.apache.org/confluence/display/KAFKA/KIP-101+-+Alter+Replication+Protocol+to+use+Leader+Epoch+rather+than+High+Watermark+for+Truncation |
| `KafkaReplication-kip101` | KafkaReplication | model | safety | https://github.com/hachikuji/kafka-specification | https://cwiki.apache.org/confluence/display/KAFKA/KIP-279%3A+Fix+log+divergence+between+leader+and+follower+after+fast+leader+fail+over |
| `KafkaReplication-kip279` | KafkaReplication | model | safety | https://github.com/hachikuji/kafka-specification | https://cwiki.apache.org/confluence/display/KAFKA/KIP-320%3A+Allow+fetchers+to+detect+and+handle+log+truncation |

## `Huang-idleldr` (Huang)

- **Origin:** https://github.com/tlaplus/Examples; buggy ref `77aae4d2c84b5ef6c789040685dddfd109b16ef6^`; fix ref `77aae4d2c84b5ef6c789040685dddfd109b16ef6`; issue –; evidence level A
- **Class / property kind:** model / deadlock
- **Description:** IdleLdr has no guard active[Leader], so it is always enabled (a stutter step once the leader is idle)
- **Discovery:** Merz, 'Deadlock upon termination': with deadlock checking on (upstream cfg default at the time), termination should show up as a deadlock but did not
- **Diff summary:** IdleLdr: removed conjunct '/\ active[Leader]'
- **Notes:** Reversed signal: in the fixed spec, termination is a deadlock state (the intended behaviour), and the seeded spec hides it. There is no liveness difference, because WF_vars(IdleLdr) needs a change to vars. Seeded cfg = corpus cfg + CHECK_DEADLOCK TRUE. Upstream later added CHECK_DEADLOCK FALSE. Detection signal is inverted: under the discovery cfg the FIXED spec deadlocks at termination (intended) and the seeded spec does not; evaluate.py treats a verdict that differs from the fixed spec's as detection.
- **Seeded into:** `input/external/Huang/Huang_seeded_idleldr.tla` (fixed: `input/external/Huang/Huang.tla`), cfg `input/external/Huang/Huang_seeded_idleldr.cfg` (fixed cfg: `input/external/Huang/Huang.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 308 distinct, 0.8s; seeded_corpus_cfg: pass, 308 distinct (2587 generated vs 2433), 0.8s; fixed_seeded_cfg: deadlock (Init -> IdleLdr; trace length 2), 0.6s; seeded_seeded_cfg: pass, 308 distinct, 0.8s

Diff (tla, fixed → seeded):

```diff
--- input/external/Huang/Huang.tla	2026-11-02 00:15:37
+++ input/external/Huang/Huang_seeded_idleldr.tla	2026-11-02 02:49:03
@@ -1,4 +1,4 @@
------------------------------- MODULE Huang ------------------------------
+------------------------------ MODULE Huang_seeded_idleldr ------------------------------
 \* https://en.wikipedia.org/wiki/Huang%27s_algorithm
 EXTENDS Naturals, DyadicRationals, Sequences, SequencesExt, Functions
 
@@ -66,7 +66,6 @@
 ----------------------------------------------------------------------------
 
 IdleLdr ==
-    /\ active[Leader]
     /\ active' = [active EXCEPT ![Leader] = FALSE]
     /\ UNCHANGED <<weight, msgs>>
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/Huang/Huang.cfg	2026-11-02 00:15:37
+++ input/external/Huang/Huang_seeded_idleldr.cfg	2026-11-02 02:49:27
@@ -1,7 +1,7 @@
-\* Corpus config for mutation testing (Huang's termination detection algorithm).
-\* Source: tlaplus/Examples test-model (Huang). Bundles community modules
-\* DyadicRationals, SequencesExt, FiniteSetsExt, Folds, Functions (CommunityModules, master).
-\* Invariant-oracle campaign: liveness (Safe/Live)/ALIAS dropped; StateConstraint kept.
+\* Seeded real-fault config (Huang-idleldr; upstream tlaplus/Examples 77aae4d2c84b "Deadlock upon termination").
+\* Discovery condition: deadlock checking ON. With the guard /\ active[Leader] in IdleLdr,
+\* global termination is a deadlock state; without it IdleLdr is an always-enabled stutter
+\* step that masks the deadlock. Otherwise identical to Huang.cfg (corpus constants/constraint).
 CONSTANTS
     L = L
     P1 = P1
@@ -12,4 +12,4 @@
 SPECIFICATION Spec
 INVARIANT TypeOK
 CONSTRAINT StateConstraint
-CHECK_DEADLOCK FALSE
+CHECK_DEADLOCK TRUE
```

## `Huang-terminated` (Huang)

- **Origin:** https://github.com/tlaplus/Examples; buggy ref `fb420b8fdc6261620824f8566b264c18282bb0c4^`; fix ref `fb420b8fdc6261620824f8566b264c18282bb0c4`; issue –; evidence level A
- **Class / property kind:** oracle / safety
- **Description:** Terminated ignores the leader (its active flag and inbox), so Safe is too weak
- **Discovery:** Merz, while aligning the spec with the EWD termination-detection specs (code review)
- **Diff summary:** Terminated: '\A p \in Procs :' -> '\A p \in Procs \ {Leader} :'
- **Notes:** Only Terminated is ported. Safe/Live are kept in our current form; reconstructing the old invariant Safe was not needed. Oracle demo: mutant M1 = Idle(p) guard '/\ active[p]' -> '/\ TRUE' (an idle process sends a zero-weight message to the leader). It needs an extra bound Len(msgs[p])<=3; 1382 states. Corpus TypeOK: pass. Fixed oracle: Safe violated (lasso of 5 states). Seeded oracle, Safe only: pass (missed). Full seeded cfg: Live violated, because a weaker Terminated makes Live stronger. So the fault is masked in Safe but not across the whole cfg.
- **Seeded into:** `input/external/Huang/Huang_seeded_terminated.tla` (fixed: `input/external/Huang/Huang.tla`), cfg `input/external/Huang/Huang_seeded_terminated.cfg` (fixed cfg: `input/external/Huang/Huang.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 308 distinct, 0.9s; seeded_corpus_cfg: pass, 308 distinct, 0.9s; fixed_seeded_cfg: pass (TypeOK, Safe, Live), 308 distinct, 1.0s; seeded_seeded_cfg: pass, 308 distinct, 1.0s

Diff (tla, fixed → seeded):

```diff
--- input/external/Huang/Huang.tla	2026-11-02 00:15:37
+++ input/external/Huang/Huang_seeded_terminated.tla	2026-11-02 02:49:03
@@ -1,4 +1,4 @@
------------------------------- MODULE Huang ------------------------------
+------------------------------ MODULE Huang_seeded_terminated ------------------------------
 \* https://en.wikipedia.org/wiki/Huang%27s_algorithm
 EXTENDS Naturals, DyadicRationals, Sequences, SequencesExt, Functions
 
@@ -96,7 +96,7 @@
     /\ weight[Leader] = One
 
 Terminated ==
-    \A p \in Procs : 
+    \A p \in Procs \ {Leader} :
         /\ ~active[p] 
         /\ msgs[p] = <<>>
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/Huang/Huang.cfg	2026-11-02 00:15:37
+++ input/external/Huang/Huang_seeded_terminated.cfg	2026-11-02 02:49:27
@@ -1,7 +1,5 @@
-\* Corpus config for mutation testing (Huang's termination detection algorithm).
-\* Source: tlaplus/Examples test-model (Huang). Bundles community modules
-\* DyadicRationals, SequencesExt, FiniteSetsExt, Folds, Functions (CommunityModules, master).
-\* Invariant-oracle campaign: liveness (Safe/Live)/ALIAS dropped; StateConstraint kept.
+\* Seeded real-fault config (Huang-terminated). Checks the temporal properties Safe and Live
+\* (as upstream tlaplus/Examples Huang.cfg after the fixes); corpus constants/constraint.
 CONSTANTS
     L = L
     P1 = P1
@@ -11,5 +9,6 @@
     Procs = {P1, P2, P3, L}
 SPECIFICATION Spec
 INVARIANT TypeOK
+PROPERTY Safe Live
 CONSTRAINT StateConstraint
 CHECK_DEADLOCK FALSE
```

## `Huang-vacuous` (Huang)

- **Origin:** https://github.com/tlaplus/Examples; buggy ref `5ef47ac84064da2bdda9c8c81eb72febaec4120d^`; fix ref `5ef47ac84064da2bdda9c8c81eb72febaec4120d`; issue –; evidence level A
- **Class / property kind:** oracle / safety
- **Description:** Safe stated as []TerminationDetected => []Terminated, which is vacuous because TerminationDetected is false initially
- **Discovery:** Merz, 'Strengthen Safe' (review right after fb420b8)
- **Diff summary:** Safe: '[](TerminationDetected => []Terminated)' -> '[]TerminationDetected => []Terminated'
- **Notes:** Oracle demo with the same mutant M1: fixed oracle -> Safe violated (lasso of 5 states). Seeded oracle -> pass under both Safe-only and Safe+Live (1382 states). Corpus TypeOK also misses M1.
- **Seeded into:** `input/external/Huang/Huang_seeded_vacuous.tla` (fixed: `input/external/Huang/Huang.tla`), cfg `input/external/Huang/Huang_seeded_vacuous.cfg` (fixed cfg: `input/external/Huang/Huang.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 308 distinct, 1.0s; seeded_corpus_cfg: pass, 308 distinct, 0.9s; fixed_seeded_cfg: pass (TypeOK, Safe, Live), 308 distinct, 1.0s; seeded_seeded_cfg: pass, 308 distinct, 1.2s

Diff (tla, fixed → seeded):

```diff
--- input/external/Huang/Huang.tla	2026-11-02 00:15:37
+++ input/external/Huang/Huang_seeded_vacuous.tla	2026-11-02 02:49:03
@@ -1,4 +1,4 @@
------------------------------- MODULE Huang ------------------------------
+------------------------------ MODULE Huang_seeded_vacuous ------------------------------
 \* https://en.wikipedia.org/wiki/Huang%27s_algorithm
 EXTENDS Naturals, DyadicRationals, Sequences, SequencesExt, Functions
 
@@ -101,7 +101,7 @@
         /\ msgs[p] = <<>>
 
 Safe == 
-    [](TerminationDetected => []Terminated)
+    []TerminationDetected => []Terminated
 
 THEOREM Spec => Safe
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/Huang/Huang.cfg	2026-11-02 00:15:37
+++ input/external/Huang/Huang_seeded_vacuous.cfg	2026-11-02 02:49:27
@@ -1,7 +1,5 @@
-\* Corpus config for mutation testing (Huang's termination detection algorithm).
-\* Source: tlaplus/Examples test-model (Huang). Bundles community modules
-\* DyadicRationals, SequencesExt, FiniteSetsExt, Folds, Functions (CommunityModules, master).
-\* Invariant-oracle campaign: liveness (Safe/Live)/ALIAS dropped; StateConstraint kept.
+\* Seeded real-fault config (Huang-vacuous). Checks the temporal properties Safe and Live
+\* (as upstream tlaplus/Examples Huang.cfg after the fixes); corpus constants/constraint.
 CONSTANTS
     L = L
     P1 = P1
@@ -11,5 +9,6 @@
     Procs = {P1, P2, P3, L}
 SPECIFICATION Spec
 INVARIANT TypeOK
+PROPERTY Safe Live
 CONSTRAINT StateConstraint
 CHECK_DEADLOCK FALSE
```

## `AbaAsynByz-guard` (AbaAsynByz)

- **Origin:** https://github.com/tlaplus/Examples; buggy ref `c02f4ca10e517566ba69b30c681706f6b88d599e^`; fix ref `c02f4ca10e517566ba69b30c681706f6b88d599e`; issue https://github.com/tlaplus/Examples/issues/80; evidence level A
- **Class / property kind:** model / safety
- **Description:** BecomeByzantine is enabled in any pc (EC/RD/AC), so a sender that turns Byzantine is counted twice (nSnt* + nByz)
- **Discovery:** Manual review by J. Widder while answering a modelling question in issue #80 (fix in PR #81). No failing check is mentioned.
- **Diff summary:** BecomeByzantine: removed conjunct '/\ \/ pc[i] = "V1" \/ pc[i] = "V0"'; comment reverted to the pre-fix one-liner
- **Notes:** No property in the module exposes it: Unforg needs a correct sender first, and Corr/Agreement still hold. TypeOK's ranges are relative to nSnt*+nByz. Exposing it needs a counting-abstraction invariant (e.g. nSntE = |{i: pc[i] in {EC,RD,AC}}|), which is not in the module and could not be added. Extra unbounded runs: seeded TypeOK-only pass, 50,807,401 states (8 min, 4 workers); fixed under the full upstream liveness cfg pass, 5,843,977 states. The seeded full liveness run was killed by memory pressure at 9.09M states (~25 min); its 5 periodic liveness checks found nothing. PostCondition line numbers shift by 4 (PostCondition is unused).
- **Seeded into:** `input/external/AbaAsynByz/aba_asyn_byz_seeded_guard.tla` (fixed: `input/external/AbaAsynByz/aba_asyn_byz.tla`), cfg `input/external/AbaAsynByz/aba_asyn_byz_seeded_guard.cfg` (fixed cfg: `input/external/AbaAsynByz/aba_asyn_byz.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 13633 distinct, 2.3s; seeded_corpus_cfg: pass, 19821 distinct, 2.7s; fixed_seeded_cfg: pass (TypeOK + Unforg_Ltl, StateConstraint), 13633 distinct, 1.7s; seeded_seeded_cfg: pass, 19821 distinct, 1.9s

Diff (tla, fixed → seeded):

```diff
--- input/external/AbaAsynByz/aba_asyn_byz.tla	2026-11-02 00:15:37
+++ input/external/AbaAsynByz/aba_asyn_byz_seeded_guard.tla	2026-11-02 02:56:32
@@ -1,4 +1,4 @@
------------------------------- MODULE aba_asyn_byz ------------------------------
+------------------------------ MODULE aba_asyn_byz_seeded_guard ------------------------------
 
 (* An encoding of the asynchronous Byzantine consensus protocol in Fig.3 [1]: 
 
@@ -59,13 +59,9 @@
   /\ nByz = 0
   /\ pc \in [ i \in Proc |-> "V1" ]  
   
-(* If there are less than F Byzantine processes, process i becomes faulty. *)
-(* We requite i to be in an initial state (V0 or V1) to not break the      *)
-(* message counting abstraction.                                           *)
+(* If there are less than F Byzantine processes, process i becomes faulty.*)
 BecomeByzantine(i) ==
   /\ nByz < F
-  /\ \/ pc[i] = "V1"
-     \/ pc[i] = "V0"
   /\ nByz' = nByz + 1  
   /\ pc' = [ pc EXCEPT ![i] = "BYZ" ]  
   /\ UNCHANGED << nSntE, nSntR, nRcvdE, nRcvdR >>
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/AbaAsynByz/aba_asyn_byz.cfg	2026-11-02 00:15:37
+++ input/external/AbaAsynByz/aba_asyn_byz_seeded_guard.cfg	2026-11-02 04:07:00
@@ -1,10 +1,15 @@
-\* Corpus config for mutation testing (asynchronous Byzantine agreement, Bracha-Toueg).
-\* Source: tlaplus/Examples test-model (aba-asyn-byz, Konnov et al. benchmark).
-\* Invariant-oracle campaign: LTL properties/POSTCONDITION dropped; StateConstraint kept.
+\* Seeded real-fault config (AbaAsynByz-guard; upstream tlaplus/Examples c02f4ca10e51, PR #81 / issue #80).
+\* Fault: BecomeByzantine lacks the guard pc[i] \in {"V0","V1"}, so a process that already sent
+\* ECHO/READY can turn Byzantine and its messages are counted twice (nSntE/nSntR + nByz).
+\* The bug was found by manual review (issue #80), not by a failing check; no property defined in
+\* the module is known to expose it. This cfg checks TypeOK plus the spec's safety property
+\* Unforg_Ltl under the corpus StateConstraint (the upstream liveness model, without constraint,
+\* takes ~15 min for the fixed spec and did not finish for the seeded one).
 CONSTANTS
   N = 4
   T = 1
   F = 1
 SPECIFICATION Spec
 INVARIANT TypeOK
+PROPERTY Unforg_Ltl
 CONSTRAINT StateConstraint
```

## `AbaAsynByz-fairness` (AbaAsynByz)

- **Origin:** https://github.com/tlaplus/Examples; buggy ref `d6466cad0361827b568bf92b9aa8dee3a644ff27^`; fix ref `d6466cad0361827b568bf92b9aa8dee3a644ff27`; issue –; evidence level A
- **Class / property kind:** model / liveness
- **Description:** Weak fairness includes receiving Byzantine messages, which forces Byzantine processes to cooperate (fairness too strong)
- **Discovery:** A. Tonkikh, review of the liveness setup ('Fix liveness checking')
- **Diff summary:** Spec and Spec0 WF: 'Receive(self, FALSE)' -> 'Receive(self, TRUE)'
- **Notes:** Too slow for <=60s: N=4,T=1,F=1 is the smallest legal model, and a constraint would make the liveness check vacuous. Spec0 was buggy in the same way before the fix (7a6aa9c2 completed it), so both were reverted. Masking demo: mutant Decide 'nRcvdR[i] >= guardR2' -> '>'. Fixed fairness: Corr_Ltl violated (37 states + stuttering, 3,603,049 states, 12 min). Seeded fairness: pass (3,603,049 states, 11.6 min).
- **Seeded into:** `input/external/AbaAsynByz/aba_asyn_byz_seeded_fairness.tla` (fixed: `input/external/AbaAsynByz/aba_asyn_byz.tla`), cfg `input/external/AbaAsynByz/aba_asyn_byz_seeded_fairness.cfg` (fixed cfg: `input/external/AbaAsynByz/aba_asyn_byz.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 13633 distinct, 2.3s; seeded_corpus_cfg: pass, 13633 distinct, 1.9s; fixed_seeded_cfg: pass (TypeOK, Unforg_Ltl, Corr_Ltl, Agreement_Ltl; no constraint), 5,843,977 distinct, 14m54s (-workers 4); seeded_seeded_cfg: pass, 5,843,977 distinct, 14m35s (-workers 4)

Diff (tla, fixed → seeded):

```diff
--- input/external/AbaAsynByz/aba_asyn_byz.tla	2026-11-02 00:15:37
+++ input/external/AbaAsynByz/aba_asyn_byz_seeded_fairness.tla	2026-11-02 02:56:32
@@ -1,4 +1,4 @@
------------------------------- MODULE aba_asyn_byz ------------------------------
+------------------------------ MODULE aba_asyn_byz_seeded_fairness ------------------------------
 
 (* An encoding of the asynchronous Byzantine consensus protocol in Fig.3 [1]: 
 
@@ -124,13 +124,13 @@
 
 (* Add weak fairness condition since we want to check liveness properties.  *)
 Spec == Init /\ [][Next]_vars 
-             /\ WF_vars(\E self \in Proc : \/ Receive(self, FALSE)
+             /\ WF_vars(\E self \in Proc : \/ Receive(self, TRUE)
                                            \/ SendEcho(self)
                                            \/ SendReady(self)
                                            \/ Decide(self))
                                            
 Spec0 == Init0 /\ [][Next]_vars 
-               /\ WF_vars(\E self \in Proc : \/ Receive(self, FALSE)
+               /\ WF_vars(\E self \in Proc : \/ Receive(self, TRUE)
                                              \/ SendEcho(self)
                                              \/ SendReady(self)
                                              \/ Decide(self))
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/AbaAsynByz/aba_asyn_byz.cfg	2026-11-02 00:15:37
+++ input/external/AbaAsynByz/aba_asyn_byz_seeded_fairness.cfg	2026-11-02 02:56:40
@@ -1,10 +1,11 @@
-\* Corpus config for mutation testing (asynchronous Byzantine agreement, Bracha-Toueg).
-\* Source: tlaplus/Examples test-model (aba-asyn-byz, Konnov et al. benchmark).
-\* Invariant-oracle campaign: LTL properties/POSTCONDITION dropped; StateConstraint kept.
+\* Seeded real-fault config (AbaAsynByz-fairness; upstream tlaplus/Examples d6466cad0361).
+\* Liveness fault: weak fairness must not cover receipt of Byzantine messages.
+\* Checks the spec's LTL properties as in upstream aba_asyn_byz.cfg (no state constraint:
+\* a CONSTRAINT would truncate behaviors and make the liveness check meaningless).
 CONSTANTS
   N = 4
   T = 1
   F = 1
 SPECIFICATION Spec
 INVARIANT TypeOK
-CONSTRAINT StateConstraint
+PROPERTIES Unforg_Ltl Corr_Ltl Agreement_Ltl
```

## `BcastByz-fairness` (BcastByz)

- **Origin:** https://github.com/tlaplus/Examples; buggy ref `a8c5a9e20c290f874d918eddb8d2c6cf600bcdb7^`; fix ref `a8c5a9e20c290f874d918eddb8d2c6cf600bcdb7`; issue –; evidence level A
- **Class / property kind:** model / liveness
- **Description:** Weak fairness in Spec covers receipt from any sender, including Byzantine ones
- **Discovery:** A. Tonkikh, same review as the AbaAsynByz fairness fix
- **Diff summary:** Spec WF: 'ReceiveFromCorrectSender(self)' -> 'ReceiveFromAnySender(self)'
- **Notes:** The corpus cfg uses SpecNoBcast, which has no fairness, so the fault cannot show there. Masking demo: mutant UponAcceptSentBefore '>= N - T' -> '> N - T'. Fixed fairness: CorrLtl and RelayLtl violated (5 states + stuttering, 4s). Seeded fairness: pass (4288 states, 5.6s). Corpus cfg: pass.
- **Seeded into:** `input/external/BcastByz/bcastByz_seeded.tla` (fixed: `input/external/BcastByz/bcastByz.tla`), cfg `input/external/BcastByz/bcastByz_seeded.cfg` (fixed cfg: `input/external/BcastByz/bcastByz.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 45 distinct, 1.0s; seeded_corpus_cfg: pass, 45 distinct, 1.0s; fixed_seeded_cfg: pass (upstream bcastByz.cfg: N=4,T=1,F=1, Spec, TypeOK, FCConstraints, CorrLtl, RelayLtl, UnforgLtl), 14424 distinct, 38s; seeded_seeded_cfg: pass, 14424 distinct, 40s

Diff (tla, fixed → seeded):

```diff
--- input/external/BcastByz/bcastByz.tla	2026-11-02 00:15:37
+++ input/external/BcastByz/bcastByz_seeded.tla	2026-11-02 03:08:33
@@ -1,4 +1,4 @@
------------------------------- MODULE bcastByz ------------------------------
+------------------------------ MODULE bcastByz_seeded ------------------------------
 
 (* TLA+ encoding of a parameterized model of the broadcast distributed  
    algorithm with Byzantine faults.
@@ -159,7 +159,7 @@
    forever enabled, then this step must eventually occur.      
  *)
 Spec == Init /\ [][Next]_vars 
-             /\ WF_vars(\E self \in Corr: /\ ReceiveFromCorrectSender(self)
+             /\ WF_vars(\E self \in Corr: /\ ReceiveFromAnySender(self)
                                           /\ \/ UponV1(self)
                                              \/ UponNonFaulty(self)
                                              \/ UponAcceptNotSentBefore(self)
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/BcastByz/bcastByz.cfg	2026-11-02 00:15:37
+++ input/external/BcastByz/bcastByz_seeded.cfg	2026-11-02 03:08:33
@@ -1,12 +1,12 @@
-\* Corpus config for mutation testing (asynchronous Byzantine reliable broadcast).
-\* Source: tlaplus/Examples test-model (bcastByz, Konnov et al. benchmark). Bundles
-\* community modules Functions, Folds (CommunityModules, master).
-\* Invariant-oracle campaign: LTL properties dropped. SpecNoBcast + FCConstraints
-\* (finite-counter bound) keep the state space finite.
+\* Seeded real-fault config (BcastByz; upstream tlaplus/Examples a8c5a9e20c29).
+\* Liveness fault: weak fairness must only cover receipt of messages from correct senders
+\* (ReceiveFromCorrectSender), not Byzantine ones. Reproduces upstream bcastByz.cfg:
+\* Spec (with fairness, all initial values) + the spec's LTL properties.
 CONSTANTS
-  N = 10
-  T = 3
-  F = 2
-SPECIFICATION SpecNoBcast
+  N = 4
+  T = 1
+  F = 1
+SPECIFICATION Spec
 INVARIANT TypeOK
 INVARIANT FCConstraints
+PROPERTIES CorrLtl RelayLtl UnforgLtl
```

## `KVsnap-emptywk` (KVsnap)

- **Origin:** https://github.com/tlaplus/Examples; buggy ref `897c904e03cc609034d16f94baccac6ab127419b^`; fix ref `897c904e03cc609034d16f94baccac6ab127419b`; issue –; evidence level A
- **Class / property kind:** model / safety
- **Description:** 'SUBSET Key \ {}' removes nothing, so empty write sets are allowed
- **Discovery:** Author review (Demirbas); no failing check
- **Diff summary:** wk domain 'SUBSET Key \ { {} }' -> 'SUBSET Key \ {}' in both the PlusCal comment (l.49) and the translation (l.105)
- **Notes:** No invariant difference, but behaviour does change (state counts above). 3 txns (upstream bounds, no symmetry, 4 workers): fixed 189,664 vs seeded 367,711 states, both pass. The seeded cfg has the same content as the corpus cfg. a73562a changed rk, not wk, so it was not ported.
- **Seeded into:** `input/external/KVsnap/KVsnap_seeded.tla` (fixed: `input/external/KVsnap/KVsnap.tla`), cfg `input/external/KVsnap/KVsnap_seeded.cfg` (fixed cfg: `input/external/KVsnap/KVsnap.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 2098 distinct, 2.5s; seeded_corpus_cfg: pass, 3400 distinct, 3.1s; fixed_seeded_cfg: pass, 2098 distinct, 2.1s; seeded_seeded_cfg: pass, 3400 distinct, 2.6s

Diff (tla, fixed → seeded):

```diff
--- input/external/KVsnap/KVsnap.tla	2026-11-02 01:38:10
+++ input/external/KVsnap/KVsnap_seeded.tla	2026-11-02 03:10:52
@@ -1,4 +1,4 @@
---------------------------- MODULE KVsnap ---------------------------------
+--------------------------- MODULE KVsnap_seeded ---------------------------------
 (**************************************************************************)
 (* Pluscal algorithm for a simple key-value store with snapshot isolation  *)
 (* This version has atomic updates of store and missed sets of txns       *)
@@ -46,7 +46,7 @@
     tx := tx \union {self};
     snapshotStore := store; \* take my snapshot of store
 
-    with (rk \in SUBSET Key \ { {} }; wk \in SUBSET Key \ { {} }) {
+    with (rk \in SUBSET Key \ { {} }; wk \in SUBSET Key \ {}) {
         read_keys := rk;     \* select a random read-key-set  from possible read-keys
         write_keys := wk;    \* select a random write-key-set from possible write-keys  
     };
@@ -102,7 +102,7 @@
                /\ tx' = (tx \union {self})
                /\ snapshotStore' = [snapshotStore EXCEPT ![self] = store]
                /\ \E rk \in SUBSET Key \ { {} }:
-                    \E wk \in SUBSET Key \ { {} }:
+                    \E wk \in SUBSET Key \ {}:
                       /\ read_keys' = [read_keys EXCEPT ![self] = rk]
                       /\ write_keys' = [write_keys EXCEPT ![self] = wk]
                /\ pc' = [pc EXCEPT ![self] = "READ"]
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/KVsnap/KVsnap.cfg	2026-11-02 01:38:17
+++ input/external/KVsnap/KVsnap_seeded.cfg	2026-11-02 03:11:04
@@ -1,13 +1,8 @@
-\* Mutation-testing corpus config for KVsnap (PlusCal key-value store with
-\* snapshot-isolation transactions; tlaplus/Examples KeyValueStore).
-\* Invariant-only oracle: SnapshotIsolation (genuine safety property, checked
-\* against the vendored ClientCentric isolation model) plus TypeOK.
-\* Bounds: 2 keys, 2 transactions (upstream MCKVsnap: 3 transactions with
-\* TxId symmetry); each transaction runs once, so the model is finite and
-\* small enough that no SYMMETRY is needed. BaitInv, Serialization and the
-\* Termination PROPERTY are dropped. Finished runs stutter via the PlusCal
-\* Terminating action; deadlock checking is disabled so kills come from the
-\* invariants only.
+\* Seeded real-fault config (KVsnap; upstream tlaplus/Examples 897c904e03cc).
+\* Fault: write-key set chosen from SUBSET Key \ {} (a no-op: empty write sets allowed)
+\* instead of SUBSET Key \ { {} }. The fix was found by code review, not by a failing check;
+\* no invariant is expected to distinguish the pair. Same invariants/bounds as the corpus cfg
+\* (upstream MCKVsnap used 3 transactions + symmetry; 2 transactions keep the run ~1 s).
 CONSTANTS
     Key = {k1, k2}
     TxId = {t1, t2}
```

## `SimpleAllocator-fairness` (SimpleAllocator)

- **Origin:** https://github.com/tlaplus/Examples; buggy ref `specifications/allocator/SimpleAllocator.tla: SimpleAllocator2 (single import 73525b9)`; fix ref `specifications/allocator/SimpleAllocator.tla: SimpleAllocator`; issue –; evidence level B
- **Class / property kind:** model / liveness
- **Description:** Client return fairness is too weak: resources must be returned only after the whole request is satisfied
- **Discovery:** Documented in the spec (Merz): SimpleAllocator2 => ClientsWillObtain / InfOftenSatisfied 'do not hold'
- **Diff summary:** SimpleAllocator: 'WF_vars(Return(c, alloc[c]))' -> 'WF_vars(unsat[c] = {} /\ Return(c, alloc[c]))'
- **Notes:** Seeded Spec equals SimpleAllocator2, which is left unchanged. No SYMMETRY, because it is unsound with liveness.
- **Seeded into:** `input/external/SimpleAllocator/SimpleAllocator_seeded.tla` (fixed: `input/external/SimpleAllocator/SimpleAllocator.tla`), cfg `input/external/SimpleAllocator/SimpleAllocator_seeded.cfg` (fixed cfg: `input/external/SimpleAllocator/SimpleAllocator.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 400 distinct, 1.0s; seeded_corpus_cfg: pass, 400 distinct, 1.0s; fixed_seeded_cfg: pass (TypeInvariant, ResourceMutex, ClientsWillReturn, ClientsWillObtain, InfOftenSatisfied), 400 distinct, 2.1s; seeded_seeded_cfg: property violated: ClientsWillObtain and InfOftenSatisfied; 6 states + stuttering; 400 distinct, 2.6s

Diff (tla, fixed → seeded):

```diff
--- input/external/SimpleAllocator/SimpleAllocator.tla	2026-11-02 00:15:37
+++ input/external/SimpleAllocator/SimpleAllocator_seeded.tla	2026-11-02 03:13:00
@@ -1,4 +1,4 @@
------------------------- MODULE SimpleAllocator -------------------------
+------------------------ MODULE SimpleAllocator_seeded -------------------------
 (***********************************************************************)
 (* Specification of an allocator managing a set of resources:          *)
 (* - Clients can request sets of resources whenever all their previous *)
@@ -70,7 +70,7 @@
 (* The complete high-level specification. *)
 SimpleAllocator == 
   /\ Init /\ [][Next]_vars
-  /\ \A c \in Clients: WF_vars(Return(c, alloc[c]))
+  /\ \A c \in Clients: WF_vars(unsat[c] = {} /\ Return(c, alloc[c]))
   /\ \A c \in Clients: SF_vars(\E S \in SUBSET Resources: Allocate(c,S))
 
 -------------------------------------------------------------------------
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/SimpleAllocator/SimpleAllocator.cfg	2026-11-02 00:15:37
+++ input/external/SimpleAllocator/SimpleAllocator_seeded.cfg	2026-11-02 03:13:00
@@ -1,6 +1,8 @@
-\* Corpus config for mutation testing (SimpleAllocator).
-\* Source: tlaplus/Examples test-model (allocator). Domain: resource allocation.
-\* Invariant-oracle campaign: liveness properties/POSTCONDITION dropped.
+\* Seeded real-fault config (SimpleAllocator; documented in tlaplus/Examples allocator
+\* SimpleAllocator.tla: SimpleAllocator2 => ClientsWillObtain / InfOftenSatisfied "do not hold").
+\* Liveness fault: client fairness weakened to WF_vars(unsat[c] = {} /\ Return(c, alloc[c])).
+\* Checks the liveness properties that the weaker fairness breaks (plus ClientsWillReturn,
+\* which holds for both). No SYMMETRY (unsound with liveness checking).
 CONSTANTS
   c1 = c1
   c2 = c2
@@ -12,3 +14,4 @@
 SPECIFICATION SimpleAllocator
 INVARIANT TypeInvariant
 INVARIANT ResourceMutex
+PROPERTIES ClientsWillReturn ClientsWillObtain InfOftenSatisfied
```

## `CrdbParallelCommits-54130` (CrdbParallelCommits)

- **Origin:** https://github.com/cockroachdb/cockroach; buggy ref `9a4a5da22861bded11d37a8502a623b76a2d7f20`; fix ref `abc7f04791315c949bcd4fc13248ef41630eada3`; issue https://github.com/cockroachdb/cockroach/issues/54130; evidence level A
- **Class / property kind:** model / liveness
- **Description:** Pipelined-write check loop never shrinks to_check (\union instead of \), so the committer cannot leave StageWritesAndRecordLoop by itself
- **Discovery:** Found by chance (issue #54130) in a modified model (fair committer, no 'unsuccessful consensus' skip, no preventers): TLC reported a violation of liveness ImplicitCommitLeadsToExplicitCommit via a QueryPipelinedWrite/StageWritesAndRecordLoop infinite loop
- **Diff summary:** QueryPipelinedWrite (PlusCal line 231 and translation line 615): to_check \ {key} -> to_check \union {key} (translation: (to_check \union {key}))
- **Notes:** The seeded cfg keeps the corpus oracle (TypeInvariants, AckImpliesCommit, PlusCal asserts) and adds CHECK_DEADLOCK TRUE, as in the upstream Toolbox model. The discovery check can't go in a module-agnostic cfg: ImplicitCommitLeadsToExplicitCommit was removed on import, the committer is not fair, and PREVENTERS must be non-empty. Out-of-band wrapper (scratch dir session-state/files/seedwork/pcwrap, EXTENDS each module, 1 worker except as noted): (a) committer-only Next + WF(committer): seeded VIOLATES ImplicitCommitLeadsToExplicitCommit and <>(pc[committer]="Done") (11-state lasso, back to state 10; 536 distinct); fixed passes (810 distinct). (b) Corpus Spec + WF(committer), properties Termination and ImplicitCommitLeadsToExplicitCommit, no symmetry, 4 workers: both PASS (fixed 1,252,240 distinct, 78s; seeded 828,662 distinct, 101s). Fair preventers always finalise the record and resolve the intents, which masks the bug. The only observable effect under the corpus model is a smaller reachable state space (427,880 vs 645,391). PCal/TLA hash comments left unchanged.
- **Seeded into:** `input/external/CrdbParallelCommits/ParallelCommits_seeded_54130.tla` (fixed: `input/external/CrdbParallelCommits/ParallelCommits.tla`), cfg `input/external/CrdbParallelCommits/ParallelCommits_seeded_54130.cfg` (fixed cfg: `input/external/CrdbParallelCommits/ParallelCommits.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 645,391 distinct, 8s; seeded_corpus_cfg: pass, 427,880 distinct, 6s (NOT detected); fixed_seeded_cfg: pass, 645,391 distinct, 8s; seeded_seeded_cfg: pass, 427,880 distinct, 6s (NOT detected)

Diff (tla, fixed → seeded):

```diff
--- input/external/CrdbParallelCommits/ParallelCommits.tla	2026-11-02 01:33:49
+++ input/external/CrdbParallelCommits/ParallelCommits_seeded_54130.tla	2026-11-02 02:48:36
@@ -1,4 +1,4 @@
--------------------------- MODULE ParallelCommits --------------------------
+----------------------- MODULE ParallelCommits_seeded_54130 -----------------------
 EXTENDS TLC, Integers, FiniteSets, Sequences
 CONSTANTS KEYS, PREVENTERS, MAX_ATTEMPTS
 ASSUME Cardinality(KEYS) > 0
@@ -228,7 +228,7 @@
             with key \in to_check do
               if QueryIntent(key, txn_epoch, txn_ts) then
                 \* Intent found. Pipelined write succeeded.
-                to_check := to_check \ {key}
+                to_check := to_check \union {key}
               else
                 \* Intent missing. Pipelined write failed.
                 \* Check the transaction record to see whether it has already
@@ -612,7 +612,7 @@
 QueryPipelinedWrite == /\ pc["committer"] = "QueryPipelinedWrite"
                        /\ \E key \in to_check:
                             IF QueryIntent(key, txn_epoch, txn_ts)
-                               THEN /\ to_check' = to_check \ {key}
+                               THEN /\ to_check' = (to_check \union {key})
                                     /\ pc' = [pc EXCEPT !["committer"] = "StageWritesAndRecordLoop"]
                                     /\ UNCHANGED attempt
                                ELSE /\ IF record.status \in {"pending", "staging"}
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/CrdbParallelCommits/ParallelCommits.cfg	2026-11-02 01:37:47
+++ input/external/CrdbParallelCommits/ParallelCommits_seeded_54130.cfg	2026-11-02 02:49:29
@@ -1,12 +1,16 @@
-\* Mutation-testing corpus config for CockroachDB Parallel Commits (PlusCal;
-\* a transaction committer racing concurrent recovery/"preventer" processes).
-\* Invariant-only oracle: AckImpliesCommit (genuine safety property: an acked
-\* commit must be implicitly or explicitly committed) plus TypeInvariants; the
-\* PlusCal asserts remain active. The upstream temporal/action PROPERTIES are
-\* dropped (none is a plain []StatePredicate). Bounds: 2 keys, 2 preventers,
-\* MAX_ATTEMPTS = 2 (upstream 3, which exceeds 5.8M states), with SYMMETRY over
-\* the preventers. The model terminates (Terminating stutter step); deadlock
-\* checking is disabled so kills come from invariants/asserts only.
+\* Seeded real-fault config for ParallelCommits_seeded_54130 (CockroachDB
+\* #54130, fix abc7f04791315c949bcd4fc13248ef41630eada3): the pipelined-write
+\* check loop used `to_check \union {key}` instead of `to_check \ {key}`.
+\* Discovery (issue #54130): found by chance with a MODIFIED model (committer
+\* made `fair`, the "unsuccessful consensus" skip removed, preventers deleted),
+\* where TLC reported a violation of the liveness property
+\* ImplicitCommitLeadsToExplicitCommit (QueryPipelinedWrite /
+\* StageWritesAndRecordLoop infinite loop). That property and committer
+\* fairness are not part of the corpus module (the temporal properties were
+\* removed on import, the committer is not fair, PREVENTERS must be non-empty),
+\* so the discovery check is not expressible in a module-agnostic cfg; this cfg
+\* keeps the corpus oracle (invariants + PlusCal asserts), with deadlock
+\* checking on as in the upstream Toolbox model.
 SPECIFICATION
   Spec
 
@@ -23,4 +27,4 @@
   PreventerSymmetry
 
 CHECK_DEADLOCK
-  FALSE
+  TRUE
```

## `CrdbParallelCommits-37866` (CrdbParallelCommits)

- **Origin:** https://github.com/cockroachdb/cockroach; buggy ref `74c36e51a5b3825076c378834558de234b13feae`; fix ref `8dc06b6a49fbf43b6e81baa2693e5c890a36e21b`; issue https://github.com/cockroachdb/cockroach/issues/37866; evidence level B
- **Class / property kind:** model / assertion
- **Description:** When a pre-commit QueryIntent misses an intent that recovery already resolved, the committer restarts unconditionally instead of first checking the txn record (QueryTxn), and later finds the record unexpectedly COMMITTED
- **Discovery:** Upstream modelled pipelined writes plus concurrent intent resolution (74c36e5); running the Toolbox model fired a PlusCal assertion (StageRecord: record already committed); fixed in 8dc06b6
- **Diff summary:** QueryPipelinedWrite intent-missing branch: 'if record.status \in {pending,staging} then attempt+1; goto BeginTxnEpoch elsif aborted goto EndCommitter elsif committed goto AckClient end if' -> 'attempt := attempt + 1; goto BeginTxnEpoch' (PlusCal comment, padded with 14 '\*' lines so assert line numbers stay valid; TLA+ ELSE branch -> /\ attempt' = attempt + 1 /\ pc' = [pc EXCEPT !["committer"] = "BeginTxnEpoch"])
- **Notes:** Trace: implicit commit -> preventer p1 recovers, commits and resolves intents -> committer QueryIntent misses -> new epoch -> StageRecord asserts. Matches the upstream commit message. The seeded cfg equals the corpus bounds plus CHECK_DEADLOCK TRUE (the upstream model had deadlock checking on).
- **Seeded into:** `input/external/CrdbParallelCommits/ParallelCommits_seeded_37866.tla` (fixed: `input/external/CrdbParallelCommits/ParallelCommits.tla`), cfg `input/external/CrdbParallelCommits/ParallelCommits_seeded_37866.cfg` (fixed cfg: `input/external/CrdbParallelCommits/ParallelCommits.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 645,391 distinct, 8s; seeded_corpus_cfg: assertion failure 'Failure of assertion at line 303, column 15.' (StageRecord, record committed), 109,905 distinct at stop, 2s, trace 23 states; fixed_seeded_cfg: pass, 645,391 distinct, 8s; seeded_seeded_cfg: assertion failure line 303, 109,905 distinct, 2s, trace 23 states

Diff (tla, fixed → seeded):

```diff
--- input/external/CrdbParallelCommits/ParallelCommits.tla	2026-11-02 01:33:49
+++ input/external/CrdbParallelCommits/ParallelCommits_seeded_37866.tla	2026-11-02 02:48:36
@@ -1,4 +1,4 @@
--------------------------- MODULE ParallelCommits --------------------------
+----------------------- MODULE ParallelCommits_seeded_37866 -----------------------
 EXTENDS TLC, Integers, FiniteSets, Sequences
 CONSTANTS KEYS, PREVENTERS, MAX_ATTEMPTS
 ASSUME Cardinality(KEYS) > 0
@@ -231,23 +231,23 @@
                 to_check := to_check \ {key}
               else
                 \* Intent missing. Pipelined write failed.
-                \* Check the transaction record to see whether it has already
-                \* been finalized using a QueryTxn request. This would indicate
-                \* that the missing intent is due to intent resolution.
-                if record.status \in {"pending", "staging"} then
-                  \* Unambiguously not finalized. Perform a transaction restart
-                  \* at new epoch.
-                  attempt := attempt + 1;
-                  goto BeginTxnEpoch;
-                elsif record.status = "aborted" then
-                  \* Unambiguously aborted here, but in the implementation this is
-                  \* ambiguous because "aborted" may indicate an aborted record or
-                  \* a committed record that was GCed.
-                  goto EndCommitter;
-                elsif record.status = "committed" then
-                  \* Unambiguously committed.
-                  goto AckClient;
-                end if;
+                \* Perform a transaction restart at new epoch.
+                attempt := attempt + 1;
+                goto BeginTxnEpoch;
+                \*
+                \*
+                \*
+                \*
+                \*
+                \*
+                \*
+                \*
+                \*
+                \*
+                \*
+                \*
+                \*
+                \*
               end if;
             end with;
         or
@@ -615,15 +615,8 @@
                                THEN /\ to_check' = to_check \ {key}
                                     /\ pc' = [pc EXCEPT !["committer"] = "StageWritesAndRecordLoop"]
                                     /\ UNCHANGED attempt
-                               ELSE /\ IF record.status \in {"pending", "staging"}
-                                          THEN /\ attempt' = attempt + 1
-                                               /\ pc' = [pc EXCEPT !["committer"] = "BeginTxnEpoch"]
-                                          ELSE /\ IF record.status = "aborted"
-                                                     THEN /\ pc' = [pc EXCEPT !["committer"] = "EndCommitter"]
-                                                     ELSE /\ IF record.status = "committed"
-                                                                THEN /\ pc' = [pc EXCEPT !["committer"] = "AckClient"]
-                                                                ELSE /\ pc' = [pc EXCEPT !["committer"] = "StageWritesAndRecordLoop"]
-                                               /\ UNCHANGED attempt
+                               ELSE /\ attempt' = attempt + 1
+                                    /\ pc' = [pc EXCEPT !["committer"] = "BeginTxnEpoch"]
                                     /\ UNCHANGED to_check
                        /\ UNCHANGED << record, intent_writes, tscache, 
                                        commit_ack, pipelined_keys,
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/CrdbParallelCommits/ParallelCommits.cfg	2026-11-02 01:37:47
+++ input/external/CrdbParallelCommits/ParallelCommits_seeded_37866.cfg	2026-11-02 02:49:29
@@ -1,12 +1,12 @@
-\* Mutation-testing corpus config for CockroachDB Parallel Commits (PlusCal;
-\* a transaction committer racing concurrent recovery/"preventer" processes).
-\* Invariant-only oracle: AckImpliesCommit (genuine safety property: an acked
-\* commit must be implicitly or explicitly committed) plus TypeInvariants; the
-\* PlusCal asserts remain active. The upstream temporal/action PROPERTIES are
-\* dropped (none is a plain []StatePredicate). Bounds: 2 keys, 2 preventers,
-\* MAX_ATTEMPTS = 2 (upstream 3, which exceeds 5.8M states), with SYMMETRY over
-\* the preventers. The model terminates (Terminating stutter step); deadlock
-\* checking is disabled so kills come from invariants/asserts only.
+\* Seeded real-fault config for ParallelCommits_seeded_37866 (CockroachDB
+\* #37866, upstream 74c36e51a5b3 -> 8dc06b6a49fb). Discovery: upstream ran the
+\* Toolbox model (ParallelCommits___Model_1, deadlock checking on) after adding
+\* pipelined writes + concurrent intent resolution, and a PlusCal assertion
+\* fired: a pre-commit QueryIntent misses an intent that a recovery process
+\* already resolved, the committer retries, and StageRecord finds the record
+\* unexpectedly COMMITTED (assert FALSE). The PlusCal asserts are the oracle
+\* here; invariants as in the corpus config. Bounds as in the corpus config
+\* (2 keys, 2 preventers, MAX_ATTEMPTS = 2, preventer symmetry).
 SPECIFICATION
   Spec
 
@@ -23,4 +23,4 @@
   PreventerSymmetry
 
 CHECK_DEADLOCK
-  FALSE
+  TRUE
```

## `ZenWithTerms-34` (ZenWithTerms)

- **Origin:** https://github.com/elastic/elasticsearch-formal-models; buggy ref `76e0c6d93811fb100640cf4a0c40bb160007bd92`; fix ref `3a21f92d68829016277ca90c753cf0abc581a21c`; issue https://github.com/elastic/elasticsearch-formal-models/pull/34; evidence level A
- **Class / property kind:** model / safety
- **Description:** Leader may apply a Commit between sending its next PublishRequest and its own PublishResponse, so that request carries a stale commConf and is committed without a quorum of it
- **Discovery:** TLC counterexample to the new invariant CommitHasQuorumVsPreviousCommittedConfiguration on the Toolbox model (3 nodes, term 1, version 2), reported in PR #34
- **Diff summary:** HandleCommit: removed conjunct /\ (electionWon[n] => lastAcceptedVersion[n] = lastPublishedVersion[n])
- **Notes:** The counterexample needs ~13 messages. The seeded cfg drops the CONSTRAINT and overrides Terms = {0, 1} instead (cfg definition override); 2 nodes suffice (initialConfiguration {n1}, reconfig to {n2}, version 2 committed with only n2's response). All ten corpus invariants checked; 1 worker. 3 nodes not needed (not tried). For scale: Terms {0,1,2} with no constraint is 2,341,095 distinct (fixed, 8 workers, 164s).
- **Seeded into:** `input/external/ZenWithTerms/ZenWithTerms_seeded_34.tla` (fixed: `input/external/ZenWithTerms/ZenWithTerms.tla`), cfg `input/external/ZenWithTerms/ZenWithTerms_seeded_34.cfg` (fixed cfg: `input/external/ZenWithTerms/ZenWithTerms.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 128,831 distinct, 24s; seeded_corpus_cfg: pass, 128,831 distinct (790,938 vs 790,906 generated), 24s (NOT detected: the <=8-message bound is too tight); fixed_seeded_cfg: pass, 40,173 distinct, 8s; seeded_seeded_cfg: invariant CommitHasQuorumVsPreviousCommittedConfiguration violated, 23,823 distinct at stop, 4s, trace 15 states

Diff (tla, fixed → seeded):

```diff
--- input/external/ZenWithTerms/ZenWithTerms.tla	2026-11-02 01:44:45
+++ input/external/ZenWithTerms/ZenWithTerms_seeded_34.tla	2026-11-02 02:48:43
@@ -1,6 +1,6 @@
 -------------------------------------------------------------------------------------
 
--------------------------------- MODULE ZenWithTerms --------------------------------
+-------------------------- MODULE ZenWithTerms_seeded_34 ---------------------------
 \* Imported modules used in this specification
 EXTENDS Naturals, FiniteSets, Sequences, TLC
 
@@ -243,7 +243,6 @@
   /\ m.term = currentTerm[n]
   /\ m.term = lastAcceptedTerm[n]
   /\ m.version = lastAcceptedVersion[n]
-  /\ (electionWon[n] => lastAcceptedVersion[n] = lastPublishedVersion[n])
   /\ lastCommittedConfiguration' = [lastCommittedConfiguration EXCEPT ![n] = lastAcceptedConfiguration[n]]
   /\ UNCHANGED <<currentTerm, joinVotes, messages, lastAcceptedTerm, lastAcceptedValue, startedJoinSinceLastReboot, descendant,
                  electionWon, lastAcceptedConfiguration, lastAcceptedVersion, lastPublishedVersion, publishVotes,
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/ZenWithTerms/ZenWithTerms.cfg	2026-11-02 01:44:45
+++ input/external/ZenWithTerms/ZenWithTerms_seeded_34.cfg	2026-11-02 03:00:04
@@ -1,14 +1,17 @@
-\* Mutation-testing corpus config for ZenWithTerms (Elasticsearch Zen2 cluster
-\* coordination: elections via join votes, two-phase publish/commit of cluster
-\* states, reconfiguration). Invariant-only oracle: all ten safety invariants
-\* checked by the original Toolbox model (ZenWithTerms___model.launch), incl.
-\* CommittedValuesDescendantsFromCommittedValues, NewerOpsBasedOnOlderCommittedOps,
-\* CommitHasQuorumVsPreviousCommittedConfiguration and P2bInvariant.
-\* Bounds (tightened from the original 3 nodes / Versions 0..3 / InitialVersions
-\* 0..2 / <= 15 messages, whose state space is far beyond the 30 s budget):
-\* 2 nodes (configs {n1}, {n2}, {n1,n2}), 2 values, Terms = {0,1,2},
-\* Versions = {0,1,2}, InitialVersions = {0}; StateConstraint (in the root)
-\* limits the message set to <= 8; SYMMETRY over Nodes and Values.
+\* Seeded real-fault config for ZenWithTerms_seeded_34 (elastic/
+\* elasticsearch-formal-models #34, fix 3a21f92d6882): without the HandleCommit
+\* guard (electionWon[n] => lastAcceptedVersion[n] = lastPublishedVersion[n]) the
+\* leader can apply a Commit between sending its next PublishRequest and its own
+\* PublishResponse, so that request quotes a stale commConf and is committed
+\* without a quorum of responses from it. Discovery: TLC counterexample to
+\* CommitHasQuorumVsPreviousCommittedConfiguration (added by the same commit)
+\* on the Toolbox model (3 nodes, version 2, term 1).
+\* Bounds: the counterexample needs ~13 messages, more than the corpus
+\* StateConstraint (<= 8 messages) allows, so NO CONSTRAINT is used; instead the
+\* term range is cut to Terms = {0, 1} (a single election term suffices; cfg
+\* override of the Terms definition). 2 nodes reproduce it (commConf {n1,n2},
+\* new config {n2}); Versions = {0,1,2}, InitialVersions = {0}, 2 values,
+\* SYMMETRY as in the corpus config. All ten corpus invariants are checked.
 CONSTANTS
     Values = {v1, v2}
     Nodes = {n1, n2}
@@ -16,7 +19,7 @@
     PublishRequest = PublishRequest
     PublishResponse = PublishResponse
     Commit = Commit
-    Terms <- MCTerms
+    Terms = {0, 1}
     Versions <- MCVersions
     InitialVersions <- MCInitialVersions
 INIT Init
@@ -32,6 +35,5 @@
     CommitHasQuorumVsPreviousCommittedConfiguration
     P2bInvariant
     DescendantRelationIsTransitive
-CONSTRAINT StateConstraint
 SYMMETRY Symmetry
 CHECK_DEADLOCK FALSE
```

## `ZenWithTerms-32` (ZenWithTerms)

- **Origin:** https://github.com/elastic/elasticsearch-formal-models; buggy ref `31a9d4f8b8e84c457ca70d8a19680d73e7da942c`; fix ref `1a46507b23249844c9c529e1fb29858a881f1f7f`; issue https://github.com/elastic/elasticsearch-formal-models/pull/32; evidence level B
- **Class / property kind:** model / safety
- **Description:** HandlePublishResponse without the electionWon[n] guard (could in principle run on a non-leader after a reboot)
- **Discovery:** Conceptual hardening (commit message: 'might still happen on a non-leader if the leader was just rebooted'); no counterexample reported
- **Diff summary:** HandlePublishResponse: removed conjunct /\ electionWon[n]
- **Notes:** NO OBSERVABLE DIFFERENCE. A non-leader always has lastPublishedVersion = 0 (reset on StartJoin/Restart; SingleNodeInvariant), while every PublishResponse has version >= 1, so m.version = lastPublishedVersion[n] already implies electionWon[n]. The same holds upstream at the buggy commit. Extra run with Terms {0,1,2}, no constraint, 8 workers: fixed and seeded both 13,297,454 generated / 2,341,095 distinct (164s / 263s). The seeded cfg uses the same widened bounds as #34.
- **Seeded into:** `input/external/ZenWithTerms/ZenWithTerms_seeded_32.tla` (fixed: `input/external/ZenWithTerms/ZenWithTerms.tla`), cfg `input/external/ZenWithTerms/ZenWithTerms_seeded_32.cfg` (fixed cfg: `input/external/ZenWithTerms/ZenWithTerms.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 128,831 distinct, 24s; seeded_corpus_cfg: pass, 128,831 distinct, 790,906 generated (identical), 25s; fixed_seeded_cfg: pass, 40,173 distinct, 7s; seeded_seeded_cfg: pass, 40,173 distinct, 229,818 generated (identical), 8s

Diff (tla, fixed → seeded):

```diff
--- input/external/ZenWithTerms/ZenWithTerms.tla	2026-11-02 01:44:45
+++ input/external/ZenWithTerms/ZenWithTerms_seeded_32.tla	2026-11-02 02:48:43
@@ -1,6 +1,6 @@
 -------------------------------------------------------------------------------------
 
--------------------------------- MODULE ZenWithTerms --------------------------------
+-------------------------- MODULE ZenWithTerms_seeded_32 ---------------------------
 \* Imported modules used in this specification
 EXTENDS Naturals, FiniteSets, Sequences, TLC
 
@@ -215,7 +215,6 @@
 \* node n commits a change
 HandlePublishResponse(n, m) ==
   /\ m.method = PublishResponse
-  /\ electionWon[n]
   /\ m.term = currentTerm[n]
   /\ m.version = lastPublishedVersion[n]
   /\ publishVotes' = [publishVotes EXCEPT ![n] = @ \cup {m.source}]
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/ZenWithTerms/ZenWithTerms.cfg	2026-11-02 01:44:45
+++ input/external/ZenWithTerms/ZenWithTerms_seeded_32.cfg	2026-11-02 03:00:04
@@ -1,14 +1,14 @@
-\* Mutation-testing corpus config for ZenWithTerms (Elasticsearch Zen2 cluster
-\* coordination: elections via join votes, two-phase publish/commit of cluster
-\* states, reconfiguration). Invariant-only oracle: all ten safety invariants
-\* checked by the original Toolbox model (ZenWithTerms___model.launch), incl.
-\* CommittedValuesDescendantsFromCommittedValues, NewerOpsBasedOnOlderCommittedOps,
-\* CommitHasQuorumVsPreviousCommittedConfiguration and P2bInvariant.
-\* Bounds (tightened from the original 3 nodes / Versions 0..3 / InitialVersions
-\* 0..2 / <= 15 messages, whose state space is far beyond the 30 s budget):
-\* 2 nodes (configs {n1}, {n2}, {n1,n2}), 2 values, Terms = {0,1,2},
-\* Versions = {0,1,2}, InitialVersions = {0}; StateConstraint (in the root)
-\* limits the message set to <= 8; SYMMETRY over Nodes and Values.
+\* Seeded real-fault config for ZenWithTerms_seeded_32 (elastic/
+\* elasticsearch-formal-models #32, fix 1a46507b): HandlePublishResponse without
+\* the guard electionWon[n]. Upstream motivation (no counterexample reported):
+\* the action "might still happen on a non-leader if the leader was just
+\* rebooted"; the guard avoids reasoning about lastPublishedConfiguration on
+\* non-leaders (cf. SingleNodeInvariant: publishVotes[n] /= {} => electionWon[n]).
+\* To give leader reboots and late PublishResponses room beyond the corpus
+\* message bound, this cfg drops the StateConstraint (<= 8 messages) and cuts
+\* the term range to Terms = {0, 1} (cfg override of the Terms definition);
+\* otherwise as the corpus config (2 nodes, 2 values, Versions = {0,1,2},
+\* InitialVersions = {0}, SYMMETRY, all ten corpus invariants).
 CONSTANTS
     Values = {v1, v2}
     Nodes = {n1, n2}
@@ -16,7 +16,7 @@
     PublishRequest = PublishRequest
     PublishResponse = PublishResponse
     Commit = Commit
-    Terms <- MCTerms
+    Terms = {0, 1}
     Versions <- MCVersions
     InitialVersions <- MCInitialVersions
 INIT Init
@@ -32,6 +32,5 @@
     CommitHasQuorumVsPreviousCommittedConfiguration
     P2bInvariant
     DescendantRelationIsTransitive
-CONSTRAINT StateConstraint
 SYMMETRY Symmetry
 CHECK_DEADLOCK FALSE
```

## `FPaxos-decided` (FPaxos)

- **Origin:** https://github.com/fpaxos/fpaxos-tlaplus; buggy ref `ca5e524b7942c8d5db2cb713e8c9b68ddd049e47`; fix ref `None`; issue –; evidence level C
- **Class / property kind:** oracle / safety
- **Description:** Decided(v) quantifies universally over ballots, so Safety (at most one decided value) is nearly vacuous
- **Discovery:** Our own finding during corpus analysis; never reported or fixed upstream (main still has \A)
- **Diff summary:** Decided(v): \E b \in Ballot: Agreed(v,b) (fixed, corpus corrected) -> \A b \in Ballot: Agreed(v,b) (seeded = upstream)
- **Notes:** Corpus FPaxos.tla edited to the \E form (as instructed); SOURCE.md updated. Seeded cfg checks Safety and TypeOK (SafeValue doesn't depend on Decided). Oracle-fault demo (mutants in scratch session-state/files/seedwork/fpmut): Phase2a '~ \E m \in 2aMsgs : m.bal = b' -> 'm.bal # b'. Under the corrected oracle: Safety violated, 10-state trace, <1s (both cfgs). Under the seeded oracle: pass, 156,655 distinct, 10s with the corpus cfg (including SafeValue) and 8s with the seeded cfg. Evidence grade C chosen because this is our own, unreported finding.
- **Seeded into:** `input/external/FPaxos/FPaxos_seeded.tla` (fixed: `input/external/FPaxos/FPaxos.tla`), cfg `input/external/FPaxos/FPaxos_seeded.cfg` (fixed cfg: `input/external/FPaxos/FPaxos.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 39,937 distinct, 2s; seeded_corpus_cfg: pass, 39,937 distinct, 2s; fixed_seeded_cfg: pass, 39,937 distinct, 1s; seeded_seeded_cfg: pass, 39,937 distinct, 1s

Diff (tla, fixed → seeded):

```diff
--- input/external/FPaxos/FPaxos.tla	2026-11-02 02:48:43
+++ input/external/FPaxos/FPaxos_seeded.tla	2026-11-02 02:48:21
@@ -1,4 +1,4 @@
----- MODULE FPaxos ----
+---- MODULE FPaxos_seeded ----
 
 EXTENDS Integers, FiniteSets
 
@@ -113,7 +113,7 @@
         \A a \in Q: Sent2b(a,v,b)
 
 Decided(v) ==
-    \E b \in Ballot: Agreed(v,b)
+    \A b \in Ballot: Agreed(v,b)
 
 NoFutureProposal(v,b) ==
     \A v2 \in Value:
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/FPaxos/FPaxos.cfg	2026-11-02 01:00:21
+++ input/external/FPaxos/FPaxos_seeded.cfg	2026-11-02 02:49:29
@@ -1,11 +1,9 @@
-\* Mutation-testing corpus config for FPaxos (Flexible Paxos, single-decree).
-\* Invariant-only oracle: Safety (at most one value decided) and SafeValue
-\* (once a value is agreed by a phase-2 quorum at ballot b, no higher ballot
-\* proposes a different value); TypeOK in addition.
-\* Bounds: four acceptors with NON-majority flexible quorums (|Q1| = |Q2| = 2,
-\* every Q1 intersects every Q2; taken from upstream MCFPaxosFourAcc.tla),
-\* values {0, 1}, ballots {0, 1} (three ballots with four acceptors
-\* exceeds the 30 s budget). Constants are inlined as explicit sets.
+\* Seeded real-fault (oracle) config for FPaxos_seeded: upstream defines
+\* Decided(v) == \A b \in Ballot : Agreed(v,b) (a value counts as decided only
+\* if it is agreed in EVERY ballot), which makes Safety nearly vacuous; the
+\* corrected oracle is \E b. This cfg checks the property the fault lives in,
+\* Safety (at most one value decided), plus TypeOK; SafeValue is omitted
+\* because it does not depend on Decided. Bounds as in the corpus config.
 CONSTANTS
     Acceptor = {a1, a2, a3, a4}
     Value = {0, 1}
@@ -16,7 +14,6 @@
 SPECIFICATION Spec
 
 INVARIANT Safety
-INVARIANT SafeValue
 INVARIANT TypeOK
 
 CHECK_DEADLOCK FALSE
```

## `Raft-22136` (Raft)

- **Origin:** https://github.com/visualzhou/mongo-repl-tla; buggy ref `README 'Play with the Spec' @ b6279c0558 (comment out Line 112)`; fix ref `RaftMongo.tla @ b6279c0558 (line present)`; issue https://jira.mongodb.org/browse/SERVER-22136; evidence level C
- **Class / property kind:** model / safety
- **Description:** An entry counts as committed once a majority holds it, without requiring that it is from the current term, so an old primary's majority-replicated entry is later rolled back.
- **Discovery:** Author reasoning plus TLC (3 nodes); README gives a 3-step counterexample.
- **Diff summary:** RollbackCommitted/IsCommitted: conjunct '/\ LogTerm(me, logIndex) = globalCurrentTerm' commented out.
- **Notes:** Trace matches the README: s1 leader in term 2 writes; s2 elected in term 3 and writes; s3 copies the term-2 entry. Seeded cfg = corpus constants; our log<=4 bound suffices (README used log<=10). The changed conjunct lives in the invariant's helper but encodes the system's commit rule, so it is classed as model.
- **Seeded into:** `input/external/Raft/Raft_seeded_22136.tla` (fixed: `input/external/Raft/Raft.tla`), cfg `input/external/Raft/Raft_seeded_22136.cfg` (fixed cfg: `input/external/Raft/Raft.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 2041 states, 0.95s; seeded_corpus_cfg: invariant NeverRollbackCommitted violated, 109 states, 0.54s, trace 6; fixed_seeded_cfg: pass, 2041 states, 0.81s; seeded_seeded_cfg: invariant NeverRollbackCommitted violated, 109 states, 0.54s, trace 6

Diff (tla, fixed → seeded):

```diff
--- input/external/Raft/Raft.tla	2026-11-02 00:15:41
+++ input/external/Raft/Raft_seeded_22136.tla	2026-11-02 02:59:04
@@ -1,4 +1,4 @@
---------------------------------- MODULE Raft ---------------------------------
+--------------------------------- MODULE Raft_seeded_22136 ---------------------------------
 \* Simplified Raft/MongoDB-replication consensus spec.
 \* Imported for the mutation-testing corpus from the in-tree
 \* general/performance/MongoRepl/RaftMongo.tla (origin: github.com/visualzhou/
@@ -113,7 +113,7 @@
             \* [ P (2), S (), S ()]
             \* [ S (2), S (), P (3)]
             \* [ S (2), S (2), P (3)] !!! the log from term 2 shouldn't be considered as committed.
-            /\ LogTerm(me, logIndex) = globalCurrentTerm
+            \* /\ LogTerm(me, logIndex) = globalCurrentTerm
     IN  \E j \in Server:
         /\ CanRollbackOplog(i, j)
         /\ IsCommitted(i, Len(log[i]))
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/Raft/Raft.cfg	2026-11-02 00:15:41
+++ input/external/Raft/Raft_seeded_22136.cfg	2026-11-02 02:59:04
@@ -1,6 +1,10 @@
-\* Mutation-testing corpus config for Raft (simplified MongoDB-replication
-\* consensus). Invariant-only oracle: NeverRollbackCommitted (genuine safety
-\* property). Bounded by StateConstraint (term <= 3, log length <= 4).
+\* Seeded-fault (discovery) config for Raft_seeded_22136 (SERVER-22136,
+\* visualzhou/mongo-repl-tla README "Play with the Spec"): with the current-term
+\* condition of IsCommitted commented out, an entry from an old primary that is
+\* replicated to a majority after a newer primary was elected counts as
+\* committed and is later rolled back. README model: 3 nodes, term <= 3
+\* (log <= 10; our corpus StateConstraint fixes log length <= 4, which suffices).
+\* Oracle: NeverRollbackCommitted. Runnable against Raft and Raft_seeded_22136.
 CONSTANTS
     Server = {s1, s2, s3}
     Value = {v1}
```

## `RaftMongo-39367` (RaftMongo)

- **Origin:** https://github.com/visualzhou/mongo-repl-tla; buggy ref `1b2f2b03e79ff01d4756da91e24ab95ec50bbdcf`; fix ref `f40449bb2838c989e5836c45b2b7db95bf4d9599`; issue https://jira.mongodb.org/browse/SERVER-39367; evidence level B
- **Class / property kind:** model / safety
- **Description:** A node learns the commit point by heartbeat without checking that its last log term equals the commit point's term, then rolls back entries at or below its learned commit point.
- **Discovery:** Commit 1b2f2b03 added NeverRollbackBeforeCommitPoint (SERVER-39367) with the unchecked LearnCommitPoint; f40449bb added LearnCommitPointWithTermCheck and commented the buggy action out of Next.
- **Diff summary:** Next: '\* \/ \E i, j \in Server : LearnCommitPoint(i, j)' uncommented; '\/ \E i, j \in Server : LearnCommitPointWithTermCheck(i, j)' commented out.
- **Notes:** Our corpus Raft.tla has no commit points, so the pair is based on upstream f40449bb as a new spec. Only change to the fixed file: StateConstraint term<=3, log length<=3. With log<=4 it is 177k states / ~30s. Corpus cfg checks NeverRollbackCommitted and NeverRollbackBeforeCommitPoint; seeded cfg checks only the latter. The match to the Jira text is partly unverified.
- **Seeded into:** `input/external/RaftMongo/RaftMongo_seeded_39367.tla` (fixed: `input/external/RaftMongo/RaftMongo.tla`), cfg `input/external/RaftMongo/RaftMongo_seeded_39367.cfg` (fixed cfg: `input/external/RaftMongo/RaftMongo.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 38107 states, 4.96s; seeded_corpus_cfg: invariant NeverRollbackBeforeCommitPoint violated, 1356 states, 0.67s, trace 8; fixed_seeded_cfg: pass, 38107 states, 4.44s; seeded_seeded_cfg: invariant NeverRollbackBeforeCommitPoint violated, 1356 states, 1.40s, trace 8

Diff (tla, fixed → seeded):

```diff
--- input/external/RaftMongo/RaftMongo.tla	2026-11-02 03:00:21
+++ input/external/RaftMongo/RaftMongo_seeded_39367.tla	2026-11-02 03:00:21
@@ -1,4 +1,4 @@
---------------------------------- MODULE RaftMongo ---------------------------------
+--------------------------------- MODULE RaftMongo_seeded_39367 ---------------------------------
 \* This is the formal specification for the Raft consensus algorithm in MongoDB
 \* Imported for the mutation-testing corpus from github.com/visualzhou/mongo-repl-tla
 \* RaftMongo.tla @ f40449bb2838c989e5836c45b2b7db95bf4d9599 ("Add
@@ -214,10 +214,10 @@
            \/ \E i \in Server : BecomePrimaryByMagic(i)
            \/ \E i \in Server, v \in Value : ClientWrite(i, v)
            \/ AdvanceCommitPoint
-           \* \/ \E i, j \in Server : LearnCommitPoint(i, j)
+           \/ \E i, j \in Server : LearnCommitPoint(i, j)
            \* \/ \E i, j \in Server : LearnCommitPointFromSyncSource(i, j)
            \* \/ \E i, j \in Server : AppendEntryAndLearnCommitPointFromSyncSource(i, j)
-           \/ \E i, j \in Server : LearnCommitPointWithTermCheck(i, j)
+           \* \/ \E i, j \in Server : LearnCommitPointWithTermCheck(i, j)
 
 
 \* State constraint to bound the search (term and log length), added for the
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/RaftMongo/RaftMongo.cfg	2026-11-02 03:00:21
+++ input/external/RaftMongo/RaftMongo_seeded_39367.cfg	2026-11-02 03:00:21
@@ -1,8 +1,10 @@
-\* Mutation-testing corpus config for RaftMongo (visualzhou/mongo-repl-tla
-\* RaftMongo.tla @ f40449bb: simplified MongoDB replication with commit-point
-\* propagation). Invariant-only oracle: NeverRollbackCommitted and
-\* NeverRollbackBeforeCommitPoint (both genuine safety properties defined in the
-\* spec). Bounded by StateConstraint (term <= 3, log length <= 3), 3 servers.
+\* Seeded-fault (discovery) config for RaftMongo_seeded_39367 (SERVER-39367):
+\* a node learns the commit point via heartbeat (LearnCommitPoint) without
+\* checking that its last log term equals the commit point's term, so it can
+\* later roll back an entry at/below its learned commit point. Oracle:
+\* NeverRollbackBeforeCommitPoint, the invariant added together with the buggy
+\* action in 1b2f2b03 ("Add NeverRollbackBeforeCommitPoint (SERVER-39367)").
+\* Corpus constants/bounds. Runnable against RaftMongo and RaftMongo_seeded_39367.
 CONSTANTS
     Server = {s1, s2, s3}
     Value = {v1}
@@ -13,7 +15,6 @@
 
 SPECIFICATION Spec
 
-INVARIANT NeverRollbackCommitted
 INVARIANT NeverRollbackBeforeCommitPoint
 
 CONSTRAINT StateConstraint
```

## `MongoDynamicRaft-cfgterm` (MongoDynamicRaft)

- **Origin:** https://github.com/will62794/logless-reconfig; buggy ref `none (reconstructed; notes/raft_reconfig_bug/raft_reconfig_bug.tex @05178a7)`; fix ref `5b1d0f3bfd93c4d78470689a56959d1dcc5297a2 MongoLoglessDynamicRaft.tla#L90-L91 (corpus @05178a7)`; issue https://groups.google.com/g/raft-dev/c/t4xj6dJTP6E/m/d2D9LrWRza8J; evidence level C
- **Class / property kind:** model / safety
- **Description:** Without rewriting the config term on election, a new primary can reconfigure while a sibling config from an older term is still live. The two sibling configs have no quorum overlap, so they elect two primaries in the same term (Ongaro's single-server reconfiguration bug).
- **Discovery:** Ongaro's raft-dev post (2015); Schultz's notes name the config-term rewrite on election as the MongoDB fix.
- **Diff summary:** BecomeLeader: deleted '\* Update config's term on step-up.' and '/\ configTerm' = [configTerm EXCEPT ![i] = newTerm]'; UNCHANGED <<config, configVersion>> -> <<config, configVersion, configTerm>> (needed so configTerm' stays defined).
- **Notes:** The spec has no log, so the notes' property (committed entries are known to newer leaders) is not expressible; OnePrimaryPerTerm is the target. It misses the bug at corpus bounds (3 servers, MaxTerm=3, MaxConfigVersion=3); MaxTerm=4 is needed. Trace: C={1,2,3}; D={1,3} at term 1; E={1,2} at term 2; D is propagated as newer than C; D-child {3} at term 3; n1 and n3 are both primary in term 4. Ongaro's exact 'two removes' shape (C={1,2,3,4}, D={1,2}, E={3,4}) is found with 4 servers, MaxTerm=3, MaxConfigVersion=2: trace 8, 23s. The fixed spec passes that cfg too, but needs 1,637,659 states and 300s, so it was not used. Times measured standalone; under host load the same runs took 8.0/5.4/31.7/21.5s.
- **Seeded into:** `input/external/MongoDynamicRaft/MongoDynamicRaft_seeded.tla` (fixed: `input/external/MongoDynamicRaft/MongoDynamicRaft.tla`), cfg `input/external/MongoDynamicRaft/MongoDynamicRaft_seeded.cfg` (fixed cfg: `input/external/MongoDynamicRaft/MongoDynamicRaft.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 66259 states, 4.35s; seeded_corpus_cfg: pass (NOT detected), 38035 states, 3.07s; fixed_seeded_cfg: pass, 179101 states, 24.29s; seeded_seeded_cfg: invariant OnePrimaryPerTerm violated, 100797 states, 12.15s, trace 11

Diff (tla, fixed → seeded):

```diff
--- input/external/MongoDynamicRaft/MongoDynamicRaft.tla	2026-11-02 00:57:42
+++ input/external/MongoDynamicRaft/MongoDynamicRaft_seeded.tla	2026-11-02 02:47:16
@@ -1,4 +1,4 @@
----- MODULE MongoDynamicRaft ----
+---- MODULE MongoDynamicRaft_seeded ----
 \*
 \* Logless protocol for managing configuration state for dynamic reconfiguration
 \* in MongoDB replication.
@@ -96,9 +96,7 @@
                     IF s = i THEN Primary
                     ELSE IF s \in voteQuorum THEN Secondary \* All voters should revert to secondary state.
                     ELSE state[s]]
-    \* Update config's term on step-up.
-    /\ configTerm' = [configTerm EXCEPT ![i] = newTerm]
-    /\ UNCHANGED <<config, configVersion>>    
+    /\ UNCHANGED <<config, configVersion, configTerm>>
 
 \* A reconfig occurs on node i. The node must currently be a leader.
 Reconfig(i, newConfig) ==
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/MongoDynamicRaft/MongoDynamicRaft.cfg	2026-11-02 00:57:42
+++ input/external/MongoDynamicRaft/MongoDynamicRaft_seeded.cfg	2026-11-02 02:58:54
@@ -1,14 +1,18 @@
-\* Mutation-testing corpus config for MongoDynamicRaft (MongoLoglessDynamicRaft:
-\* logless dynamic-reconfiguration config-state protocol of MongoDB; Schultz
-\* et al., logless-reconfig). Invariant-only oracle: OnePrimaryPerTerm (election
-\* safety; the only safety invariant defined by the spec/MC wrapper). Bounded by
-\* StateConstraint (term <= MaxTerm, configVersion <= MaxConfigVersion), 3 servers.
+\* Seeded-fault (discovery) config for MongoDynamicRaft_seeded: Ongaro's
+\* single-server reconfiguration bug (raft-dev 2015), reconstructed by deleting
+\* the config-term rewrite on election (logless-reconfig notes/raft_reconfig_bug).
+\* Oracle: OnePrimaryPerTerm (election safety; the spec has no log, so the
+\* "committed entries known to newer leaders" property of the notes manifests as
+\* two primaries elected in the same term by quorums of non-overlapping sibling
+\* configs). Corpus bounds (MaxTerm = 3, MaxConfigVersion = 3) are too small for
+\* 3 servers; one more term is needed (MaxTerm = 4). Runnable against both
+\* MongoDynamicRaft (passes) and MongoDynamicRaft_seeded (violated).
 CONSTANTS
     Server = {n1, n2, n3}
     Secondary = Secondary
     Primary = Primary
     Nil = Nil
-    MaxTerm = 3
+    MaxTerm = 4
     MaxConfigVersion = 3
 SPECIFICATION Spec
 INVARIANT OnePrimaryPerTerm
```

## `KafkaReplication-kip320firsttry` (KafkaReplication)

- **Origin:** https://github.com/hachikuji/kafka-specification; buggy ref `Kip320FirstTry.tla @ d68782b5772f93e2ef01f8a9ff68bbd9370f6b7f`; fix ref `Kip320.tla @ d68782b5772f93e2ef01f8a9ff68bbd9370f6b7f`; issue https://cwiki.apache.org/confluence/display/KAFKA/KIP-320%3A+Allow+fetchers+to+detect+and+handle+log+truncation; evidence level B
- **Class / property kind:** model / safety
- **Description:** KIP-320 first try: no truncation on becoming follower, lazy truncation on fetch, and HW increment / ISR expansion do not require the follower to be on the leader's epoch. A follower on an old epoch lets the HW advance, then truncates the committed data.
- **Discovery:** TLC on Kip320FirstTry.tla by the author; the module header describes the StrongIsr counterexample.
- **Diff summary:** The Kip320 section (IsFollowingLeaderEpoch, FencedFollowerFetch, FencedLeaderIncHighWatermark, FencedLeaderShrinkIsr, FencedLeaderExpandIsr, BecomeFollower helper, FencedBecomeFollowerAndTruncate, Next, Spec) is replaced verbatim by Kip320FirstTry's IsFollowerCaughtUpToLeaderEpoch, FollowerNeedsTruncation, FollowerTruncate, ImprovedLeaderIncHighWatermark, FollowerFetch, LeaderShrinkIsrBetterFencing, LeaderExpandIsrBetterFencing, BecomeFollower, Next and Spec, plus ReplicaIsFollowing. Shared base is identical.
- **Notes:** This is a design-level diff, not a one-liner. The trace matches the header: epochs 0..2 with fast elections; b3 still on epoch 0 lets leader b1 (epoch 2) bump the HW; b3 then follows stale leader b2 (epoch 1) and FollowerTruncate removes committed data. Fairness SF_vars(LeaderExpandIsr) was mapped to LeaderExpandIsrBetterFencing because the base action is not in our root.
- **Seeded into:** `input/external/KafkaReplication/Kip320_seeded.tla` (fixed: `input/external/KafkaReplication/Kip320.tla`), cfg `input/external/KafkaReplication/Kip320_seeded.cfg` (fixed cfg: `input/external/KafkaReplication/Kip320.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 123311 states, 18.2s; seeded_corpus_cfg: invariant WeakIsr violated, 19539 states, 2.35s, trace 12; fixed_seeded_cfg: pass, 123311 states, 24.3s; seeded_seeded_cfg: invariant StrongIsr violated, 31539 states, 6.14s, trace 13

Diff (tla, fixed → seeded):

```diff
--- input/external/KafkaReplication/Kip320.tla	2026-11-02 03:03:07
+++ input/external/KafkaReplication/Kip320_seeded.tla	2026-11-02 03:03:07
@@ -19,8 +19,12 @@
 \* spec uses are inlined into this root module; FiniteReplicatedLog and IdSequence are
 \* vendored unchanged and INSTANCEd as in the original.
 
-------------------------------- MODULE Kip320 -------------------------------
-
+\* SEEDED FAULT (KIP-320 first try): identical to Kip320.tla except that the
+\* Kip320 section below is replaced by the actions of the upstream
+\* Kip320FirstTry.tla (no truncation on becoming follower; lazy truncation on
+\* fetch; HW increment / ISR expansion check only the record epoch at the
+\* fetch offset, not that the follower is on the leader's current epoch).
+------------------------------- MODULE Kip320_seeded -------------------------------
 (** 
  * We failed to fence fetch requests properly, which led to KIP-320. Here is a summary
  * of the basic replication rules that we found while verifying this model.
@@ -302,55 +306,110 @@
             ELSE Max(matchingOffsets) + 1 
 
 \* ---------------------------------------------------------------------------
-\* Kip320.tla
+\* Kip320FirstTry.tla (seeded fault: replaces the Kip320.tla section)
 \* ---------------------------------------------------------------------------
 
-LOCAL IsFollowingLeaderEpoch(leader, follower) == 
+(**
+ * This was a first attempt at the improved fencing logic in KIP-320. The basic
+ * idea was to have the followers send an expected epoch in the fetch request and
+ * do the truncation upon receiving a LOG_TRUNCATION error. Rather than only doing
+ * the truncation upon becoming a follower, we would simply begin fetching and only 
+ * truncate when needed.
+ *  
+ * However, this model fails to guarantee the StrongIsr property because the leader
+ * cannot guarantee that followers are on the same epoch when bumping the high watermark 
+ * or expanding the ISR. You can run the model to find an example of this, but 
+ * one case involves several fast leader elections and  a leader bumping the high 
+ * watermark due to a follower on an older epoch. As the follower catches up to the 
+ * current epoch, it may truncate the committed data, which results in a window during 
+ * which it could be elected as leader and cause data loss.
+ * 
+ * Fixing the problem seems to be a simple matter of adding the current epoch to
+ * the Fetch request, but then the existing logic of truncating only on leader epoch
+ * changes makes more sense. For a given epoch, the follower only needs to truncate
+ * once upon observing the new epoch and it should not need truncation again until
+ * the next leader change.
+ *)
+
+\* Inlined from KafkaReplication.tla (used only by the first-try actions).
+ReplicaIsFollowing(follower, leader) == replicaState[follower].leader = leader
+
+(**
+ * A follower is considered caught up to a particular offset if the epoch of 
+ * the record at the previous offset is the same as what the leader has for
+ * the same offset.
+ *) 
+IsFollowerCaughtUpToLeaderEpoch(leader, follower, endOffset) ==
     /\ ReplicaPresumesLeadership(leader)
-    /\ replicaState[follower].leader = leader
-    /\ replicaState[follower].leaderEpoch = replicaState[leader].leaderEpoch
+    /\ ReplicaIsFollowing(follower, leader) 
+    /\  \/ endOffset = 0
+        \/  /\ endOffset > 0 
+            /\ LET offset == endOffset - 1 IN \E record \in LogRecords : 
+                /\ ReplicaLog!HasEntry(leader, record, offset)
+                /\ ReplicaLog!HasOffset(follower, offset)
+                /\ ReplicaLog!GetRecordAtOffset(follower, offset).epoch = record.epoch 
 
 (**
- * Followers can fetch as long as they have the same epoch as the leader. Prior to fetching,
- * followers are responsible for truncating the log so that it matches the leader's. The
- * local high watermark is updated at the time of fetching.
+ * A follower needs truncation if its end offset is ahead of the leader, or if the
+ * epoch of the latest record does not match the record with the same offset on the
+ * leader.
  *)
-FencedFollowerFetch == \E follower, leader \in Replicas :
-    /\ IsFollowingLeaderEpoch(leader, follower)
-    /\ ReplicaLog!ReplicateTo(leader, follower)
-    /\ LET  newEndOffset == ReplicaLog!GetEndOffset(follower) + 1
-            leaderHw == replicaState[leader].hw
-            followerHw == Min({leaderHw, newEndOffset}) 
-       IN   replicaState' = [replicaState EXCEPT ![follower].hw = followerHw]
+FollowerNeedsTruncation(follower, leader) ==
+    \/ ReplicaLog!GetEndOffset(follower) > ReplicaLog!GetEndOffset(leader)
+    \/ \E record \in LogRecords, offset \in ReplicaLog!Offsets : 
+       /\ ReplicaLog!IsLatestEntry(follower, record, offset)
+       /\ ReplicaLog!HasOffset(leader, offset)
+       /\ ReplicaLog!GetRecordAtOffset(leader, offset).epoch # record.epoch
+
+(**
+ * Following KIP-320, truncation is possible at any time if the follower finds that
+ * the epoch of its last appended entry does not match the same entry on the leader.
+ *)
+FollowerTruncate == \E leader, follower \in Replicas :
+    /\ ReplicaPresumesLeadership(leader)
+    /\ ReplicaIsFollowing(follower, leader)
+    /\ FollowerNeedsTruncation(follower, leader)
+    /\ LET truncationOffset == FirstNonMatchingOffsetFromTail(leader, follower) 
+       IN  /\ ReplicaLog!TruncateTo(follower, truncationOffset)
+           /\ replicaState' = [replicaState EXCEPT ![follower].hw = Min({truncationOffset, @})]
     /\ UNCHANGED <<nextRecordId, quorumState, nextLeaderEpoch, leaderAndIsrRequests>>
 
 (**
- * The high watermark is advanced if all members of the ISR are following the leader's
- * epoch and have replicated up to the current high watermark. Note that we depend only
- * on the leader's local ISR and not the quorum.
+ * Following KIP-320, we are smarter about incrementing the high watermark. If
+ * all replicas in the ISR acknowledge the leader and have matching epochs for 
+ * the entry at the current high watermark, then we can increment. The leader
+ * is able to verify the epoch of this record when the replica sends a fetch.
  *)
-FencedLeaderIncHighWatermark == \E leader \in Replicas :
+ImprovedLeaderIncHighWatermark == \E leader \in Replicas :
+    /\ ReplicaPresumesLeadership(leader)
     /\ LET leaderHw == replicaState[leader].hw 
-       IN  /\ ReplicaLog!HasOffset(leader, leaderHw)
-           /\ \A follower \in replicaState[leader].isr : 
-              /\ IsFollowingLeaderEpoch(leader, follower)
-              /\ ReplicaLog!HasOffset(follower, leaderHw)
+       IN \E record \in LogRecords : 
+        /\ ReplicaLog!HasEntry(leader, record, leaderHw)
+        /\ \A follower \in replicaState[leader].isr : IsFollowerCaughtUpToLeaderEpoch(leader, follower, leaderHw + 1)      
     /\ replicaState' = [replicaState EXCEPT ![leader].hw = @ + 1]
     /\ UNCHANGED <<nextRecordId, replicaLog, quorumState, nextLeaderEpoch, leaderAndIsrRequests>>
 
 (**
- * A replica is taken out of the ISR by the leader if it is not following the right epoch 
- * or if its end offset is lagging. In this model, the decision to shrink the ISR is made 
- * arbitrarily by the leader if either of these conditions is met. It can choose to shrink 
- * the ISR immediately after becoming leader or it can wait indefinitely before doing so.
+ * This is KIP-320 fetch behavior. Note the stronger fencing. We can only replicate
+ * if the epoch at the end of the log is correct.
  *)
-FencedLeaderShrinkIsr == \E leader \in Replicas :
+FollowerFetch == \E follower, leader \in Replicas :
+    LET followerEndOffset == ReplicaLog!GetEndOffset(follower)
+    IN  /\ IsFollowerCaughtUpToLeaderEpoch(leader, follower, followerEndOffset)
+        /\ ReplicaLog!ReplicateTo(leader, follower)
+        /\ LET  newEndOffset == followerEndOffset + 1
+                leaderHw == replicaState[leader].hw
+                followerHw == Min({leaderHw, newEndOffset}) 
+           IN   replicaState' = [replicaState EXCEPT ![follower].hw = followerHw]
+    /\ UNCHANGED <<nextRecordId, quorumState, nextLeaderEpoch, leaderAndIsrRequests>>
+
+
+LeaderShrinkIsrBetterFencing == \E leader \in Replicas :
     /\ LET isr == replicaState[leader].isr
-           leaderEndOffset == ReplicaLog!GetEndOffset(leader) 
-       IN  \E follower \in isr \ {leader} :
-           /\ \/ ~ IsFollowingLeaderEpoch(leader, follower)
-              \/ ReplicaLog!GetEndOffset(follower) < leaderEndOffset
-           /\ QuorumUpdateLeaderAndIsr(leader, isr \ {follower})
+           endOffset == ReplicaLog!GetEndOffset(leader) 
+       IN  \E replica \in isr \ {leader} :
+           /\ ~ IsFollowerCaughtUpToLeaderEpoch(leader, replica, endOffset) 
+           /\ QuorumUpdateLeaderAndIsr(leader, isr \ {replica})
     /\ UNCHANGED <<nextRecordId, replicaLog, nextLeaderEpoch, leaderAndIsrRequests>>
 
 LOCAL HasHighWatermarkReachedCurrentEpoch(leader) ==
@@ -360,78 +419,53 @@
             /\ ReplicaLog!HasEntry(leader, record, hw)
             /\ record.epoch = replicaState[leader].leaderEpoch
 
-LOCAL HasFollowerReachedHighWatermark(leader, follower) == 
-    LET hw == replicaState[leader].hw
-    IN  \/ hw = 0
-        \/ /\ hw > 0
-           /\ ReplicaLog!HasOffset(follower, hw - 1)
 (**
- * Generally speaking, a replica which has caught up to the high watermark is eligible
- * to join the ISR, but there is one subtlety. When a follower becomes leader, 
- * its high watermark is typically behind the leader. Since it does not know what the true
- * high watermark was at the time the leader failed (or shutdown), it must be conservative 
- * when adding new members to the ISR. We can be assured that all members of the current 
- * ISR have replicated up to whatever the leader's high watermark was, but it is not safe 
- * to assume the same for new replicas until they have replicated ALL of the messages from 
- * the previous leader. In other words, we need to wait until it has at least replicated up
- * to the start of the its own leader epoch.
- *)
-FencedLeaderExpandIsr == \E leader \in Replicas :
+ * Note this version includes a bug fix in the ISR expansion logic following a leader election.
+ * Basically the leader should not admit any new replicas into the ISR until they have at least
+ * caught up to the start of the current epoch. 
+ *)   
+LeaderExpandIsrBetterFencing == \E leader \in Replicas :
     /\ LET isr == replicaState[leader].isr
-       IN  \E follower \in Replicas \ isr :
-           /\ IsFollowingLeaderEpoch(leader, follower)
-           /\ HasFollowerReachedHighWatermark(leader, follower)
+           leaderHw == replicaState[leader].hw
+       IN  \E replica \in Replicas \ isr :
+           /\ IsFollowerCaughtUpToLeaderEpoch(leader, replica, leaderHw)
            /\ HasHighWatermarkReachedCurrentEpoch(leader)
-           /\ QuorumUpdateLeaderAndIsr(leader, isr \union {follower})
+           /\ QuorumUpdateLeaderAndIsr(leader, isr \union {replica})
     /\ UNCHANGED <<nextRecordId, replicaLog, nextLeaderEpoch, leaderAndIsrRequests>>
 
-LOCAL BecomeFollower(replica, leaderAndIsrRequest, newHighWatermark) ==
-    replicaState' = [replicaState EXCEPT ![replica] = 
-                         [leaderEpoch |-> leaderAndIsrRequest.leaderEpoch,                                                          
-                          leader |-> leaderAndIsrRequest.leader,
-                          isr |-> leaderAndIsrRequest.isr,                                                        
-                          hw |-> newHighWatermark]]
-
 (**
- * The only improvement here over the KIP-279 truncation logic is that we ensure that the
- * leader and follower have the same epoch. Without it, we violate the strong ISR property
- * when a follower uses a leader with stale state to find the truncation offset. Later
- * the stale leader may do some truncation of its own before catching up to the follower's
- * epoch. You can verify this failure by replacing this action with `BecomeFollowerTruncateKip279`
- * in the spec below.
+ * In this model, the replica does not truncate upon becoming follower. It simply begins
+ * fetching and relies on receiving a truncation error in order to indicate when truncation 
+ * is necessary.
  *)
-FencedBecomeFollowerAndTruncate == \E leader, replica \in Replicas, leaderAndIsrRequest \in leaderAndIsrRequests :
+BecomeFollower == \E leader, replica \in Replicas, leaderAndIsrRequest \in leaderAndIsrRequests :
     /\ leader # replica
     /\ leaderAndIsrRequest.leader = leader
     /\ leaderAndIsrRequest.leaderEpoch > replicaState[replica].leaderEpoch
-    /\  \/  /\ leader = None
-            /\ BecomeFollower(replica, leaderAndIsrRequest, replicaState[replica].hw)
-            /\ UNCHANGED replicaLog
-        \/  /\ leader # None
-            /\ ReplicaPresumesLeadership(leader)
-            /\ replicaState[leader].leaderEpoch = leaderAndIsrRequest.leaderEpoch
-            /\ LET truncationOffset == FirstNonMatchingOffsetFromTail(leader, replica)
-                   newHighWatermark == Min({truncationOffset, replicaState[replica].hw})
-               IN  /\ ReplicaLog!TruncateTo(replica, truncationOffset)
-                   /\ BecomeFollower(replica, leaderAndIsrRequest, newHighWatermark)
-    /\ UNCHANGED <<nextRecordId, quorumState, nextLeaderEpoch, leaderAndIsrRequests>>
-
+    /\ replicaState' = [replicaState EXCEPT ![replica] = 
+        [leaderEpoch |-> leaderAndIsrRequest.leaderEpoch,                                                          
+         leader |-> leader,
+         isr |-> leaderAndIsrRequest.isr,                                                        
+         hw |-> @.hw]]
+    /\ UNCHANGED <<nextRecordId, replicaLog, quorumState, nextLeaderEpoch, leaderAndIsrRequests>>
+    
 Next ==
     \/ ControllerElectLeader 
     \/ ControllerShrinkIsr
     \/ BecomeLeader
-    \/ FencedLeaderExpandIsr
-    \/ FencedLeaderShrinkIsr
+    \/ LeaderExpandIsrBetterFencing
+    \/ LeaderShrinkIsrBetterFencing
     \/ LeaderWrite
-    \/ FencedLeaderIncHighWatermark 
-    \/ FencedBecomeFollowerAndTruncate
-    \/ FencedFollowerFetch
+    \/ ImprovedLeaderIncHighWatermark 
+    \/ BecomeFollower
+    \/ FollowerFetch
+    \/ FollowerTruncate
 
 Spec == Init /\ [][Next]_vars 
-             /\ SF_vars(FencedLeaderIncHighWatermark)
-             /\ SF_vars(FencedLeaderExpandIsr)
+             /\ SF_vars(ImprovedLeaderIncHighWatermark)
+             /\ SF_vars(LeaderExpandIsrBetterFencing)
              /\ SF_vars(LeaderWrite)
-             /\ WF_vars(FencedBecomeFollowerAndTruncate)
+             /\ WF_vars(BecomeFollower)
              /\ WF_vars(BecomeLeader)
 
 =============================================================================
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/KafkaReplication/Kip320.cfg	2026-11-02 03:03:16
+++ input/external/KafkaReplication/Kip320_seeded.cfg	2026-11-02 03:07:47
@@ -1,19 +1,18 @@
-\* Mutation-testing corpus config for KafkaReplication (hachikuji/kafka-specification
-\* Kip320.tla: Kafka partition replication with KIP-320 epoch fencing; flattened root).
-\* Invariant-only oracle: StrongIsr (all data below a presumed leader's high
-\* watermark is on every member of the true ISR) and WeakIsr (same w.r.t. the
-\* leader's local ISR) -- the two safety THEOREMs of Kip320.tla. TypeOk is omitted
-\* (TLC cannot evaluate it: FiniteReplicatedLog compares records with Nil = -1);
-\* LeaderInIsr is omitted (false in the initial state: leader = None).
-\* Bounds: 3 replicas, LogSize = 2, MaxRecords = 2, MaxLeaderEpoch = 2 (epochs 0..2,
-\* i.e. three controller elections); SYMMETRY over replica ids for tractability.
+\* Seeded-fault (discovery) config for Kip320_seeded (KIP-320 first try,
+\* upstream Kip320FirstTry.tla): its header documents a StrongIsr counterexample in
+\* which, after several fast leader elections, the leader bumps the high watermark
+\* because of a follower on an older epoch, and the follower later truncates the
+\* committed data while catching up to the current epoch.
+\* Oracle: StrongIsr (committed data below a presumed leader's high watermark is
+\* on every member of the true ISR). Corpus bounds: 3 replicas, LogSize = 2,
+\* MaxRecords = 2, MaxLeaderEpoch = 2, SYMMETRY ReplicaSymmetry. Runnable against
+\* both Kip320 (passes) and the seeded module.
 CONSTANTS
     Replicas = {b1, b2, b3}
     LogSize = 2
     MaxRecords = 2
     MaxLeaderEpoch = 2
 SPECIFICATION Spec
-INVARIANT WeakIsr
 INVARIANT StrongIsr
 SYMMETRY ReplicaSymmetry
 CHECK_DEADLOCK FALSE
```

## `KafkaReplication-truncatehw` (KafkaReplication)

- **Origin:** https://github.com/hachikuji/kafka-specification; buggy ref `KafkaTruncateToHighWatermark.tla @ d68782b`; fix ref `Kip101.tla @ d68782b (truncation logic current in Kip320.tla)`; issue https://cwiki.apache.org/confluence/display/KAFKA/KIP-101+-+Alter+Replication+Protocol+to+use+Leader+Epoch+rather+than+High+Watermark+for+Truncation; evidence level B
- **Class / property kind:** model / safety
- **Description:** On becoming follower a replica truncates to its local (lagging) high watermark, losing committed data that it then lacks as an ISR member or leader.
- **Discovery:** Known Kafka edge case (KIP-101); modelled by the author in KafkaTruncateToHighWatermark.tla.
- **Diff summary:** FencedBecomeFollowerAndTruncate: 'truncationOffset == FirstNonMatchingOffsetFromTail(leader, replica)' -> 'truncationOffset == replicaState[replica].hw'.
- **Notes:** Kip320's epoch fencing is kept; only the truncation offset is changed.
- **Seeded into:** `input/external/KafkaReplication/Kip320_seeded_truncatehw.tla` (fixed: `input/external/KafkaReplication/Kip320.tla`), cfg `input/external/KafkaReplication/Kip320_seeded_truncatehw.cfg` (fixed cfg: `input/external/KafkaReplication/Kip320.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 123311 states, 37.1s (host load); seeded_corpus_cfg: invariant WeakIsr violated, 13816 states, 2.49s, trace 12; fixed_seeded_cfg: pass, 123311 states, 28.5s; seeded_seeded_cfg: invariant StrongIsr violated, 13816 states, 2.58s, trace 12

Diff (tla, fixed → seeded):

```diff
--- input/external/KafkaReplication/Kip320.tla	2026-11-02 03:03:07
+++ input/external/KafkaReplication/Kip320_seeded_truncatehw.tla	2026-11-02 03:07:18
@@ -19,7 +19,11 @@
 \* spec uses are inlined into this root module; FiniteReplicatedLog and IdSequence are
 \* vendored unchanged and INSTANCEd as in the original.
 
-------------------------------- MODULE Kip320 -------------------------------
+\* SEEDED FAULT (truncate to high watermark, pre-KIP-101): identical to Kip320.tla
+\* except that FencedBecomeFollowerAndTruncate truncates the follower to its local
+\* high watermark (KafkaTruncateToHighWatermark.tla) instead of the first
+\* non-matching offset from the tail.
+------------------------------- MODULE Kip320_seeded_truncatehw -------------------------------
 
 (** 
  * We failed to fence fetch requests properly, which led to KIP-320. Here is a summary
@@ -410,7 +414,7 @@
         \/  /\ leader # None
             /\ ReplicaPresumesLeadership(leader)
             /\ replicaState[leader].leaderEpoch = leaderAndIsrRequest.leaderEpoch
-            /\ LET truncationOffset == FirstNonMatchingOffsetFromTail(leader, replica)
+            /\ LET truncationOffset == replicaState[replica].hw
                    newHighWatermark == Min({truncationOffset, replicaState[replica].hw})
                IN  /\ ReplicaLog!TruncateTo(replica, truncationOffset)
                    /\ BecomeFollower(replica, leaderAndIsrRequest, newHighWatermark)
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/KafkaReplication/Kip320.cfg	2026-11-02 03:03:16
+++ input/external/KafkaReplication/Kip320_seeded_truncatehw.cfg	2026-11-02 03:07:47
@@ -1,19 +1,17 @@
-\* Mutation-testing corpus config for KafkaReplication (hachikuji/kafka-specification
-\* Kip320.tla: Kafka partition replication with KIP-320 epoch fencing; flattened root).
-\* Invariant-only oracle: StrongIsr (all data below a presumed leader's high
-\* watermark is on every member of the true ISR) and WeakIsr (same w.r.t. the
-\* leader's local ISR) -- the two safety THEOREMs of Kip320.tla. TypeOk is omitted
-\* (TLC cannot evaluate it: FiniteReplicatedLog compares records with Nil = -1);
-\* LeaderInIsr is omitted (false in the initial state: leader = None).
-\* Bounds: 3 replicas, LogSize = 2, MaxRecords = 2, MaxLeaderEpoch = 2 (epochs 0..2,
-\* i.e. three controller elections); SYMMETRY over replica ids for tractability.
+\* Seeded-fault (discovery) config for Kip320_seeded_truncatehw (pre-KIP-101
+\* KafkaTruncateToHighWatermark.tla): a replica that truncates to its local high
+\* watermark on becoming follower can lose committed data (high watermark lags the
+\* leader's) and then be elected leader.
+\* Oracle: StrongIsr (committed data below a presumed leader's high watermark is
+\* on every member of the true ISR). Corpus bounds: 3 replicas, LogSize = 2,
+\* MaxRecords = 2, MaxLeaderEpoch = 2, SYMMETRY ReplicaSymmetry. Runnable against
+\* both Kip320 (passes) and the seeded module.
 CONSTANTS
     Replicas = {b1, b2, b3}
     LogSize = 2
     MaxRecords = 2
     MaxLeaderEpoch = 2
 SPECIFICATION Spec
-INVARIANT WeakIsr
 INVARIANT StrongIsr
 SYMMETRY ReplicaSymmetry
 CHECK_DEADLOCK FALSE
```

## `KafkaReplication-kip101` (KafkaReplication)

- **Origin:** https://github.com/hachikuji/kafka-specification; buggy ref `Kip101.tla @ d68782b`; fix ref `Kip279.tla @ d68782b`; issue https://cwiki.apache.org/confluence/display/KAFKA/KIP-279%3A+Fix+log+divergence+between+leader+and+follower+after+fast+leader+fail+over; evidence level B
- **Class / property kind:** model / safety
- **Description:** KIP-101 truncation (OffsetForLeaderEpoch lookup of only the follower's latest record epoch) leaves divergent entries after consecutive fast leader changes, so ISR members miss committed data.
- **Discovery:** Kafka KIP-279 (log divergence after fast leader failover); modelled in Kip101.tla vs Kip279.tla.
- **Diff summary:** Added Kip101's OffsetsWithLargerEpochs and LookupOffsetForEpoch. FencedBecomeFollowerAndTruncate: truncationOffset -> 'IF ReplicaLog!IsEmpty(replica) THEN 0 ELSE LookupOffsetForEpoch(leader, replica, ReplicaLog!GetLatestRecord(replica).epoch)'.
- **Notes:** Kip320's fencing is kept. As upstream, TruncateTo is disabled if the lookup offset exceeds the follower's end offset.
- **Seeded into:** `input/external/KafkaReplication/Kip320_seeded_kip101.tla` (fixed: `input/external/KafkaReplication/Kip320.tla`), cfg `input/external/KafkaReplication/Kip320_seeded_kip101.cfg` (fixed cfg: `input/external/KafkaReplication/Kip320.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 123311 states, 23.9s; seeded_corpus_cfg: invariant WeakIsr violated, 34432 states, 4.32s, trace 14; fixed_seeded_cfg: pass, 123311 states, 20.2s; seeded_seeded_cfg: invariant StrongIsr violated, 34432 states, 3.84s, trace 14

Diff (tla, fixed → seeded):

```diff
--- input/external/KafkaReplication/Kip320.tla	2026-11-02 03:03:07
+++ input/external/KafkaReplication/Kip320_seeded_kip101.tla	2026-11-02 03:07:18
@@ -19,7 +19,11 @@
 \* spec uses are inlined into this root module; FiniteReplicatedLog and IdSequence are
 \* vendored unchanged and INSTANCEd as in the original.
 
-------------------------------- MODULE Kip320 -------------------------------
+\* SEEDED FAULT (KIP-101 truncation, fixed by KIP-279): identical to Kip320.tla
+\* except that FencedBecomeFollowerAndTruncate uses the Kip101.tla truncation
+\* offset (OffsetForLeaderEpoch lookup of the follower's latest record epoch;
+\* 0 for an empty follower log) instead of FirstNonMatchingOffsetFromTail.
+------------------------------- MODULE Kip320_seeded_kip101 -------------------------------
 
 (** 
  * We failed to fence fetch requests properly, which led to KIP-320. Here is a summary
@@ -391,6 +395,21 @@
                           leader |-> leaderAndIsrRequest.leader,
                           isr |-> leaderAndIsrRequest.isr,                                                        
                           hw |-> newHighWatermark]]
+
+\* Seeded (KIP-101 truncation logic, from Kip101.tla).
+OffsetsWithLargerEpochs(replica, epoch) ==
+    {entry.offset : entry \in 
+        {entry \in ReplicaLog!GetAllEntries(replica) : entry.record.epoch > epoch}}
+
+LookupOffsetForEpoch(leader, follower, epoch) == 
+    IF ReplicaLog!IsEmpty(leader)
+    THEN replicaState[follower].hw
+    ELSE IF ReplicaLog!GetLatestRecord(leader).epoch = epoch
+    THEN ReplicaLog!GetEndOffset(leader)
+    ELSE LET offsetWithLargerEpochs == OffsetsWithLargerEpochs(leader, epoch)
+         IN IF offsetWithLargerEpochs = {} 
+            THEN replicaState[follower].hw 
+            ELSE Min(offsetWithLargerEpochs) 
 
 (**
  * The only improvement here over the KIP-279 truncation logic is that we ensure that the
@@ -410,7 +429,8 @@
         \/  /\ leader # None
             /\ ReplicaPresumesLeadership(leader)
             /\ replicaState[leader].leaderEpoch = leaderAndIsrRequest.leaderEpoch
-            /\ LET truncationOffset == FirstNonMatchingOffsetFromTail(leader, replica)
+            /\ LET truncationOffset == IF ReplicaLog!IsEmpty(replica) THEN 0
+                                        ELSE LookupOffsetForEpoch(leader, replica, ReplicaLog!GetLatestRecord(replica).epoch)
                    newHighWatermark == Min({truncationOffset, replicaState[replica].hw})
                IN  /\ ReplicaLog!TruncateTo(replica, truncationOffset)
                    /\ BecomeFollower(replica, leaderAndIsrRequest, newHighWatermark)
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/KafkaReplication/Kip320.cfg	2026-11-02 03:03:16
+++ input/external/KafkaReplication/Kip320_seeded_kip101.cfg	2026-11-02 03:07:47
@@ -1,19 +1,16 @@
-\* Mutation-testing corpus config for KafkaReplication (hachikuji/kafka-specification
-\* Kip320.tla: Kafka partition replication with KIP-320 epoch fencing; flattened root).
-\* Invariant-only oracle: StrongIsr (all data below a presumed leader's high
-\* watermark is on every member of the true ISR) and WeakIsr (same w.r.t. the
-\* leader's local ISR) -- the two safety THEOREMs of Kip320.tla. TypeOk is omitted
-\* (TLC cannot evaluate it: FiniteReplicatedLog compares records with Nil = -1);
-\* LeaderInIsr is omitted (false in the initial state: leader = None).
-\* Bounds: 3 replicas, LogSize = 2, MaxRecords = 2, MaxLeaderEpoch = 2 (epochs 0..2,
-\* i.e. three controller elections); SYMMETRY over replica ids for tractability.
+\* Seeded-fault (discovery) config for Kip320_seeded_kip101 (Kip101.tla, fixed by
+\* Kip279.tla: "a hole in the truncation logic which led to log divergence when
+\* there were consecutive fast leader changes").
+\* Oracle: StrongIsr (committed data below a presumed leader's high watermark is
+\* on every member of the true ISR). Corpus bounds: 3 replicas, LogSize = 2,
+\* MaxRecords = 2, MaxLeaderEpoch = 2, SYMMETRY ReplicaSymmetry. Runnable against
+\* both Kip320 (passes) and the seeded module.
 CONSTANTS
     Replicas = {b1, b2, b3}
     LogSize = 2
     MaxRecords = 2
     MaxLeaderEpoch = 2
 SPECIFICATION Spec
-INVARIANT WeakIsr
 INVARIANT StrongIsr
 SYMMETRY ReplicaSymmetry
 CHECK_DEADLOCK FALSE
```

## `KafkaReplication-kip279` (KafkaReplication)

- **Origin:** https://github.com/hachikuji/kafka-specification; buggy ref `Kip279.tla BecomeFollowerTruncateKip279 @ d68782b`; fix ref `Kip320.tla FencedBecomeFollowerAndTruncate @ d68782b`; issue https://cwiki.apache.org/confluence/display/KAFKA/KIP-320%3A+Allow+fetchers+to+detect+and+handle+log+truncation; evidence level B
- **Class / property kind:** model / safety
- **Description:** Truncation on becoming follower uses a leader that is not yet in the request's epoch (stale state), which later truncates itself, breaking StrongIsr.
- **Discovery:** The Kip320.tla header: replacing the action with BecomeFollowerTruncateKip279 violates the strong ISR property.
- **Diff summary:** FencedBecomeFollowerAndTruncate: deleted '/\ ReplicaPresumesLeadership(leader)' and '/\ replicaState[leader].leaderEpoch = leaderAndIsrRequest.leaderEpoch'.
- **Notes:** Extra variant beyond the request. It is the step that completes the truncation chain truncatehw -> kip101 -> kip279 -> Kip320.
- **Seeded into:** `input/external/KafkaReplication/Kip320_seeded_kip279.tla` (fixed: `input/external/KafkaReplication/Kip320.tla`), cfg `input/external/KafkaReplication/Kip320_seeded_kip279.cfg` (fixed cfg: `input/external/KafkaReplication/Kip320.cfg`)
- **Verification at seeding time:** fixed_corpus_cfg: pass, 123311 states, 33.3s (host load); seeded_corpus_cfg: invariant WeakIsr violated, 34220 states, 13.6s, trace 14; fixed_seeded_cfg: pass, 123311 states, 30.2s; seeded_seeded_cfg: invariant StrongIsr violated, 34220 states, 5.23s, trace 14

Diff (tla, fixed → seeded):

```diff
--- input/external/KafkaReplication/Kip320.tla	2026-11-02 03:03:07
+++ input/external/KafkaReplication/Kip320_seeded_kip279.tla	2026-11-02 03:07:18
@@ -19,7 +19,10 @@
 \* spec uses are inlined into this root module; FiniteReplicatedLog and IdSequence are
 \* vendored unchanged and INSTANCEd as in the original.
 
-------------------------------- MODULE Kip320 -------------------------------
+\* SEEDED FAULT (KIP-279 truncation, fixed by KIP-320): identical to Kip320.tla
+\* except that FencedBecomeFollowerAndTruncate does not check that the leader
+\* presumes leadership in the request's epoch (BecomeFollowerTruncateKip279).
+------------------------------- MODULE Kip320_seeded_kip279 -------------------------------
 
 (** 
  * We failed to fence fetch requests properly, which led to KIP-320. Here is a summary
@@ -408,8 +411,6 @@
             /\ BecomeFollower(replica, leaderAndIsrRequest, replicaState[replica].hw)
             /\ UNCHANGED replicaLog
         \/  /\ leader # None
-            /\ ReplicaPresumesLeadership(leader)
-            /\ replicaState[leader].leaderEpoch = leaderAndIsrRequest.leaderEpoch
             /\ LET truncationOffset == FirstNonMatchingOffsetFromTail(leader, replica)
                    newHighWatermark == Min({truncationOffset, replicaState[replica].hw})
                IN  /\ ReplicaLog!TruncateTo(replica, truncationOffset)
```

Diff (cfg, fixed → seeded):

```diff
--- input/external/KafkaReplication/Kip320.cfg	2026-11-02 03:03:16
+++ input/external/KafkaReplication/Kip320_seeded_kip279.cfg	2026-11-02 03:07:47
@@ -1,19 +1,18 @@
-\* Mutation-testing corpus config for KafkaReplication (hachikuji/kafka-specification
-\* Kip320.tla: Kafka partition replication with KIP-320 epoch fencing; flattened root).
-\* Invariant-only oracle: StrongIsr (all data below a presumed leader's high
-\* watermark is on every member of the true ISR) and WeakIsr (same w.r.t. the
-\* leader's local ISR) -- the two safety THEOREMs of Kip320.tla. TypeOk is omitted
-\* (TLC cannot evaluate it: FiniteReplicatedLog compares records with Nil = -1);
-\* LeaderInIsr is omitted (false in the initial state: leader = None).
-\* Bounds: 3 replicas, LogSize = 2, MaxRecords = 2, MaxLeaderEpoch = 2 (epochs 0..2,
-\* i.e. three controller elections); SYMMETRY over replica ids for tractability.
+\* Seeded-fault (discovery) config for Kip320_seeded_kip279 (Kip320.tla header:
+\* "Without it [leader/follower same-epoch check during truncation], we violate the
+\* strong ISR property when a follower uses a leader with stale state to find the
+\* truncation offset ... verify this failure by replacing this action with
+\* BecomeFollowerTruncateKip279").
+\* Oracle: StrongIsr (committed data below a presumed leader's high watermark is
+\* on every member of the true ISR). Corpus bounds: 3 replicas, LogSize = 2,
+\* MaxRecords = 2, MaxLeaderEpoch = 2, SYMMETRY ReplicaSymmetry. Runnable against
+\* both Kip320 (passes) and the seeded module.
 CONSTANTS
     Replicas = {b1, b2, b3}
     LogSize = 2
     MaxRecords = 2
     MaxLeaderEpoch = 2
 SPECIFICATION Spec
-INVARIANT WeakIsr
 INVARIANT StrongIsr
 SYMMETRY ReplicaSymmetry
 CHECK_DEADLOCK FALSE
```


## Re-seeding status (2026-12-21)

After the catalogue above was recorded, all seeded copies were deleted, the corpus specs were updated to their
latest upstream versions, and every bug was re-seeded. Verdicts: fixed/seeded spec under the corpus cfg and
under the fault's discovery cfg (`configs/seeded_faults.json`, field `reseeding_2026_12_21`).

| id | how | fixed + discovery cfg | seeded + discovery cfg |
|---|---|---|---|
| `Huang-idleldr` | re-applied to tlaplus/Examples@59fd4c8 (spec diff applied cleanly; cfg rebuilt from the new corpus cfg) | deadlock, 29 distinct | pass, 308 distinct |
| `Huang-terminated` | re-applied to tlaplus/Examples@59fd4c8 (spec diff applied cleanly; cfg rebuilt from the new corpus cfg) | pass, 308 distinct | pass, 308 distinct |
| `Huang-vacuous` | re-applied to tlaplus/Examples@59fd4c8 (spec diff applied cleanly; cfg rebuilt from the new corpus cfg) | pass, 308 distinct | pass, 308 distinct |
| `AbaAsynByz-guard` | re-applied to tlaplus/Examples@59fd4c8 (spec and cfg diffs applied cleanly) | pass, 13633 distinct | pass, 19821 distinct |
| `AbaAsynByz-fairness` | re-applied to tlaplus/Examples@59fd4c8 (spec and cfg diffs applied cleanly) | timeout, 1935516 distinct | timeout, 1618907 distinct |
| `BcastByz-fairness` | re-applied to tlaplus/Examples@59fd4c8 (spec and cfg diffs applied cleanly) | pass, 14424 distinct | pass, 14424 distinct |
| `KVsnap-emptywk` | re-applied to tlaplus/Examples@59fd4c8 by hand: upstream now writes (SUBSET Key) \ { {} }; seeded wk domain (SUBSET Key) \ {} at the same two places | pass, 2098 distinct | pass, 3400 distinct |
| `SimpleAllocator-fairness` | re-applied to tlaplus/Examples@59fd4c8 (spec diff applied cleanly; cfg rebuilt from the new corpus cfg) | pass, 400 distinct | property ClientsWillObtain and InfOftenSatisfied, 400 distinct |
| `CrdbParallelCommits-54130` | restored verbatim (base spec unchanged) | pass, 645391 distinct | pass, 427880 distinct |
| `CrdbParallelCommits-37866` | restored verbatim (base spec unchanged) | pass, 645391 distinct | assert, 109905 distinct |
| `ZenWithTerms-34` | restored verbatim (base spec unchanged) | pass, 40173 distinct | invariant CommitHasQuorumVsPreviousCommittedConfiguration, 23823 distinct |
| `ZenWithTerms-32` | restored verbatim (base spec unchanged) | pass, 40173 distinct | pass, 40173 distinct |
| `FPaxos-decided` | restored verbatim (base spec unchanged) | pass, 39937 distinct | pass, 39937 distinct |
| `Raft-22136` | restored verbatim (base spec unchanged) | pass, 2041 distinct | invariant NeverRollbackCommitted, 109 distinct |
| `RaftMongo-39367` | re-applied to mongo-repl-tla HEAD 7ea53f7 by hand: HEAD learns the commit point via LearnCommitPointFromSyncSourceAction (LearnCommitPointWithTermCheck is no longer used); the seeded Next enables the buggy heartbeat action LearnCommitPointAction in its place | pass, 42034 distinct | invariant NeverRollbackBeforeCommitPoint, 1356 distinct |
| `MongoDynamicRaft-cfgterm` | restored verbatim (base spec unchanged) | pass, 179101 distinct | invariant OnePrimaryPerTerm, 100797 distinct |
| `KafkaReplication-kip320firsttry` | restored verbatim (base spec unchanged) | pass, 123311 distinct | invariant StrongIsr, 31539 distinct |
| `KafkaReplication-truncatehw` | restored verbatim (base spec unchanged) | pass, 123311 distinct | invariant StrongIsr, 13816 distinct |
| `KafkaReplication-kip101` | restored verbatim (base spec unchanged) | pass, 123311 distinct | invariant StrongIsr, 34432 distinct |
| `KafkaReplication-kip279` | restored verbatim (base spec unchanged) | pass, 123311 distinct | invariant StrongIsr, 34220 distinct |

All verdicts match the original seeding, except that the AbaAsynByz-fairness discovery check (about 15 min)
was not run to completion in the 300 s verification.
