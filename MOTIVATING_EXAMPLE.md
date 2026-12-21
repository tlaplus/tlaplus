# Motivating example: a one-token change that breaks MongoDB replication safety, which the spec's own checks never notice

> **Status (2026-12-17).** Complete. Every claim is backed by exhaustive TLC runs, on our corpus copy
> of the spec (§3–8) and on the unmodified current upstream file (§9). All evidence (spec copies,
> configs, TLC output) is in [`evaluation/motivating-example/`](evaluation/motivating-example/).
## TL;DR

`RaftMongo.tla` is a TLA+ model of MongoDB's Raft-based replication protocol, and it has found real bugs
in MongoDB. We change a single token in the guard that lets a secondary copy the next log entry from its
sync source: `=` becomes `#`. TLC still reports **"No error has been found"**: the spec's checked
invariants accept the broken protocol, at the corpus bound and at two larger bounds.

The broken protocol is not harmless. In a 9-step execution, two replicas end up holding **different
entries at a log index that both consider committed**: their state machines diverge. That violates the
most basic replication guarantee (state-machine safety). The spec never states Raft's *Log Matching*
property or state-machine safety; it checks only that committed entries are never rolled back. The
divergence here involves no rollback at all, so it is invisible to those checks.

Our mutation-testing pipeline flagged this mutant automatically, as a survivor that reaches **new**
states (720 of them) while still making progress. Adding the missing `LogMatching` invariant kills it.
The original spec satisfies that invariant at every bound we tried. All of this also holds for the
**unmodified current upstream file** (§9).

## 1. The system and the specification

MongoDB replicates its operation log (the *oplog*) with a Raft-based protocol. Unlike Raft's push model,
secondaries **pull** oplog entries from any node whose log is more up to date. `RaftMongo.tla`
(Siyuan Zhou, [visualzhou/mongo-repl-tla](https://github.com/visualzhou/mongo-repl-tla)) models this
with two synchronizing actions, `AppendOplog` (copy the next entry from a sync source) and
`RollbackOplog` (drop a divergent last entry). Other actions cover elections, client writes and
commit-point propagation.

The spec has a track record. Its README describes how model checking it uncovered MongoDB bug
[SERVER-22136](https://jira.mongodb.org/browse/SERVER-22136) (an entry from an old primary could be
considered committed and later rolled back). Later commits referencing
[SERVER-39367](https://jira.mongodb.org/browse/SERVER-39367) add a term check to commit-point learning.
Both are part of our seeded-fault ground truth (`configs/seeded_faults.json`: `Raft-22136`,
`RaftMongo-39367`), and the spec's invariants catch both.

**What the spec checks.** Two safety invariants, both about rollback:

```tla
RollbackCommitted(i) ==
    \E j \in Server:
        /\ CanRollbackOplog(i, j)
        /\ IsCommitted(i, Len(log[i]))
NeverRollbackCommitted == \A i \in Server: ~RollbackCommitted(i)

RollbackBeforeCommitPoint(i) ==
    /\ \E j \in Server: CanRollbackOplog(i, j)
    /\ \/ LastTerm(log[i]) < commitPoint[i].term
       \/ /\ LastTerm(log[i]) = commitPoint[i].term
          /\ Len(log[i]) <= commitPoint[i].index
NeverRollbackBeforeCommitPoint == \A i \in Server: ~RollbackBeforeCommitPoint(i)
```

Our corpus copy (`input/external/RaftMongo/RaftMongo.tla`) is upstream commit `f40449bb` (the
SERVER-39367 fix). Its only addition is a bounding state constraint; the corpus config checks exactly
these two invariants with 3 servers, term ≤ 3, and log length ≤ 3 (38,107 reachable states).

## 2. The mutation

`AppendOplog(i, j)`: node `i` copies the next entry from sync source `j`. The second conjunct is the
*log-consistency check*: `i` may extend its log only if its last entry matches `j`'s entry at the same
index.

```tla
AppendOplog(i, j) ==
    /\ Len(log[i]) < Len(log[j])
    /\ LastTerm(log[i]) = LogTerm(j, Len(log[i]))      \* original
 \* /\ LastTerm(log[i]) # LogTerm(j, Len(log[i]))      \* mutant: append only if they DON'T match
    /\ log' = [log EXCEPT ![i] = Append(log[i], log[j][Len(log[i]) + 1])]
    /\ UNCHANGED <<serverVars>>
```

This is line 87 of the corpus copy (line 80 of upstream HEAD). The mutation tool generated it twice,
with `ROR(=→/=)` (relational operator replacement) and `COI(P→~P)` (negating the conjunct). The two
mutants have identical reachable state spaces. The site is in the *behaviour* region: it is reachable
from `Next`, so the mutation changes what the system does, not what is checked.

It is exactly the kind of mistake a specifier can make: an inverted comparison in one guard of one
action.

## 3. What model checking says

| run | invariants checked | bound | result | distinct states |
|---|---|---|---|---:|
| original | existing two | corpus (term ≤ 3, log ≤ 3) | pass | 38,107 |
| **mutant** | existing two | corpus | **pass (survives)** | 1,327 |
| mutant | existing two | log ≤ 4 | pass (survives) | 3,496 |
| mutant | existing two | term ≤ 4 | pass (survives) | 5,662 |

The mutant passes the spec's own oracle at the corpus bound and at two larger bounds, so it is not a
small-model artefact. A model checker user sees a green run.

## 4. What the mutant actually does: logs diverge

Adding Raft's Log Matching property ("if two logs contain an entry with the same index and term, they
are identical in all preceding entries") exposes the mutant immediately. TLC's breadth-first search
finds a 7-state counterexample. Log entries are shown by their term:

| step | action | term | leader | `s1` log | `s2` log | `s3` log |
|---:|---|---:|---|---|---|---|
| 1 | initial state | 0 | – | ⟨⟩ | ⟨⟩ | ⟨⟩ |
| 2 | `s1` becomes primary | 1 | s1 | ⟨⟩ | ⟨⟩ | ⟨⟩ |
| 3 | `s1` writes | 1 | s1 | ⟨1⟩ | ⟨⟩ | ⟨⟩ |
| 4 | `s2` becomes primary (votes of `s2`, `s3`) | 2 | s2 | ⟨1⟩ | ⟨⟩ | ⟨⟩ |
| 5 | `s2` writes | 2 | s2 | ⟨1⟩ | ⟨2⟩ | ⟨⟩ |
| 6 | `s2` writes | 2 | s2 | ⟨1⟩ | ⟨2, 2⟩ | ⟨⟩ |
| 7 | **`s1` appends from `s2`** | 2 | s2 | **⟨1, 2⟩** | ⟨2, 2⟩ | ⟨⟩ |

In step 7, `s1`'s last entry (term 1) does **not** match `s2`'s entry at index 1 (term 2). The original
guard forbids the append; instead `RollbackOplog` is enabled and `s1` drops its stale term-1 entry
before re-syncing. The mutant's inverted guard *only* allows the append in that situation, so `s1`
builds a log that agrees with `s2` at index 2 but disagrees at index 1. `LogMatching` is violated.

## 5. The consequence: committed state diverges

The divergence does not stay harmless. With a second added property, **state-machine safety over
commit points** (`CommittedEntriesAgree`: two servers never hold different entries at an index both
consider committed), TLC finds a 9-state counterexample. It is the trace above plus two steps:

| step | action | `s1` log | `s2` log | `s1` commit point | `s2` commit point |
|---:|---|---|---|---|---|
| 7 | `s1` appends from `s2` (as above) | ⟨1, 2⟩ | ⟨2, 2⟩ | 0 | 0 |
| 8 | `s2` advances its commit point to index 2 | ⟨1, 2⟩ | ⟨2, 2⟩ | 0 | **2** |
| 9 | `s1` learns the commit point from `s2` | ⟨1, 2⟩ | ⟨2, 2⟩ | **2** | 2 |

Both replicas now consider indices 1–2 committed, but they hold different entries at index 1. Applied
to a state machine, they diverge permanently.

Two details make this example instructive:

- **The commit rule silently depends on Log Matching.** `IsCommitted` decides that an entry is committed
  if a majority holds an entry *with the same term at that index* (`Agree`). It never compares the
  prefix. That is sound only because Log Matching makes "same term at index n" imply "same entries
  1..n". In step 8, `s1`'s copy counts towards `s2`'s majority even though `s1`'s prefix is different.
- **The SERVER-39367 fix does not help.** In step 9, `s1` learns the commit point through
  `LearnCommitPointWithTermCheck`, the action added for SERVER-39367. Its check (`s1`'s last term equals
  the commit point's term) passes, because the bad entry at index 2 *does* have the right term.

## 6. Why the existing invariants miss it

Both checked invariants constrain **rollback**: a committed entry, or one below the commit point, must
never be rolled back. In this execution no rollback ever happens, and none can:
`CanRollbackOplog(s1, s2)` requires `s1`'s last term to be *strictly smaller* than `s2`'s, and both are
2. The divergence is therefore permanent *and* invisible to properties that only talk about rollback.

The spec's oracle states one consequence of correct replication ("committed entries are never undone")
but not the structural property the protocol relies on (Log Matching), nor the end-to-end guarantee
(state-machine safety). Any behaviour that corrupts committed state *without* a rollback goes undetected.

## 7. How mutation testing surfaced it

This mutant is one of 183 generated for RaftMongo in the E10 evaluation (`RESULTS.md`): 37 killed, 71
survived. Most survivors are not interesting, and the pipeline classifies them automatically by
comparing each survivor's reachable states with the original's (TLC state fingerprints):

| RaftMongo survivor class | count | meaning |
|---|---:|---|
| dead | 23 | mutation in code TLC never evaluates |
| config | 6 | constraint / constant set-up |
| oracle slack | 7 | mutation inside an invariant that still holds |
| state-equivalent | 7 | identical reachable states: no state invariant can kill it |
| restricting | 20 | strict subset of the original's states: invariant-blind by construction |
| **expanding** | **8** | **reaches new states without violating an invariant: oracle-gap candidates** |

The line-87 mutant is **expanding**: it reaches **720 states the original never reaches** (and loses
37,500, see the note below). It also passes the progress check: both of the spec's progress goals (a
commit point advances; a non-leader learns a commit point) are still reachable. So it is neither dead
code nor a mutant that merely stalls the protocol. It is ranked among the 8 candidates that point at a
genuine gap in the oracle. Rebuilding it and writing the missing property took one candidate invariant
and three TLC runs.

*Note on the lost states.* The inverted guard also blocks some correct behaviour: when `i`'s log is
empty, `LastTerm` and `LogTerm(j, 0)` are both 0, so a fresh secondary can never copy its first entry.
That removes most of the original's states (38,107 → 1,327). It does not make the mutant less
dangerous, because the 720 *new* states include the divergent ones above. It is also why the survivor
classification uses **new** states, not the state count, to rank candidates.

## 8. The missing invariants

Both properties are standard (Raft paper, §5.3 and §5.4.3), state-level (no liveness needed), and cheap
to check.

```tla
\* Raft Log Matching: same index and term => identical prefixes.
LogMatching == \A i, j \in Server : \A n \in 1..Len(log[i]) :
    (n <= Len(log[j]) /\ log[i][n].term = log[j][n].term) =>
        SubSeq(log[i], 1, n) = SubSeq(log[j], 1, n)

\* State-machine safety over commit points: no two servers hold different entries
\* at an index both consider committed.
CommittedEntriesAgree == \A i, j \in Server : \A n \in 1..Len(log[i]) :
    (n <= commitPoint[i].index /\ n <= commitPoint[j].index /\ n <= Len(log[j]))
        => log[i][n] = log[j][n]
```

| property | original, corpus bound | original, log ≤ 4 | original, term ≤ 4 | mutant |
|---|---|---|---|---|
| `LogMatching` | pass (38,107) | pass (177,334) | pass (139,726) | **violated**, 7-state trace |
| `CommittedEntriesAgree` | pass (38,107) | pass (177,334) | pass (139,726) | **violated**, 9-state trace |
| `CommittedImpliesMatchingPrefix`¹ | pass (38,107) | pass (177,334) | pass (139,726) | **violated** |

¹ A leader-side variant: an entry `IsCommitted` certifies must have an identical prefix on every node
counted in its majority.

So the original spec **satisfies** these properties (exhaustively, at three bounds); it simply never
states them. This is a gap in the oracle, not a bug in MongoDB or in the spec's protocol.

## 9. Reproduction on the current upstream specification

The example also holds for the **unmodified current upstream file**, not only for our pinned corpus copy.

**Setup.**
- **File.** `RaftMongo.tla` at upstream HEAD `7ea53f7` (current per `git ls-remote`, 2026-12-17). It is
  unchanged except for definitions appended at the end: the bounding constraints, `LogMatching` and
  `CommittedEntriesAgree`. No existing line moves.
- **Mutation.** The same one-token change, at HEAD's line 80.
- **Oracle.** HEAD's own invariants: `NeverRollbackCommitted` (the one its README lists) and
  `NeverRollbackBeforeCommitPoint`. 3 servers, term ≤ 3.
- **How HEAD differs from our copy.** Log entries carry only a term (no value), and commit points are
  learned only from a sync source (`LearnCommitPointFromSyncSource`), not by the term-checked heartbeat.

**Results** (distinct states in parentheses; trace lengths are BFS-shortest, single TLC worker):

| bound (log length) | original: upstream invariants / `LogMatching` / `CommittedEntriesAgree` | mutant: upstream invariants | mutant + `LogMatching` | mutant + `CommittedEntriesAgree` |
|---|---|---|---|---|
| ≤ 3 | pass / pass / pass (42,034) | **survives** (1,165) | **violated**, 7 states | pass (1,165)¹ |
| ≤ 4 | pass / pass / pass (196,744) | **survives** (3,064) | **violated**, 7 states | **violated**, 13 states |
| ≤ 5 | pass / pass / pass (710,563) | **survives** (7,084) | **violated**, 7 states | **violated**, 13 states |
| ≤ 10 (the README's model) | no violation in 17–23 M states; cut off after 20 min² | **survives** (213,970, exhaustive) | **violated**, 7 states | **violated**, 13 states |

¹ On HEAD the committed-state divergence needs one more log entry than on our copy (see below).
² Not exhaustive. The README documents this model as 7,778 states, which no longer matches HEAD: HEAD
  added commit-point propagation and its state space under that model exceeds 23 M. The exhaustive
  passes at log ≤ 3, 4 and 5 are the evidence for the original.

**The HEAD trace to divergent committed state (13 states).** Steps 1–8 are the same as in §4–5: `s1`
appends onto its conflicting term-1 entry, and `s2` commits index 2 counting `s1`'s copy. Then:

| step | action | `s1` log | `s2` log | `s1` commit point | `s2` commit point |
|---:|---|---|---|---|---|
| 8 | `s2` advances its commit point to index 2 | ⟨1, 2⟩ | ⟨2, 2⟩ | 0 | 2 |
| 9–10 | `s2` writes two more entries | ⟨1, 2⟩ | ⟨2, 2, 2, 2⟩ | 0 | 2 |
| 11 | `s1` becomes primary in term 3 | ⟨1, 2⟩ | ⟨2, 2, 2, 2⟩ | 0 | 2 |
| 12 | `s1` writes | ⟨1, 2, 3⟩ | ⟨2, 2, 2, 2⟩ | 0 | 2 |
| 13 | `s1` learns the commit point from sync source `s2` | ⟨1, 2, 3⟩ | ⟨2, 2, 2, 2⟩ | **2** | 2 |

HEAD lets a node learn a commit point only from a node it could sync from:
`LearnCommitPointFromSyncSource(i, j) == ENABLED AppendOplog(i, j) /\ LearnCommitPoint(i, j)`. That
reuses the mutated guard, so on HEAD the **one-token change corrupts two behaviours at once**:
replication, and commit-point learning. `s1` needs a log whose last term differs from `s2`'s entry at
that index (steps 11–12), which is why the trace is longer and needs log length 4.

**Conclusion.** The gap is present in the current upstream specification. Its checked invariants pass
the mutant at every bound, including exhaustively on the README's own model. The original satisfies
`LogMatching` and `CommittedEntriesAgree` exhaustively at three bounds. The mutant violates both.

## 10. Why this works as a motivating example

- **Real system, trusted spec.** MongoDB replication; the spec has already found production bugs.
- **Plausible fault.** A single inverted comparison in one guard.
- **Green model checker.** TLC reports no error, at the corpus bound and at larger bounds, on both our
  copy and the current upstream file.
- **Severe consequence.** Divergent committed state: the guarantee replication exists to provide.
- **Mutation testing pinpoints it.** The mutant is one of only 8 "expanding" survivors among 71 for the
  spec, and it leads directly to two standard missing invariants.
- **Honest scope.** The spec is correct; what is missing is a property. That is exactly the question the
  paper asks: *model checking tells us whether a specification satisfies the properties we wrote;
  mutation testing tells us whether those properties are strong enough, and where they are not.*

**Caveats to state in the paper.**
- **Artificial fault.** The fault is a mutant, not a historical bug.
- **Bounded checking.** All results are bounded model checking (3 servers; terms and log lengths
  bounded).
- **Simplified model.** The spec abstracts elections (`BecomePrimaryByMagic`), so the traces are
  executions of the *model*, not of MongoDB's implementation.
- **Manual last step.** Mutation testing identified the gap; writing the missing property was a short
  manual step.

## 11. Reproducing

Mutant and original differ only in line 87; both copies have `LogMatching`, the state-machine-safety
properties and the larger-bound constraints appended at the end, so no existing line number changes.

```bash
REPO=$(git rev-parse --show-toplevel)       # build first: scripts/build_engine.sh
CP=$REPO/tlatools/org.lamport.tlatools/dist/mutation-tools.jar:$REPO/tlatools/org.lamport.tlatools/dist/tla2tools.jar
JAVA=$(/usr/libexec/java_home -v 11)/bin/java
cd $REPO/evaluation/motivating-example

diff original/RaftMongo.tla mutant/RaftMongo.tla                    # the one-token change
(cd mutant   && $JAVA -cp $CP tlc2.TLC -config corpus.cfg RaftMongo)  # survives the existing oracle
(cd mutant   && $JAVA -cp $CP tlc2.TLC -config lm.cfg RaftMongo)      # LogMatching violated (7 states)
(cd mutant   && $JAVA -cp $CP tlc2.TLC -config sms_CommittedEntriesAgree.cfg RaftMongo)  # 9 states
(cd original && $JAVA -cp $CP tlc2.TLC -config lm.cfg RaftMongo)      # original passes

# the same on the unmodified upstream HEAD file (see §9)
(cd upstream-head/mutant   && $JAVA -cp $CP tlc2.TLC -config upstream.cfg RaftMongo)               # survives
(cd upstream-head/mutant   && $JAVA -cp $CP tlc2.TLC -config LogMatching.cfg RaftMongo)            # 7 states
(cd upstream-head/mutant   && $JAVA -cp $CP tlc2.TLC -config CommittedEntriesAgree.cfg RaftMongo)  # 13 states
(cd upstream-head/original && $JAVA -cp $CP tlc2.TLC -config LogMatching_Log5.cfg RaftMongo)       # passes
```

Configs: `corpus.cfg` (existing invariants), `lm.cfg` (+ `LogMatching`),
`sms_<Property>.cfg` (+ the state-machine-safety property), and `*_Log4.cfg` / `*_Term4.cfg` for the
larger bounds. The TLC outputs of every run are saved next to them as `tlc_<config>.txt`.
`upstream-head/` holds the same for HEAD: `upstream.cfg` (HEAD's invariants), `LogMatching.cfg`,
`CommittedEntriesAgree.cfg` (README model, log ≤ 10) and `*_Log3/4/5.cfg`. The three README-model runs of
the original are labelled `*.readme-bound-CUTOFF-1200s.txt` because they were cut off. The
campaign-level data for this mutant is in the E10 run (`RaftMongo`, `ROR(=→/=)` / `COI(P→~P)` at line 87):
`evaluation/2026-11-02/survivors_inspection.md`, and `results/2026-11-02_eval/RaftMongo/` (git-ignored).
