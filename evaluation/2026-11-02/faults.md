# Real-fault (seeded) evaluation

| fault | class | kind | ev. | fixed ok | corpus oracle detects | discovery cfg detects | detection vector | coupled mutants |
|---|---|---|---|---|---|---|---|---|
| Huang-idleldr | model | deadlock | A | True | False (pass) | True (pass) | - | fault not detected by the corpus oracle; coupling undefined |
| Huang-terminated | oracle | safety | A | True | False (pass) | False (pass) | - | corpus_cfg: score fixed 17.0% vs seeded 17.0%, 0 mutant(s) killed only by the fixed oracle; discovery_cfg: score fixed 42.6% vs seeded 57.4%, 0 mutant(s) killed only by the fixed oracle |
| Huang-vacuous | oracle | safety | A | True | False (pass) | False (pass) | - | corpus_cfg: score fixed 17.0% vs seeded 17.0%, 0 mutant(s) killed only by the fixed oracle; discovery_cfg: score fixed 42.6% vs seeded 34.0%, 5 mutant(s) killed only by the fixed oracle |
| AbaAsynByz-guard | model | safety | A | True | False (pass) | False (pass) | - | fault not detected by the corpus oracle; coupling undefined |
| AbaAsynByz-fairness | model | liveness | A | True | False (pass) | False (skipped (expensive; --include-expensive)) | - | fault not detected by the corpus oracle; coupling undefined |
| BcastByz-fairness | model | liveness | A | True | False (pass) | False (pass) | - | fault not detected by the corpus oracle; coupling undefined |
| KVsnap-emptywk | model | safety | A | True | False (pass) | False (pass) | - | fault not detected by the corpus oracle; coupling undefined |
| SimpleAllocator-fairness | model | liveness | B | True | False (pass) | True (property) | - | fault not detected by the corpus oracle; coupling undefined |
| CrdbParallelCommits-54130 | model | liveness | A | True | False (pass) | False (pass) | - | fault not detected by the corpus oracle; coupling undefined |
| CrdbParallelCommits-37866 | model | assertion | B | True | True (assert) | True (assert) | <assert> | 87/107 |
| ZenWithTerms-34 | model | safety | A | True | False (pass) | True (invariant) | - | fault not detected by the corpus oracle; coupling undefined |
| ZenWithTerms-32 | model | safety | B | True | False (pass) | False (pass) | - | fault not detected by the corpus oracle; coupling undefined |
| FPaxos-decided | oracle | safety | C | True | False (pass) | False (pass) | - | corpus_cfg: score fixed 53.8% vs seeded 52.9%, 1 mutant(s) killed only by the fixed oracle; discovery_cfg: score fixed 37.5% vs seeded 26.0%, 10 mutant(s) killed only by the fixed oracle |
| Raft-22136 | model | safety | C | True | True (invariant) | True (invariant) | NeverRollbackCommitted | 9/9 |
| RaftMongo-39367 | model | safety | B | True | True (invariant) | True (invariant) | NeverRollbackBeforeCommitPoint | 34/37 |
| MongoDynamicRaft-cfgterm | model | safety | C | True | False (pass) | True (invariant) | - | fault not detected by the corpus oracle; coupling undefined |
| KafkaReplication-kip320firsttry | model | safety | B | True | True (invariant) | True (invariant) | StrongIsr, WeakIsr | 48/48 |
| KafkaReplication-truncatehw | model | safety | B | True | True (invariant) | True (invariant) | StrongIsr, WeakIsr | 48/48 |
| KafkaReplication-kip101 | model | safety | B | True | True (invariant) | True (invariant) | StrongIsr, WeakIsr | 48/48 |
| KafkaReplication-kip279 | model | safety | B | True | True (invariant) | True (invariant) | StrongIsr, WeakIsr | 48/48 |
