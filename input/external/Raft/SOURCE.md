# Raft (simplified MongoDB replication model): source

- **Source:** in-tree copy, tlaplus/tlaplus `general/performance/MongoRepl/RaftMongo.tla` (last changed
  2018-02-09), kept upstream as a TLC **performance benchmark**. Renamed to module `Raft` for the corpus.
- **Origin:** an early version of Siyuan Zhou's `RaftMongo.tla` (github.com/visualzhou/mongo-repl-tla),
  predating the SERVER-39367 fix. Leaders are chosen by `BecomePrimaryByMagic` (no voting).
- **No official source of its own.** Its closest official descendant is `RaftMongo.tla` at
  visualzhou/mongo-repl-tla HEAD, which is the separate corpus spec `input/external/RaftMongo/`. This spec is
  kept deliberately as a **variant** of the same system (decision 2026-12-21) and should be reported as such,
  not as an independent system.
- **License:** part of the tlaplus/tlaplus repository (MIT); original authorship disclaimed in that directory's README.

## Modifications

Module renamed `RaftMongo` → `Raft`; corpus config `Raft.cfg` (invariant `NeverRollbackCommitted`,
`CONSTRAINT StateConstraint`) and `Raft_large.cfg`. The seeded bug `Raft-22136` is recorded in
`input/SEEDED_BUGS.md`.
