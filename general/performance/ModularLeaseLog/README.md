# ModularLeaseLog Benchmark

A self-contained, modular TLA+ specification of an epoch-based replicated log
and leader-lease key-value protocol designed to benchmark TLC `INSTANCE` /
`SubstInNode` substitution and `Context` lookup performance.

## Architecture

- `ClusterDecls.tla`: Shared constant and variable declarations.
- `QuorumOps.tla`: Quorum intersection and majority predicates.
- `MessageBus.tla`: Unordered asynchronous message helpers and validation.
- `ReplicatedLog.tla`: Log indexing, up-to-date checks, and truncation helpers.
- `LeaseState.tla`: Epoch, election vote, and quorum-lease state predicates.
- `StateMachine.tla`: Deterministic key-value state machine application.
- `SafetyProps.tla`: Modular safety invariants (election uniqueness, quorum
  lease exclusivity, log matching, committed prefix consistency, and leader
  completeness).
- `ModularLeaseLog.tla`: Top-level specification instantiating all component
  modules via `INSTANCE`.
- `MC.tla` / `MC.cfg`: Finite model configuration (`3` nodes, `MaxEpoch = 2`,
  `MaxLogLen = 2`, `294,874` generated states, `42,485` distinct states),
  verified by `POSTCONDITION PostCondition`.

## Running

Run from `general/performance/ModularLeaseLog/` without `-coverage` (passing
`-coverage 0` enables coverage collection and disables `FastTool`'s static
`SubstInNode` cache):

```bash
java -XX:+UseParallelGC -Xmx4g \
  -cp path/to/tla2tools.jar tlc2.TLC \
  -workers 4 -cleanup -checkpoint 0 -noGenerateSpecTE \
  -config MC.cfg MC.tla
```

To compare two TLC builds (e.g., baseline vs patched `class` directories or
`tla2tools.jar` builds), run the command above against each classpath and
compare wall-clock duration. Both builds should complete with exit code `0`,
`294,874` generated states, and `42,485` distinct states.
