# SwarmKit (Docker SwarmKit orchestration)

- Upstream: https://github.com/moby/swarmkit/tree/074508be6b394a83397ac7896054a481c5b663ba/design/tla
  (`SwarmKit.tla`, `Types.tla`, `Tasks.tla`, `EventCounter.tla`, `WorkerSpec.tla`,
  `models/SwarmKit.cfg`), pinned to commit `074508be6b394a83397ac7896054a481c5b663ba`.
- Copied (not moved) from the in-repo snapshot `general/performance/SwarmKit/`
  (itself a snapshot of talex5/swarmkit@c43c5852be355dae2e32328c17b8885cfc86600f/design/tla);
  all five files are byte-identical to the upstream files at the pinned commit.
- License: Apache License 2.0 (moby/swarmkit `LICENSE`).

## Files

- `SwarmKit.tla` — root module (contains the inner modules User, Orchestrator,
  Allocator, Scheduler, Reaper, which are mutated together with the root).
- `Types.tla`, `Tasks.tla`, `EventCounter.tla`, `WorkerSpec.tla` — vendored local
  modules EXTENDed by the root (unmodified).
- `SwarmKit.cfg` — corpus config.

## Modifications

- No modifications to any `.tla` file. The prose that precedes the `MODULE` line in
  `SwarmKit.tla` is ignored by SANY/TLC and was left in place.
- The root is `SwarmKit.tla` checked directly; the in-repo `MC.tla` wrapper (which
  EXTENDS a non-existent `stats` module) and `MC.cfg` are not used.
- `WorkerImpl.tla` (a separate refinement of `WorkerSpec`, not EXTENDed by
  `SwarmKit.tla`) is not vendored.
- `SwarmKit.cfg` is based on upstream `models/SwarmKit.cfg` (same constants:
  1 node, 1 service, 2 task IDs, maxReplicas = 1, maxTerminated = 1):
  - kept `INVARIANT TypeOK` and `INVARIANT Inv`;
  - dropped `PROPERTY TransitionsOK` (an action property `[][StepTransitionsOK]_vars`)
    and `PROPERTY EventuallyAsDesired` (liveness);
  - added a header comment describing oracle and bounds.
