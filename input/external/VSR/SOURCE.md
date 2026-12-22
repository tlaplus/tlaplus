# VSR (Viewstamped Replication Revisited), v2 specification

- Upstream spec: https://github.com/Vanlightly/vsr-tlaplus/blob/d9cf30d/vsr-revisited/paper/v2/VSR.tla
- Upstream config: https://github.com/Vanlightly/vsr-tlaplus/blob/d9cf30d/vsr-revisited/paper/v2/VSR.cfg
- Pinned commit: `d9cf30d` ("Updated specs based on the paper", 2026-12-15).
- License: MIT (Copyright (c) 2022 Jack Vanlightly).
- Paper: B. Liskov and J. Cowling, *Viewstamped Replication Revisited*, MIT-CSAIL-TR-2012-021, 2012.
- Replaces the v1 spec (`vsr-revisited/paper/VSR.tla` @ 7566e8a), used in the corpus until
  2026-12-21 (archived at tag `archive/e10-2026-11-02`).

## Files

- `VSR.tla`: root module, unchanged from upstream (standard modules only).
- `VSR.cfg`: corpus config.

## Config changes vs upstream `VSR.cfg`

- Bounds: `Values = {v1}` (upstream `{v1, v2}`), `MaxView = 1`, `MaxCrashes = 0` (upstream 2),
  `EnableCheckpoints = FALSE` (upstream TRUE). Upstream's default model has ~175M distinct
  states (checked with warpspec); the mutation campaign needs one TLC run per mutant with one worker.
  Measured with TLC, one worker:
  - `MaxView = 1, MaxCrashes = 0`: 303,620 distinct states, ~30 s (chosen);
  - `MaxView = 0, MaxCrashes = 1`: 7,444 states, ~1 s (no view change);
  - `MaxView = 1, MaxCrashes = 1`: > 1.6M states and still growing after 2 min;
  - `MaxView = 1, MaxCrashes = 0` with checkpoints: > 800k states after 5 min.
  The chosen model exercises normal operation, view change and state transfer; crash recovery and
  checkpoints are not exercised (their sites are reachable code that never runs).
- All eight paper-defect fixes are `TRUE` (as upstream); the log-suffix extension is off (as upstream).
- Oracle: `TypeOK`; the nine conjuncts of upstream's `Safety`, listed separately (equivalent to
  `Safety`, but kill vectors record which one is violated); and `CommittedOpsOnQuorum`, upstream's
  optional invariant for `MaxCrashes = 0`.
- No `SYMMETRY` (one value, one client).
- Per-mutant timeout 300 s (`configs/corpus.json`).
