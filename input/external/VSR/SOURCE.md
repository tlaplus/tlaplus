# VSR (Viewstamped Replication Revisited)

- Upstream spec: https://github.com/Vanlightly/vsr-tlaplus/blob/7566e8af7bb4f5e323bb5601340c7d8192a1fab8/vsr-revisited/paper/VSR.tla
- Upstream config: https://github.com/Vanlightly/vsr-tlaplus/blob/7566e8af7bb4f5e323bb5601340c7d8192a1fab8/vsr-revisited/paper/VSR.cfg
- Pinned commit: `7566e8af7bb4f5e323bb5601340c7d8192a1fab8` (main).
- License: MIT (Copyright (c) 2022 Jack Vanlightly).

## Files

- `VSR.tla` — root module (no vendored modules).
- `VSR.cfg` — corpus config based on upstream `VSR.cfg`.

## Modifications

- `EXTENDS`: removed the CommunityModules `FiniteSetsExt` and `SequencesExt`
  (only `Quantify` from FiniteSetsExt was used; nothing from SequencesExt).
- Inlined `Quantify(S, P(_)) == Cardinality({s \in S : P(s)})` after `MinVal`.
- Appended `StateConstraint == Cardinality(DOMAIN messages) <= 15` after `Spec`
  (bounds the total number of distinct messages ever sent).
- Config changes vs upstream:
  - `StartViewOnTimerLimit = 1` (upstream 2; with 2 and no message bound the run
    had > 390k distinct states and was still growing after 5 min; with 1 and no
    message bound: 349k distinct states, 80 s); `ReplicaCount = 3`,
    `ClientCount = 1`, `Values = {v1, v2}`, `RestartEmptyLimit = 0` unchanged.
  - Added `CONSTRAINT StateConstraint`, `CHECK_DEADLOCK FALSE`.
  - Dropped `VIEW view` (identical distinct-state count without it); kept
    `SYMMETRY symmValues` (halves the state space: 158k -> 80k).
  - Oracle: `INVARIANT AcknowledgedWriteNotLost` only.
    - `AcknowledgedWritesExistOnMajority` (commented out upstream) is violated on
      this baseline, so it is not enabled.
    - `NoLogDivergence` (commented out upstream) is vacuous as written
      (compares `rep_log[r1][op_number]` with itself), so it is not enabled.
  - `RestartEmptyLimit = 1` was tried: `AcknowledgedWriteNotLost` is violated
    (the recovery part of the spec is marked "first draft" upstream), so empty
    restarts stay disabled as in the upstream config.
- Sanity checks on the final bounds: both operations can be acknowledged, and a
  new primary can reach Normal status in view 2 after an acknowledgement.
