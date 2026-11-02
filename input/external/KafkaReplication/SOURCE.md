# KafkaReplication (Kip320) — provenance

- Original repository: https://github.com/hachikuji/kafka-specification
- Pinned commit: `d68782b5772f93e2ef01f8a9ff68bbd9370f6b7f` (HEAD of `master`, 2020-01-02)
- Files used (all @ the pinned commit):
  - https://github.com/hachikuji/kafka-specification/blob/d68782b5772f93e2ef01f8a9ff68bbd9370f6b7f/Kip320.tla (root; current/fixed protocol)
  - https://github.com/hachikuji/kafka-specification/blob/d68782b5772f93e2ef01f8a9ff68bbd9370f6b7f/Kip279.tla (EXTENDed by Kip320)
  - https://github.com/hachikuji/kafka-specification/blob/d68782b5772f93e2ef01f8a9ff68bbd9370f6b7f/KafkaReplication.tla (EXTENDed by Kip279)
  - https://github.com/hachikuji/kafka-specification/blob/d68782b5772f93e2ef01f8a9ff68bbd9370f6b7f/Util.tla (EXTENDed by KafkaReplication)
  - https://github.com/hachikuji/kafka-specification/blob/d68782b5772f93e2ef01f8a9ff68bbd9370f6b7f/FiniteReplicatedLog.tla (INSTANCEd)
  - https://github.com/hachikuji/kafka-specification/blob/d68782b5772f93e2ef01f8a9ff68bbd9370f6b7f/IdSequence.tla (INSTANCEd)
  - Seeded variants are derived from Kip320FirstTry.tla, KafkaTruncateToHighWatermark.tla,
    Kip101.tla and Kip279.tla at the same commit.
- Author: Jason Gustafson (hachikuji); one invariant added by Guozhang Wang.
- License: Apache License 2.0 (per the ASF header in every file; the repository has no
  LICENSE file). The header is retained in all copied/derived files.
- Vendored modules (unchanged copies): `FiniteReplicatedLog.tla`, `IdSequence.tla`.

## Modifications

- Root is `Kip320.tla` (module name kept; no clash in the corpus). Because the
  mutation tool mutates only the root module, the EXTENDS chain was flattened:
  - `KafkaReplication.tla`: constants, `None`/`Nil`, ASSUME, variables, `vars`, the
    `IdSequence`/`FiniteReplicatedLog` INSTANCEs, type sets, `TypeOk`, `Init`,
    `ReplicaPresumesLeadership`, `IsTrueLeader`, `ControllerUpdateIsr`,
    `ControllerShrinkIsr`, `ControllerElectLeader`, `BecomeLeader`, `LeaderWrite`,
    `QuorumUpdateLeaderAndIsr`, `WeakIsr`, `StrongIsr` inlined verbatim.
    Definitions not used by Kip320 were NOT copied (`ReplicaIsFollowing`,
    `IsFollowerCaughtUp`, `LeaderShrinkIsr`, `LeaderExpandIsr`,
    `LeaderIncHighWatermark`, `BecomeFollowerAndTruncateTo`, `FollowerReplicate`,
    `LeaderInIsr`), so they do not create dead mutation sites.
  - `Kip279.tla`: `MatchingOffsets`, `FirstNonMatchingOffsetFromTail` inlined
    (its LOCAL Next/Spec and `BecomeFollowerTruncateKip279` not copied).
  - `Util.tla`: `Max`, `Min` inlined (`Range` unused). EXTENDS is now `Integers, TLC`.
- Added `ReplicaSymmetry == Permutations(Replicas)` (used by `SYMMETRY` in the cfg;
  replica ids are interchangeable). Without symmetry the same bounds give 737,794
  distinct states / ~114 s; with it 123,311 states / ~12-18 s (`-workers 1`).
- Removed the trailing `THEOREM` lines (their invariants are checked via the cfg) and
  the "Modification History" footers of the inlined modules.
- Protocol actions, `Next` and `Spec` (incl. fairness) of Kip320 are unchanged.
- Config `Kip320.cfg` (upstream ships none): 3 replicas `{b1, b2, b3}`, `LogSize = 2`,
  `MaxRecords = 2`, `MaxLeaderEpoch = 2`; `INVARIANT WeakIsr`, `INVARIANT StrongIsr`;
  `SYMMETRY ReplicaSymmetry`; `CHECK_DEADLOCK FALSE`.
  - `TypeOk` is not checked: TLC cannot evaluate it (FiniteReplicatedLog's `LogType`
    compares a record with `Nil = -1`: "Attempted to check equality of integer -1 with
    non-integer").
  - `LeaderInIsr` (KafkaReplication) is not checked: it is false in the initial state
    (`quorumState.leader = "NONE"`).

## Seeded real-fault variants (same directory)

| File | Fault | Source of the buggy behaviour |
|---|---|---|
| `Kip320_seeded.tla` / `.cfg` | KIP-320 first try | `Kip320FirstTry.tla` actions replace the Kip320 section |
| `Kip320_seeded_truncatehw.tla` / `.cfg` | truncate to local HW on becoming follower | `KafkaTruncateToHighWatermark.tla` |
| `Kip320_seeded_kip101.tla` / `.cfg` | KIP-101 epoch-lookup truncation offset | `Kip101.tla` (fixed by `Kip279.tla`) |
| `Kip320_seeded_kip279.tla` / `.cfg` | unfenced truncation (stale leader state) | `BecomeFollowerTruncateKip279` (fixed by `Kip320.tla`) |
