# Percolator (TiKV / TiDB transaction protocol)

## Origin

- Root spec: https://github.com/pingcap/tla-plus/blob/8ae629ddf9f5ad8efc763bff93e3e43ce0a3585d/Percolator/Percolator.tla
- Model wrapper (constants + symmetry): https://github.com/pingcap/tla-plus/blob/8ae629ddf9f5ad8efc763bff93e3e43ce0a3585d/Percolator/Test1.tla
  and https://github.com/pingcap/tla-plus/blob/8ae629ddf9f5ad8efc763bff93e3e43ce0a3585d/Percolator/Test1.cfg
- Repository: `pingcap/tla-plus`, branch `master`, pinned commit
  `8ae629ddf9f5ad8efc763bff93e3e43ce0a3585d`.

## License

Apache License 2.0 (repository `LICENSE` of `pingcap/tla-plus`). Copyright
PingCAP, Inc. Imported for research use only.

## Vendored modules

None (only standard modules: Integers, FiniteSets, Sequences, TLC).

## Modifications

- Replaced the function-valued constant `CLIENT_PRIMARY_KEY` (instantiated in
  `Test1.tla` as `c1 :> 1 @@ c2 :> 1 @@ c3 :> 1`) by a new cfg-expressible
  constant `PRIMARY_KEY` (`ASSUME PRIMARY_KEY \in KEY`) and the definition
  `CLIENT_PRIMARY_KEY == [c \in CLIENT |-> PRIMARY_KEY]`; the original
  `ASSUME CLIENT_PRIMARY_KEY \in [CLIENT -> KEY]` is kept.
- Renamed the specification `PercolatorSpec` to `Spec`.
- Moved the symmetry from `Test1.tla` into the root as
  `Symmetry == Permutations(CLIENT)`.
- Removed the (TLAPS-only) `THEOREM Safety`, which TLC does not check.
- New `Percolator.cfg` replacing `Test1.cfg`: the `Test1` wrapper is no longer
  used; `KEY = {1, 2}` (original: `{1, 2, 3}`), `CLIENT = {c1, c2, c3}`,
  `PRIMARY_KEY = 1`, `SYMMETRY Symmetry`, `CHECK_DEADLOCK FALSE` (the original
  README runs TLC with `-deadlock`; clients halt after commit/abort).
  Invariants unchanged: `TypeInvariant`, `WriteConsistency`, `LockConsistency`,
  `CommittedConsistency`, `AbortedConsistency`, `SnapshotIsolation`.
- Bound rationale: the original 3-key model has ~774k distinct states (~35 s
  single-worker); 2 keys / 3 clients gives 60,818 distinct states (~3.5 s).
