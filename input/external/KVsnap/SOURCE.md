# KVsnap (snapshot-isolation key-value store, PlusCal)

## Origin

- Root spec: https://github.com/tlaplus/Examples/blob/0e32a039a4286cc3e1b0f70c00eaff3178d49f85/specifications/KeyValueStore/KVsnap.tla
- Model wrapper: https://github.com/tlaplus/Examples/blob/0e32a039a4286cc3e1b0f70c00eaff3178d49f85/specifications/KeyValueStore/MCKVsnap.tla
  and https://github.com/tlaplus/Examples/blob/0e32a039a4286cc3e1b0f70c00eaff3178d49f85/specifications/KeyValueStore/MCKVsnap.cfg
- Helper modules (vendored, unmodified):
  - `Util.tla`, `ClientCentric.tla` from
    https://github.com/tlaplus/Examples/tree/0e32a039a4286cc3e1b0f70c00eaff3178d49f85/specifications/KeyValueStore
  - `Functions.tla`, `Folds.tla` (needed by `Util.tla`) from
    https://github.com/tlaplus/CommunityModules/tree/1805e9d5e1cef05d74806309fb87788e69b48f26/modules
    (byte-identical to the copies already vendored in `input/external/Huang/`).
- Repository: `tlaplus/Examples`, branch `master`, pinned commit
  `0e32a039a4286cc3e1b0f70c00eaff3178d49f85`. Authors: Murat Demirbas,
  Andrew Helwer; `ClientCentric`/`Util` by Tim Soethout (adapted).

## License

MIT License (`tlaplus/Examples` `LICENSE.md`: "All these TLA+ examples are
licensed under the MIT License"). CommunityModules: MIT License. Imported for
research use only.

## Modifications

- `KVsnap.tla` (PlusCal source and translation otherwise unchanged; not
  re-translated):
  - Removed the PlusCal-generated `Termination` liveness definition and the
    unchecked `Serialization` definition (expected to fail due to write skew;
    commented out in the upstream cfg). Neither is checked by the
    invariant-only oracle.
- `KVsnap.cfg` replaces `MCKVsnap.cfg` (the `MCKVsnap` wrapper is no longer
  used; it only added `TxIdSymmetric` and the debug-only `BaitInv`):
  - `Key = {k1, k2}`, `TxId = {t1, t2}` (upstream 3 transactions),
    `NoVal = NoVal`.
  - Invariants `TypeOK`, `SnapshotIsolation` (unchanged). Dropped
    `PROPERTIES Termination` and `BaitInv`.
  - Dropped `SYMMETRY TxIdSymmetric`: not needed at 2 transactions
    (2,098 distinct states, ~1 s single-worker). Upstream bounds with symmetry:
    32,293 distinct states, ~12-19 s single-worker (~140 s without symmetry);
    the 3-transaction model killed exactly the same ROR mutants.
  - Added `CHECK_DEADLOCK FALSE` and a header comment.
