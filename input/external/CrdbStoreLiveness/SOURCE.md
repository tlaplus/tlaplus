# CrdbStoreLiveness (CockroachDB Store Liveness)

## Origin

- Spec: https://github.com/cockroachdb/cockroach/blob/d30c905fff79ef825adc96bcc647f1872a90f2ff/docs/tla-plus/StoreLiveness/StoreLiveness.tla
- Config: https://github.com/cockroachdb/cockroach/blob/d30c905fff79ef825adc96bcc647f1872a90f2ff/docs/tla-plus/StoreLiveness/StoreLiveness.cfg
- Repository: `cockroachdb/cockroach`, branch `master`, pinned commit
  `d30c905fff79ef825adc96bcc647f1872a90f2ff`.

## License

CockroachDB Software License (repository-level `LICENSE` at the pinned
commit; the `.tla` file carries no separate license header). Copyright
Cockroach Labs, Inc. Imported for research use only.

## Vendored modules

None (only standard modules: TLC, Integers, FiniteSets, Sequences).

## Modifications

- `StoreLiveness.tla`: unmodified (byte-identical to upstream; PlusCal
  translation is the checked/mutated root).
- `StoreLiveness.cfg` (based on upstream cfg):
  - `MaxClock = 2` (upstream `3`) and `HeartbeatIntervals = {1}` (upstream
    `{1, 2}`) to bound the state space (upstream model: >5.8M distinct
    states, did not finish within 10 min single-worker; this model: 11,134
    distinct states, ~1.3 s).
  - `Nodes`, `MaxRestarts`, `AllowMsgReordering`,
    `AllowClockRegressionOnRestart`, `SYMMETRY Symmetry`, the four
    invariants and `CHECK_DEADLOCK FALSE` unchanged.
  - Added header comment describing oracle and bounds.
  - Bound choice: among the candidate reductions tried (MaxClock 3 with
    interval {1} and either FIFO network or no clock regression), this one
    was smallest and killed a superset of the ROR mutants killed by the others.
