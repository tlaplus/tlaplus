# Vendored modules

Some corpus specs EXTEND or INSTANCE modules that are not bundled in `tla2tools.jar`. To keep each spec
self-contained and reproducible, every required module (and its dependency closure) is copied, unmodified,
into the consuming spec's directory. Each spec's `SOURCE.md` lists the exact source of every file.

| source | pinned commit | modules |
|---|---|---|
| [tlaplus/CommunityModules](https://github.com/tlaplus/CommunityModules) `modules/` (MIT) | `1208ecff78e617762ca5d85d2bcdd75a06cc7a13` (2026-12-16) | `Functions`, `FunctionTheorems`, `Folds`, `SequencesExt`, `FiniteSetsExt`, `DyadicRationals` |
| [tlaplus/tlapm](https://github.com/tlaplus/tlapm) `library/` (see tlapm `LICENSE`) | `bc735c3c44a37730ae91b28d429dd9b186b4b583` (2026-12-15) | `TLAPS`, `FiniteSetTheorems`, `NaturalsInduction`, `SequenceTheorems`, `WellFoundedInduction` |
| [tlaplus/Examples](https://github.com/tlaplus/Examples) (MIT) | `59fd4c8af32d7e4d6787a5547a8955a0e0aa893e` (2026-12-14) | spec-local helpers: `AsyncTerminationDetection`, `EWD998`, `EWD998Chan`, `Utils`, `Folds` (ewd998 copy), `SyncTerminationDetection`, `Lock`, `TCommit`, `Util`, `ClientCentric` |

The TLAPS library modules are needed only because some official specs now contain TLAPS proofs; TLC does
not evaluate proofs, so their content never affects model checking (mutation sites inside proofs are dead).
