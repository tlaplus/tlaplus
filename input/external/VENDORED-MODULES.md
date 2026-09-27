# Vendored community modules

Some corpus specs under `input/external/` EXTEND modules from the official
[tlaplus/CommunityModules](https://github.com/tlaplus/CommunityModules) project,
which are **not** bundled inside `tla2tools.jar`. To keep each spec self-contained
and reproducible (the same pattern as `Peterson/` bundling its `Lock` dependency),
the required community modules — and their transitive dependency closure — are
copied into each consuming spec's own directory.

**Provenance.** Fetched from `tlaplus/CommunityModules` (`master`), which is
distributed under the MIT License. Copyright the TLA+ CommunityModules
contributors. The files are unmodified.

| module | fetched | used by (spec dir) |
| --- | --- | --- |
| `Functions.tla` | CommunityModules/master | Ewd998, Ewd998Chan, Ewd998ChanID, BcastByz, Huang |
| `Folds.tla` | CommunityModules/master | Ewd998, Ewd998Chan, Ewd998ChanID, BcastByz, Huang |
| `SequencesExt.tla` | CommunityModules/master | Ewd998Chan, Ewd998ChanID, Huang |
| `FiniteSetsExt.tla` | CommunityModules/master | Ewd998Chan, Ewd998ChanID, Huang |
| `DyadicRationals.tla` | CommunityModules/master | Huang |

Local (in-tree) dependencies bundled alongside the roots — `AsyncTerminationDetection`,
`Utils`, `EWD998`, `EWD998Chan` — originate from the `tlaplus/Examples` test-model
(also MIT) and are copied from `tlatools/.../test-model/examples/ewd998/`.
