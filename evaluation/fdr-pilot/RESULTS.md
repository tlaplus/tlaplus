# FDR pilot (option A): results, 2026-12-20

Protocol: `PROTOCOL.md` (pre-registered, plus one amendment made before any projection was computed).
Annotations: `annotations.json` (frozen; sha256 in `annotations.sha256`). Full output: `analysis.txt`.
Per-mutant data: `results/<Spec>.json`.

## Setup

- **Mutants:** 219 labelled expanding survivors from 19 specs, rebuilt by the engine (`--select-sites`) with
  TLC state dumps.
- **Validity:** all 219 are valid (outcome SURVIVED, distinct-state count equal to E10's). For the 12 specs
  without symmetry, the raw number of new states also equals E10's for all 135 mutants.
- **Flag:** the mutant reaches at least one projected outcome the original never reaches. Comparison is up
  to permutation of the symmetric values.

## Main result

| definition | level | n | flags | false flags | FDR | 95% upper bound |
|---|---|---:|---:|---:|---:|---:|
| primary (liveness gaps count as true) | mutant | 219 | 122 | 30 | **24.6%** | **31.8%** (Clopper–Pearson) |
| primary | behaviour (ROR/COI duplicates merged) | 151 | 80 | 22 | 27.5% | 36.9% (Clopper–Pearson) |
| primary | mutant, specs resampled | 219 | 122 | 30 | 24.6% | 35.9% (cluster bootstrap) |
| strict (liveness gaps count as false) | mutant | 219 | 122 | 55 | 45.1% | 52.9% (Clopper–Pearson) |
| strict | mutant, specs resampled | 219 | 122 | 55 | 45.1% | 60.7% (cluster bootstrap) |

- **Recall (primary):** 70.8%.
- **False-positive rate (primary):** 33.7% of non-gap survivors are flagged.

## Flags by label

| label | flagged | not flagged |
|---|---:|---:|
| genuine safety gap | 58 | 7 |
| genuine liveness gap | 25 | 6 |
| small-bound artefact | 9 | 25 |
| safe relaxation | 25 | 37 |
| safe, progress lost | 4 | 17 |
| equivalent | 1 | 5 |

## Observations

- **Genuine safety gaps: 58 of 65 flagged.**
  - The 7 misses all come from annotation choices: Kafka L385 (the ISR gap; the ISR was annotated as
    bookkeeping), KRaft L310, NbacgGuer01 L117 (3), VSR L729.
- **Small-bound artefacts are mostly not flagged (25 of 34).** This is expected: by definition, they only
  produce a bad outcome in a larger model.
- **False flags concentrate in a few specs.**
  - SwarmKit 7: the annotation covers tasks, services and nodes, which is nearly the whole state.
  - VSR 5, MultiPaxos 4, Kafka 3, Percolator 3.
  - Mutants of a spec are correlated, so the spec-resampled bound (35.9%) is wider than the
    per-mutant one (31.8%).
- **To claim FDR ≤ 10%, the projection itself must improve.** At the observed rate of ~25%, more labels
  only narrow the interval around 25%.

## Threats

- **Labels:** produced by the LLM case-study agents; several specs were only sampled.
- **Annotation:** a single annotator, not blind to the labels.
- **Scope:** CrdbStoreLiveness, CrdbParallelCommits and FPaxos were excluded because of size.
