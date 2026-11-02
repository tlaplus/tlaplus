# Evaluation methodology

This document fixes how mutation-testing results for TLA+ specifications are
produced, scored and reported. The scripts implement it directly:
`scripts/run_campaign_corpus.sh` (campaigns), `scripts/evaluate.py`
(follow-up passes, report, sampling, real faults, statistics) and
`scripts/mstats.py` (statistics). Every rule cites the literature it follows;
full references are at the end.

## 1. Pipeline

```bash
# 0. build the engine snapshot (dist/mutation-tools.jar; see below)
scripts/build_engine.sh

# 1. campaigns + follow-up passes + report (one run directory)
scripts/run_campaign_corpus.sh configs/corpus.json --follow-up
#    = run_campaign_corpus.sh, then
#      evaluate.py timeouts  RUN   (re-run TIMEOUT mutants with 300 s)
#      evaluate.py survivors RUN   (state diff, witnesses, larger bound)
#      evaluate.py killvec   RUN   (per-invariant kill vectors)
#      evaluate.py report    RUN   (RUN/report.md, report.json, report.scores.csv)

# 2. manual equivalent-mutant classification (two raters, blind to each other)
scripts/evaluate.py sample RUN --n 200 --out labels.csv
scripts/evaluate.py agreement labels.csv --run RUN

# 3. real faults (configs/seeded_faults.json)
scripts/evaluate.py faults --run RUN --campaigns

# 4. determinism check and statistics
scripts/evaluate.py determinism RUN --n 10
scripts/evaluate.py stats RUN/report.scores.csv --corr baseline_states "strict (violations only)"
```

Every campaign first model-checks the unmutated spec under the same TLC
arguments; if that baseline is not clean the spec's campaign is aborted
(a score against a failing baseline is meaningless). TLC runs with
`-workers 1` (deterministic verdicts and state counts; comparable timeouts),
`-noTE`, and a private `-metadir`. The engine is loaded from
`dist/mutation-tools.jar`, compiled by `scripts/build_engine.sh` into a private
directory, because IDE builders recompile `class/` (with a different compiler)
and can replace class files under a running campaign. `run.json` and `campaign.csv.meta.json`
record git commit, host, CPU, Java, TLC arguments, time budget, baseline
state count and per-operator site counts (Wohlin et al. 2012; Ralph et al.).

## 2. Outcome taxonomy

Each mutant gets an outcome (`KILLED`/`SURVIVED`/`ERROR`/`TIMEOUT`, unchanged
from earlier runs) and a finer `kind` (CSV column), derived from TLC's exit code:

| kind | outcome | meaning | treatment |
|---|---|---|---|
| `safety`, `liveness`, `deadlock`, `assert` | KILLED | TLC reports a violation | kill |
| `assumption` | KILLED | a mutated `ASSUME` is false at start-up | start-up failure, **excluded** from strict scores, reported separately |
| `survived` | SURVIVED | all checks pass | survivor (classified, section 4) |
| `stillborn` | ERROR | spec/level parse failure: not a valid spec | excluded, reported per operator (PIT "non viable"; Jia & Harman 2011) |
| `config` | ERROR | config binding / start-up failure | excluded, reported separately |
| `runtime` | ERROR | evaluation error while exploring (e.g. `TLC_NESTED_EXPRESSION`, `TLC_INTEGER_TOO_BIG`) | excluded from the strict score, counted as a kill only in the *lenient* rung |
| `crash` | ERROR | engine/TLC exception | excluded, investigated |
| `timeout` | TIMEOUT | budget exceeded: no verdict | never a kill; reported as score bounds (Shi et al. 2019) |

Each mutant is also tagged with the **region** its mutation affects
(`SiteRegions`): `behaviour` (reachable from `Init`/`Next`/`Spec`), `oracle`
(reachable only from `INVARIANT`/`PROPERTY`), `config` (`ASSUME`,
`CONSTRAINT`, `SYMMETRY`, `VIEW`), or `dead` (never evaluated under the config).
Dead-region mutants are the analogue of PIT's "no coverage" and Google's arid
nodes (Petrović & Ivanković 2018) and are excluded from covered scores.

## 3. Score ladder

Reported per spec, pooled (from summed counts, never averaged percentages), and
as the median over specs (Arcuri & Briand 2011):

| rung | definition |
|---|---|
| raw | (violations + assumption kills) / (… + survived) — the engine's historic score |
| strict | violations / (violations + survived) |
| covered | strict, restricted to the `behaviour` and `oracle` regions |
| lenient covered | (violations + runtime errors) / (… + survived), covered regions |
| timeout bounds | [K/(K+S+T), (K+T)/(K+S+T)], covered regions |
| behaviour region | strict, `behaviour` region only |
| invariant-reachable | behaviour region, excluding survivors no state invariant can kill (section 4) |
| equivalent-adjusted | strict score with the estimated equivalent survivors removed, with a 95% CI (`agreement`) |
| subsuming | per-invariant share of the minimal (subsuming) mutant set (`killvec`; Ammann et al. 2014; Papadakis et al. 2016) |

Raw scores are inflated by redundant mutants (Papadakis et al. 2016), so
conclusions must also hold on the subsuming rung; `killvec` re-runs each killed
mutant once with TLC `-continue` (exploration continues after a violation and
every violated invariant is recorded in `violated_all`), and `report` gives the number of distinct
kill vectors (deduplication) and of subsuming mutants (Kurtz et al. 2014).

## 4. Survivor taxonomy

`evaluate.py survivors` re-runs every survivor with `--state-diff`: the engine
collects TLC's own state fingerprints (symmetry- and view-aware) for the
unmutated spec and for the mutant, and records `states_new` (reachable only in
the mutant) and `states_missing` (reachable only in the original).

| class | rule | interpretation |
|---|---|---|
| `dead` | region `dead` | never evaluated; excluded (no coverage) |
| `config` | region `config` | model set-up changed; reported separately |
| `oracle_slack` | region `oracle` | the mutated invariant still holds: the invariant is looser than it could be (oracle strengthening, E7) |
| `state_equivalent` | new = 0, missing = 0 | same reachable states: no state invariant can distinguish it (bounded equivalence; cf. MuAlloy's analyzer-based check) |
| `restricting` | new = 0, missing > 0 | reaches a strict subset of the original's states: every invariant the original satisfies still holds, so **no invariant can ever kill it** — a sanity/coverage problem (Hoskote et al. 1999; Chockler et al. 2001; Kupferman 2006), not a weak-oracle verdict |
| `small_scope` | killed under the spec's `cfg_large` | hidden by the bounded model (Jackson & Damon 1996) |
| `expanding` | new > 0, not killed at the larger bound | reaches new states without violating an invariant: an oracle-gap **candidate** — classified manually (section 5) |
| `unclassified` | follow-up not run / timed out | reported, never silently dropped |

Corpus entries can declare **progress witnesses** (`"witnesses": {"Name":
"<state predicate>"}`): goals the protocol must be able to reach (e.g. `decision #
none`). Each goal is checked separately (TLC stops at the first violation, so a
combined run would let an easy goal mask a harder one): `~goal` as an invariant
on the survivors, after confirming the unmutated spec violates it (goal
reachable). A survivor for which `~goal` holds has lost that progress — the reachability / non-vacuity witness of
Beer et al. (1997) and Kupferman (2006). Witness definitions are appended to a
temporary copy of the spec, so site keys and line numbers stay aligned.

Corpus entries can declare **`cfg_large`**, a larger-bound config used to
re-check survivors (model-size sensitivity).

## 5. Equivalent mutants (manual)

Only `expanding` and `unclassified` survivors need manual analysis; the other
classes are decided mechanically. `evaluate.py sample` draws a stratified
(by operator, proportional allocation, seeded) random sample; two raters label
each mutant `equivalent` / `non-equivalent` / `unsure` independently;
`agreement` reports Cohen's κ with the Landis & Koch interpretation, the
equivalent rate with a Wilson 95% CI, and the equivalent-adjusted score with
its CI (Yao et al. 2014; Schuler & Zeller 2013; Madeyski et al. 2014). Sample
size: about 385 gives ±5% at 95% for large pools; apply the finite-population
correction for smaller pools.

## 6. Real faults

`configs/seeded_faults.json` lists historical specification bugs re-introduced
into the current corpus specs as `<Module>_seeded[_tag].tla` (one fault per
file, identical to the fixed spec except for the fault), each with a
*discovery* config that reproduces how the bug was found. `evaluate.py faults`:

1. checks the fixed spec passes both the corpus and the discovery config;
2. records whether the **corpus oracle** detects the seeded fault, and whether
   the discovery config does;
3. for model faults, computes the fault's **detection vector** (which corpus
   invariants detect it) and the number of mutants of the fixed spec whose kill
   vector intersects it — the fault is *coupled* to those mutants (adapting
   Just et al. 2014 with invariants as tests);
4. for oracle faults (too-weak or vacuous properties), runs mutation campaigns
   under the fixed and the seeded oracle and lists mutants killed only by the
   fixed oracle — the mutation score must expose the weaker oracle.

Typical real fixes touch more than one token (Gopinath et al. 2014), so
coupling to first-order mutants is reported, not assumed.

## 7. Statistics

Per-spec results are always reported next to aggregates. Paired comparisons
over the same specs (e.g. oracle levels, fixed vs. seeded oracle) use the
Wilcoxon signed-rank test; unpaired comparisons use Mann-Whitney U with the
Vargha-Delaney Â12 effect size; associations (e.g. score vs. state-space size
or number of invariants) use Spearman's ρ with a permutation p-value; multiple
tests are Holm-adjusted (`evaluate.py stats`; Arcuri & Briand 2011). When
comparing oracle strength, control for the number of invariants and the state
space, since suite size confounds score–effectiveness correlations
(Papadakis et al. 2018; Inozemtseva & Holmes 2014).

Exhaustive TLC verdicts are deterministic for invariant-only configs (60/60
re-runs reproduced in a different order on Paxos); `evaluate.py determinism`
re-runs a seeded sample of mutants to confirm it on the hardware used, and
timeouts are re-run with a larger budget before being reported. Configs with
temporal `PROPERTY`s are **not** safe to run as one in-process campaign: TLC's
liveness checker keeps static state between runs and produced spurious
temporal "kills" of dead-code mutants (SimpleAllocator discovery config). The
engine warns, and `evaluate.py` runs such configs one mutant per JVM.

## 8. Threats to validity (template)

- **Construct.** Redundant/equivalent mutants inflate scores → subsuming rung,
  deduplication, equivalent-adjusted score. ERROR/TIMEOUT conventions → strict
  and lenient rungs, timeout bounds. Restricting and state-equivalent survivors
  are invariant-blind by construction → reported separately, witnesses.
- **Internal.** Tool defects in mutation, classification and state diffing →
  baseline check, unit tests of the classifier, manual audit of samples; κ for
  rater bias; state fingerprints can collide (64-bit, negligible) and under
  `SYMMETRY`/`VIEW` compare canonical states.
- **External.** Corpus selection (real systems, several authors and domains,
  criteria fixed before selection), bounded models (small scope; `cfg_large`),
  operator-set dependence (Gopinath et al. 2016), and transfer of program-mutation
  findings to specifications (coupling measured on seeded real faults, section 6).
- **Conclusion.** Few subjects → non-parametric tests, effect sizes, per-spec
  reporting.

## References

- Ammann, Delamaro, Offutt. Establishing theoretical minimal sets of mutants. ICST 2014. doi:10.1109/ICST.2014.13
- Arcuri, Briand. A practical guide for using statistical tests to assess randomized algorithms in SE. ICSE 2011. doi:10.1145/1985793.1985795
- Beer, Ben-David, Eisner, Rodeh. Efficient detection of vacuity in ACTL formulas. CAV 1997. doi:10.1007/3-540-63166-6_28
- Chockler, Kupferman, Vardi. Coverage metrics for temporal logic model checking. TACAS 2001. doi:10.1007/3-540-45319-9_36
- Cohen. A coefficient of agreement for nominal scales. 1960. doi:10.1177/001316446002000104
- Gopinath, Jensen, Groce. Mutations: how close are they to real faults? ISSRE 2014. doi:10.1109/ISSRE.2014.40
- Gopinath et al. Does choice of mutation tool matter? Software Quality Journal 2016. doi:10.1007/s11219-016-9317-7
- Hoskote, Kam, Ho, Zhao. Coverage estimation for symbolic model checking. DAC 1999. doi:10.1145/309847.309936
- Inozemtseva, Holmes. Coverage is not strongly correlated with test suite effectiveness. ICSE 2014. doi:10.1145/2568225.2568271
- Jackson, Damon. Elements of style: analyzing a software design feature with a counterexample detector. TSE 1996. doi:10.1109/32.538605
- Jia, Harman. An analysis and survey of the development of mutation testing. TSE 2011. doi:10.1109/TSE.2010.62
- Just et al. Are mutants a valid substitute for real faults in software testing? FSE 2014. doi:10.1145/2635868.2635929
- Kupferman. Sanity checks in formal verification. CONCUR 2006. doi:10.1007/11817949_3
- Kurtz, Ammann, Delamaro, Offutt, Deng. Mutant subsumption graphs. ICSTW 2014. doi:10.1109/ICSTW.2014.20
- Landis, Koch. The measurement of observer agreement for categorical data. Biometrics 1977. doi:10.2307/2529310
- Madeyski et al. Overcoming the equivalent mutant problem. TSE 2014. doi:10.1109/TSE.2013.44
- Papadakis, Henard, Harman, Jia, Le Traon. Threats to the validity of mutation-based test assessment. ISSTA 2016. doi:10.1145/2931037.2931040
- Papadakis, Shin, Yoo, Bae. Are mutation scores correlated with real fault detection? ICSE 2018. doi:10.1145/3180155.3180183
- Papadakis et al. Mutation testing advances: an analysis and survey. Advances in Computers 2019. doi:10.1016/bs.adcom.2018.03.015
- Petrović, Ivanković. State of mutation testing at Google. ICSE-SEIP 2018. doi:10.1145/3183519.3183521
- Ralph et al. Empirical standards for software engineering research. arXiv:2010.03525
- Schuler, Zeller. Covering and uncovering equivalent mutants. STVR 2013. doi:10.1002/stvr.1473
- Shi, Bell, Marinov. Mitigating the effects of flaky tests on mutation testing. ISSTA 2019. doi:10.1145/3293882.3330568
- Vargha, Delaney. A critique and improvement of the CL common language effect size statistics. JEBS 2000. doi:10.3102/10769986025002101
- Wang, Sullivan, Khurshid. MuAlloy: a mutation testing framework for Alloy. ICSE 2018 Companion. doi:10.1145/3183440.3183488
- Wohlin et al. Experimentation in Software Engineering. Springer 2012. doi:10.1007/978-3-642-29044-2
- Yao, Harman, Jia. A study of equivalent and stubborn mutation operators using human analysis of equivalence. ICSE 2014. doi:10.1145/2568225.2568265
