# Literature survey: automatically separating genuine gaps from safe relaxations among expanding survivors in TLA+/TLC mutation testing

> Saved 2026-12-17. Produced by a research sub-agent, then spot-checked in the main session: Crossref re-resolved for refs 24, 25, 34–37 and 45; Schuler & Zeller numbers re-read from the abstracts; IC3PO, DistAI, SWISS and DuoAI verified (they were UNVERIFIED in the agent's draft); the ISSTA 2009 abstract was read. Only abstracts were read, not full texts.

**Verification legend.**
- **V-Crossref**: DOI resolved via the Crossref API, with title, authors and year matching.
- **V-arXiv**: the arXiv API record matched.
- **V-abstract**: I also read the abstract text, so numbers are quoted from it.
- **UNVERIFIED**: cited from memory, or the lookup failed. Treat these as leads.

DBLP and Semantic Scholar returned no usable data, so several invariant-inference and coverage entries are UNVERIFIED. Only one source's numbers were read: Schuler & Zeller (STVR 2012). Everything else is described qualitatively.

## Executive answer

- **Fully automatic, sound separation of (a) from (b) is impossible without extra input.** A relaxation and a gap are both "new reachable states". The difference is whether those states violate an *intended* property, and that property is by definition not in the spec. The literature never claims to solve this. Mutation-testing work calls it the oracle problem, and specification-mutation work (MutDafny, Cordy et al.) hands survivors to the human.
- **What can be automated is an approximation that needs a cheap side input.** The most promising side inputs:
  1. a property catalogue or a mined invariant set (Daikon-style or Endive/DistAI-style) used as a *candidate oracle*;
  2. an abstract spec or observable-variable projection (refinement or trace inclusion), used as a *safety-relaxation detector*;
  3. cheap structural features (is the new behaviour only in ghost/history variables, which message or state fields changed, does the mutant stay inside the observable projection).
- **Best-supported evidence is by analogy.** Schuler & Zeller (STVR 2012) report that a coverage-change signal identifies non-equivalent mutants with 75% precision and 56% recall on 140 manually labelled Java mutants. They also report that it is superior to Daikon invariant-violation detectors. Mined invariants therefore help only as a ranking signal, not a decision procedure. I found no evidence for this approach in TLA+ or specification mutation.
- **Recommendation: treat this as ranking and triage, not decision.** Cheapest first:
  1. observable-projection and ghost-variable filtering (flags (b));
  2. bound escalation (removes (c));
  3. catalogue/mined-invariant violation (flags (a));
  4. liveness check (separates (d)).

  Evaluate each stage's precision/recall against your ~380 labelled survivors.

## 1. Equivalent mutants, redundancy, subsumption, and the oracle problem

**Key papers.**
- Papadakis, Jia, Harman, Le Traon, "Trivial Compiler Equivalence", ICSE 2015, doi:10.1109/icse.2015.103 (V-Crossref). Extended in Kintis et al., "Detecting Trivial Mutant Equivalences via Compiler Optimisations", TSE 2018, doi:10.1109/tse.2017.2684805 (V-Crossref).
- Madeyski, Orzeszyna, Torkar, Jozala, "Overcoming the Equivalent Mutant Problem: A Systematic Literature Review and a Comparative Experiment of Second Order Mutation", TSE 2014, doi:10.1109/tse.2013.44 (V-Crossref).
- Polo, Piattini, García-Rodríguez, "Decreasing the cost of mutation testing with second-order mutants", STVR 2008, doi:10.1002/stvr.392 (V-Crossref).
- Ammann, Delamaro, Offutt, "Establishing Theoretical Minimal Sets of Mutants", ICST 2014, doi:10.1109/icst.2014.13 (V-Crossref).
- Kurtz, Ammann, Delamaro, Offutt, Deng, "Mutant Subsumption Graphs", ICSTW 2014, doi:10.1109/icstw.2014.20 (V-Crossref; author list truncated in the lookup).
- Kurtz et al., "Analyzing the validity of selective mutation with dominator mutants", FSE 2016, doi:10.1145/2950290.2950322 (V-Crossref).
- Just, Kapfhammer, Schweiggert, "Do Redundant Mutants Affect the Effectiveness and Efficiency of Mutation Analysis?", ICST 2012, doi:10.1109/icst.2012.162 (V-Crossref).
- Papadakis, Henard, Harman, Jia, Le Traon, "Threats to the validity of mutation-based test assessment", ISSTA 2016, doi:10.1145/2931037.2931040 (V-Crossref).
- Papadakis, Chekam, Le Traon, "Mutant Quality Indicators", ICSTW 2018, doi:10.1109/icstw.2018.00025 (V-Crossref).
- Gopinath, Jensen, Groce, "The Theory of Composite Faults", ICST 2017, doi:10.1109/icst.2017.12 (V-Crossref).
- Papadakis et al., "Mutation Testing Advances: An Analysis and Survey", Advances in Computers 2019, doi:10.1016/bs.adcom.2018.03.015 (V-Crossref).

**Core techniques.**
- **TCE.** Compile the original and the mutant with optimisations and compare the binaries. Identical code means equivalent. It is cheap but only finds syntactically trivial equivalence. I did not read the numbers, so none are quoted.
- **Second-order mutants (Madeyski, Polo).** These reduce cost and the equivalent-mutant rate by combining mutants.
- **Subsumption and dominator mutants.** Mutant A subsumes B if every test killing A also kills B. A minimal "dominator" set represents the whole mutant set.
- **Redundant mutants.** These are non-equivalent mutants that add no information. Just et al. show that they distort the mutation score.
- **Composite faults (Gopinath).** This explains why simple mutants approximate complex faults.

**Applicability to TLA+/TLC.**
- Equivalence is decidable per bound: your state-set comparison is the exact analogue of TCE and the strongest equivalence check possible here. It is stronger than anything in the test-based literature, because TLC gives an exhaustive within-bound comparison rather than a test-suite-relative one.
- Your "restricting" class corresponds to mutants that are subsumed by or trivially safe against the property set. "Expanding" is the genuinely open class.
- Subsumption transfers directly. Compare reachable-state-set inclusion between mutants. If mutant A's states are a strict superset of mutant B's, and A is a safe relaxation, then B is probably safe too. This is a way to propagate labels from one survivor to others.
- Dominator ideas suggest triaging only the maximal (most-expanding) survivors first.

**Limitations.**
- Equivalence in these papers is relative to a test suite or a program, not to an intended spec.
- The "oracle problem for survivors" is open in the general case: a surviving non-equivalent mutant means the oracle is weak, or the mutant is a benign variation. Neither TCE nor subsumption separates these.

## 2. Automatic assessment and ranking of survivors

**Key papers.**
- Petrović & Ivanković, "State of mutation testing at Google", ICSE-SEIP 2018, doi:10.1145/3183519.3183521 (V-Crossref).
- Petrović, Ivanković, Kurtz, Ammann, Just, "An Industrial Application of Mutation Testing: Lessons, Challenges, and Research Directions", ICSTW 2018, doi:10.1109/icstw.2018.00027 (V-Crossref).
- Petrović, Ivanković, Fraser, Just, "Does Mutation Testing Improve Testing Practices?", ICSE 2021, doi:10.1109/icse43902.2021.00087 (V-Crossref).
- Petrović et al., "Practical Mutation Testing at Scale: A view from Google", TSE 2022, doi:10.1109/tse.2021.3107634 (V-Crossref).
- Zhang, Wang, Zhang, Hao, Zhang, Mei, "Predictive Mutation Testing", ISSTA 2016, doi:10.1145/2931037.2931038 (V-Crossref).
- Jahangirova, Clark, Harman, Tonella, "Test Oracle Assessment and Improvement", ISSTA 2016, doi:10.1145/2931037.2931062 (V-Crossref).
- Fraser & Zeller, "Mutation-driven generation of unit tests and oracles", ISSTA 2010, doi:10.1145/1831708.1831728 (V-Crossref).
- Just, Jalali, Inozemtseva, Ernst, Holmes, Fraser, "Are mutants a valid substitute for real faults in software testing?", FSE 2014, doi:10.1145/2635868.2635929 (V-Crossref).
- Papadakis et al., "Are mutation scores correlated with real fault detection?", ICSE 2018, doi:10.1145/3180155.3180183 (V-Crossref).
- Chekam, Papadakis, Le Traon, Harman, "An empirical study on mutation, statement and branch coverage fault revelation that avoids the unreliable clean program assumption", ICSE 2017, doi:10.1109/icse.2017.61 (V-Crossref).

**Core techniques.**
- **Google approach.**
  - Mutants are generated only on changed lines and shown as code-review findings.
  - "Arid nodes" (log statements, etc.) are suppressed.
  - Mutants are ranked by developer feedback ("useful"/"not useful").
  - I found no numbers in the abstracts I did not read, so none are quoted.
- **Predictive mutation testing.** A classifier predicts killed/survived without executing the tests. It predicts kill status, not usefulness.
- **Jahangirova et al.** A survivor that is "undetected" while the mutant is non-equivalent identifies an oracle gap. They automatically add assertions and check them against the original (to avoid false alarms) and against the mutants. This is the closest conceptual match to your (a)-vs-(b) problem. A candidate new assertion is accepted if it holds on all original-program executions and fails on the mutant.
- **Fraser & Zeller.** Generate assertions from observed original behaviour and keep those that kill the mutant.

**Applicability.**
- The Jahangirova/Fraser-Zeller loop maps onto your setting: propose a candidate invariant I, accept I only if the *original* satisfies it, and flag the mutant as (a)-candidate if it violates I.
- The crux is the trust in I. In their work, I comes from observed behaviour (Daikon-like). In TLA+ the equivalent is exhaustive reachable-state mining (see §4). Because TLC explores all states within the bound, the mined invariants are strong, but over-fitted to the bound.
- The (b) relaxations in your case study (resent message, early vote, ghost variables) are exactly what an observed-behaviour invariant will wrongly flag, because the original never exhibited them. This gives the false-positive risk: a mined invariant over-constrains. Mitigation: mine only over projections and prefer catalogue invariants.

**Limitations.**
- Predictive mutation is about kill prediction, not usefulness.
- Google's measures are developer-feedback based, and need human labels.
- Whether a mutant is a real fault substitute is correlational (Just 2014, Papadakis 2018), not a classification method.

## 3. Specification-side: vacuity, coverage, specification mutation

**Key papers.**
- Beer, Ben-David, Eisner, Rodeh, "Efficient detection of vacuity in ACTL formulas", CAV 1997, doi:10.1007/3-540-63166-6_28 (V-Crossref).
- Kupferman & Vardi, "Vacuity detection in temporal model checking", STTT 2003, doi:10.1007/s100090100062 (V-Crossref).
- Chockler, Kupferman, Vardi, "Coverage Metrics for Formal Verification", CHARME 2003, doi:10.1007/978-3-540-39724-3_11 (V-Crossref).
- Hoskote, Kam, Ho, Zhao, "Coverage estimation for symbolic model checking", DAC 1999 (UNVERIFIED: lookup failed; cited from memory).
- Black, Okun, Yesha, "Mutation operators for specifications", ASE 2000, doi:10.1109/ase.2000.873653 (V-Crossref).
- Black, Okun, Yesha, "Mutation of Model Checker Specifications for Test Generation and Evaluation", in *Mutation Testing for the New Century*, 2001, doi:10.1007/978-1-4757-5939-6_5 (V-Crossref).
- Ammann, Black, Majurski, "Using Model Checking to Generate Tests from Specifications", NIST IR 6166, 1998, doi:10.6028/nist.ir.6166 (V-Crossref).
- Fraser & Wotawa, "Using Model-Checkers for Mutation-Based Test-Case Generation, Coverage Analysis and Specification Analysis", ICSEA 2006, doi:10.1109/icsea.2006.261272 (V-Crossref).
- Cordy, Lazreg, Legay, Schobbens et al., "Towards Strengthening Formal Specifications with Mutation Model Checking", ESEC/FSE 2023, doi:10.1145/3611643.3613080 (V-Crossref; full author list not checked).
- Amaral, Mendes, Campos, "MutDafny: A Mutation-Based Approach to Assess Dafny Specifications", arXiv:2511.15403 (V-arXiv); ICSE 2026, doi:10.1145/3744916.3787816 (V-Crossref).
- Wang, Sullivan, Khurshid, "MuAlloy", ICSE 2018 (Demo), doi:10.1145/3183440.3183488 (V-Crossref).
- Aichernig, Jöbstl, "Efficient Refinement Checking for Model-Based Mutation Testing", QSIC 2012, doi:10.1109/qsic.2012.58 (V-Crossref). Also Aichernig, Lorber, Ničković, "Time for Mutants: Model-Based Mutation Testing with Timed Automata", TAP 2013, doi:10.1007/978-3-642-38916-0_2 (V-Crossref).

**Core techniques and treatment of survivors.**
- **Vacuity (Beer, Kupferman & Vardi).** A property passes vacuously if a subformula can be replaced by true/false without changing the result. This is mutation applied to the *property*. It detects weak specs but does not target behaviour mutation.
- **Coverage metrics (Chockler et al., Hoskote).** Mutate a state/signal of the model and check whether the property still holds. If it does, that element is "uncovered" by the specification. This is exactly your setup, in the symbolic-hardware world. The uncovered parts are *reported* as specification holes for human inspection. They are not classified further.
- **Black/Okun/Yesha, Ammann/Black, Fraser/Wotawa.** The mutation here is mainly on *properties/specs* (SMV), with the model checker's counterexample used as a test. A mutant "survives" when the model checker finds no counterexample. Fraser & Wotawa use this for specification analysis, to find properties that are too weak. Survivors are examined by hand.
- **Cordy et al. (FSE 2023).** Mutation model checking on featured transition systems and temporal properties. Surviving mutants indicate missing or weak properties, and they propose strengthening. I read only the Crossref record, so I cannot quote their evaluation numbers or whether any automatic triage exists. Check the paper directly.
- **MutDafny.** Mutates Dafny code to find weak specifications. Surviving mutants are surfaced for the user. I did not read the paper, so claims about its triage are UNVERIFIED. Check its handling of equivalent mutants.
- **MuAlloy.** Mutates Alloy models and uses surviving mutants to guide test/property generation (UNVERIFIED in detail).
- **Aichernig et al.** Refinement-checking-based mutant killing: a mutant is non-conforming if it is not a ioco/refinement of the original. This is a useful template for stage 2 of the pipeline.

**Applicability and limits.**
- In all of these, survivors are surfaced as potential spec weaknesses, and a human decides. None that I read classifies "weak spec" vs "benign variation" automatically. I found no work that does.
- Coverage-metric work uses the *whole* property set as the oracle, so uncovered ≈ your "survives". Your state-set comparison adds a refinement over them: you can tell restricting from expanding, and thereby remove most survivors soundly.

## 4. Invariant inference and mining as a source of the missing property

**Key papers.**
- Ernst, Cockrell, Griswold, Notkin, "Dynamically discovering likely program invariants to support program evolution", ICSE 1999, doi:10.1145/302405.302467 (V-Crossref). (The journal version, TSE 2001, is UNVERIFIED.)
- Ma, Goel, Jeannin, Kapritsos et al., "I4: Incremental Inference of Inductive Invariants for Verification of Distributed Protocols", SOSP 2019, doi:10.1145/3341301.3359651 (V-Crossref).
- Schultz, Dardik, Tripakis, "Plain and Simple Inductive Invariant Inference for Distributed Protocols in TLA+" (Endive), FMCAD 2022, arXiv:2205.06360 (V-arXiv). The FMCAD DOI is UNVERIFIED.
- Schultz, Dardik, Tripakis, "Formal verification of a distributed dynamic reconfiguration protocol", CPP 2022, doi:10.1145/3497775.3503688 (V-Crossref). This is the MongoDB reconfiguration case study, relevant as TLA+ context.
- Goel, Merz, Sakallah, "Towards an Automatic Proof of the Bakery Algorithm" (IC3PO), FORTE 2023, doi:10.1007/978-3-031-35355-0_2 (V-Crossref). The *original* IC3PO paper is "Towards an Automatic Proof of the Bakery Algorithm" and was not separately checked.
- Yao et al., DistAI (OSDI 2021; ref 44). Hance et al., SWISS: "Finding Invariants of Distributed Systems: It's a Small (Enough) World After All" (NSDI 2021; ref 44b). Yao et al., DuoAI (OSDI 2022; ref 44c). All three were verified on their USENIX pages (title and venue).
- Cao, Wu, Yao, Wei et al., I3DP, SOSP 2026, doi:10.1145/3830418.3843876 (V-Crossref), and arXiv:2605.24619 (V-arXiv; same author group, which suggests an IC3 + LLM approach). These come from the future relative to my training data, so I rely on the records only and did not read them.

**Core techniques.**
- **Daikon.** It instruments a program, observes traces, and outputs invariants from a template grammar that held in all observations. These are likely, not proven.
- **I4, DistAI, SWISS, DuoAI, IC3PO.** They infer *inductive* invariants for distributed protocols, from small-instance reachable states (I4, DistAI, SWISS) or IC3-style (IC3PO). They are aimed at *proving* safety, in Ivy, not at finding spec gaps.
- **Endive.** The same idea in TLA+. It uses TLC to sample reachable states for a small instance, generates candidate invariants from a grammar, and uses Apalache for inductive checking. I did not read the evaluation, so no numbers are quoted.

**Does a mutant violating a mined invariant indicate a genuine gap?**
- The only evidence I found in this survey is Schuler et al. (§8). They found invariant-violation was a weaker signal than a coverage-change signal. So a mined invariant is a ranking feature rather than a verdict.
- Endive-style invariants mined from a small TLC instance are conservative and *include the spec's real safety properties and also incidental ones* (e.g. "every message sent was sent exactly once"), and the latter will flag (b) relaxations. The aim is to use mined invariants that are *inductive and implied by an intended property*. Without knowing the intended property, that distinction is not computable. This is the central limitation.
- A usable mitigation: mine from the original, then keep only invariants that mention *observable* (non-ghost) variables and are strictly stronger than the checked ones. Rank mutants by the number of such invariants they violate and by the invariant's "importance" (a catalogue match).
- I found no work that combines TLA+ mined invariants with mutation survivors. State this as "we found no" rather than "none exists".

## 5. Refinement, abstraction, projection, and differential checks

**Relevant sources.**
- Aichernig & Jöbstl (QSIC 2012, above) and Aichernig et al. (TAP 2013, above): mutants are killed by refinement-check non-conformance.
- Abadi & Lamport, "The existence of refinement mappings", TCS 1991 (UNVERIFIED; cited from memory). It is the theoretical basis of TLA+ refinement.
- Bisimulation, trace inclusion, and noninterference (Goguen–Meseguer 1982): standard but UNVERIFIED here.
- TLC mechanism: `VIEW` (state projection fingerprints) and the `SPECIFICATION`/`PROPERTY` refinement check, so a refinement mapping can be checked by TLC directly. This is tool documentation, not a paper, and I did not re-verify it.

**Technique and applicability.**
- If an abstract spec S_abs exists, check each expanding mutant M with `M ⇒ S_abs` under a refinement mapping. If M refines S_abs, the new states are safe relaxations within S_abs's semantics (b). If not, M violates the intended abstract behaviour (a-candidate). This is the strongest *sound* automatic criterion available. Its input is the abstract spec, which for many systems (e.g. Raft's abstract log spec) already exists.
- Without S_abs, a cheaper variant is **observable projection**: compute reachable states projected onto an observables list (e.g. committed log, decisions). If the projection of M's states ⊆ the projection of the original's states, the expansion is only in ghost or internal variables, and almost certainly a relaxation. This directly covers your ghost-variable case. For trace (rather than state) inclusion you would also need projected transitions (stuttering-insensitive).
- Differential testing of specs is essentially your fingerprint comparison, and I found no distinct literature on it. UNVERIFIED as a gap.
- Limitation: an observable projection that is a subset can still hide a liveness regression, and projection-superset does not imply a safety violation (the new behaviour may be benign externally observable behaviour such as extra message reordering).

## 6. Property catalogues and patterns

- Dwyer, Avrunin, Corbett, "Property specification patterns for finite-state verification", FMSP 1998, doi:10.1145/298595.298598 (V-Crossref). The ICSE 1999 paper "Patterns in property specifications for finite-state verification" (the one you named) was not separately looked up, so its DOI is UNVERIFIED.
- Core idea: recurring property templates (absence, universality, existence, response, precedence) with scopes.
- Applicability: this catalogue is about *temporal* patterns and tells you what *shapes* to test, not what values to test. For consensus/replication, standard property names are Election Safety, Log Matching, Leader Completeness, State Machine Safety (Ongaro & Ousterhout, Raft, USENIX ATC 2014: UNVERIFIED here), plus Agreement/Validity/Integrity for consensus. Stage 3 of the pipeline could implement them as a per-protocol-family library of parameterised TLA+ invariants, instantiated to the spec by a variable mapping. This needs manual setup per protocol family, and is a real cost.
- I found no paper that systematically catalogues reusable *state-invariant* templates for TLA+. This is a "we found no" statement from a limited search, so verify before claiming.

## 7. Bounded-scope arguments

- Jackson, *Software Abstractions*, MIT Press (book, UNVERIFIED). Andoni, Daniliuc, Khurshid, Marinov, "Evaluating the small scope hypothesis", MIT-LCS-TR-842, 2002 (UNVERIFIED; the Crossref lookup returned an unrelated linguistics record).
- Emerson & Namjoshi, "Reasoning about rings", POPL 1995, doi:10.1145/199448.199468 (V-Crossref). Emerson & Kahlon, "Reducing Model Checking of the Many to the Few", CADE 2000, doi:10.1007/10721959_19 (V-Crossref).
- Small-scope hypothesis: most bugs have small counterexamples. Cutoff results: for restricted classes (ring or token topologies, uniform processes) a small instance size is provably sufficient.
- Applicability: Cutoffs rarely apply to protocols like Raft or MongoDB replication because of quorums and unbounded logs/terms, so you cannot soundly use them to certify (c). The practical use is **empirical bound escalation**: re-run survivors at k+1 and k+2 parameter values (servers, terms, log length). A survivor killed at a larger bound is (c). This is cheap and fully automatic, but only up to resources. TLC's `-simulate` and swarm (random simulation) can extend depth beyond exhaustive reach, but they only *find* violations and never certify absence.
- Limitation: a survivor still alive at the largest feasible bound is not proven safe, so it should be labelled "unresolved", not (b).

## 8. Automatic classification and impact of survivors

**Key sources.**
- Schuler & Zeller, "(Un-)Covering Equivalent Mutants", ICST 2010, doi:10.1109/icst.2010.30 (V-Crossref). The extended journal version, "Covering and Uncovering Equivalent Mutants", STVR 2012, doi:10.1002/stvr.1473 (V-abstract).
- Schuler, Dallmeier, Zeller, "Efficient mutation testing by checking invariant violations", ISSTA 2009, doi:10.1145/1572272.1572282 (V-Crossref; abstract read on the authors' publication page, st.cs.uni-saarland.de).

**Measured results (quoted from the STVR 2012 abstract, which I read).**
- 140 manually classified mutations across seven Java programs of 5,000–100,000 lines.
- About 45% of undetected mutants were equivalent.
- Manual classification took about 15 min per mutation.
- A coverage-change detector had a classification precision of 75% and a recall of 56%.
- The paper states coverage is "superior to the state of the art, in particular violations of dynamic invariants".

**The ISSTA 2009 paper (abstract read).** Javalanche learns dynamic invariants (Daikon-style) from the original program and checks which mutants violate them. On seven industrial-size programs, mutants that violate invariants were "significantly more likely to be detectable by a test suite", and fewer than 3% of them were equivalent. So invariant violation is a precise but incomplete non-equivalence signal. The 2012 journal paper later found coverage change to be the better signal overall.

**Applicability.**
- The "impact" idea is the direct ancestor of your expanding/restricting/equivalent classification, with your state-set comparison as a much stronger impact measure (exact within bound).
- The study's labels are equivalent vs not, i.e. what you already decide by state-set comparison, so the *measured* precision numbers do not transfer. What transfers is the design: a cheap behavioural-change signal, validated against manual labels, with precision/recall reported.
- Their finding that invariant violation is a weaker signal than coverage should lower expectations for stage 3 (mined invariants) in your pipeline.
- I did not find a paper that classifies surviving mutants in a *model checking* setting into gap vs relaxation. Neither the Cordy et al. nor the MutDafny record I checked says they do, but I did not read either paper in full.

## Synthesis table

| Technique | Decides/ranks | Automatic? | Extra input | Applicability to TLA+/TLC | Evidence | Key citation |
|---|---|---|---|---|---|---|
| Reachable-state-set comparison | equivalent / restricting / expanding | Yes | none | Already in your tool | n/a (yours) | — |
| TCE | trivial equivalence | Yes | none | Subsumed by state comparison | not read | Papadakis ICSE'15 |
| Mutant subsumption (state-set inclusion between mutants) | propagates labels | Yes | none | Direct, via fingerprints | none in this setting | Ammann ICST'14 |
| Observable projection / VIEW | relaxation (b) vs the rest | Yes | observables list | Direct with TLC VIEW | none; my proposal | — |
| Refinement vs abstract spec | (b) sound, (a) candidate | Yes | abstract spec + mapping | TLC refinement check | none in this setting | Aichernig QSIC'12 (analogy) |
| Bound escalation | removes (c) | Yes | none | Direct; costly | small-scope studies (UNVERIFIED) | Andoni 2002 |
| Property catalogue | (a) candidates | Semi (library per protocol family) | property library | Direct | none | Dwyer FMSP'98 (patterns only) |
| Mined invariants (Daikon/Endive) | (a) candidates, ranking | Yes | none | Endive supports TLA+ | invariants weaker than coverage signal in Java | Schuler & Zeller STVR'12 |
| Oracle-improvement loop | candidate assertions accepted if the original satisfies them and the mutant violates them | Yes | candidate generator | Direct, as pipeline stage 3 | not read | Jahangirova ISSTA'16 |
| Coverage-change impact | non-equivalent ranking | Yes | none | Not needed; state sets are stronger | 75% precision, 56% recall (Java) | Schuler & Zeller STVR'12 |
| Vacuity/coverage in model checking | spec holes | Yes | none | Conceptual match; symbolic | not read | Chockler CHARME'03 |
| Liveness/progress check | separates (d) | Yes | the temporal properties | TLC temporal checking | none | — |

## Recommended pipeline (cheapest first)

1. **State-set classification** (existing). Drop dead, equivalent, and restricting survivors.
2. **Subsumption grouping.** Build the state-set inclusion graph among expanding survivors and triage only the maximal ones first; propagate the verdict downward as a *default suggestion* (unsound, so mark it "inferred"). Backing: Ammann ICST'14, Kurtz FSE'16.
3. **Observable-projection filter.** Project onto an observables list. If the projection of M's states ⊆ the original's, label "likely (b), ghost/internal only".
4. **Bound escalation.** Re-run survivors at larger bounds. If an invariant kills a mutant, it is (c). Backing: small-scope work (UNVERIFIED), used empirically.
5. **Refinement check** against an abstract spec, if one exists. Failure = strong (a) candidate; pass = (b).
6. **Candidate-invariant oracle.** Use the catalogue and the Endive/Daikon-style mined invariants (inductive, observable-only), accepted only if they hold on the original. Rank mutants by the number and importance of violated invariants. Backing: Jahangirova ISSTA'16 loop, Ernst ICSE'99, Endive.
7. **Temporal/liveness check** for (d).
8. **Residual** goes to a human or LLM, sorted by the combined score.

**Evaluation design on the ~380 labelled survivors.**
- Treat (a) as the positive class. Report per-stage precision, recall, and F1 for "flags (a)" and "flags (b)".
- Report stages cumulatively (ablation) and standalone.
- Report the fraction of survivors left for the human, and the proportion of (a) mutants lost by an early filter (the cost of a false (b) label). That cost matters most.
- Use stratified cross-validation by *spec*, not random, because mutants of the same spec correlate. Leave-one-spec-out is better.
- Rank-quality metrics: precision@k and AUC for the ranked output (stage 6 score).
- Check the sensitivity of the observables list by perturbing it, and compare mined versus catalogue invariants.
- Baseline: the LLM labeller, plus a random order.
- Mirror Schuler & Zeller's reporting (precision/recall against manual labels) so the results are comparable.

## Novelty notes

We found no prior work that does any of the following for TLA+/TLC or similar specification-mutation tools. Treat each as "not found in a limited search":
- Classifying surviving behavioural mutants by state-set comparison into restricting/expanding.
- Using observable projection or refinement checks to auto-label safe relaxations.
- Using TLC-mined or Endive-mined invariants as an oracle for mutant triage.
- Subsumption-graph propagation of labels over state-set inclusion.
- Bound escalation as an explicit (c) detector.
- A reusable library of replication/consensus state-invariants used for mutation triage.

Caveats: I did not read the Cordy et al. or MutDafny papers in full, so overlap is possible. Search also a Event-B/ProB and Alloy mutation literature before claiming novelty.

## Reference list with verification status

| # | Reference | ID | Status |
|---|---|---|---|
| 1 | Papadakis, Jia, Harman, Le Traon. Trivial Compiler Equivalence. ICSE 2015 | 10.1109/icse.2015.103 | V-Crossref |
| 2 | Kintis, Papadakis, Jia, Malevris et al. Detecting Trivial Mutant Equivalences via Compiler Optimisations. TSE 2018 | 10.1109/tse.2017.2684805 | V-Crossref |
| 3 | Madeyski, Orzeszyna, Torkar, Jozala. Overcoming the Equivalent Mutant Problem. TSE 2014 | 10.1109/tse.2013.44 | V-Crossref |
| 4 | Polo, Piattini, García-Rodríguez. Second-order mutants. STVR 2008 | 10.1002/stvr.392 | V-Crossref |
| 5 | Ammann, Delamaro, Offutt. Theoretical Minimal Sets of Mutants. ICST 2014 | 10.1109/icst.2014.13 | V-Crossref |
| 6 | Kurtz et al. Mutant Subsumption Graphs. ICSTW 2014 | 10.1109/icstw.2014.20 | V-Crossref |
| 7 | Kurtz et al. Selective mutation with dominator mutants. FSE 2016 | 10.1145/2950290.2950322 | V-Crossref |
| 8 | Just, Kapfhammer, Schweiggert. Redundant Mutants. ICST 2012 | 10.1109/icst.2012.162 | V-Crossref |
| 9 | Papadakis et al. Threats to validity of mutation-based test assessment. ISSTA 2016 | 10.1145/2931037.2931040 | V-Crossref |
| 10 | Papadakis, Chekam, Le Traon. Mutant Quality Indicators. ICSTW 2018 | 10.1109/icstw.2018.00025 | V-Crossref |
| 11 | Gopinath, Jensen, Groce. Theory of Composite Faults. ICST 2017 | 10.1109/icst.2017.12 | V-Crossref |
| 12 | Papadakis et al. Mutation Testing Advances. Adv. Comput. 2019 | 10.1016/bs.adcom.2018.03.015 | V-Crossref |
| 13 | Petrović, Ivanković. State of mutation testing at Google. ICSE-SEIP 2018 | 10.1145/3183519.3183521 | V-Crossref |
| 14 | Petrović et al. Industrial Application of Mutation Testing. ICSTW 2018 | 10.1109/icstw.2018.00027 | V-Crossref |
| 15 | Petrović et al. Does Mutation Testing Improve Testing Practices? ICSE 2021 | 10.1109/icse43902.2021.00087 | V-Crossref |
| 16 | Petrović et al. Practical Mutation Testing at Scale. TSE 2022 | 10.1109/tse.2021.3107634 | V-Crossref |
| 17 | Zhang et al. Predictive Mutation Testing. ISSTA 2016 | 10.1145/2931037.2931038 | V-Crossref |
| 18 | Jahangirova, Clark, Harman, Tonella. Test Oracle Assessment and Improvement. ISSTA 2016 | 10.1145/2931037.2931062 | V-Crossref |
| 19 | Fraser, Zeller. Mutation-driven generation of unit tests and oracles. ISSTA 2010 | 10.1145/1831708.1831728 | V-Crossref |
| 20 | Just et al. Are mutants a valid substitute for real faults? FSE 2014 | 10.1145/2635868.2635929 | V-Crossref |
| 21 | Papadakis et al. Are mutation scores correlated with real fault detection? ICSE 2018 | 10.1145/3180155.3180183 | V-Crossref |
| 22 | Chekam et al. Mutation, statement and branch coverage fault revelation. ICSE 2017 | 10.1109/icse.2017.61 | V-Crossref |
| 23 | Schuler, Zeller. (Un-)Covering Equivalent Mutants. ICST 2010 | 10.1109/icst.2010.30 | V-Crossref |
| 24 | Schuler, Zeller. Covering and Uncovering Equivalent Mutants. STVR 2012 | 10.1002/stvr.1473 | V-abstract |
| 25 | Schuler, Dallmeier, Zeller. Efficient mutation testing by checking invariant violations. ISSTA 2009 | 10.1145/1572272.1572282 | V-Crossref; abstract read (authors' page) |
| 26 | Beer et al. Efficient detection of vacuity in ACTL formulas. CAV 1997 | 10.1007/3-540-63166-6_28 | V-Crossref |
| 27 | Kupferman, Vardi. Vacuity detection in temporal model checking. STTT 2003 | 10.1007/s100090100062 | V-Crossref |
| 28 | Chockler, Kupferman, Vardi. Coverage Metrics for Formal Verification. CHARME 2003 | 10.1007/978-3-540-39724-3_11 | V-Crossref |
| 29 | Hoskote et al. Coverage estimation for symbolic model checking. DAC 1999 | — | UNVERIFIED |
| 30 | Black, Okun, Yesha. Mutation operators for specifications. ASE 2000 | 10.1109/ase.2000.873653 | V-Crossref |
| 31 | Black, Okun, Yesha. Mutation of Model Checker Specifications. 2001 | 10.1007/978-1-4757-5939-6_5 | V-Crossref |
| 32 | Ammann, Black, Majurski. Using Model Checking to Generate Tests from Specifications. NIST IR 6166, 1998 | 10.6028/nist.ir.6166 | V-Crossref |
| 33 | Fraser, Wotawa. Model-Checkers for Mutation-Based Test-Case Generation. ICSEA 2006 | 10.1109/icsea.2006.261272 | V-Crossref |
| 34 | Cordy et al. Strengthening Formal Specifications with Mutation Model Checking. ESEC/FSE 2023 | 10.1145/3611643.3613080 | V-Crossref; not read |
| 35 | Amaral, Mendes, Campos. MutDafny. ICSE 2026 | arXiv:2511.15403; 10.1145/3744916.3787816 | V-arXiv, V-Crossref; not read |
| 36 | Wang, Sullivan, Khurshid. MuAlloy. ICSE 2018 | 10.1145/3183440.3183488 | V-Crossref |
| 37 | Aichernig, Jöbstl. Efficient Refinement Checking for Model-Based Mutation Testing. QSIC 2012 | 10.1109/qsic.2012.58 | V-Crossref |
| 38 | Aichernig, Lorber, Ničković. Time for Mutants. TAP 2013 | 10.1007/978-3-642-38916-0_2 | V-Crossref |
| 39 | Ernst et al. Dynamically discovering likely program invariants. ICSE 1999 | 10.1145/302405.302467 | V-Crossref |
| 40 | Ma et al. I4. SOSP 2019 | 10.1145/3341301.3359651 | V-Crossref |
| 41 | Schultz, Dardik, Tripakis. Plain and Simple Inductive Invariant Inference in TLA+ (Endive). FMCAD 2022 | arXiv:2205.06360 | V-arXiv |
| 42 | Schultz, Dardik, Tripakis. Verification of a distributed dynamic reconfiguration protocol. CPP 2022 | 10.1145/3497775.3503688 | V-Crossref |
| 43 | Goel, Sakallah. On Symmetry and Quantification: A New Approach to Verify Distributed Protocols (IC3PO). NFM 2021, LNCS | 10.1007/978-3-030-76384-8_9 | V-Crossref |
| 43b | Goel, Merz, Sakallah. Towards an Automatic Proof of the Bakery Algorithm. 2023 | 10.1007/978-3-031-35355-0_2 | V-Crossref |
| 44 | Yao et al. DistAI: Data-Driven Automated Invariant Learning for Distributed Protocols. OSDI 2021 | usenix.org/conference/osdi21/presentation/yao | V-USENIX page (title, venue) |
| 44b | Hance et al. Finding Invariants of Distributed Systems: It's a Small (Enough) World After All (SWISS). NSDI 2021 | usenix.org/conference/nsdi21/presentation/hance | V-USENIX page (title, venue) |
| 44c | Yao et al. DuoAI: Fast, Automated Inference of Inductive Invariants for Verifying Distributed Protocols. OSDI 2022 | usenix.org/conference/osdi22/presentation/yao | V-USENIX page (title, venue) |
| 45 | Cao, Wu, Yao, Wei. I3DP. SOSP 2026 | 10.1145/3830418.3843876; arXiv:2605.24619 (same group, record matched) | V-Crossref/V-arXiv; not read |
| 46 | Dwyer, Avrunin, Corbett. Property specification patterns. FMSP 1998 | 10.1145/298595.298598 | V-Crossref (ICSE 1999 version UNVERIFIED) |
| 47 | Emerson, Namjoshi. Reasoning about rings. POPL 1995 | 10.1145/199448.199468 | V-Crossref |
| 48 | Emerson, Kahlon. Reducing Model Checking of the Many to the Few. CADE 2000 | 10.1007/10721959_19 | V-Crossref |
| 49 | Andoni et al. Evaluating the small scope hypothesis. MIT-LCS-TR-842, 2002 | — | UNVERIFIED |
| 50 | Jackson, *Software Abstractions*; Abadi & Lamport, Refinement mappings; Ongaro & Ousterhout, Raft | — | UNVERIFIED |

**Gaps in this survey.**
- I did not read any full text, apart from abstracts.
- I did not verify Apalache or TLC documentation.
- I did not search ProB, Event-B, or Alloy-specific mutation survivor handling beyond the entries above.
- Any claim marked "not read" needs a read of the paper before you cite results from it.