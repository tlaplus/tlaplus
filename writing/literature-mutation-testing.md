# Literature notes: mutation-testing evaluation practice and specification mutation

> Research-agent report, 2026-11-02 (copied from the session that produced it). Citations were checked against Crossref; ✔ = abstract also read, ✘ = not verified. Treat ✘ items as unverified until checked.

I checked every citation below against Crossref by title and authors. For the key claims I also read the abstract through OpenAlex or Semantic Scholar, and ✔ marks those. Ones I couldn't verify are marked ✘. I also found TLC's coverage feature in the vendored `tlatools/` source and read its documentation.

## 1. Summary

- **What reviewers will look for.** Raw mutation scores are inflated by duplicate, subsumed and equivalent mutants. So the literature expects:
  - deduplication (TCE-style);
  - a subsuming (minimal) mutant score;
  - equivalent mutants estimated by manual sampling with inter-rater agreement;
  - stillborn mutants excluded and reported separately;
  - inconclusive outcomes (timeouts) reported separately;
  - per-subject and per-operator reporting with effect sizes;
  - and either evidence linking mutants to real faults, or an explicit threat paragraph saying it is missing.
- **Our behaviour-restricting survivors (category a) aren't really a weak-oracle problem.** If a mutant's Init/Next are stronger than the original's and there is no fairness, its behaviours are a subset of the original's. Every linear-time property the original satisfies then also holds on the mutant, so no invariant can ever kill it.
  - The model-checking literature handles this with sanity checks, vacuity and coverage, not with the mutation score.
  - TLC deadlock checking, liveness under fairness, reachability witnesses, a reverse refinement check, and TLC `-coverage` are all ways to detect these mutants.
- **Our ERROR rate (~50-60%) is far outside program-mutation norms** and must be split up:
  - parse/level errors are stillborn (PIT's "non viable");
  - TLC runtime evaluation errors are behavioural divergences, which some conventions count as kills.

  Report both conventions.

### Corrections to the brief (checked against Crossref)
- **ISSTA 2016 "Threats to the validity…"**: the authors are **Papadakis, Henard, Harman, Jia, Le Traon**, not Kintis or Zhang.
- **Chekam et al.** is **ICSE 2017**, not ESEC/FSE 2017.
- **ICSE 2018 "Are mutation scores correlated…"**: the authors are **Papadakis, Shin, Yoo, Bae**.
- **Petrović et al., "Practical Mutation Testing at Scale: A view from Google"**: TSE 48(10), Oct **2022** (online 2021). Authors are Petrović, Ivanković, Fraser, Just.
- **Arcuri & Briand, STVR version**: titled "A Hitchhiker's guide to statistical tests for assessing randomized algorithms in software engineering" (online 2012, STVR 2014).
- **Beer et al., FMSD 2001 title**: "Efficient Detection of Vacuity in **Temporal Model Checking**". The CAV 1997 paper is "…in ACTL formulas".
- **Kupferman & Vardi**: CHARME 1999, journal version STTT **2003**.
- **"Laurent et al."**: the verifiable paper is ICSTW 2022, "Re-visiting the coupling between mutants and real faults with Defects4J 2.0".

## 2. Verified literature by topic

### 2.1 Surveys and guidelines
- ✔ Jia, Harman. "An Analysis and Survey of the Development of Mutation Testing." IEEE TSE 37(5), 2011. https://doi.org/10.1109/TSE.2010.62
- ✔ Papadakis, Kintis, Zhang, Jia, Le Traon, Harman. "Mutation Testing Advances: An Analysis and Survey." Advances in Computers 112, 2019. https://doi.org/10.1016/bs.adcom.2018.03.015
  - The abstract (via Semantic Scholar) says it "collects advices on best practices related to the use of mutation in empirical studies… a 'mini-handbook'-style roadmap for… mutation testing as experimental methodology."
  - Open-access PDF: https://orbilu.uni.lu/bitstream/10993/31612/1/survey.pdf. The PDF wouldn't parse, so I couldn't quote that section verbatim.
- ✔ Ralph et al. "Empirical Standards for Software Engineering Research" (ACM SIGSOFT), arXiv:2010.03525. This is the general reporting checklist; I found no mutation-specific checklist besides the Papadakis survey.
- ✔ Wohlin et al. *Experimentation in Software Engineering*, Springer 2012. https://doi.org/10.1007/978-3-642-29044-2 (2nd ed. 2024: 10.1007/978-3-662-69306-3). This is the standard threats-to-validity taxonomy.
- ✔ DeMillo, Lipton, Sayward. "Hints on Test Data Selection." IEEE Computer, 1978. https://doi.org/10.1109/C-M.1978.218136

### 2.2 Threats: subsumption, redundancy, sampling
- ✔ Papadakis, Henard, Harman, Jia, Le Traon. "Threats to the validity of mutation-based test assessment." ISSTA 2016, pp. 354–365. https://doi.org/10.1145/2931037.2931040
  - Abstract: mixing subsuming and subsumed mutants causes Type I errors "approximately 62% of the time."
  - Of recent ICSE/FSE/ISSTA-type papers using mutation-based assessment, "68% are vulnerable."
- ✔ Ammann, Delamaro, Offutt. "Establishing Theoretical Minimal Sets of Mutants." ICST 2014. https://doi.org/10.1109/ICST.2014.13. Abstract: redundant mutants "can inflate the mutation score"; it gives the theoretical basis for minimal (subsuming) sets.
- ✔ Kurtz, Ammann, Delamaro, Offutt, Deng. "Mutant Subsumption Graphs." ICSTW 2014. https://doi.org/10.1109/ICSTW.2014.20
- ✔ Kurtz, Ammann, Offutt. "Static analysis of mutant subsumption." ICSTW 2015. https://doi.org/10.1109/ICSTW.2015.7107454
- ✔ Kurtz, Ammann, Offutt, Kurtz. "Are We There Yet? How Redundant and Equivalent Mutants Affect Determination of Test Completeness." ICSTW 2016. https://doi.org/10.1109/ICSTW.2016.41
- ✔ Kintis, Papadakis, Malevris. "Evaluating Mutation Testing Alternatives: A Collateral Experiment." APSEC 2010. https://doi.org/10.1109/APSEC.2010.42
  - Abstract: "only a small portion of a set of mutants needs to be targeted… the rest can be killed collaterally."
  - This is the "disjoint mutants" paper. That term is from my memory of the paper, not the abstract.
- ✔ Gopinath, Alipour, Ahmed, Jensen, Groce. "How hard does mutation analysis have to be, anyway?" ISSRE 2015. https://doi.org/10.1109/ISSRE.2015.7381815. Abstract: "a small constant sample of mutants yields statistically similar results to running a full mutation analysis, regardless of the size of the program."
- ✔ Gopinath et al. "On the limits of mutation reduction strategies." ICSE 2016. https://doi.org/10.1145/2884781.2884787
- ✔ Gopinath et al. "Mutation Reduction Strategies Considered Harmful." IEEE Trans. Reliability 66(3), 2017. https://doi.org/10.1109/TR.2017.2705662
- ✔ Gopinath et al. "Does choice of mutation tool matter?" Software Quality Journal, 2016/17. https://doi.org/10.1007/s11219-016-9317-7. This is a threat when comparing against other tools or operator sets.

### 2.3 Equivalent and duplicate mutants
- ✔ Papadakis, Jia, Harman, Le Traon. "Trivial Compiler Equivalence…" ICSE 2015. https://doi.org/10.1109/ICSE.2015.103. Abstract: TCE discards "more than 7% and 21% of all the mutants as being equivalent and duplicated," and detects "approximately 30% of all the existing equivalent mutants."
- ✔ Kintis, Papadakis, Jia, Malevris, Le Traon, Harman. "Detecting Trivial Mutant Equivalences via Compiler Optimisations." IEEE TSE 44(4), 2018. https://doi.org/10.1109/TSE.2017.2684805
- ✔ Madeyski, Orzeszyna, Torkar, Józala. "Overcoming the Equivalent Mutant Problem: A Systematic Literature Review and a Comparative Experiment of Second Order Mutation." IEEE TSE 40(1), 2014. https://doi.org/10.1109/TSE.2013.44
- ✔ Yao, Harman, Jia. "A study of equivalent and stubborn mutation operators using human analysis of equivalence." ICSE 2014. https://doi.org/10.1145/2568225.2568265. This is the precedent for manual equivalence labelling.
- ✔ Schuler, Zeller. "Covering and Uncovering Equivalent Mutants." STVR 2013 (online 2012). https://doi.org/10.1002/stvr.1473 (ICST 2010 version: 10.1109/ICST.2010.30). The "≈15 min per mutant" manual-classification cost is from my memory; it is not in the abstract I saw.
- ✔ Cohen. "A Coefficient of Agreement for Nominal Scales." Educ. Psychol. Meas., 1960. https://doi.org/10.1177/001316446002000104
- ✔ Landis, Koch. "The Measurement of Observer Agreement for Categorical Data." Biometrics, 1977. https://doi.org/10.2307/2529310

### 2.4 Mutants vs. real faults
- ✔ Just, Jalali, Inozemtseva, Ernst, Holmes, Fraser. "Are mutants a valid substitute for real faults in software testing?" FSE 2014. https://doi.org/10.1145/2635868.2635929. Abstract: 357 real faults in 5 applications; "statistically significant correlation between mutant detection and real fault detection, independently of code coverage"; the paper also reports "inherent limitations."
- ✔ Papadakis, Shin, Yoo, Bae. "Are mutation scores correlated with real fault detection?" ICSE 2018. https://doi.org/10.1145/3180155.3180183. Abstract: correlations are "confounding effects of the test suite size… weak when controlling for test suite size." Mutants still "provide good guidance."
- ✔ Chekam, Papadakis, Le Traon, Harman. "An Empirical Study on Mutation, Statement and Branch Coverage Fault Revelation That Avoids the Unreliable Clean Program Assumption." **ICSE 2017**. https://doi.org/10.1109/ICSE.2017.61. Abstract: strong mutation has the highest fault revelation, but only "once relatively high levels of coverage are attained."
- ✔ Gopinath, Jensen, Groce. "Mutations: How Close are they to Real Faults?" ISSRE 2014. https://doi.org/10.1109/ISSRE.2014.40. Abstract: a typical fault fix touches "about three to four tokens" and is "seldom equivalent to any traditional mutation operator."
- ✔ Laurent, Gaffney, Ventresque. "Re-visiting the coupling between mutants and real faults with Defects4J 2.0." ICSTW 2022. https://doi.org/10.1109/ICSTW55395.2022.00042
- ✔ Offutt. "Investigations of the software testing coupling effect." ACM TOSEM 1(1), 1992. https://doi.org/10.1145/125489.125473
- ✔ Andrews, Briand, Labiche. "Is mutation an appropriate tool for testing experiments?" ICSE 2005. https://doi.org/10.1145/1062455.1062530
- ✔ Inozemtseva, Holmes. "Coverage is not strongly correlated with test suite effectiveness." ICSE 2014. https://doi.org/10.1145/2568225.2568271
- ✔ Zhang, Mesbah. "Assertions are strongly correlated with test suite effectiveness." ESEC/FSE 2015. https://doi.org/10.1145/2786805.2786858. Our invariants play the role of assertions, so this is the oracle-strength analogue.

### 2.5 Selective mutation and operator sufficiency
- ✔ Offutt, Lee, Rothermel, Untch, Zapf. "An experimental determination of sufficient mutant operators." ACM TOSEM 5(2), 1996. https://doi.org/10.1145/227607.227610
- ✔ Siami Namin, Andrews, Murdoch. "Sufficient mutation operators for measuring test effectiveness." ICSE 2008. https://doi.org/10.1145/1368088.1368136
- ✔ Zhang, Hou, Hu, Xie, Mei. "Is operator-based mutant selection superior to random mutant selection?" ICSE 2010. https://doi.org/10.1145/1806799.1806863. Abstract: operator-based selection "is not superior to random mutant selection."
- ✔ L. Zhang, Gligoric, Marinov, Khurshid. "Operator-based and random mutant selection: Better together." ASE 2013. https://doi.org/10.1109/ASE.2013.6693070

### 2.6 Stillborn, unproductive and timeout mutants; industrial practice
- ✔ Petrović, Ivanković. "State of mutation testing at Google." ICSE-SEIP 2018. https://doi.org/10.1145/3183519.3183521. Abstract: lines determined to be uninteresting are dubbed "**arid** lines" and get no mutants.
- ✔ Petrović, Ivanković, Kurtz, Ammann, Just. "An Industrial Application of Mutation Testing: Lessons, Challenges, and Research Directions." ICSTW 2018. https://doi.org/10.1109/ICSTW.2018.00027
- ✔ Petrović, Ivanković, Fraser, Just. "Practical Mutation Testing at Scale: A view from Google." IEEE TSE 48(10), 2022. https://doi.org/10.1109/TSE.2021.3107634. Abstract: mutants are filtered to remove those "likely to be irrelevant to developers," and operators are selected by historical performance.
- ✔ PIT outcome taxonomy (https://pitest.org/quickstart/basic_concepts/): Killed / Survived / **No coverage** / **Non viable** / **Timed Out** / Memory error / Run error.
  - "Non viable": the mutant "could not be loaded by the JVM." This maps to our parse/level ERROR.
  - "No coverage": no test exercises the mutated line. This maps to our dead-code survivors (c).
  - Whether PIT's score counts timeouts as kills: ✘ I didn't verify this from PIT docs.
- ✔ Shi, Bell, Marinov. "Mitigating the effects of flaky tests on mutation testing." ISSTA 2019. https://doi.org/10.1145/3293882.3330568
- ✘ I didn't verify a specific "type-aware mutation" paper. Cite one only after checking it yourself.

### 2.7 Statistics
- ✔ Arcuri, Briand. "A practical guide for using statistical tests to assess randomized algorithms in software engineering." ICSE 2011. https://doi.org/10.1145/1985793.1985795
- ✔ Arcuri, Briand. "A Hitchhiker's guide to statistical tests…" STVR, online 2012. https://doi.org/10.1002/stvr.1486
- ✔ Vargha, Delaney. "A Critique and Improvement of the CL Common Language Effect Size Statistics of McGraw and Wong." J. Educ. Behav. Stat. 25(2), 2000. https://doi.org/10.3102/10769986025002101

### 2.8 Specification mutation and model checking (most relevant)
- ✔ Budd, Gopal. "Program testing by specification mutation." Computer Languages 10(1), 1985. https://doi.org/10.1016/0096-0551(85)90011-6
- ✔ Ammann, Black, Majurski. "Using model checking to generate tests from specifications." ICFEM 1998. https://doi.org/10.1109/ICFEM.1998.730569
- ✔ Ammann, Black. "A specification-based coverage metric to evaluate test sets." HASE 1999. https://doi.org/10.1109/HASE.1999.809499
- ✔ Black, Okun, Yesha. "Mutation operators for specifications." ASE 2000. https://doi.org/10.1109/ASE.2000.873653. Abstract: gives operator sets, relationships between the fault classes they detect, and a recommended reduced operator set.
- ✔ Black, Okun, Yesha. "Mutation of Model Checker Specifications for Test Generation and Evaluation." *Mutation Testing for the New Century*, 2001. https://doi.org/10.1007/978-1-4757-5939-6_5
- ✔ Okun, Black, Yesha. "Comparison of fault classes in specification-based testing." IST 46(8), 2004. https://doi.org/10.1016/j.infsof.2003.10.003
- ✔ Fraser, Wotawa. "Mutant Minimization for Model-Checker Based Test-Case Generation." TAICPART-MUTATION 2007. https://doi.org/10.1109/TAICPART.2007.4344120. Abstract: equivalent spec mutants yield no tests, and "many different mutants lead to identical or subsumed test-cases."
- ✔ Fraser, Wotawa. "Using model-checkers to generate and analyze property relevant test-cases." Software Quality Journal 16, 2008 (online 2007). https://doi.org/10.1007/s11219-007-9031-6
- ✔ Fraser, Wotawa, Ammann. "Testing with model checkers: a survey." STVR 19(3), 2009 (online 2008). https://doi.org/10.1002/stvr.402
- ✔ Hoskote, Kam, Ho, Zhao. "Coverage estimation for symbolic model checking." DAC 1999. https://doi.org/10.1145/309847.309936. Abstract: "a bug can still escape detection if the erroneous behavior does not violate any verified property." The metric estimates the "completeness" of the verified property set.
- ✔ Chockler, Kupferman, Vardi. "Coverage Metrics for Temporal Logic Model Checking." TACAS 2001, https://doi.org/10.1007/3-540-45319-9_36. FMSD 28(3), 2006, https://doi.org/10.1007/s10703-006-0001-6
- ✔ Chockler, Kupferman, Kurshan, Vardi. "A Practical Approach to Coverage in Model Checking." CAV 2001. https://doi.org/10.1007/3-540-44585-4_7
- ✔ Chockler, Kupferman, Vardi. "Coverage Metrics for Formal Verification." CHARME 2003, https://doi.org/10.1007/978-3-540-39724-3_11. STTT 8, 2006, https://doi.org/10.1007/s10009-004-0175-4
  - I couldn't get abstracts for these three Chockler papers. From memory: coverage is defined by mutating the model (e.g., flipping a variable in a state) and checking whether the property then fails.
- ✔ Beer, Ben-David, Eisner, Rodeh. "Efficient detection of vacuity in ACTL formulas." CAV 1997, https://doi.org/10.1007/3-540-63166-6_28. "…in Temporal Model Checking." FMSD 18(2), 2001, https://doi.org/10.1023/A:1008779610539
- ✔ Kupferman, Vardi. "Vacuity Detection in Temporal Model Checking." CHARME 1999, https://doi.org/10.1007/3-540-48153-2_8. STTT 4(2), 2003, https://doi.org/10.1007/s100090100062
- ✔ Kupferman. "Sanity Checks in Formal Verification." CONCUR 2006. https://doi.org/10.1007/11817949_3
- ✔ Ball, Kupferman. "Vacuity in Testing." TAP 2008. https://doi.org/10.1007/978-3-540-79124-9_2
- ✔ Fisman, Kupferman, Sheinvald-Faragy, Vardi. "A Framework for Inherent Vacuity." HVC 2008 (LNCS 2009). https://doi.org/10.1007/978-3-642-01702-5_7
- ✔ Alpern, Schneider. "Defining liveness." IPL 21(4), 1985. https://doi.org/10.1016/0020-0190(85)90056-0
- **Alloy:**
  - ✔ Wang, Sullivan, Khurshid. "MuAlloy: a mutation testing framework for Alloy." ICSE 2018 Companion. https://doi.org/10.1145/3183440.3183488. Abstract: it includes "equivalent mutant checking" done with the Alloy analyzer itself, which is a precedent for solver-based bounded equivalence.
  - ✔ Sullivan, Wang, Khurshid. "AUnit: A Test Automation Tool for Alloy." ICST 2018. https://doi.org/10.1109/ICST.2018.00047
  - ✔ Wang, Sullivan, Khurshid. "Automated model repair for Alloy." ASE 2018. https://doi.org/10.1145/3238147.3238162
  - ✔ "ARepair: A Repair Framework for Alloy." ICSE-Companion 2019. https://doi.org/10.1109/ICSE-Companion.2019.00049
  - ✔ Macedo, Cunha et al. "Experiences on teaching Alloy with an automated assessment platform." SCP 2021, https://doi.org/10.1016/j.scico.2021.102690 (ABZ 2020 version: 10.1007/978-3-030-48077-6_5). This is the Alloy4Fun real-fault dataset.
- **TLA+:**
  - ✔ Kuppe, Lamport, Ricketts. "The TLA+ Toolbox." F-IDE 2019, EPTCS 310. https://doi.org/10.4204/EPTCS.310.6
  - ✔ Cirstea, Kuppe, Loillier, Merz. "Validating Traces of Distributed Programs Against TLA+ Specifications." SEFM 2024. https://doi.org/10.1007/978-3-031-77382-2_8
  - ✔ Merz. "Validating Traces of Distributed Programs against High-Level Specifications." EPTCS 399, 2024. https://doi.org/10.4204/EPTCS.399.2
- **TLC coverage:**
  - `-coverage minutes` is defined at `tlatools/org.lamport.tlatools/src/tlc2/TLC.java:283-285` and `:1746-1748`. Output messages are at `tlc2/output/MP.java:1300-1333`.
  - The docs (https://explain.tlapl.us/module-coverage-statistics) say each action reports `evaluations:distinct-new-states` (e.g., `Dec … 0:9`) and every sub-expression gets an evaluation count. So zero counts directly expose dead definitions and never-enabled or unproductive actions.

### 2.9 Small scope
- ✔ Jackson, Damon. "Elements of style: analyzing a software design feature with a counterexample detector." IEEE TSE 22(7), 1996. https://doi.org/10.1109/32.538605. ISSTA'96 version: 10.1145/226295.226322.
- ✔ Jackson. "Alloy: a language and tool for exploring software designs." CACM 62(9), 2019. https://doi.org/10.1145/3338843

## 3. Why behaviour-restricting survivors (category a) need separate treatment

The inclusion argument below is my own derivation, using standard linear-time semantics (Alpern & Schneider 1985).

1. Let Spec = Init ∧ □[Next]_v with no fairness. Suppose a mutant has Init′ ⇒ Init and Next′ ⇒ Next, e.g. a strengthened guard or a disabled disjunct.
2. Then every behaviour of the mutant is a behaviour of the original. If the original satisfies a property P, so does the mutant, for every P, safety or liveness. The mutant is therefore unkillable by any invariant **by construction**. It is not equivalent; the oracle is simply blind to it.
3. This is exactly the escape described by Hoskote et al. 1999 and the motivation for the coverage, vacuity and sanity-check line of work (Chockler/Kupferman/Vardi; Beer et al.; Kupferman 2006).

Detectors that do apply:
- **TLC deadlock checking.** It is not a TLA property, so it falls outside the inclusion argument.
- **Liveness under fairness.** With WF/SF, behaviour inclusion breaks.
- **Reachability / non-vacuity witnesses.** Check "sanity invariants" ¬Goal that are expected to *fail* (Kupferman 2006; Beer et al. witness formulas).
- **A reverse refinement check.** Check Spec_orig ⇒ Spec_mut in TLC.
- **TLC `-coverage`.** Look for actions or sub-expressions whose count dropped to 0 relative to the original.

So report category (a) as "outside the safety oracle's reach", not as killed or as weak-oracle survivors. Reviewers are more likely to accept that than a score depressed by it.

## 4. Evaluation methodology checklist (TLA+/TLC)

**A. Outcome taxonomy and denominators**
1. **Split ERROR into three classes.**
   - (i) SANY parse/level errors = stillborn. Exclude them from all scores and report the count per operator. (PIT "Non viable"; Jia & Harman 2011.)
   - (ii) Config/ASSUME/startup failures. Report separately.
   - (iii) Runtime evaluation errors during exploration. Report two scores: a strict one (only invariant/property violations count as kills) and a lenient one (runtime errors count too, as a crash-kill analogue; PIT reports "Run error" separately).
   - Explain why ERROR is 50-60%, and try to reduce it with typing-guided operator applicability. Precedent: Google's arid-node and irrelevant-mutant filtering (Petrović & Ivanković 2018; Petrović et al. 2022).
   - Note: our current pipeline already uses the strict convention ("eval/config/parse errors = ERROR"; `EXPERIMENTS.md:838`).
2. **TIMEOUT is no verdict, not a kill.**
   - With K killed, S survived and T timeouts, report the bounds [K/(K+S+T), (K+T)/(K+S+T)].
   - Re-run timeouts with a larger budget and report the sensitivity.
   - We currently exclude T from the denominator (`EXPERIMENTS.md:9,358-366`). Add the bounds.
   - Precedent: PIT's "Timed Out" status; Shi et al. 2019 on nondeterministic outcomes.
3. **Exclude dead-code mutants (c)** from the covered score, or report them as "no coverage". Detect them with TLC `-coverage` zero counts or definition reachability (PIT "No coverage"; Google arid nodes). Our E6 pre-filter already removes 150 provably-dead sites (`EXPERIMENTS.md:481-521`).

**B. Report a ladder of scores, per subject and per operator**
4. Raw score → after removing stillborn → after removing dead code → after deduplication (TCE analogue) → equivalent-adjusted → **subsuming (minimal) score**.
   - Sources: Papadakis et al. ISSTA 2016; Ammann et al. ICST 2014; Kurtz et al. 2014/2016; Kintis et al. 2010.
   - We already compute dynamic subsumption (`DECISIONS.md:3-15`; E8 at `EXPERIMENTS.md:653-685`).
   - Dynamic subsumption needs a kill matrix over several "tests". Use each invariant/property separately as a test so the kill vectors are meaningful.
5. **Deduplicate.** Use a "trivial model-checker equivalence" filter: identical normalised ASTs after constant folding, or identical reachable state graphs/fingerprints (TLC `-dump`) compared with the original and with other mutants. This is our adaptation of TCE (Papadakis et al. 2015; Kintis et al. 2018), with precedent in Fraser & Wotawa 2007. Report how many it removes.

**C. Classifying survivors**
6. **Automatic bounded classification** before any manual work, modelled on MuAlloy's analyzer-based equivalence check (Wang et al. 2018). Check refinement both ways in TLC:
   - Mut ⇒ Orig only: behaviour-restricting (a).
   - Both directions hold: bounded-equivalent (b′).
   - Otherwise: an oracle-gap candidate (e).

   Then re-check (b′) at a larger bound to separate true equivalence from small-scope-hidden mutants (d). This procedure is my proposal; I found no published precedent for TLA+.
7. **Manual sampling of the rest.**
   - Draw a stratified random sample per operator. ~385 gives ±5% at 95% for large populations; apply a finite-population correction.
   - Two raters label independently. Report Cohen's κ (interpret via Landis & Koch 1977), Wilson confidence intervals for the equivalent rate, and the equivalent-adjusted score with its CI.
   - Precedents: Yao et al. 2014; Schuler & Zeller 2013; Madeyski et al. 2014.
8. **Report the survivor taxonomy (a)-(e)** with counts per subject, and state that categories (a) and (d) are oracle- or bound-limited by construction. Back this with the sanity-check, vacuity and coverage literature (Section 3).

**D. Operators and sampling**
9. If everything can be run, run all mutants. Otherwise use random or stratified sampling and report its size; random is not worse than operator-based selection (Zhang et al. 2010; Gopinath et al. 2015/2016/2017).
10. Report per-operator generated / stillborn / killed / survived / equivalent counts and subsumption share. Relate the operators to Black, Okun & Yesha 2000 and Okun et al. 2004.

**E. Validity against real faults**
11. **Build a real-fault set.** Use bug-fix commits in public TLA+ specs (e.g., the tlaplus/Examples history, published spec errata), and seeded faults from other people if needed.
    - Measure coupling the way Just et al. 2014 did: is each real fault detected by the invariants that kill its coupled mutants? (Also Laurent et al. 2022.)
    - Gopinath et al. 2014 found real fixes touch ~3-4 tokens, so add a higher-order threat note.
    - Alloy precedent: Alloy4Fun and ARepair.
12. **Show the score tracks oracle strength while controlling size.** Our invariant-strengthening ladder (E1) plays the role of test suites. Control for the number of invariants and the state-space size, since Papadakis et al. 2018 found a size confound and Inozemtseva & Holmes 2014 found coverage weakly correlated with effectiveness once size is controlled.

**F. Statistics**
13. Report each subject separately as well as aggregates (Arcuri & Briand 2011/2014).
    - Paired comparisons across subjects: Wilcoxon signed-rank. Unpaired: Mann-Whitney U plus Vargha–Delaney Â12.
    - Correlations: Spearman or Kendall.
    - Correct for multiple comparisons. Holm is a general recommendation I did not verify against a source.
14. **Determinism.**
    - TLC exhaustive BFS verdicts are deterministic. Verify this once by re-running a sample, and fix `-workers` and seeds; simulation mode needs `-seed`.
    - Repeat runs only for timing/cost metrics and for timeouts that depend on machine load (Shi et al. 2019).
    - Report hardware and time budgets.

**G. Subjects and bounds**
15. Write down the subject selection criteria before selecting. For each subject report LOC, number of definitions, actions and invariants, and distinct states. Use several authors and domains (Wohlin et al. 2012; Ralph et al. Empirical Standards).
16. **Model-size sensitivity.** Run at two or more bounds. Report how many survivors at bound k are killed at k+1 and how the score changes (Jackson & Damon 1996; Jackson 2019; Andoni et al. ✘ unverified).

### Threats-to-validity paragraphs reviewers will expect
- **Construct validity.**
  - Score inflation from redundant, subsumed and equivalent mutants. Mitigation: subsuming score plus dedup plus an equivalent estimate (Papadakis 2016; Ammann 2014).
  - The ERROR and TIMEOUT conventions. Mitigation: dual and bounded scores.
  - Category (a) is oracle-blind by construction (Section 3).
- **Internal validity.**
  - Tool bugs in mutation and classification. Mitigation: a validated oracle classifier (E6) and manual audit.
  - Rater bias. Mitigation: κ.
  - The bounded-equivalence check is sound only within the model.
- **External validity.**
  - The subject corpus (size, provenance). Small models (small scope). Operator-set dependence (Gopinath et al. 2016/17).
  - Transfer of program-mutation findings to specifications is unproven: mutant/real-fault coupling has not been shown for TLA+ (Just 2014; Papadakis 2018).
- **Conclusion validity.**
  - Few subjects. Nonparametric tests with effect sizes; per-subject reporting (Arcuri & Briand).

## 5. Gaps and uncertainties
- **Not verified:**
  - Andoni, Daniliuc, Khurshid, Marinov, "Evaluating the Small Scope Hypothesis" (MIT manuscript, c. 2002). Not in Crossref; the MIT URL returned 404; search engines were blocked.
  - Any B/Event-B, Z, SMV/NuSMV- or PROMELA/SPIN-specific mutation papers. Crossref searches returned nothing relevant.
  - A type-aware mutation citation.
  - The counting conventions for PIT's timeout and run-error statuses in its score.
- **No TLA+-specific mutation-testing publication found.** Crossref "mutation TLA+" gave nothing; a GitHub repository search ("tla+ mutation") returned only 4 repos, the one I opened being a student Raft project. This supports a novelty claim but should be re-checked on Google Scholar/DBLP, which blocked me.
- **Papadakis survey (2019) guidelines:** I confirmed its "best practices / mini-handbook" scope from the abstract only. Read the guidelines section in the open-access PDF before quoting specific recommendations.
- **From memory, not abstracts:** the specific Chockler/Kupferman coverage definitions and the Schuler & Zeller per-mutant time cost.
- **Unpublished proposals:** the refinement-based classification (C.6) and the state-graph dedup (C.5) are my adaptations, not published methods. Present them as contributions inspired by TCE, MuAlloy, and Fraser & Wotawa.