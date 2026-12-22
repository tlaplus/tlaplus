package tlc2.tool;

import java.io.OutputStream;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.EnumMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.Callable;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.TimeoutException;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import tla2sany.drivers.SANY;
import tla2sany.modanalyzer.SpecObj;
import tla2sany.output.LogLevel;
import tla2sany.output.SimpleSanyOutput;
import tla2sany.semantic.ExternalModuleTable;
import tla2sany.semantic.ModuleNode;
import tlc2.TLC;
import tlc2.TLCGlobals;
import tlc2.output.EC;
import tlc2.tool.impl.EquivalentMutantFilter;
import tlc2.tool.impl.ModelConfig;
import tlc2.tool.impl.Mutation;
import tlc2.tool.impl.MutationOperator;
import tlc2.tool.impl.MutationResult;
import tlc2.tool.impl.MutationResult.Outcome;
import tlc2.tool.impl.OracleFreezer;
import tlc2.tool.impl.OracleScope;
import tlc2.tool.impl.OutcomeProjection;
import tlc2.tool.impl.SiteRegions;
import tlc2.tool.impl.SpecTransformer;
import tlc2.tool.impl.StateFingerprintCollector;
import util.FileUtil;
import util.SimpleFilenameToStream;
import util.ToolIO;
import util.UniqueString;

/**
 * Runs a full mutation testing campaign against a TLA+ specification.
 *
 * <p>For each site discovered by the registered {@link MutationOperator}s, the
 * engine:
 * <ol>
 *   <li>Parses the spec once (for enumeration).</li>
 *   <li>For each {@link Mutation}: starts a fresh {@link TLC} instance, applies
 *       the mutation as a {@link SpecTransformer}, and runs model checking.</li>
 *   <li>Records a {@link MutationResult}: {@code KILLED} if TLC found a
 *       violation, {@code SURVIVED} if the spec passed all checks unchanged,
 *       or {@code ERROR} if TLC failed to complete normally.</li>
 * </ol>
 *
 * <p>Survived mutations indicate that the specification's properties are too
 * weak to distinguish correct from mutated behaviour — a potential sign of an
 * under-specified system.
 *
 * <p>TLC output is suppressed during campaign runs to keep progress reporting
 * clean. Pass {@code verbose = true} to the constructor to see per-mutation
 * TLC output.
 */
public class MutationEngine {

    private final String specFile;
    private final String[] tlcArgs;
    private final List<MutationOperator> operators;
    private final boolean verbose;
    /** Optional path for structured per-mutant CSV output; null disables it. */
    private final Path csvOut;
    /** Per-mutant wall-clock budget in seconds; {@code <= 0} disables the timeout. */
    private final long timeoutSeconds;
    /**
     * When {@code true}, skip mutation sites in dead code (THEOREM statements and
     * definitions unreachable from the config oracle) via {@link EquivalentMutantFilter}.
     */
    private boolean filterEquivalent = false;
    /**
     * When {@code true}, restrict mutation sites to the checked oracle — the
     * definitions reachable from the config's {@code INVARIANT}/{@code PROPERTY}
     * formulas — via {@link OracleScope}. This turns the campaign into an
     * oracle-mutation run rather than a system-model mutation run.
     */
    private boolean targetOracle = false;

    /** When non-null, only sites whose {@code operator|line|index} key is in this set are run. */
    private Set<String> selectedSites = null;
    /** Record per-mutant reachable-state fingerprint diffs against the baseline. */
    private boolean stateDiff = false;
    /** Outcome paths (corpus observables) for the projected state diff; null = none. */
    private List<String> observables = null;
    /** Run the unmutated spec first and record its verdict (default on). */
    private boolean runBaseline = true;
    /** Continue even if the unmutated spec does not pass cleanly. */
    private boolean allowFailingBaseline = false;
    /** Run shared-definition mutants against a frozen copy of the original oracle (OracleFreezer). */
    private boolean freezeOracle = true;
    private OracleFreezer.Result frozen = null;
    private String[] frozenTlcArgs = null;
    /** "off", "none" (nothing shared), "ok", or "unsupported: ..."/"baseline-mismatch: ...". */
    private String freezeStatus = "off";
    private long frozenBaselineDistinct = -1;

    /** Enable/disable the static equivalent-mutant pre-filter (default off). */
    public void setFilterEquivalent(boolean filterEquivalent) {
        this.filterEquivalent = filterEquivalent;
    }

    /**
     * Restrict the campaign to the given site keys ({@code operator|line|index}),
     * e.g. to re-run only the survivors of an earlier campaign under another
     * config. {@code null} runs every enumerated site.
     */
    public void setSelectedSites(Set<String> keys) {
        this.selectedSites = keys;
    }

    /** Enable reachable-state fingerprint diffing against the baseline (default off). */
    public void setStateDiff(boolean stateDiff) {
        this.stateDiff = stateDiff;
    }

    /**
     * Also diff the reachable states projected onto these outcome paths (requires
     * {@link #setStateDiff}); see {@link OutcomeProjection}.
     */
    public void setObservables(List<String> paths) {
        this.observables = paths == null || paths.isEmpty() ? null : new ArrayList<>(paths);
    }

    /** Enable/disable the baseline run of the unmutated spec (default on). */
    public void setRunBaseline(boolean runBaseline) {
        this.runBaseline = runBaseline;
    }

    /** Allow the campaign to proceed when the baseline is not clean (default off). */
    public void setFreezeOracle(boolean freeze) {
        this.freezeOracle = freeze;
    }

    public void setAllowFailingBaseline(boolean allow) {
        this.allowFailingBaseline = allow;
    }

    /** Key identifying a mutation site across campaigns over the same root module. */
    public static String siteKey(String operator, int line, int index) {
        return operator + "|" + line + "|" + index;
    }

    /** Enable/disable restricting mutation sites to the checked oracle (default off). */
    public void setTargetOracle(boolean targetOracle) {
        this.targetOracle = targetOracle;
    }

    /**
     * @param specFile  path to the root {@code .tla} file (used for enumeration)
     * @param tlcArgs   standard TLC arguments (e.g. {@code ["-config", "Spec.cfg", "Spec"]})
     *                  passed verbatim to each per-mutation TLC run
     * @param operators the mutation operators to apply; each enumerates its own sites
     * @param verbose   if {@code true}, TLC output is printed during each mutation run
     * @param csvOut    optional path for structured CSV output; {@code null} disables it
     * @param timeoutSeconds per-mutant wall-clock budget in seconds; {@code <= 0} disables it
     */
    public MutationEngine(String specFile, String[] tlcArgs,
                          List<MutationOperator> operators, boolean verbose, Path csvOut,
                          long timeoutSeconds) {
        this.specFile  = specFile;
        this.tlcArgs   = tlcArgs;
        this.operators = operators;
        this.verbose   = verbose;
        this.csvOut    = csvOut;
        this.timeoutSeconds = timeoutSeconds;
    }

    /**
     * @param specFile  path to the root {@code .tla} file (used for enumeration)
     * @param tlcArgs   standard TLC arguments (e.g. {@code ["-config", "Spec.cfg", "Spec"]})
     *                  passed verbatim to each per-mutation TLC run
     * @param operators the mutation operators to apply; each enumerates its own sites
     * @param verbose   if {@code true}, TLC output is printed during each mutation run
     * @param csvOut    optional path for structured CSV output; {@code null} disables it
     */
    public MutationEngine(String specFile, String[] tlcArgs,
                          List<MutationOperator> operators, boolean verbose, Path csvOut) {
        this(specFile, tlcArgs, operators, verbose, csvOut, 0L);
    }

    /**
     * @param specFile  path to the root {@code .tla} file (used for enumeration)
     * @param tlcArgs   standard TLC arguments (e.g. {@code ["-config", "Spec.cfg", "Spec"]})
     *                  passed verbatim to each per-mutation TLC run
     * @param operators the mutation operators to apply; each enumerates its own sites
     * @param verbose   if {@code true}, TLC output is printed during each mutation run
     */
    public MutationEngine(String specFile, String[] tlcArgs,
                          List<MutationOperator> operators, boolean verbose) {
        this(specFile, tlcArgs, operators, verbose, null, 0L);
    }

    /** Convenience constructor with verbose output disabled. */
    public MutationEngine(String specFile, String[] tlcArgs, List<MutationOperator> operators) {
        this(specFile, tlcArgs, operators, false, null, 0L);
    }

    /** Pairs a mutation with the name of the operator that produced it. */
    private static final class Site {
        final String operator;
        final Mutation mutation;
        String region = "";
        /** "true"/"false": site in a definition shared by behaviour and oracle; "" if unknown. */
        String shared = "";
        /** True if the mutant was checked against the frozen (original) judging side. */
        boolean frozen = false;
        Site(String operator, Mutation mutation) {
            this.operator = operator;
            this.mutation = mutation;
        }
        String key() {
            return siteKey(operator, mutation.line(), mutation.siteIndex());
        }
    }

    /**
     * Facts observed while TLC ran one (mutated or unmutated) spec. Filled from
     * TLC's output stream and, with {@link #stateDiff}, from the fingerprint
     * collector. Fields stay at their sentinel values when not observed.
     */
    static final class Observation {
        volatile int exitCode = Integer.MIN_VALUE;
        volatile long distinctStates = -1;
        volatile String violated = "";
        /** Every distinct violated invariant/property, in order (several with TLC -continue). */
        final java.util.Set<String> violatedAll = java.util.Collections.synchronizedSet(new java.util.LinkedHashSet<>());
        volatile int traceLength = -1;
        volatile long statesNew = -1;
        volatile long statesMissing = -1;
        /** Distinct projected outcomes reachable only in the mutant; -1 if not computed. */
        volatile long outcomesNew = -1;
    }

    /** Baseline facts for the unmutated spec (null when the baseline run is disabled). */
    private Observation baseline = null;
    private Set<Long> baselineFingerprints = null;
    private Set<Long> baselineOutcomes = null;

    /**
     * Enumerate every mutation site without running TLC and write one CSV row per
     * site ({@code key,operator,line,index,region,shared}), in campaign order. Used to
     * split a campaign into batches ({@code --select-sites}) for distributed runs.
     *
     * @return the number of sites written
     */
    public int writeSiteList(Path out) throws Exception {
        ModuleNode rootModule = parseSpec();
        List<Site> sites = new ArrayList<>();
        for (MutationOperator op : operators) {
            for (Mutation m : op.enumerate(rootModule)) sites.add(new Site(op.name(), m));
        }
        try {
            ModelConfig cfg = loadConfig();
            if (cfg != null) {
                SiteRegions regions = new SiteRegions(rootModule, cfg);
                for (Site s : sites) {
                    s.region = regions.regionOf(s.mutation.line()).name().toLowerCase(Locale.ROOT);
                    s.shared = String.valueOf(regions.isShared(s.mutation.line()));
                }
            }
        } catch (RuntimeException e) {
            System.out.println("Site-region analysis failed (" + e.getMessage() + "); regions left blank.");
        }
        StringBuilder sb = new StringBuilder("key,operator,line,index,region,shared\n");
        for (Site s : sites) {
            sb.append(csv(s.key())).append(',').append(csv(s.operator)).append(',')
              .append(s.mutation.line()).append(',').append(s.mutation.siteIndex()).append(',')
              .append(s.region).append(',').append(s.shared).append('\n');
        }
        if (out.getParent() != null) Files.createDirectories(out.getParent());
        Files.write(out, sb.toString().getBytes(StandardCharsets.UTF_8));
        return sites.size();
    }

    /**
     * Run the full campaign: enumerate all mutation sites, run TLC per site,
     * print a summary, and return all results.
     *
     * @return ordered list of results, one per mutation site
     * @throws Exception if the initial spec parse or enumeration fails
     */
    public List<MutationResult> run() throws Exception {
        final long campaignStart = System.nanoTime();
        // --- Enumerate mutation sites ---
        System.out.println("Parsing spec for enumeration: " + specFile);
        ModuleNode rootModule = parseSpec();

        List<Site> sites = new ArrayList<>();
        Map<String, Integer> enumerated = new LinkedHashMap<>();
        for (MutationOperator op : operators) {
            List<Mutation> opSites = op.enumerate(rootModule);
            System.out.printf("  %s: %d site(s)%n", op.name(), opSites.size());
            enumerated.put(op.name(), opSites.size());
            for (Mutation m : opSites) {
                sites.add(new Site(op.name(), m));
            }
        }

        // Tag every site with the region a mutation there affects (behaviour /
        // oracle / config / dead), so dead-code and config mutants can be reported
        // separately instead of silently inflating or deflating the score.
        boolean symmetry = false;
        try {
            ModelConfig cfg = loadConfig();
            if (cfg != null) {
                SiteRegions regions = new SiteRegions(rootModule, cfg);
                for (Site s : sites) {
                    s.region = regions.regionOf(s.mutation.line()).name().toLowerCase(Locale.ROOT);
                    s.shared = String.valueOf(regions.isShared(s.mutation.line()));
                }
                symmetry = cfg.getSymmetry() != null && !cfg.getSymmetry().trim().isEmpty();
                temporalProperties = cfg.getProperties() != null && cfg.getProperties().size() > 0;
            }
        } catch (RuntimeException e) {
            System.out.println("Site-region analysis failed (" + e.getMessage() + "); regions left blank.");
        }

        if (filterEquivalent) {
            sites = applyEquivalentFilter(rootModule, sites);
        }

        if (targetOracle) {
            sites = applyOracleScope(rootModule, sites);
        }

        if (selectedSites != null) {
            List<Site> kept = new ArrayList<>();
            for (Site s : sites) if (selectedSites.contains(s.key())) kept.add(s);
            System.out.printf("Site selection: kept %d of %d site(s) (%d key(s) requested).%n",
                    kept.size(), sites.size(), selectedSites.size());
            sites = kept;
        }

        if (freezeOracle && !targetOracle && sites.stream().anyMatch(s -> "true".equals(s.shared))) {
            prepareFrozenOracle(rootModule);
        } else if (freezeOracle && !targetOracle) {
            freezeStatus = "none";
        }

        if (sites.isEmpty()) {
            System.out.println("No mutation sites found. Aborting campaign.");
            return new ArrayList<>();
        }
        System.out.printf("Total: %d mutation site(s) across %d operator(s).%n%n",
                sites.size(), operators.size());
        if (temporalProperties && sites.size() > 1) {
            System.out.println("WARNING: the config checks temporal PROPERTYs. TLC's liveness checker keeps"
                    + " static state across in-process runs, which can produce spurious temporal"
                    + " 'kills'. Run one mutant per JVM (scripts/evaluate.py does this automatically).");
            System.out.println();
        }

        // --- Baseline: the unmutated spec must pass cleanly under the same args ---
        if (stateDiff && !runBaseline) {
            System.out.println("Note: --state-diff needs the baseline's reachable states; running the baseline anyway.");
        }
        StateFingerprintCollector.setProjection(
                stateDiff && observables != null ? new OutcomeProjection(observables) : null);
        if (runBaseline || stateDiff) {
            System.out.println("[baseline] unmutated spec");
            baseline = new Observation();
            long t0 = System.nanoTime();
            MutationResult b = runTLC(null, baseline, tlcArgs);
            long ms = (System.nanoTime() - t0) / 1_000_000L;
            if (stateDiff) {
                baselineFingerprints = StateFingerprintCollector.collected();
                baselineOutcomes = StateFingerprintCollector.collectedOutcomes();
            }
            System.out.printf("       -> %s  (%s)  distinct=%d  [%d ms]%n",
                    b.outcome == Outcome.SURVIVED ? "CLEAN" : b.outcome, b.details, baseline.distinctStates, ms);
            if (b.outcome != Outcome.SURVIVED) {
                String msg = "Baseline is not clean (" + b.outcome + ", " + b.details
                        + (baseline.violated.isEmpty() ? "" : ", " + baseline.violated) + ").";
                if (!allowFailingBaseline) {
                    System.out.println(msg + " A mutation score is meaningless against a failing baseline;"
                            + " aborting (use --allow-failing-baseline to override).");
                    writeMeta(enumerated, sites, new ArrayList<>(), b, symmetry, campaignStart);
                    return new ArrayList<>();
                }
                System.out.println(msg + " Continuing because --allow-failing-baseline is set.");
            }
            baselineResult = b;
            System.out.println();
        }
        if (frozen != null && baseline != null) validateFrozenBaseline();
        else if (frozen != null) freezeStatus = "ok (frozen baseline not validated: --no-baseline)";

        // --- Run TLC per mutation ---
        List<MutationResult> results = new ArrayList<>();
        List<Long> timings = new ArrayList<>();
        List<Observation> observations = new ArrayList<>();
        for (int i = 0; i < sites.size(); i++) {
            Site site = sites.get(i);
            Mutation mutation = site.mutation;
            System.out.printf("[%d/%d] %s%n", i + 1, sites.size(), mutation.describe());
            Observation obs = new Observation();
            long startNanos = System.nanoTime();
            boolean useFrozen = frozen != null && "true".equals(site.shared);
            site.frozen = useFrozen;
            MutationResult result = runTLC(mutation, obs, useFrozen ? frozenTlcArgs : tlcArgs);
            if (useFrozen) {
                obs.violated = frozen.originalName(obs.violated);
                List<String> all = new ArrayList<>(obs.violatedAll);
                obs.violatedAll.clear();
                for (String v : all) obs.violatedAll.add(frozen.originalName(v));
            }
            long elapsedMs = (System.nanoTime() - startNanos) / 1_000_000L;
            if (stateDiff && baselineFingerprints != null && result.outcome != Outcome.TIMEOUT) {
                Set<Long> fps = StateFingerprintCollector.collected();
                long added = 0;
                for (Long fp : fps) if (!baselineFingerprints.contains(fp)) added++;
                obs.statesNew = added;
                obs.statesMissing = baselineFingerprints.size() - (fps.size() - added);
                Set<Long> outs = StateFingerprintCollector.collectedOutcomes();
                if (baselineOutcomes != null && outs != null) {
                    long newOutcomes = 0;
                    for (Long k : outs) if (!baselineOutcomes.contains(k)) newOutcomes++;
                    obs.outcomesNew = newOutcomes;
                }
            }
            results.add(result);
            timings.add(elapsedMs);
            observations.add(obs);
            System.out.printf("       -> %s  (%s)  [%d ms]%n", result.outcome, result.details, elapsedMs);
        }

        // --- Summary ---
        long killed   = results.stream().filter(r -> r.outcome == Outcome.KILLED).count();
        long survived = results.stream().filter(r -> r.outcome == Outcome.SURVIVED).count();
        long timeout  = results.stream().filter(r -> r.outcome == Outcome.TIMEOUT).count();
        long error    = results.stream().filter(r -> r.outcome == Outcome.ERROR).count();
        int  total    = results.size();
        long scored   = killed + survived; // exclude TIMEOUT and ERROR from the score denominator

        System.out.println();
        System.out.println("=== Mutation Testing Summary ===");
        System.out.printf("  Total:    %d%n", total);
        System.out.printf("  Killed:   %d%n", killed);
        System.out.printf("  Survived: %d%s%n", survived,
                survived > 0 ? "  <-- potential weak specification" : "");
        System.out.printf("  Timeout:  %d  (excluded from score)%n", timeout);
        System.out.printf("  Error:    %d  (excluded from score)%n", error);
        if (scored > 0) {
            System.out.printf(Locale.ROOT, "  Score:    %.1f%%  (killed / (killed + survived))%n",
                    100.0 * killed / scored);
        }
        Map<String, Integer> kinds = new LinkedHashMap<>();
        for (int i = 0; i < results.size(); i++) {
            kinds.merge(kindOf(results.get(i), observations.get(i)), 1, Integer::sum);
        }
        System.out.println("  Outcome kinds: " + kinds);
        if (sites.stream().anyMatch(s -> !s.region.isEmpty())) {
            Map<String, int[]> byRegion = new LinkedHashMap<>();
            for (int i = 0; i < results.size(); i++) {
                int[] c = byRegion.computeIfAbsent(sites.get(i).region, k -> new int[2]);
                if (results.get(i).outcome == Outcome.KILLED) c[0]++;
                if (results.get(i).outcome == Outcome.SURVIVED) c[1]++;
            }
            StringBuilder sb = new StringBuilder("  Killed/survived by region:");
            byRegion.forEach((k, v) -> sb.append(' ').append(k).append('=').append(v[0]).append('/').append(v[1]));
            System.out.println(sb);
        }

        if (survived > 0) {
            System.out.println();
            System.out.println("Survived mutations (specification may be too weak to detect these):");
            for (MutationResult r : results) {
                if (r.outcome == Outcome.SURVIVED) {
                    System.out.println("  " + r.mutation.describe());
                }
            }
        }

        if (csvOut != null) {
            writeCsv(sites, results, timings, observations);
            writeMeta(enumerated, sites, results, baselineResult, symmetry, campaignStart);
            System.out.println();
            System.out.println("Wrote per-mutant CSV: " + csvOut);
        }

        return results;
    }

    private MutationResult baselineResult = null;
    private boolean temporalProperties = false;

    /**
     * Fine-grained outcome kind, following the mutation-testing reporting
     * conventions used by the evaluation scripts:
     * <ul>
     *   <li>KILLED: {@code safety}, {@code liveness}, {@code deadlock},
     *       {@code assert}, or {@code assumption} (an {@code ASSUME} became false —
     *       a start-up failure the evaluation reports separately).</li>
     *   <li>ERROR: {@code stillborn} (spec/level parse failure — the mutant is not
     *       a valid spec), {@code config} (config binding/startup failure),
     *       {@code runtime} (evaluation error while exploring states),
     *       {@code crash} (exception in the engine/TLC).</li>
     *   <li>{@code survived}, {@code timeout}.</li>
     * </ul>
     */
    static String kindOf(MutationResult r, Observation obs) {
        // Plain ifs, not a switch on the enum: an enum switch compiles to a
        // synthetic class that the ant build does not always emit.
        if (r.outcome == Outcome.SURVIVED) return "survived";
        if (r.outcome == Outcome.TIMEOUT) return "timeout";
        int code = obs != null ? obs.exitCode : Integer.MIN_VALUE;
        if (code == Integer.MIN_VALUE) {
            return r.outcome == Outcome.KILLED ? "killed" : "crash";
        }
        int status = EC.ExitStatus.errorConstantToExitStatus(code);
        switch (status) {
            case EC.ExitStatus.VIOLATION_SAFETY:     return "safety";
            case EC.ExitStatus.VIOLATION_LIVENESS:   return "liveness";
            case EC.ExitStatus.VIOLATION_DEADLOCK:   return "deadlock";
            case EC.ExitStatus.VIOLATION_ASSERT:     return "assert";
            case EC.ExitStatus.VIOLATION_ASSUMPTION: return "assumption";
            case EC.ExitStatus.ERROR_SPEC_PARSE:     return "stillborn";
            case EC.ExitStatus.ERROR_CONFIG_PARSE:   return "config";
            case EC.ExitStatus.FAILURE_SPEC_EVAL:
            case EC.ExitStatus.FAILURE_SAFETY_EVAL:
            case EC.ExitStatus.FAILURE_LIVENESS_EVAL:
            case EC.ExitStatus.ERROR_STATESPACE_TOO_LARGE:
                return "runtime";
            case EC.ExitStatus.ERROR_SYSTEM:         return "crash";
            default:
                // Unmapped error codes (e.g. TLC_INTEGER_TOO_BIG, TLC_MODULE_ARGUMENT_*)
                // are raised while evaluating states, i.e. at run time.
                return "runtime";
        }
    }

    /**
     * Write one CSV row per mutant with structured fields for downstream
     * analysis (per-operator, per-line, cost, kill/survive). The first seven
     * columns are stable; later columns were appended for the evaluation
     * methodology (outcome kind, site region, reachable-state facts).
     */
    private void writeCsv(List<Site> sites, List<MutationResult> results, List<Long> timings,
                          List<Observation> observations) throws java.io.IOException {
        String spec = specModuleName();
        StringBuilder sb = new StringBuilder();
        sb.append("spec,operator,line,index,outcome,details,time_ms,"
                + "kind,region,exit_code,violated,distinct_states,trace_length,states_new,states_missing,violated_all,shared,outcomes_new,frozen\n");
        for (int i = 0; i < results.size(); i++) {
            Site site = sites.get(i);
            MutationResult r = results.get(i);
            Observation o = observations.get(i);
            sb.append(csv(spec)).append(',')
              .append(csv(site.operator)).append(',')
              .append(site.mutation.line()).append(',')
              .append(site.mutation.siteIndex()).append(',')
              .append(r.outcome).append(',')
              .append(csv(r.details)).append(',')
              .append(timings.get(i)).append(',')
              .append(kindOf(r, o)).append(',')
              .append(csv(site.region)).append(',')
              .append(o.exitCode == Integer.MIN_VALUE ? "" : String.valueOf(o.exitCode)).append(',')
              .append(csv(o.violated)).append(',')
              .append(o.distinctStates).append(',')
              .append(o.traceLength).append(',')
              .append(o.statesNew).append(',')
              .append(o.statesMissing).append(',')
              .append(csv(String.join(";", new ArrayList<>(o.violatedAll)))).append(',')
              .append(site.shared).append(',')
              .append(o.outcomesNew).append(',')
              .append(site.frozen).append('\n');
        }
        if (csvOut.getParent() != null && !Files.isDirectory(csvOut.getParent())) {
            Files.createDirectories(csvOut.getParent());
        }
        Files.write(csvOut, sb.toString().getBytes(StandardCharsets.UTF_8));
    }

    /**
     * Write {@code <csv>.meta.json}: provenance and campaign-level facts needed
     * to interpret the CSV (baseline verdict and state count, per-operator site
     * counts, region counts, TLC arguments, time budget, environment).
     */
    private void writeMeta(Map<String, Integer> enumerated, List<Site> sites, List<MutationResult> results,
                           MutationResult base, boolean symmetry, long campaignStart) throws java.io.IOException {
        if (csvOut == null) return;
        Map<String, Integer> regions = new LinkedHashMap<>();
        for (Site s : sites) regions.merge(s.region.isEmpty() ? "unknown" : s.region, 1, Integer::sum);
        StringBuilder sb = new StringBuilder("{\n");
        kv(sb, "spec", specModuleName()); sb.append(",\n");
        kv(sb, "spec_file", specFile); sb.append(",\n");
        sb.append("  \"tlc_args\": ").append(jsonArray(Arrays.asList(tlcArgs))).append(",\n");
        sb.append("  \"timeout_seconds\": ").append(timeoutSeconds).append(",\n");
        sb.append("  \"filter_equivalent\": ").append(filterEquivalent).append(",\n");
        sb.append("  \"target_oracle\": ").append(targetOracle).append(",\n");
        sb.append("  \"selected_sites\": ").append(selectedSites == null ? "null" : selectedSites.size()).append(",\n");
        sb.append("  \"state_diff\": ").append(stateDiff).append(",\n");
        sb.append("  \"observables\": ").append(observables == null ? "null"
                : "[" + String.join(", ", observables.stream().map(o -> "\"" + o + "\"").toArray(String[]::new)) + "]").append(",\n");
        sb.append("  \"symmetry\": ").append(symmetry).append(",\n");
        sb.append("  \"oracle_freeze\": {");
        kv(sb, "status", freezeStatus);
        sb.append(", \"renames\": ");
        StringBuilder rn = new StringBuilder("{");
        if (frozen != null) {
            int k = 0;
            for (Map.Entry<String, String> e : frozen.renames.entrySet()) {
                if (k++ > 0) rn.append(", ");
                rn.append(jsonString(e.getKey())).append(": ").append(jsonString(e.getValue()));
            }
        }
        sb.append(rn).append('}');
        sb.append(", \"frozen_baseline_distinct\": ").append(frozenBaselineDistinct);
        sb.append(", \"mutants_frozen\": ").append(sites.stream().filter(x -> x.frozen).count());
        sb.append("},\n");
        sb.append("  \"temporal_properties\": ").append(temporalProperties).append(",\n");
        sb.append("  \"enumerated\": ").append(jsonMap(enumerated)).append(",\n");
        sb.append("  \"regions\": ").append(jsonMap(regions)).append(",\n");
        sb.append("  \"mutants_run\": ").append(results.size()).append(",\n");
        if (baseline != null) {
            sb.append("  \"baseline\": {");
            kv(sb, "outcome", base == null ? "" : (base.outcome == Outcome.SURVIVED ? "CLEAN" : base.outcome.name()));
            sb.append(", ");
            kv(sb, "violated", baseline.violated);
            sb.append(", \"exit_code\": ").append(baseline.exitCode == Integer.MIN_VALUE ? "null" : baseline.exitCode);
            sb.append(", \"distinct_states\": ").append(baseline.distinctStates);
            sb.append(", \"fingerprints\": ").append(baselineFingerprints == null ? -1 : baselineFingerprints.size());
            sb.append(", \"outcomes\": ").append(baselineOutcomes == null ? -1 : baselineOutcomes.size());
            sb.append("},\n");
        } else {
            sb.append("  \"baseline\": null,\n");
        }
        sb.append("  \"wall_seconds\": ").append((System.nanoTime() - campaignStart) / 1_000_000_000L).append(",\n");
        kv(sb, "java", System.getProperty("java.version")); sb.append(",\n");
        kv(sb, "os", System.getProperty("os.name") + " " + System.getProperty("os.arch")); sb.append(",\n");
        sb.append("  \"cpus\": ").append(Runtime.getRuntime().availableProcessors()).append(",\n");
        sb.append("  \"max_heap_mb\": ").append(Runtime.getRuntime().maxMemory() / (1024 * 1024)).append(",\n");
        kv(sb, "finished_at", java.time.Instant.now().toString()); sb.append("\n}\n");
        Path meta = Paths.get(csvOut.toString() + ".meta.json");
        if (meta.getParent() != null && !Files.isDirectory(meta.getParent())) Files.createDirectories(meta.getParent());
        Files.write(meta, sb.toString().getBytes(StandardCharsets.UTF_8));
    }

    private static void kv(StringBuilder sb, String k, String v) {
        sb.append("  \"").append(k).append("\": ").append(jsonString(v));
    }

    private static String jsonString(String s) {
        if (s == null) return "null";
        StringBuilder b = new StringBuilder("\"");
        for (char c : s.toCharArray()) {
            switch (c) {
                case '"': b.append("\\\""); break;
                case '\\': b.append("\\\\"); break;
                case '\n': b.append("\\n"); break;
                case '\r': b.append("\\r"); break;
                case '\t': b.append("\\t"); break;
                default:
                    if (c < 0x20) b.append(String.format("\\u%04x", (int) c)); else b.append(c);
            }
        }
        return b.append('"').toString();
    }

    private static String jsonArray(List<String> xs) {
        StringBuilder b = new StringBuilder("[");
        for (int i = 0; i < xs.size(); i++) { if (i > 0) b.append(", "); b.append(jsonString(xs.get(i))); }
        return b.append(']').toString();
    }

    private static String jsonMap(Map<String, Integer> m) {
        StringBuilder b = new StringBuilder("{");
        int i = 0;
        for (Map.Entry<String, Integer> e : m.entrySet()) {
            if (i++ > 0) b.append(", ");
            b.append(jsonString(e.getKey())).append(": ").append(e.getValue());
        }
        return b.append('}').toString();
    }

    /** Minimal RFC-4180 CSV field quoting. */
    private static String csv(String field) {
        if (field == null) return "";
        if (field.contains(",") || field.contains("\"") || field.contains("\n")) {
            return '"' + field.replace("\"", "\"\"") + '"';
        }
        return field;
    }

    /** Module name derived from the spec file path (without directory or extension). */
    private String specModuleName() {
        String fileName = Paths.get(specFile).getFileName().toString();
        return fileName.endsWith(".tla")
                ? fileName.substring(0, fileName.length() - 4)
                : fileName;
    }

    // -------------------------------------------------------------------------
    // Internal helpers
    // -------------------------------------------------------------------------

    /**
     * Drop mutation sites that {@link EquivalentMutantFilter} proves are dead
     * code (THEOREM statements, definitions unreachable from the config oracle).
     * On any failure the original site list is returned unchanged (fail-open),
     * so the filter can never cause a valid mutant to be silently lost.
     */
    private List<Site> applyEquivalentFilter(ModuleNode rootModule, List<Site> sites) {
        try {
            ModelConfig config = loadConfig();
            if (config == null) {
                System.out.println("Equivalent-mutant filter: no config found; filter disabled.");
                return sites;
            }
            EquivalentMutantFilter filter = new EquivalentMutantFilter(rootModule, config);
            List<Site> kept = new ArrayList<>(sites.size());
            for (Site s : sites) {
                if (!filter.isDead(s.mutation.line())) kept.add(s);
            }
            int removed = sites.size() - kept.size();
            System.out.printf(
                    "Equivalent-mutant filter: removed %d dead-code mutation site(s); "
                    + "%d site(s) remain. Dead units: %d unreachable definition(s), "
                    + "%d THEOREM(s).%n",
                    removed, kept.size(), filter.deadDefCount(), filter.deadTheoremCount());
            return kept;
        } catch (RuntimeException e) {
            System.out.println("Equivalent-mutant filter failed (" + e.getMessage()
                    + "); running without it.");
            return sites;
        }
    }

    /**
     * Restrict mutation sites to the checked oracle — definitions reachable from
     * the config's {@code INVARIANT}/{@code PROPERTY} formulas — via
     * {@link OracleScope}. On any failure the original list is returned unchanged
     * (fail-open). When no config is available the scope cannot be computed, so
     * the campaign runs unrestricted with a warning.
     */
    private List<Site> applyOracleScope(ModuleNode rootModule, List<Site> sites) {
        try {
            ModelConfig config = loadConfig();
            if (config == null) {
                System.out.println("Oracle scope: no config found; scoping disabled.");
                return sites;
            }
            OracleScope scope = new OracleScope(rootModule, config);
            List<Site> kept = new ArrayList<>(sites.size());
            for (Site s : sites) {
                if (scope.inScope(s.mutation.line())) kept.add(s);
            }
            int removed = sites.size() - kept.size();
            System.out.printf(
                    "Oracle scope: kept %d site(s) inside %d invariant/property "
                    + "definition(s); dropped %d site(s) outside the checked oracle.%n",
                    kept.size(), scope.oracleDefCount(), removed);
            return kept;
        } catch (RuntimeException e) {
            System.out.println("Oracle scope failed (" + e.getMessage()
                    + "); running without it.");
            return sites;
        }
    }

    /**
     * Load the model config for reachability analysis. Honours an explicit
     * {@code -config <file>} in {@link #tlcArgs}; otherwise falls back to
     * {@code <module>.cfg} next to the spec. Returns {@code null} if none exists.
     */
    private ModelConfig loadConfig() {
        Path cfgPath = configPath();
        if (cfgPath == null) return null;
        String cfgDir  = cfgPath.toAbsolutePath().getParent().toString();
        String cfgName = cfgPath.getFileName().toString();
        ModelConfig config = new ModelConfig(cfgName, new SimpleFilenameToStream(cfgDir));
        config.parse();
        return config;
    }

    /** The model config file TLC will use, or null if there is none. */
    private Path configPath() {
        String configArg = null;
        for (int i = 0; i < tlcArgs.length - 1; i++) {
            if ("-config".equals(tlcArgs[i])) { configArg = tlcArgs[i + 1]; break; }
        }
        Path cfgPath;
        if (configArg != null) {
            // A relative -config path is relative to the current working
            // directory; fall back to the spec's own directory if not found there.
            cfgPath = Paths.get(configArg);
            if (!cfgPath.isAbsolute() && !Files.exists(cfgPath)) {
                Path alt = Paths.get(specFile).toAbsolutePath().getParent()
                        .resolve(Paths.get(configArg).getFileName().toString());
                if (Files.exists(alt)) cfgPath = alt;
            }
        } else {
            cfgPath = Paths.get(specFile).toAbsolutePath();
            String base = cfgPath.getFileName().toString();
            if (base.endsWith(".tla")) base = base.substring(0, base.length() - 4);
            cfgPath = cfgPath.getParent().resolve(base + ".cfg");
        }
        return Files.exists(cfgPath) ? cfgPath.toAbsolutePath() : null;
    }

    /**
     * Build the frozen-oracle variant (see {@link OracleFreezer}) in a temporary
     * directory and the TLC arguments that check it. On failure, shared mutants run
     * in place and the reason is recorded in the meta file.
     */
    private void prepareFrozenOracle(ModuleNode rootModule) {
        try {
            Path cfgPath = configPath();
            ModelConfig cfg = loadConfig();
            if (cfgPath == null || cfg == null) { freezeStatus = "unsupported: no config"; return; }
            Path dir = Files.createTempDirectory("frozen-oracle");
            deleteOnExit(dir);
            Path spec = Paths.get(specFile.endsWith(".tla") ? specFile : specFile + ".tla").toAbsolutePath();
            OracleFreezer.Result r = OracleFreezer.build(rootModule, cfg, spec, cfgPath, dir);
            if (!r.ok()) {
                freezeStatus = r.unsupported != null ? "unsupported: " + r.unsupported : "none";
                System.out.println("Oracle freezing: " + freezeStatus + "; shared mutants run in place.");
                return;
            }
            List<String> a = new ArrayList<>();
            boolean cfgSet = false;
            for (int i = 0; i < tlcArgs.length; i++) {
                if (i == tlcArgs.length - 1) {
                    if (!cfgSet) { a.add("-config"); a.add(r.cfgFile.toString()); }
                    String sp = r.specFile.toString();
                    a.add(tlcArgs[i].endsWith(".tla") ? sp : sp.substring(0, sp.length() - 4));
                } else if ("-config".equals(tlcArgs[i]) && i + 1 < tlcArgs.length - 1) {
                    a.add("-config");
                    a.add(r.cfgFile.toString());
                    cfgSet = true;
                    i++;
                } else {
                    a.add(tlcArgs[i]);
                }
            }
            frozen = r;
            frozenTlcArgs = a.toArray(new String[0]);
            freezeStatus = "ok";
            System.out.println("Oracle freezing: judging side frozen as " + r.renames + " (" + dir + ").");
        } catch (Exception e) {
            freezeStatus = "unsupported: " + e;
            System.out.println("Oracle freezing failed (" + e + "); shared mutants run in place.");
        }
    }

    /**
     * The unmutated frozen variant must behave exactly like the original: same
     * verdict and the same reachable states. Otherwise freezing is disabled.
     */
    private void validateFrozenBaseline() {
        System.out.println("[baseline] unmutated spec, frozen oracle");
        Observation fo = new Observation();
        Set<Long> origFps = baselineFingerprints;
        MutationResult fb = runTLC(null, fo, frozenTlcArgs);
        frozenBaselineDistinct = fo.distinctStates;
        String mismatch = null;
        if (baselineResult != null && fb.outcome != baselineResult.outcome) {
            mismatch = "verdict " + fb.outcome + " vs " + baselineResult.outcome;
        } else if (fo.distinctStates != baseline.distinctStates) {
            mismatch = "distinct states " + fo.distinctStates + " vs " + baseline.distinctStates;
        } else if (stateDiff && origFps != null && !origFps.equals(StateFingerprintCollector.collected())) {
            mismatch = "reachable-state fingerprints differ";
        }
        System.out.printf("       -> %s  (%s)  distinct=%d%s%n%n",
                fb.outcome == Outcome.SURVIVED ? "CLEAN" : fb.outcome, fb.details, fo.distinctStates,
                mismatch == null ? "  [identical to the original]" : "  MISMATCH: " + mismatch);
        if (mismatch != null) {
            freezeStatus = "baseline-mismatch: " + mismatch;
            frozen = null;
            frozenTlcArgs = null;
        }
    }

    private static void deleteOnExit(Path dir) {
        Runtime.getRuntime().addShutdownHook(new Thread(() -> {
            try (java.util.stream.Stream<Path> w = Files.walk(dir)) {
                w.sorted(java.util.Comparator.reverseOrder()).forEach(p -> p.toFile().delete());
            } catch (java.io.IOException ignore) {
                // best effort
            }
        }));
    }

    /**
     * Parse the spec with SANY and return the root module for enumeration.
     * Output is suppressed unless {@link #verbose} is set.
     */
    private ModuleNode parseSpec() throws Exception {
        Path specPath = Paths.get(specFile).toAbsolutePath();
        String fileName  = specPath.getFileName().toString();
        String moduleName = fileName.endsWith(".tla")
                ? fileName.substring(0, fileName.length() - 4)
                : fileName;
        String specDir = specPath.getParent().toString();

        SimpleFilenameToStream resolver = new SimpleFilenameToStream(specDir);
        SpecObj specObj = new SpecObj(moduleName, resolver);

        PrintStream sanyOut = verbose ? System.err
                : new PrintStream(OutputStream.nullOutputStream());
        SANY.frontEndMain(specObj, moduleName, new SimpleSanyOutput(sanyOut, LogLevel.WARNING));

        if (!specObj.parseErrors.isSuccess() || !specObj.semanticErrors.isSuccess()) {
            throw new RuntimeException("Failed to parse spec for enumeration: " + specFile);
        }

        ExternalModuleTable moduleTbl = specObj.getExternalModuleTable();
        ModuleNode rootModule = moduleTbl.getModuleNode(UniqueString.uniqueStringOf(moduleName));
        if (rootModule == null) {
            throw new RuntimeException("Root module not found: " + moduleName);
        }
        return rootModule;
    }

    /**
     * Run TLC against a single mutant (or, when {@code mutation} is null, the
     * unmutated spec), optionally under a per-mutant wall-clock budget. Output
     * redirection is applied here (on the caller thread) so it is cleanly
     * restored even when a timed-out worker is abandoned. TLC's output is scanned
     * line by line into {@code obs} (distinct states, violated property, trace
     * length) rather than stored.
     *
     * @return {@code SURVIVED} (exit 0), {@code KILLED} (violation),
     *         {@code TIMEOUT} (budget exceeded), or {@code ERROR}.
     */
    private MutationResult runTLC(Mutation mutation, Observation obs, String[] args) {
        PrintStream origOut = System.out;
        PrintStream origErr = System.err;
        PrintStream origToolOut = ToolIO.out;
        PrintStream origToolErr = ToolIO.err;
        // TLC sets ToolIO's user dir (searched first by module resolvers) for absolute spec
        // paths only; restore it so a run of the frozen variant cannot leak into the next run.
        String origUserDir = ToolIO.getUserDir();
        OutputScanner scanner = new OutputScanner(obs, verbose ? origOut : null);
        PrintStream capture = new PrintStream(scanner, true);
        System.setOut(capture);
        System.setErr(verbose ? origErr : capture);
        ToolIO.out = capture;
        ToolIO.err = verbose ? origErr : capture;
        if (stateDiff) StateFingerprintCollector.reset();
        try {
            // The baseline (mutation == null) is never cut short: a timed-out
            // baseline would abort the whole campaign on a merely loaded machine.
            if (timeoutSeconds <= 0 || mutation == null) {
                return runTLCOnce(mutation, obs, args);
            }
            ExecutorService exec = Executors.newSingleThreadExecutor(r -> {
                Thread t = new Thread(r, "tlc-mutant");
                t.setDaemon(true);
                return t;
            });
            Future<MutationResult> future = exec.submit(new Callable<MutationResult>() {
                @Override
                public MutationResult call() {
                    return runTLCOnce(mutation, obs, args);
                }
            });
            try {
                return future.get(timeoutSeconds, TimeUnit.SECONDS);
            } catch (TimeoutException te) {
                // Ask the running checker to stop, then wait briefly so the
                // worker thread can unwind (and its output redirection settle).
                AbstractChecker mc = TLCGlobals.mainChecker;
                if (mc != null) {
                    try { mc.stop(); } catch (RuntimeException ignore) { /* not stoppable */ }
                }
                try { future.get(5, TimeUnit.SECONDS); } catch (Exception ignore) { /* abandoned */ }
                return new MutationResult(mutation, Outcome.TIMEOUT,
                        "timeout=" + timeoutSeconds + "s");
            } catch (ExecutionException ee) {
                Throwable cause = ee.getCause() != null ? ee.getCause() : ee;
                return new MutationResult(mutation, Outcome.ERROR,
                        cause.getClass().getSimpleName() + ": " + cause.getMessage());
            } catch (InterruptedException ie) {
                Thread.currentThread().interrupt();
                return new MutationResult(mutation, Outcome.ERROR, "interrupted");
            } finally {
                exec.shutdownNow();
            }
        } finally {
            capture.flush();
            scanner.flushLine();
            System.setOut(origOut);
            System.setErr(origErr);
            ToolIO.out = origToolOut;
            ToolIO.err = origToolErr;
            ToolIO.setUserDir(origUserDir);
        }
    }

    /**
     * Run a single TLC instance with this mutation applied as a
     * {@link SpecTransformer} (no transformer when {@code mutation} is null),
     * without any timeout or output redirection.
     */
    private MutationResult runTLCOnce(Mutation mutation, Observation obs, String[] args) {
        try {
            TLC tlc = new TLC();

            if (mutation != null) {
                // Wrap the Mutation as a SpecTransformer for the TLC pipeline.
                tlc.setSpecTransformers(java.util.Collections.singletonList(
                        new SpecTransformer() {
                            @Override
                            public void transform(SpecObj specObj, ModuleNode rootModule) {
                                mutation.apply(rootModule);
                            }
                            @Override
                            public List<SpecTransformer.TextEdit> collectEdits(
                                    ModuleNode rootModule, List<String> lines) {
                                return mutation.collectEdits(rootModule, lines);
                            }
                        }));
            }

            if (!tlc.handleParameters(effectiveTlcArgs(args))) {
                return new MutationResult(mutation, Outcome.ERROR, "parameter error");
            }
            if (!tlc.checkEnvironment()) {
                return new MutationResult(mutation, Outcome.ERROR, "environment check failed");
            }

            String dir = FileUtil.parseDirname(tlc.getMainFile());
            tlc.setResolver(dir != null && !dir.isEmpty()
                    ? new SimpleFilenameToStream(dir)
                    : new SimpleFilenameToStream());

            int exitCode = tlc.process();
            obs.exitCode = exitCode;
            return new MutationResult(mutation, classify(exitCode),
                    "exit=" + exitCode);

        } catch (Exception e) {
            return new MutationResult(mutation, Outcome.ERROR,
                    e.getClass().getSimpleName() + ": " + e.getMessage());
        }
    }

    /**
     * TLC arguments for one run. With state diffing, adds the fingerprint
     * collector and pins the fingerprint polynomial ({@code -fp 0} unless the
     * caller chose one) — TLC otherwise picks a random polynomial per run, which
     * would make fingerprints incomparable across runs.
     */
    private String[] effectiveTlcArgs(String[] tlcArgs) {
        if (!stateDiff) return tlcArgs;
        boolean hasFp = Arrays.asList(tlcArgs).contains("-fp");
        List<String> a = new ArrayList<>();
        int specIdx = tlcArgs.length - 1; // the spec name is the last non-option argument
        for (int i = 0; i < tlcArgs.length; i++) {
            if (i == specIdx) {
                a.add("-dump");
                a.add("class," + StateFingerprintCollector.class.getName());
                if (!hasFp) { a.add("-fp"); a.add("0"); }
            }
            a.add(tlcArgs[i]);
        }
        return a.toArray(new String[0]);
    }

    /**
     * Line-oriented scanner over TLC's output that extracts the facts the
     * evaluation needs. Optionally tees everything to {@code echo} (verbose).
     */
    static final class OutputScanner extends OutputStream {
        private static final Pattern DISTINCT = Pattern.compile("([\\d,.]+) distinct states? found");
        private static final Pattern INVARIANT = Pattern.compile(
                "Error: Invariant (\\S+) is violated");
        private static final Pattern PROPERTY = Pattern.compile(
                "Error: (?:Action property|Property|The property|Temporal property) (\\S+) is violated");
        private static final Pattern TEMPORAL = Pattern.compile(
                "Error: Temporal propert(?:y|ies) (.+?) (?:were|was|is) violated");
        private static final Pattern STATE_NO = Pattern.compile("^(?:State )?(\\d+): ?<");
        private final Observation obs;
        private final PrintStream echo;
        private final java.io.ByteArrayOutputStream line = new java.io.ByteArrayOutputStream(256);

        OutputScanner(Observation obs, PrintStream echo) {
            this.obs = obs;
            this.echo = echo;
        }

        @Override
        public synchronized void write(int b) {
            if (echo != null) echo.write(b);
            if (b == '\n') {
                flushLine();
            } else if (line.size() < 4096) {
                line.write(b);
            }
        }

        @Override
        public synchronized void write(byte[] buf, int off, int len) {
            for (int i = off; i < off + len; i++) write(buf[i]);
        }

        synchronized void flushLine() {
            if (line.size() == 0) return;
            String l = new String(line.toByteArray(), StandardCharsets.UTF_8).trim();
            line.reset();
            Matcher m;
            if ((m = DISTINCT.matcher(l)).find()) {
                try { obs.distinctStates = Long.parseLong(m.group(1).replaceAll("[,.]", "")); }
                catch (NumberFormatException ignore) { /* keep previous */ }
            } else {
                String v = null;
                if ((m = INVARIANT.matcher(l)).find()) v = m.group(1).replaceAll("[.:]+$", "");
                else if ((m = PROPERTY.matcher(l)).find()) v = m.group(1).replaceAll("[.:]+$", "");
                else if (l.startsWith("Error: Deadlock reached")) v = "<deadlock>";
                else if (l.startsWith("Error: Temporal propert")) {
                    Matcher t = TEMPORAL.matcher(l);
                    v = t.find() ? t.group(1) : "<temporal>";
                }
                else if (l.contains("Assumption") && l.contains("is false")) v = "<assumption>";
                else if (l.startsWith("Error: The first argument of Assert") || l.startsWith("Error: Assertion")
                        || l.contains("Failure of assertion"))
                    v = "<assert>";
                if (v != null) {
                    if (obs.violated.isEmpty()) obs.violated = v;
                    obs.violatedAll.add(v);
                }
            }
            if ((m = STATE_NO.matcher(l)).find()) {
                try { obs.traceLength = Math.max(obs.traceLength, Integer.parseInt(m.group(1))); }
                catch (NumberFormatException ignore) { /* ignore */ }
            }
        }
    }

    /**
     * Classify a raw TLC error-code (as returned by {@link TLC#process()}) into a
     * mutation outcome.
     *
     * <p>A mutant is only {@code KILLED} when TLC reports a genuine violation of a
     * property the specification actually states -- a safety/invariant violation,
     * deadlock, temporal/liveness violation, false assumption, or failed assertion.
     * TLC codes that merely indicate the mutant made the model <em>inevaluable</em>
     * (integer-too-big, nested-expression evaluation failure, config parse/binding
     * errors, spec parse errors, etc.) are {@code ERROR}: the mutant broke TLC's
     * ability to run, not the spec's ability to detect a bad behavior. Counting
     * such errors as kills would inflate the mutation score with false positives
     * (e.g. numeric-literal mutations on dead code raising {@code TLC_INTEGER_TOO_BIG}).
     *
     * <p>Package-private for unit testing (see {@code MutationEngineClassifyTest}).
     */
    static Outcome classify(int exitCode) {
        if (exitCode == EC.NO_ERROR) {
            return Outcome.SURVIVED;
        }
        int status = EC.ExitStatus.errorConstantToExitStatus(exitCode);
        boolean violation = status >= EC.ExitStatus.VIOLATION_ASSUMPTION
                && status <= EC.ExitStatus.VIOLATION_ASSERT;
        return violation ? Outcome.KILLED : Outcome.ERROR;
    }
}
