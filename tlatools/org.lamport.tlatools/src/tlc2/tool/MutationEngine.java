package tlc2.tool;

import java.io.OutputStream;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;
import java.util.Locale;
import java.util.concurrent.Callable;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.TimeoutException;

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
import tlc2.tool.impl.OracleScope;
import tlc2.tool.impl.SpecTransformer;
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

    /** Enable/disable the static equivalent-mutant pre-filter (default off). */
    public void setFilterEquivalent(boolean filterEquivalent) {
        this.filterEquivalent = filterEquivalent;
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
        Site(String operator, Mutation mutation) {
            this.operator = operator;
            this.mutation = mutation;
        }
    }

    /**
     * Run the full campaign: enumerate all mutation sites, run TLC per site,
     * print a summary, and return all results.
     *
     * @return ordered list of results, one per mutation site
     * @throws Exception if the initial spec parse or enumeration fails
     */
    public List<MutationResult> run() throws Exception {
        // --- Enumerate mutation sites ---
        System.out.println("Parsing spec for enumeration: " + specFile);
        ModuleNode rootModule = parseSpec();

        List<Site> sites = new ArrayList<>();
        for (MutationOperator op : operators) {
            List<Mutation> opSites = op.enumerate(rootModule);
            System.out.printf("  %s: %d site(s)%n", op.name(), opSites.size());
            for (Mutation m : opSites) {
                sites.add(new Site(op.name(), m));
            }
        }

        if (filterEquivalent) {
            sites = applyEquivalentFilter(rootModule, sites);
        }

        if (targetOracle) {
            sites = applyOracleScope(rootModule, sites);
        }

        if (sites.isEmpty()) {
            System.out.println("No mutation sites found. Aborting campaign.");
            return new ArrayList<>();
        }
        System.out.printf("Total: %d mutation site(s) across %d operator(s).%n%n",
                sites.size(), operators.size());

        // --- Run TLC per mutation ---
        List<MutationResult> results = new ArrayList<>();
        List<Long> timings = new ArrayList<>();
        for (int i = 0; i < sites.size(); i++) {
            Site site = sites.get(i);
            Mutation mutation = site.mutation;
            System.out.printf("[%d/%d] %s%n", i + 1, sites.size(), mutation.describe());
            long startNanos = System.nanoTime();
            MutationResult result = runTLC(mutation);
            long elapsedMs = (System.nanoTime() - startNanos) / 1_000_000L;
            results.add(result);
            timings.add(elapsedMs);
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
            writeCsv(sites, results, timings);
            System.out.println();
            System.out.println("Wrote per-mutant CSV: " + csvOut);
        }

        return results;
    }

    /**
     * Write one CSV row per mutant with structured fields for downstream
     * analysis (per-operator, per-line, cost, kill/survive).
     */
    private void writeCsv(List<Site> sites, List<MutationResult> results, List<Long> timings)
            throws java.io.IOException {
        String spec = specModuleName();
        StringBuilder sb = new StringBuilder();
        sb.append("spec,operator,line,index,outcome,details,time_ms\n");
        for (int i = 0; i < results.size(); i++) {
            Site site = sites.get(i);
            MutationResult r = results.get(i);
            sb.append(csv(spec)).append(',')
              .append(csv(site.operator)).append(',')
              .append(site.mutation.line()).append(',')
              .append(site.mutation.siteIndex()).append(',')
              .append(r.outcome).append(',')
              .append(csv(r.details)).append(',')
              .append(timings.get(i)).append('\n');
        }
        if (csvOut.getParent() != null && !Files.isDirectory(csvOut.getParent())) {
            Files.createDirectories(csvOut.getParent());
        }
        Files.write(csvOut, sb.toString().getBytes(StandardCharsets.UTF_8));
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
        if (!Files.exists(cfgPath)) return null;
        String cfgDir  = cfgPath.toAbsolutePath().getParent().toString();
        String cfgName = cfgPath.getFileName().toString();
        ModelConfig config = new ModelConfig(cfgName, new SimpleFilenameToStream(cfgDir));
        config.parse();
        return config;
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
     * Run TLC against a single mutant, optionally under a per-mutant wall-clock
     * budget. Output redirection is applied here (on the caller thread) so it is
     * cleanly restored even when a timed-out worker is abandoned.
     *
     * @return {@code SURVIVED} (exit 0), {@code KILLED} (non-zero exit),
     *         {@code TIMEOUT} (budget exceeded), or {@code ERROR} (exception).
     */
    private MutationResult runTLC(Mutation mutation) {
        PrintStream origOut = System.out;
        PrintStream origErr = System.err;
        if (!verbose) {
            PrintStream sink = new PrintStream(OutputStream.nullOutputStream());
            System.setOut(sink);
            System.setErr(sink);
            ToolIO.out = sink;
            ToolIO.err = sink;
        }
        try {
            if (timeoutSeconds <= 0) {
                return runTLCOnce(mutation);
            }
            ExecutorService exec = Executors.newSingleThreadExecutor(r -> {
                Thread t = new Thread(r, "tlc-mutant");
                t.setDaemon(true);
                return t;
            });
            Future<MutationResult> future = exec.submit(new Callable<MutationResult>() {
                @Override
                public MutationResult call() {
                    return runTLCOnce(mutation);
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
            if (!verbose) {
                System.setOut(origOut);
                System.setErr(origErr);
                ToolIO.out = origOut;
                ToolIO.err = origErr;
            }
        }
    }

    /**
     * Run a single TLC instance with this mutation applied as a
     * {@link SpecTransformer}, without any timeout or output redirection.
     */
    private MutationResult runTLCOnce(Mutation mutation) {
        try {
            TLC tlc = new TLC();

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

            if (!tlc.handleParameters(tlcArgs)) {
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
            return new MutationResult(mutation, classify(exitCode),
                    "exit=" + exitCode);

        } catch (Exception e) {
            return new MutationResult(mutation, Outcome.ERROR,
                    e.getClass().getSimpleName() + ": " + e.getMessage());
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
