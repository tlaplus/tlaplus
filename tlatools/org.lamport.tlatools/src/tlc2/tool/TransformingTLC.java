package tlc2.tool;

import java.util.ArrayList;
import java.util.List;

import tlc2.TLC;
import tlc2.tool.impl.LorLandSwapOperator;
import tlc2.tool.impl.MutationOperator;
import tlc2.tool.impl.NegationInsertOperator;
import tlc2.tool.impl.NumeralOffsetOperator;
import tlc2.tool.impl.SpecTransformer;
import tlc2.tool.impl.StandardMutationOperators;
import tlc2.tool.impl.TlaFileRewriter;
import util.FileUtil;
import util.SimpleFilenameToStream;
import util.UniqueString;

/**
 * A thin wrapper around {@link TLC} that supports spec transformations
 * before model checking.
 *
 * <p>Additional command-line arguments (before standard TLC args):
 * <ul>
 *   <li>{@code --swap-op \lor \land} — swap one specific operator pair at every
 *       occurrence (single-run mode or campaign source)</li>
 *   <li>{@code --ror} — add all ROR (Relational Operator Replacement) pairs</li>
 *   <li>{@code --qor} — add all QOR (Quantifier Operator Replacement) pairs</li>
 *   <li>{@code --tor} — add all TOR (Temporal Operator Replacement) pairs</li>
 *   <li>{@code --tod} — add all TOD (Temporal Operator Deletion: []P→P, &lt;&gt;P→P)</li>
 *   <li>{@code --cor} — add all COR extension pairs ({@code =>}↔{@code \land}, etc.)</li>
 *   <li>{@code --cod} — add COD (Conditional Operator Deletion: ~P→P)</li>
 *   <li>{@code --aor} — add all AOR (Arithmetic Operator Replacement) pairs</li>
 *   <li>{@code --seq} — add SEQ (Sequence Operator Replacement: Head↔Tail)</li>
 *   <li>{@code --sor} — add all SOR-set (Set Operator Replacement) pairs</li>
 *   <li>{@code --lvr} — add LVR boolean (TRUE↔FALSE literal replacement)</li>
 *   <li>{@code --lvr-num} — add LVR numeric (n→n+1 and n→n-1 for integer literals)</li>
 *   <li>{@code --all-operators} — add all standard operators (ROR+QOR+TOR+TOD+COR+COD+COI+AOR+SEQ+SOR+LVR-bool+LVR-num)</li>
 *   <li>{@code --run-campaign} — run a full per-site mutation testing campaign
 *       using all registered operators and {@link MutationEngine}</li>
 *   <li>{@code --csv-out path.csv} — write structured per-mutant results
 *       (spec, operator, line, index, outcome, details, time_ms) to a CSV file
 *       (campaign mode only)</li>
 *   <li>{@code --timeout seconds} — per-mutant wall-clock budget; a mutant that
 *       exceeds it is recorded as {@code TIMEOUT} (campaign mode only; 0 = off)</li>
 *   <li>{@code --select-sites FILE} — run only the sites listed in FILE (a campaign
 *       CSV or one {@code operator|line|index} key per line), e.g. to re-check the
 *       survivors of an earlier campaign under another config (campaign mode only)</li>
 *   <li>{@code --state-diff} — collect reachable-state fingerprints and record, per
 *       mutant, how many states it reaches that the unmutated spec does not
 *       ({@code states_new}) and vice versa ({@code states_missing})</li>
 *   <li>{@code --observables "p1;p2"} — with {@code --state-diff}, also project states onto
 *       these outcome paths (corpus {@code observables}) and record the number of projected
 *       outcomes reachable only in the mutant ({@code outcomes_new}); see
 *       {@link tlc2.tool.impl.OutcomeProjection}</li>
 *   <li>{@code --no-freeze-oracle} — run mutants in definitions shared by the behaviour and the
 *       judging side (invariants, properties, constraints, symmetry, view) in place, i.e. against
 *       the mutated oracle, instead of against a frozen copy of the original oracle (the
 *       default); see {@link tlc2.tool.impl.OracleFreezer}</li>
 *   <li>{@code --list-sites FILE} — with {@code --run-campaign}: only enumerate the sites
 *       and write them as CSV ({@code key,operator,line,index,region,shared}); TLC is not run</li>
 *   <li>{@code --no-baseline} — skip the initial run of the unmutated spec</li>
 *   <li>{@code --allow-failing-baseline} — continue even if the unmutated spec does
 *       not pass (by default the campaign aborts)</li>
 *   <li>{@code --verbose} — when used with {@code --run-campaign}, print TLC
 *       output for each mutation run</li>
 *   <li>{@code --dump-transformed output.tla} — write the transformed spec to
 *       a file (single-run mode only)</li>
 * </ul>
 *
 * <p>To add a new mutation type:
 * <ol>
 *   <li>Create a class implementing {@link SpecTransformer} (override {@code transform}
 *       for AST mutation and {@code collectEdits} for file-dump output).</li>
 *   <li>Add a new {@code else if} branch below that parses the new flag and
 *       instantiates the new transformer.</li>
 * </ol>
 *
 * <p>Example usage:
 * <pre>
 * java tlc2.tool.TransformingTLC --swap-op \lor \land --dump-transformed mutated.tla MySpec
 * </pre>
 */
public class TransformingTLC {

    public static void main(String[] args) throws Exception {
        List<SpecTransformer> transformers = new ArrayList<>();
        List<MutationOperator> operators = new ArrayList<>();
        String dumpFile = null;
        boolean runCampaign = false;
        boolean verbose = false;
        boolean filterEquivalent = false;
        boolean targetOracle = false;
        String csvOut = null;
        long timeoutSeconds = 0L;
        java.util.List<String> observables = null;
        String selectSites = null;
        boolean stateDiff = false;
        boolean noBaseline = false;
        boolean freezeOracle = true;
        String listSites = null;
        boolean allowFailingBaseline = false;

        // Parse our custom arguments, collecting everything else for TLC.
        List<String> tlcArgs = new ArrayList<>();
        int i = 0;
        while (i < args.length) {
            if ("--swap-op".equals(args[i]) && i + 2 < args.length) {
                LorLandSwapOperator op = new LorLandSwapOperator(
                        UniqueString.uniqueStringOf(args[i + 1]),
                        UniqueString.uniqueStringOf(args[i + 2]));
                transformers.add(op);   // SpecTransformer for single-run mode
                operators.add(op);      // MutationOperator for campaign mode
                i += 3;
            } else if ("--ror".equals(args[i])) {
                operators.addAll(StandardMutationOperators.rorAll());
                i++;
            } else if ("--qor".equals(args[i])) {
                operators.addAll(StandardMutationOperators.qorAll());
                i++;
            } else if ("--tor".equals(args[i])) {
                operators.addAll(StandardMutationOperators.torAll());
                i++;
            } else if ("--tod".equals(args[i])) {
                operators.addAll(StandardMutationOperators.todAll());
                i++;
            } else if ("--cor".equals(args[i])) {
                operators.addAll(StandardMutationOperators.corAll());
                i++;
            } else if ("--cod".equals(args[i])) {
                operators.addAll(StandardMutationOperators.codAll());
                i++;
            } else if ("--coi".equals(args[i])) {
                operators.add(new NegationInsertOperator());
                i++;
            } else if ("--aor".equals(args[i])) {
                operators.addAll(StandardMutationOperators.aorAll());
                i++;
            } else if ("--seq".equals(args[i])) {
                operators.addAll(StandardMutationOperators.seqAll());
                i++;
            } else if ("--sor".equals(args[i])) {
                operators.addAll(StandardMutationOperators.sorAll());
                i++;
            } else if ("--lvr".equals(args[i])) {
                operators.addAll(StandardMutationOperators.lvrBoolAll());
                i++;
            } else if ("--lvr-num".equals(args[i])) {
                operators.add(NumeralOffsetOperator.increment());
                operators.add(NumeralOffsetOperator.decrement());
                i++;
            } else if ("--strengthen".equals(args[i])) {
                operators.addAll(StandardMutationOperators.strengthening());
                i++;
            } else if ("--all-operators".equals(args[i])) {
                operators.addAll(StandardMutationOperators.all());
                operators.add(NumeralOffsetOperator.increment());
                operators.add(NumeralOffsetOperator.decrement());
                operators.add(new NegationInsertOperator());
                i++;
            } else if ("--run-campaign".equals(args[i])) {
                runCampaign = true;
                i++;
            } else if ("--filter-equivalent".equals(args[i])) {
                filterEquivalent = true;
                i++;
            } else if ("--target-oracle".equals(args[i])) {
                targetOracle = true;
                i++;
            } else if ("--csv-out".equals(args[i]) && i + 1 < args.length) {
                csvOut = args[i + 1];
                i += 2;
            } else if ("--timeout".equals(args[i]) && i + 1 < args.length) {
                timeoutSeconds = Long.parseLong(args[i + 1]);
                i += 2;
            } else if ("--select-sites".equals(args[i]) && i + 1 < args.length) {
                selectSites = args[i + 1];
                i += 2;
            } else if ("--state-diff".equals(args[i])) {
                stateDiff = true;
                i++;
            } else if ("--observables".equals(args[i]) && i + 1 < args.length) {
                observables = java.util.Arrays.asList(args[i + 1].split(";"));
                i += 2;
            } else if ("--list-sites".equals(args[i]) && i + 1 < args.length) {
                listSites = args[i + 1];
                i += 2;
            } else if ("--no-freeze-oracle".equals(args[i])) {
                freezeOracle = false;
                i++;
            } else if ("--no-baseline".equals(args[i])) {
                noBaseline = true;
                i++;
            } else if ("--allow-failing-baseline".equals(args[i])) {
                allowFailingBaseline = true;
                i++;
            } else if ("--verbose".equals(args[i])) {
                verbose = true;
                i++;
            } else if ("--dump-transformed".equals(args[i]) && i + 1 < args.length) {
                dumpFile = args[i + 1];
                i += 2;
            } else {
                tlcArgs.add(args[i]);
                i++;
            }
        }

        // --- Campaign mode: run MutationEngine for each site independently ---
        if (runCampaign) {
            if (operators.isEmpty()) {
                System.err.println("Error: --run-campaign requires at least one operator (e.g. --swap-op \\lor \\land)");
                System.exit(1);
            }
            String specFile = findSpecFile(tlcArgs);
            if (specFile == null) {
                System.err.println("Error: could not determine spec file from TLC arguments");
                System.exit(1);
            }
            MutationEngine engine = new MutationEngine(
                    specFile, tlcArgs.toArray(new String[0]), operators, verbose,
                    csvOut != null ? java.nio.file.Paths.get(csvOut) : null,
                    timeoutSeconds);
            engine.setFilterEquivalent(filterEquivalent);
            engine.setTargetOracle(targetOracle);
            engine.setStateDiff(stateDiff);
            engine.setObservables(observables);
            engine.setRunBaseline(!noBaseline);
            engine.setFreezeOracle(freezeOracle);
            engine.setAllowFailingBaseline(allowFailingBaseline);
            if (selectSites != null) {
                engine.setSelectedSites(readSiteKeys(selectSites));
            }
            if (listSites != null) {
                int n = engine.writeSiteList(java.nio.file.Paths.get(listSites));
                System.out.println("Wrote " + n + " site(s) to " + listSites);
                return;
            }
            engine.run();
            return;
        }

        // If a dump file was requested, delegate text-level rewriting to each
        // transformer's collectEdits() — no knowledge of specific mutation types needed here.
        if (dumpFile != null && !transformers.isEmpty()) {
            String specFile = findSpecFile(tlcArgs);
            if (specFile != null) {
                System.out.println("Writing transformed spec to: " + dumpFile);
                TlaFileRewriter.rewrite(specFile, dumpFile, transformers);
            }
        }

        if (transformers.isEmpty()) {
            // No transformations: just run TLC normally.
            TLC.main(tlcArgs.toArray(new String[0]));
        } else {
            // Create TLC, register transformers, and run.
            TLC tlc = new TLC();
            tlc.setSpecTransformers(transformers);

            if (!tlc.handleParameters(tlcArgs.toArray(new String[0]))) {
                System.exit(1);
            }
            if (!tlc.checkEnvironment()) {
                System.exit(1);
            }

            String dir = FileUtil.parseDirname(tlc.getMainFile());
            tlc.setResolver(dir != null && !dir.isEmpty()
                    ? new SimpleFilenameToStream(dir)
                    : new SimpleFilenameToStream());

            System.exit(tlc.process());
        }
    }

    /**
     * Read site keys ({@code operator|line|index}) from a file. Accepts either a
     * campaign CSV (header with {@code operator}, {@code line}, {@code index}
     * columns; quoted fields allowed) or one {@code operator|line|index} key per line.
     */
    static java.util.Set<String> readSiteKeys(String path) throws java.io.IOException {
        java.util.List<String> lines = java.nio.file.Files.readAllLines(java.nio.file.Paths.get(path));
        java.util.Set<String> keys = new java.util.HashSet<>();
        if (lines.isEmpty()) return keys;
        java.util.List<String> header = splitCsv(lines.get(0));
        int op = header.indexOf("operator"), ln = header.indexOf("line"), ix = header.indexOf("index");
        if (op >= 0 && ln >= 0 && ix >= 0) {
            for (int k = 1; k < lines.size(); k++) {
                if (lines.get(k).trim().isEmpty()) continue;
                java.util.List<String> f = splitCsv(lines.get(k));
                keys.add(MutationEngine.siteKey(f.get(op), Integer.parseInt(f.get(ln).trim()),
                        Integer.parseInt(f.get(ix).trim())));
            }
        } else {
            for (String l : lines) if (!l.trim().isEmpty()) keys.add(l.trim());
        }
        return keys;
    }

    /** Minimal RFC-4180 field splitter (quotes and doubled quotes). */
    private static java.util.List<String> splitCsv(String line) {
        java.util.List<String> out = new ArrayList<>();
        StringBuilder cur = new StringBuilder();
        boolean q = false;
        for (int k = 0; k < line.length(); k++) {
            char c = line.charAt(k);
            if (q) {
                if (c == '"' && k + 1 < line.length() && line.charAt(k + 1) == '"') { cur.append('"'); k++; }
                else if (c == '"') q = false;
                else cur.append(c);
            } else if (c == '"') {
                q = true;
            } else if (c == ',') {
                out.add(cur.toString()); cur.setLength(0);
            } else {
                cur.append(c);
            }
        }
        out.add(cur.toString());
        return out;
    }

    /**
     * Heuristic to find the spec file from TLC arguments.
     * The spec file is typically the last argument that doesn't start with '-'.
     */
    private static String findSpecFile(List<String> args) {
        for (int i = args.size() - 1; i >= 0; i--) {
            if (!args.get(i).startsWith("-")) {
                return args.get(i);
            }
        }
        return null;
    }
}
