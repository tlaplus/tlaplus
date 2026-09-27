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
