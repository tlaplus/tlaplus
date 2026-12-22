package tlc2.tool.impl;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;

import tla2sany.drivers.SANY;
import tla2sany.modanalyzer.SpecObj;
import tla2sany.output.LogLevel;
import tla2sany.output.SimpleSanyOutput;
import tla2sany.semantic.ExternalModuleTable;
import tla2sany.semantic.ModuleNode;
import util.SimpleFilenameToStream;
import util.UniqueString;

/**
 * Rewrites a TLA+ source file by delegating to {@link SpecTransformer#collectEdits}
 * for each registered transformer, then applying the returned {@link SpecTransformer.TextEdit}
 * operations in reverse document order.
 *
 * <p>To support a new mutation type in {@code --dump-transformed} output, implement
 * {@link SpecTransformer#collectEdits} in the corresponding transformer class.
 * No changes to this class are required.
 */
public class TlaFileRewriter {

    /**
     * Rewrites a TLA+ source file by applying the text-level edits produced by
     * each transformer's {@link SpecTransformer#collectEdits} method.
     *
     * @param tlaFilePath  path to the original {@code .tla} file
     * @param outputPath   path for the rewritten output file
     * @param transformers transformers to query for edits
     */
    public static void rewrite(String tlaFilePath, String outputPath,
                               List<SpecTransformer> transformers) throws Exception {
        // Accept the spec as TLC does: with or without the .tla suffix.
        if (!tlaFilePath.endsWith(".tla")) tlaFilePath = tlaFilePath + ".tla";
        Path specPath = Paths.get(tlaFilePath).toAbsolutePath();
        String fileName = specPath.getFileName().toString();
        String moduleName = fileName.endsWith(".tla") ? fileName.substring(0, fileName.length() - 4) : fileName;
        String specDir = specPath.getParent().toString();

        // Parse the spec with SANY to obtain the semantic tree.
        SimpleFilenameToStream resolver = new SimpleFilenameToStream(specDir);
        SpecObj specObj = new SpecObj(moduleName, resolver);
        SANY.frontEndMain(specObj, moduleName, new SimpleSanyOutput(System.err, LogLevel.WARNING));

        if (!specObj.parseErrors.isSuccess() || !specObj.semanticErrors.isSuccess()) {
            throw new RuntimeException("Failed to parse spec: " + tlaFilePath);
        }

        ExternalModuleTable moduleTbl = specObj.getExternalModuleTable();
        ModuleNode rootModule = moduleTbl.getModuleNode(UniqueString.uniqueStringOf(moduleName));
        if (rootModule == null) {
            throw new RuntimeException("Root module not found for: " + tlaFilePath);
        }

        // Read the source lines.
        List<String> lines = new ArrayList<>(Files.readAllLines(Paths.get(tlaFilePath)));

        // Collect edits from every transformer.
        List<SpecTransformer.TextEdit> allEdits = new ArrayList<>();
        for (SpecTransformer transformer : transformers) {
            allEdits.addAll(transformer.collectEdits(rootModule, lines));
        }

        // Sort in reverse document order so applying edits left-to-right doesn't
        // shift the column positions of earlier (higher) edits.
        Collections.sort(allEdits);

        // Apply edits.
        for (SpecTransformer.TextEdit edit : allEdits) {
            String line = lines.get(edit.line - 1);
            lines.set(edit.line - 1,
                    line.substring(0, edit.column)
                    + edit.newText
                    + line.substring(edit.column + edit.oldText.length()));
        }

        // Write the output file, creating its directory if needed.
        Path out = Paths.get(outputPath).toAbsolutePath();
        Files.createDirectories(out.getParent());
        Files.write(out, lines);
    }
}
