package tlc2.tool.impl;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.DirectoryStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Hashtable;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import tla2sany.explorer.ExploreNode;
import tla2sany.explorer.ExplorerVisitor;
import tla2sany.semantic.ASTConstants;
import tla2sany.semantic.FormalParamNode;
import tla2sany.semantic.InstanceNode;
import tla2sany.semantic.ModuleNode;
import tla2sany.semantic.OpApplNode;
import tla2sany.semantic.OpArgNode;
import tla2sany.semantic.OpDefNode;
import tla2sany.semantic.SemanticNode;
import tla2sany.semantic.SymbolNode;
import tla2sany.st.Location;

/**
 * Freezes the judging side of a model so that a mutation of the <em>system</em> is
 * judged against the <em>original</em> claim.
 *
 * <p>A definition reachable from both the behaviour ({@code SPECIFICATION}/{@code INIT}/
 * {@code NEXT}) and the judging side ({@code INVARIANT}, {@code PROPERTY},
 * {@code CONSTRAINT}, {@code ACTION_CONSTRAINT}, {@code SYMMETRY}, {@code VIEW}) is
 * <em>shared</em>: mutating it in place changes the system and the oracle together,
 * so e.g. {@code Bound == 3} used by both {@code Next} and {@code Inv} can never be
 * caught. The fair semantics is copy-on-write: the mutant system is checked against
 * an untouched copy of every judging definition that depends on a shared one.
 *
 * <p>{@link #build} produces that variant at the source level, guided by SANY's
 * semantic graph (which cannot be deep-copied): the judging definitions that
 * (transitively) reach a shared definition, and named {@code INSTANCE}s whose
 * substitutions do, are copied under fresh names before the root module's closing
 * {@code ====}; references among them are redirected to the copies (implicit
 * {@code INSTANCE} substitutions are made explicit), and the judging entries of the
 * config are redirected to the copies. Appending keeps every original line, column and mutation-site key
 * unchanged, so a mutation enumerated on the original applies to the original text
 * of the variant and never to the copies. Fresh names have the same length as the
 * originals so that column-sensitive junction lists ({@code /\}, {@code \/}) in the
 * copies keep their layout. SANY re-checks the variant, and the caller is expected to
 * confirm that its unmutated baseline is identical to the original's.
 *
 * <p>Copies are made only of root-module definitions (the only ones mutated).
 * {@code ASSUME}s are not frozen: they constrain the constants, not the checked claim.
 * Cases the rewrite cannot express (a judging definition in another module, or in an
 * unnamed {@code INSTANCE}, that depends on a shared root definition, non-identifier operator names, a definition
 * overridden by value in the config, recursive operators with operator parameters)
 * make {@link #build} return an unsupported result instead of an unfair variant.
 */
public final class OracleFreezer {

    /** Outcome of {@link #build}. */
    public static final class Result {
        /** Null when nothing is shared (no freezing needed) or freezing is unsupported. */
        public final Path specFile;
        public final Path cfgFile;
        /** Original definition name to frozen-copy name. */
        public final Map<String, String> renames;
        /** Non-null when the variant could not be built; the reason. */
        public final String unsupported;

        private Result(Path specFile, Path cfgFile, Map<String, String> renames, String unsupported) {
            this.specFile = specFile;
            this.cfgFile = cfgFile;
            this.renames = renames;
            this.unsupported = unsupported;
        }

        public boolean ok() {
            return unsupported == null && specFile != null;
        }

        /** Map a violated-property name reported by TLC on the variant back to the original. */
        public String originalName(String reported) {
            for (Map.Entry<String, String> e : renames.entrySet()) {
                if (e.getValue().equals(reported)) return e.getKey();
            }
            return reported;
        }
    }

    private static final Set<String> RESERVED = new HashSet<>(Arrays.asList(
            "ASSUME", "ASSUMPTION", "AXIOM", "BOOLEAN", "CASE", "CHOOSE", "CONSTANT", "CONSTANTS",
            "DOMAIN", "ELSE", "ENABLED", "EXCEPT", "EXTENDS", "IF", "IN", "INSTANCE", "LET", "LOCAL",
            "MODULE", "OTHER", "SF_", "SUBSET", "THEN", "THEOREM", "UNCHANGED", "UNION", "VARIABLE",
            "VARIABLES", "WF_", "WITH", "ACTION", "ASSUME", "BY", "DEF", "DEFINE", "DEFS", "HAVE",
            "HIDE", "LAMBDA", "LEMMA", "NEW", "OBVIOUS", "OMITTED", "ONLY", "PICK", "PROOF",
            "PROPOSITION", "PROVE", "QED", "RECURSIVE", "STATE", "SUFFICES", "TAKE", "TEMPORAL",
            "USE", "WITNESS", "COROLLARY", "TRUE", "FALSE", "STRING", "Nat", "Int", "Real"));

    /** Config keywords whose entries name judging definitions. */
    private static final Set<String> JUDGING_KEYWORDS = new HashSet<>(Arrays.asList(
            "INVARIANT", "INVARIANTS", "PROPERTY", "PROPERTIES", "CONSTRAINT", "CONSTRAINTS",
            "ACTION_CONSTRAINT", "ACTION_CONSTRAINTS", "SYMMETRY", "VIEW"));
    private static final Set<String> CFG_KEYWORDS = new HashSet<>(Arrays.asList(
            "CONSTANT", "CONSTANTS", "INIT", "NEXT", "SPECIFICATION", "INVARIANT", "INVARIANTS",
            "PROPERTY", "PROPERTIES", "CONSTRAINT", "CONSTRAINTS", "ACTION_CONSTRAINT",
            "ACTION_CONSTRAINTS", "SYMMETRY", "VIEW", "ALIAS", "POSTCONDITION", "CHECK_DEADLOCK"));

    private static final Pattern IDENT = Pattern.compile("[A-Za-z0-9_]*[A-Za-z][A-Za-z0-9_]*");

    private OracleFreezer() {
    }

    /**
     * Build the frozen variant in {@code outDir}.
     *
     * @param root     the parsed (unmutated) root module
     * @param cfg      the parsed model config
     * @param specFile the root module's .tla file
     * @param cfgFile  the model config file
     * @param outDir   empty directory that receives the spec directory's files and the variant
     */
    public static Result build(ModuleNode root, ModelConfig cfg, Path specFile, Path cfgFile, Path outDir)
            throws IOException {
        final String rootName = root.getName().toString();
        Map<String, OpDefNode> topLevel = new LinkedHashMap<>();
        for (OpDefNode d : root.getOpDefs()) {
            Location l = locOf(d);
            if (l != null && rootName.equals(l.source()) && d.getKind() == ASTConstants.UserDefinedOpKind) {
                topLevel.put(d.getName().toString(), d);
            }
        }

        Set<String> behRoots = new HashSet<>();
        for (String n : new String[] { cfg.getSpec(), cfg.getInit(), cfg.getNext() }) {
            if (n != null && !n.trim().isEmpty()) behRoots.add(n.trim());
        }
        Set<OpDefNode> beh = SiteRegions.closure(root, behRoots, null);
        Set<OpDefNode> judging = SiteRegions.judgingClosure(root, cfg);

        Set<OpDefNode> shared = new HashSet<>();
        for (OpDefNode d : judging) {
            if (beh.contains(d) && topLevel.containsValue(d)) shared.add(d);
        }
        if (shared.isEmpty()) return new Result(null, null, Collections.emptyMap(), null);

        // C: judging definitions whose meaning depends on a shared definition.
        Map<OpDefNode, Set<OpDefNode>> refs = new HashMap<>();
        for (OpDefNode d : judging) refs.put(d, directRefs(d.getBody()));
        Set<OpDefNode> copy = new HashSet<>(shared);
        boolean changed = true;
        while (changed) {
            changed = false;
            for (OpDefNode d : judging) {
                if (copy.contains(d)) continue;
                for (OpDefNode r : refs.get(d)) {
                    if (copy.contains(r)) { copy.add(d); changed = true; break; }
                }
            }
        }
        // Copy units: top-level definitions, and named INSTANCE statements whose
        // instantiated operators (I!Op) depend on a shared definition through a substitution.
        Map<String, InstanceNode> instances = new HashMap<>();
        for (InstanceNode in : root.getInstances()) {
            Location l = locOf(in);
            if (in.getName() != null && l != null && rootName.equals(l.source())) {
                instances.put(in.getName().toString(), in);
            }
        }
        Map<String, Unit> units = new LinkedHashMap<>();
        for (OpDefNode d : copy) {
            Location l = locOf(d);
            String name = d.getName().toString();
            if (l != null && !rootName.equals(l.source())) {
                return unsupported("judging definition " + name + " in module " + l.source()
                        + " depends on a shared definition");
            }
            if (!topLevel.containsValue(d)) continue; // LET-local: copied with its enclosing definition
            int bang = name.indexOf('!');
            if (bang < 0) {
                units.put(name, new Unit(name, l, Collections.singletonList(d.getBody()), false));
                continue;
            }
            String inst = name.substring(0, bang);
            InstanceNode in = instances.get(inst);
            if (in == null) return unsupported("instance " + inst + " of " + name + " not found");
            if (!units.containsKey(inst)) {
                units.put(inst, new Unit(inst, locOf(in), Arrays.asList(in.getChildren()), true));
            }
        }
        List<Unit> ordered = new ArrayList<>(units.values());
        ordered.sort(Comparator.comparingInt((Unit u) -> u.loc.beginLine()).thenComparingInt(u -> u.loc.beginColumn()));

        List<String> lines = Files.readAllLines(specFile, StandardCharsets.UTF_8);
        Set<String> taken = takenNames(specFile.getParent(), root);
        Map<String, String> renames = new LinkedHashMap<>();
        for (Unit u : ordered) {
            if (!IDENT.matcher(u.name).matches()) {
                return unsupported("operator " + u.name + " has no identifier name");
            }
            if (!textAt(lines, u.loc.beginLine(), u.loc.beginColumn(), u.name)) {
                return unsupported("definition head of " + u.name + " not found at " + u.loc);
            }
            String fresh = freshName(u.name, taken);
            if (fresh == null) return unsupported("no fresh name of length " + u.name.length() + " for " + u.name);
            taken.add(fresh);
            renames.put(u.name, fresh);
        }

        if (cfg.getConstants() != null) {
            for (int i = 0; i < cfg.getConstants().size(); i++) {
                Object c = cfg.getConstants().elementAt(i);
                if (c instanceof tlc2.util.Vect && ((tlc2.util.Vect<?>) c).size() > 0
                        && renames.containsKey(String.valueOf(((tlc2.util.Vect<?>) c).elementAt(0)))) {
                    return unsupported("definition " + ((tlc2.util.Vect<?>) c).elementAt(0)
                            + " is replaced by a value in the config");
                }
            }
        }
        if (cfg.getModOverrides() != null && !cfg.getModOverrides().isEmpty()) {
            for (Object m : cfg.getModOverrides().values()) {
                if (m instanceof Hashtable) {
                    for (Object k : ((Hashtable<?, ?>) m).keySet()) {
                        if (renames.containsKey(String.valueOf(k))) {
                            return unsupported("definition " + k + " has a module-scoped override in the config");
                        }
                    }
                }
            }
        }

        StringBuilder copies = new StringBuilder();
        copies.append("\\* ---- Frozen judging definitions (mutation engine, OracleFreezer) ----\n");
        for (Unit u : ordered) {
            OpDefNode d = topLevel.get(u.name);
            if (d == null || !d.getInRecursive()) continue;
            StringBuilder decl = new StringBuilder("RECURSIVE ").append(renames.get(u.name));
            FormalParamNode[] ps = d.getParams();
            if (ps.length > 0) {
                decl.append('(');
                for (int i = 0; i < ps.length; i++) {
                    if (ps[i].getArity() > 0) {
                        return unsupported("recursive operator " + u.name + " has operator parameters");
                    }
                    decl.append(i == 0 ? "_" : ", _");
                }
                decl.append(')');
            }
            copies.append(decl).append('\n');
        }
        for (Unit u : ordered) {
            String text;
            try {
                text = copyText(u, lines, renames, topLevel);
            } catch (IllegalStateException e) {
                return unsupported("reference in " + u.name + " not found in the source: " + e.getMessage());
            }
            copies.append(text).append("\n\n");
        }

        Location rl = locOf(root);
        int end = rl.endLine(); // 1-based line of the closing ====
        if (end < 1 || end > lines.size() || !lines.get(end - 1).trim().startsWith("====")) {
            return unsupported("closing ==== of module " + rootName + " not found");
        }

        Files.createDirectories(outDir);
        try (DirectoryStream<Path> ds = Files.newDirectoryStream(specFile.getParent())) {
            for (Path p : ds) {
                if (Files.isRegularFile(p)) Files.copy(p, outDir.resolve(p.getFileName().toString()));
            }
        }
        List<String> out = new ArrayList<>(lines.subList(0, end - 1));
        out.addAll(Arrays.asList(copies.toString().split("\n", -1)));
        out.addAll(lines.subList(end - 1, lines.size()));
        Path variant = outDir.resolve(specFile.getFileName().toString());
        Files.write(variant, (String.join("\n", out) + "\n").getBytes(StandardCharsets.UTF_8));

        String cfgText = new String(Files.readAllBytes(cfgFile), StandardCharsets.UTF_8);
        Path frozenCfg = outDir.resolve(cfgFile.getFileName().toString());
        Files.write(frozenCfg, rewriteConfig(cfgText, renames, cfg.getOverrides()).getBytes(StandardCharsets.UTF_8));
        String leak = verifyIndependent(variant, frozenCfg, renames);
        if (leak != null) return unsupported(leak);
        return new Result(variant, frozenCfg, renames, null);
    }

    /**
     * Re-parse the variant and check that the judging closure of the rewritten config
     * reaches no original copied definition: a missed reference would let a mutation
     * leak into the frozen oracle. Returns null if independent, else the reason.
     */
    @SuppressWarnings("deprecation") // SANY.frontEndMain(SpecObj, String, SanyOutput)
    static String verifyIndependent(Path variant, Path frozenCfg, Map<String, String> renames) {
        // The resolver searches ToolIO's user dir (or the CWD) first; point it at the variant.
        String savedUserDir = util.ToolIO.getUserDir();
        util.ToolIO.setUserDir(variant.getParent().toString());
        try {
            String module = variant.getFileName().toString().replaceFirst("\\.tla$", "");
            tla2sany.modanalyzer.SpecObj so = new tla2sany.modanalyzer.SpecObj(module,
                    new util.SimpleFilenameToStream(variant.getParent().toString()));
            try {
                tla2sany.drivers.SANY.frontEndMain(so, module, new tla2sany.output.SilentSanyOutput());
            } catch (Exception e) {
                return "frozen variant does not parse: " + e.getMessage();
            }
            if (!so.parseErrors.isSuccess() || !so.semanticErrors.isSuccess()) return "frozen variant does not parse";
            ModuleNode root = so.getExternalModuleTable().getModuleNode(util.UniqueString.uniqueStringOf(module));
            ModelConfig cfg = new ModelConfig(frozenCfg.getFileName().toString(),
                    new util.SimpleFilenameToStream(frozenCfg.getParent().toString()));
            cfg.parse();
            for (OpDefNode d : SiteRegions.judgingClosure(root, cfg)) {
                String n = d.getName().toString();
                int bang = n.indexOf('!');
                if (renames.containsKey(bang < 0 ? n : n.substring(0, bang))) {
                    return "frozen judging side still reaches original definition " + n;
                }
            }
            return null;
        } finally {
            util.ToolIO.setUserDir(savedUserDir);
        }
    }

    private static Result unsupported(String why) {
        return new Result(null, null, Collections.emptyMap(), why);
    }

    // -------------------------------------------------------------------------

    /** A copied unit: a top-level definition or a named INSTANCE statement. */
    private static final class Unit {
        final String name;
        final Location loc;
        final List<SemanticNode> walkRoots;
        final boolean instance;

        Unit(String name, Location loc, List<SemanticNode> walkRoots, boolean instance) {
            this.name = name;
            this.loc = loc;
            this.walkRoots = walkRoots;
            this.instance = instance;
        }
    }

    /** Text of one unit with its head and references renamed; throws if a reference is not at its location. */
    private static String copyText(Unit u, List<String> lines, Map<String, String> renames,
                                   Map<String, OpDefNode> topLevel) {
        Location l = u.loc;
        // (line, column) -> (old, new), applied right to left per line.
        TreeMap<Long, String[]> edits = new TreeMap<>();
        edits.put(pos(l.beginLine(), l.beginColumn()), new String[] { u.name, renames.get(u.name) });
        String[] bad = { null };
        // Implicit INSTANCE substitutions (N <- N by name) carry the statement's location.
        Set<String> implicit = new java.util.TreeSet<>();
        Hashtable<Integer, ExploreNode> seen = new Hashtable<>();
        ExplorerVisitor<Void> v = new ExplorerVisitor<Void>() {
            @Override
            public void preVisit(ExploreNode node) {
                SymbolNode op = null;
                Location at = null;
                if (node instanceof OpApplNode) {
                    op = ((OpApplNode) node).getOperator();
                    at = locOf((SemanticNode) node);
                } else if (node instanceof OpArgNode) {
                    op = ((OpArgNode) node).getOp();
                    at = locOf((SemanticNode) node);
                }
                if (op == null || at == null) return;
                if (!(op instanceof OpDefNode)) {
                    // Self-reference of a recursive function definition f[x \in S] == ... f[...]
                    // binds f as a local symbol, not as the top-level OpDefNode.
                    if (!u.instance && op.getName().toString().equals(u.name) && within(at, l)
                            && !sameStart(at, l) && textAt(lines, at.beginLine(), at.beginColumn(), u.name)) {
                        edits.put(pos(at.beginLine(), at.beginColumn()), new String[] { u.name, renames.get(u.name) });
                    }
                    return;
                }
                if (topLevel.get(op.getName().toString()) != op) return;
                if (!within(at, l)) return; // walkGraph also descends into other definitions
                String n = op.getName().toString();
                int bang = n.indexOf('!');
                String head = bang < 0 ? n : n.substring(0, bang); // I!Op is renamed through its instance I
                if (!renames.containsKey(head)) return;
                if (u.instance && bang < 0 && sameSpan(at, l)) {
                    implicit.add(n);
                    return;
                }
                if (!textAt(lines, at.beginLine(), at.beginColumn(), head)) { bad[0] = n + " at " + at; return; }
                edits.put(pos(at.beginLine(), at.beginColumn()), new String[] { head, renames.get(head) });
            }
        };
        for (SemanticNode r : u.walkRoots) if (r != null) r.walkGraph(seen, v);
        if (bad[0] != null) throw new IllegalStateException(bad[0]);
        StringBuilder explicit = new StringBuilder();
        for (String n : implicit) {
            explicit.append(explicit.length() == 0 && !instanceHasWith(lines, l) ? " WITH " : ", ")
                    .append(n).append(" <- ").append(renames.get(n));
        }

        List<String> span = new ArrayList<>();
        for (int ln = l.beginLine(); ln <= l.endLine(); ln++) {
            String s = lines.get(ln - 1);
            if (ln == l.endLine() && l.endColumn() < s.length()) s = s.substring(0, l.endColumn());
            if (ln == l.beginLine()) s = spaces(l.beginColumn() - 1) + s.substring(l.beginColumn() - 1);
            span.add(s);
        }
        for (Map.Entry<Long, String[]> e : edits.descendingMap().entrySet()) {
            int ln = (int) (e.getKey() >> 32);
            int col = (int) (e.getKey() & 0xffffffffL);
            int idx = ln - l.beginLine();
            String s = span.get(idx);
            String[] r = e.getValue();
            span.set(idx, s.substring(0, col - 1) + r[1] + s.substring(col - 1 + r[0].length()));
        }
        if (explicit.length() > 0) span.set(span.size() - 1, span.get(span.size() - 1) + explicit);
        return String.join("\n", span);
    }

    /**
     * Redirect judging entries of the config to the frozen copies and duplicate
     * {@code X <- Y} overrides of copied definitions. Comments are kept verbatim.
     */
    static String rewriteConfig(String text, Map<String, String> renames, Map<String, String> overrides) {
        StringBuilder out = new StringBuilder();
        boolean judgingSection = false;
        int i = 0;
        int n = text.length();
        while (i < n) {
            char c = text.charAt(i);
            if (c == '\\' && i + 1 < n && text.charAt(i + 1) == '*') {
                int e = text.indexOf('\n', i);
                e = e < 0 ? n : e;
                out.append(text, i, e);
                i = e;
            } else if (c == '(' && i + 1 < n && text.charAt(i + 1) == '*') {
                int e = text.indexOf("*)", i + 2);
                e = e < 0 ? n : e + 2;
                out.append(text, i, e);
                i = e;
            } else if (c == '"') {
                int e = text.indexOf('"', i + 1);
                e = e < 0 ? n : e + 1;
                out.append(text, i, e);
                i = e;
            } else if (Character.isLetterOrDigit(c) || c == '_') {
                int e = i;
                while (e < n && (Character.isLetterOrDigit(text.charAt(e)) || text.charAt(e) == '_')) e++;
                String tok = text.substring(i, e);
                if (CFG_KEYWORDS.contains(tok)) {
                    judgingSection = JUDGING_KEYWORDS.contains(tok);
                    out.append(tok);
                } else if (judgingSection && renames.containsKey(tok)) {
                    out.append(renames.get(tok));
                } else {
                    out.append(tok);
                }
                i = e;
            } else {
                out.append(c);
                i++;
            }
        }
        StringBuilder extra = new StringBuilder();
        if (overrides != null) {
            for (Map.Entry<String, String> e : overrides.entrySet()) {
                if (renames.containsKey(e.getKey())) {
                    extra.append("CONSTANT ").append(renames.get(e.getKey())).append(" <- ")
                         .append(e.getValue()).append('\n');
                }
            }
        }
        if (extra.length() > 0) {
            if (out.length() > 0 && out.charAt(out.length() - 1) != '\n') out.append('\n');
            out.append("\\* Overrides of frozen judging copies (OracleFreezer)\n").append(extra);
        }
        return out.toString();
    }

    /**
     * A name of the same length as {@code name} that occurs nowhere in the spec's
     * modules: the original with its tail replaced by the shortest unused suffix.
     */
    static String freshName(String name, Set<String> taken) {
        final String alphabet = "FZQXJKVWYfzqxjkvwy0123456789ABCDEGHILMNOPRSTUabcdeghilmnoprstu_";
        int len = name.length();
        for (int k = 1; k <= Math.min(len, 3); k++) {
            String prefix = name.substring(0, len - k);
            int[] idx = new int[k];
            while (true) {
                StringBuilder sb = new StringBuilder(prefix);
                for (int j = 0; j < k; j++) sb.append(alphabet.charAt(idx[j]));
                String cand = sb.toString();
                if (!cand.equals(name) && Character.isLetter(cand.charAt(0)) && IDENT.matcher(cand).matches()
                        && !taken.contains(cand) && !RESERVED.contains(cand)
                        && !cand.startsWith("WF_") && !cand.startsWith("SF_")) {
                    return cand;
                }
                int j = k - 1;
                while (j >= 0 && ++idx[j] == alphabet.length()) { idx[j] = 0; j--; }
                if (j < 0) break;
            }
        }
        return null;
    }

    /** Every identifier-like token in the spec directory's modules, plus all names SANY knows. */
    private static Set<String> takenNames(Path dir, ModuleNode root) throws IOException {
        Set<String> s = new HashSet<>();
        Pattern tok = Pattern.compile("[A-Za-z0-9_]+");
        try (DirectoryStream<Path> ds = Files.newDirectoryStream(dir, "*.tla")) {
            for (Path p : ds) {
                Matcher m = tok.matcher(new String(Files.readAllBytes(p), StandardCharsets.UTF_8));
                while (m.find()) s.add(m.group());
            }
        }
        for (OpDefNode d : root.getOpDefs()) s.add(d.getName().toString());
        for (SymbolNode c : root.getConstantDecls()) s.add(c.getName().toString());
        for (SymbolNode v : root.getVariableDecls()) s.add(v.getName().toString());
        return s;
    }

    private static Set<OpDefNode> directRefs(SemanticNode body) {
        Set<OpDefNode> out = new HashSet<>();
        if (body == null) return out;
        java.util.ArrayDeque<OpDefNode> q = new java.util.ArrayDeque<>();
        body.walkGraph(new Hashtable<Integer, ExploreNode>(), new ExplorerVisitor<Void>() {
            @Override
            public void preVisit(ExploreNode node) {
                if (node instanceof OpApplNode && ((OpApplNode) node).getOperator() instanceof OpDefNode) {
                    q.add((OpDefNode) ((OpApplNode) node).getOperator());
                } else if (node instanceof OpArgNode && ((OpArgNode) node).getOp() instanceof OpDefNode) {
                    q.add((OpDefNode) ((OpArgNode) node).getOp());
                }
            }
        });
        out.addAll(q);
        return out;
    }

    private static boolean textAt(List<String> lines, int line, int col, String name) {
        if (line < 1 || line > lines.size()) return false;
        String s = lines.get(line - 1);
        if (col < 1 || col - 1 + name.length() > s.length()) return false;
        if (!s.startsWith(name, col - 1)) return false;
        int after = col - 1 + name.length();
        return after == s.length() || !(Character.isLetterOrDigit(s.charAt(after)) || s.charAt(after) == '_');
    }

    private static boolean sameStart(Location a, Location b) {
        return a.beginLine() == b.beginLine() && a.beginColumn() == b.beginColumn();
    }

    private static boolean sameSpan(Location a, Location b) {
        return a.beginLine() == b.beginLine() && a.beginColumn() == b.beginColumn()
                && a.endLine() == b.endLine() && a.endColumn() == b.endColumn();
    }

    /** True if the INSTANCE statement at {@code l} already has a WITH clause. */
    private static boolean instanceHasWith(List<String> lines, Location l) {
        StringBuilder sb = new StringBuilder();
        for (int ln = l.beginLine(); ln <= l.endLine(); ln++) sb.append(lines.get(ln - 1)).append('\n');
        return Pattern.compile("\\bWITH\\b").matcher(sb).find();
    }

    private static boolean within(Location in, Location outer) {
        long a = pos(in.beginLine(), in.beginColumn());
        return a >= pos(outer.beginLine(), outer.beginColumn()) && a <= pos(outer.endLine(), outer.endColumn())
                && outer.source().equals(in.source());
    }

    private static long pos(int line, int col) {
        return ((long) line << 32) | (col & 0xffffffffL);
    }

    private static String spaces(int k) {
        char[] c = new char[Math.max(0, k)];
        Arrays.fill(c, ' ');
        return new String(c);
    }

    private static Location locOf(SemanticNode n) {
        return n != null && n.getTreeNode() != null ? n.getTreeNode().getLocation() : null;
    }
}
