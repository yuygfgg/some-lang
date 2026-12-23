export type ProofKind = "assertion" | "foreign";

export function proofAt(line: string, column: number): ProofKind | undefined {
    // A short example can put a declaration and an assertion on one line.
    // A package named law is still an ordinary import.
    const law = /^\s*(?:export\s+)?(?:import\s+law\s+(?!as\b)[./A-Za-z_]|law\s+[A-Za-z_]\w*\s*\()/;
    let kind: ProofKind | undefined = law.test(line) ? "assertion" : undefined;
    const targets = /\b(?:requires|extern\s*"C"\s*fn|prove(?=\s*(?:\{|[A-Za-z_]))|given(?=\s+[A-Za-z_]))\b|#[A-Za-z_]\w*/g;
    for (const match of line.matchAll(targets)) {
        if (kind && match.index > column) break;
        kind = match[0].startsWith("extern") ? "foreign" : "assertion";
    }
    return kind;
}

export function proofFiles(source: string, preferred?: ProofKind) {
    const base = source.slice(0, -".lang".length);
    const files = [base + ".lean", base + ".ffi.lean"];
    return preferred === "foreign" ? files.reverse() : files;
}
