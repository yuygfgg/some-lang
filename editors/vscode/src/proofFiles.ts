export type ProofKind = "assertion" | "foreign";

export function proofAt(line: string, column: number): ProofKind | undefined {
    // A short example can put a declaration and an assertion on one line.
    let kind: ProofKind | undefined;
    for (const match of line.matchAll(/\b(?:(?:proof|local)_(?:assert|reach)|requires|extern\s*"C"\s*fn)\b/g)) {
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
