const assert = require("node:assert/strict");
const fs = require("node:fs");
const { before, test } = require("node:test");
const onig = require("vscode-oniguruma");
const { Registry, INITIAL } = require("vscode-textmate");

const manifest = require("../package.json");
const [grammar] = manifest.contributes.grammars;
let language;

before(async () => {
    await onig.loadWASM(fs.readFileSync(require.resolve("vscode-oniguruma/release/onig.wasm")));
    const registry = new Registry({
        onigLib: Promise.resolve(onig),
        loadGrammar: async () => require("../" + grammar.path),
    });
    language = await registry.loadGrammar(grammar.scopeName);
});

function tokens(source) {
    let stack = INITIAL;
    return source.split("\n").flatMap(line => {
        const result = language.tokenizeLine(line, stack);
        stack = result.ruleStack;
        return result.tokens.map(token => [
            line.slice(token.startIndex, token.endIndex),
            token.scopes.at(-1),
        ]);
    });
}

test("uses the compiler's reserved words and primitive type names", () => {
    const source = fs.readFileSync(require.resolve("../../../src/frontend/token.rs"), "utf8");
    const names = [...source.matchAll(/^\s*\w+\s*=>\s*"(\w+)",/gm)];
    assert.ok(names.length > 0);
    for (const [, name] of names) {
        assert.match(tokens(name)[0][1], /^(keyword|constant\.language|storage\.type)\./, name);
    }
});

test("distinguishes ranges, literals and generic functions", () => {
    const parts = tokens("fn read<T>() { 0..10; 4.5e-3; 0xA_B; 0b10; }");
    const numbers = parts.filter(([, scope]) => scope.startsWith("constant.numeric"));
    assert.deepEqual(numbers.map(([text]) => text), ["0", "10", "4.5e-3", "0xA_B", "0b10"]);
    assert.equal(new Map(parts).get("read"), "entity.name.function.some-lang");
});

test("infix function names preserve adjacent operands", () => {
    const parts = tokens("a`geom::dot::<Array<i64>>`b`combine`c");
    const functions = parts.filter(([, scope]) => scope === "entity.name.function.some-lang");
    assert.deepEqual(functions.map(([text]) => text), ["dot", "combine"]);
    assert.equal(new Map(parts).get("geom"), "entity.name.namespace.some-lang");
    assert.equal(new Map(parts).get("i64"), "storage.type.primitive.some-lang");
    assert.equal(new Map(parts).get("`"), "keyword.operator.some-lang");
});

test("contextual words can also name values", () => {
    const parts = tokens("private n: i64; owned interface I; no_park no_affinity model {}");
    const modifiers = parts.filter(([, scope]) => scope === "storage.modifier.some-lang");
    assert.deepEqual(modifiers.map(([text]) => text), ["private", "owned", "no_park", "no_affinity", "model"]);
    const signature = tokens('extern "C" fn now() -> u64 no_affinity no_park;');
    assert.deepEqual(signature.filter(([, scope]) => scope === "storage.modifier.some-lang")
        .map(([text]) => text), ["no_affinity", "no_park"]);
    assert.ok(tokens("let model = no_park;").every(([, scope]) => scope !== "storage.modifier.some-lang"));
});

test("proof markers and scoped keywords keep their own syntax", () => {
    const parts = tokens("import law ./L; #ok assert true; prove f { given P(T); reach #ok; holds #ok; }");
    const scopes = new Map(parts);
    for (const word of ["law", "assert", "prove", "given", "reach", "holds"]) {
        assert.equal(scopes.get(word), "keyword.other.some-lang", word);
    }
    assert.equal(scopes.get("#ok"), "entity.name.label.some-lang");
    const ordinary = new Map(tokens("let law = prove(holds);"));
    for (const word of ["law", "prove", "holds"]) {
        assert.notEqual(ordinary.get(word), "keyword.other.some-lang", word);
    }
    assert.ok(tokens('r#"#label"#').every(([, scope]) => scope === "string.quoted.other.raw.some-lang"));
});

test("raw strings preserve comments, escapes and unmatched fences across lines", () => {
    const parts = tokens('r##"// "\\n"#\ntrue"##; /* false */ "ok\\n" // done');
    const scopes = new Map(parts);
    assert.equal(scopes.get('// "\\n"#'), "string.quoted.other.raw.some-lang");
    assert.equal(scopes.get("true"), "string.quoted.other.raw.some-lang");
    assert.equal(scopes.get(" false "), "comment.block.some-lang");
    assert.equal(scopes.get("\\n"), "constant.character.escape.some-lang");
    assert.equal(scopes.get("// done"), "comment.line.double-slash.some-lang");
});
