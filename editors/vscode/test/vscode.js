const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const { setTimeout: delay } = require("node:timers/promises");
const vscode = require("vscode");

const source = `fn increment(x: i64) -> i64 { x + 1 }
interface<T> fn number(x: &T) -> i64;
impl number(x: &i64) { *x }
fn main() -> void {
    let inferred = increment(41);
    let annotated: i64 = inferred;
    let _ = annotated;
}
`;

const transformed = `import /meta as m;
fn main() -> void {
    let value: i64 = @(|input| m::replace(m::text("false"))) {};
}
`;

const tableExample = `import /sql;
@(table)
struct Player { id: i64; }
fn main() -> void {}
`;

const matrixExample = `fn main() -> void {
    let @matrix = matrix_from_values(1, 1, [7]);
    let layout = RowLayout { first: 0, count: 1, step: 1 };
    let result = try_row_layout(matrix_rows(&mut matrix), layout);
}
`;

async function followBuiltin(doc, name, file) {
    const root = vscode.workspace.getConfiguration("some-lang.server").get("stdRoot");
    const at = doc.positionAt(doc.getText().indexOf(name));
    const targets = await vscode.commands.executeCommand("vscode.executeDefinitionProvider", doc.uri, at);
    assert.equal(targets.length, 1, `Expected one definition for ${name}`);
    const [{ uri, range }] = targets;
    assert.equal(uri.fsPath, path.join(root, "prelude", "builtins", file));
    const target = await vscode.workspace.openTextDocument(uri);
    assert.equal(target.getText(range), name);
    const symbols = await vscode.commands.executeCommand("vscode.executeDocumentSymbolProvider", uri);
    assert.ok(symbols.some(symbol => symbol.name === name), `Missing ${name} in ${file}`);
    await expectError(uri, false);
    return target;
}

async function expectError(uri, expected) {
    const deadline = Date.now() + 15_000;
    while (Date.now() < deadline) {
        const errors = vscode.languages.getDiagnostics(uri)
            .filter(d => d.source === "some-lang" && d.severity === vscode.DiagnosticSeverity.Error);
        if (Boolean(errors.length) === expected) return errors[0];
        await delay(50);
    }
    assert.fail(`Expected error: ${expected}. Got ${JSON.stringify(vscode.languages.getDiagnostics(uri))}`);
}

async function preview(editor, command) {
    const before = editor.document.getText();
    await vscode.commands.executeCommand(command);
    const side = vscode.window.visibleTextEditors.find(e => e.document.uri.scheme === "some-lang-expansion");
    assert.ok(side, `Expected a preview for ${command}`);
    assert.notEqual(side.viewColumn, editor.viewColumn);
    assert.equal(side.document.languageId, "some-lang");
    assert.notEqual(vscode.workspace.fs.isWritableFileSystem(side.document.uri.scheme), true);
    assert.equal(vscode.window.activeTextEditor.document, editor.document);
    assert.equal(editor.document.getText(), before);
    assert.ok(editor.document.isDirty, "Showing an expansion must not save the source");
    return side;
}

async function checkExpansions(editor, execute, replace) {
    const doc = editor.document;
    await replace(0, doc.getText().length, tableExample);
    const at = doc.positionAt(tableExample.indexOf("table") + 2);
    const root = vscode.workspace.getConfiguration("some-lang.server").get("stdRoot");
    for (const command of ["executeDefinitionProvider", "executeImplementationProvider"]) {
        const targets = await execute(command, at);
        assert.equal(targets.length, 1, `Expected one table target for ${command}`);
        const [{ uri, range }] = targets;
        assert.equal(uri.fsPath, path.join(root, "sql", "derive.lang"));
        const target = await vscode.workspace.openTextDocument(uri);
        assert.equal(target.getText(range), "table");
    }
    const hover = await execute("executeHoverProvider", at);
    assert.match(hover[0].contents[0].value, /\btable\b/);

    editor.selection = new vscode.Selection(at, at);
    const macro = await preview(editor, "some-lang.showExpansion");
    assert.match(macro.document.getText(), /struct Player\b/);
    assert.match(macro.document.getText(), /struct PlayerColumns\b/);
    assert.doesNotMatch(macro.document.getText(), /fn main\b/);
    const whole = await preview(editor, "some-lang.showExpandedDocument");
    assert.match(whole.document.getText(), /struct PlayerColumns\b/);
    assert.match(whole.document.getText(), /fn main\b/);

    await replace(tableExample.indexOf("Player"), "Player".length, "Member");
    editor.selection = new vscode.Selection(at, at);
    const updated = await preview(editor, "some-lang.showExpansion");
    assert.match(updated.document.getText(), /struct MemberColumns\b/);
    assert.doesNotMatch(updated.document.getText(), /PlayerColumns/);
    await vscode.window.showTextDocument(updated.document, updated.viewColumn);
    await vscode.commands.executeCommand("workbench.action.closeActiveEditor");
    await vscode.window.showTextDocument(doc, editor.viewColumn);
}

async function checkRouteInputs() {
    const file = path.resolve(__dirname, "../../../examples/web_notes/app.lang");
    const doc = await vscode.workspace.openTextDocument(file);
    const text = doc.getText();
    const at = name => doc.positionAt(text.indexOf(name));
    const execute = (command, ...args) => vscode.commands.executeCommand("vscode." + command, doc.uri, ...args);
    const show = at("show(id:");
    const hover = await execute("executeHoverProvider", show);
    assert.match(hover[0].contents[0].value, /fn show\(id: i64\)/);

    const title = doc.positionAt(text.indexOf("json.title") + "json.".length);
    const [field] = await execute("executeDefinitionProvider", title);
    assert.equal(field.uri.fsPath, file);
    assert.equal(doc.offsetAt(field.range.start), text.indexOf("title: String"));
    const [reply] = await execute("executeDefinitionProvider", at('text("ok")'));
    assert.equal(reply.uri.fsPath, path.join(path.dirname(file), "reply.lang"));

    // A string token covering the whole fragment would hide TextMate's colors.
    const { data } = await execute("provideDocumentSemanticTokens");
    let line = 0, column = 0, found = false;
    for (let i = 0; i < data.length; i += 5) {
        line += data[i];
        column = (data[i] ? 0 : column) + data[i + 1];
        if (line === show.line && column === show.character && data[i + 2] === "show".length) {
            found = true;
        }
    }
    assert.ok(found, "Expected a separate semantic token for the route handler");
}

async function checkProofAction() {
    const folder = process.env.SOME_LANG_TEST_DIR;
    const file = path.join(folder, "proof example.lang");
    const proof = path.join(folder, "proof example.lean");
    const shadow = path.join(folder, "proof example.ffi.lean");
    fs.writeFileSync(file, 'extern "C" fn sample() -> u32;\nfn main() -> void { #ok assert true; }\nprove { holds main#ok; }\n');
    const doc = await vscode.workspace.openTextDocument(file);
    const header = "import SomeLang.FFI.Refine\n";
    fs.writeFileSync(shadow, header);
    const draft = await vscode.window.showTextDocument(vscode.Uri.file(shadow));
    assert.ok(await draft.edit(edit => edit.insert(new vscode.Position(0, 0), "-- Draft\n")));
    await vscode.commands.executeCommand("some-lang.addProofs", doc.uri);
    assert.ok(draft.document.isDirty);
    assert.equal(fs.readFileSync(shadow, "utf8"), header);
    assert.equal(fs.existsSync(proof), false);
    await draft.document.save();

    const column = (await vscode.window.showTextDocument(doc)).viewColumn;
    async function quickFix(keyword, expected) {
        await vscode.window.showTextDocument(doc, column);
        const at = doc.positionAt(doc.getText().indexOf(keyword));
        const actions = await vscode.commands.executeCommand(
            "vscode.executeCodeActionProvider", doc.uri, new vscode.Range(at, at), "quickfix",
        );
        const fix = actions.find(a => a.command?.command === "some-lang.addProofs");
        assert.ok(fix, `Expected the proof template Quick Fix for ${keyword}`);
        await vscode.commands.executeCommand(fix.command.command, ...fix.command.arguments);
        assert.equal(vscode.window.activeTextEditor.document.uri.fsPath, expected);
    }
    await quickFix("#ok", proof);
    const text = fs.readFileSync(proof, "utf8");
    assert.match(text, /theorem main\.program\.assertion_ok_proof : main\.program\.assertion_ok := by\n  some_auto/);
    const spec = fs.readFileSync(shadow, "utf8");
    assert.match(spec, /:= \.unknown\nsome_lang refine "sample" using/);
    await quickFix("extern", shadow);
    const editor = await vscode.window.showTextDocument(doc, column);
    const cursor = doc.positionAt(doc.getText().indexOf("sample"));
    editor.selection = new vscode.Selection(cursor, cursor);
    await vscode.commands.executeCommand("some-lang.addProofs");
    assert.equal(vscode.window.activeTextEditor.document.uri.fsPath, shadow);
    assert.equal(fs.readFileSync(proof, "utf8"), text);
    assert.equal(fs.readFileSync(shadow, "utf8"), spec);
}

exports.run = async function run() {
    const file = path.join(process.env.SOME_LANG_TEST_DIR, "main.lang");
    fs.writeFileSync(file, source);
    const doc = await vscode.workspace.openTextDocument(file);
    const editor = await vscode.window.showTextDocument(doc);
    assert.equal(doc.languageId, "some-lang");
    await vscode.extensions.getExtension("some-lang.some-lang").activate();

    const { uri } = doc;
    const call = doc.positionAt(source.lastIndexOf("increment") + 3);
    const execute = (command, ...args) => vscode.commands.executeCommand("vscode." + command, uri, ...args);
    const tokens = await execute("provideDocumentSemanticTokens");
    assert.ok(tokens?.data.length > 0, "Expected semantic tokens");
    const items = await execute("executeCompletionItemProvider", call);
    assert.ok(items.items.some(item => item.label === "increment"), "Expected function completion");
    const definitions = await execute("executeDefinitionProvider", call);
    assert.ok(definitions.length, "Expected a function definition");
    const operation = doc.positionAt(source.indexOf("number"));
    const impls = await execute("executeImplementationProvider", operation);
    assert.equal(impls.length, 1);
    assert.equal(doc.offsetAt(impls[0].range.start), source.lastIndexOf("number"));
    const symbols = await execute("executeDocumentSymbolProvider");
    assert.ok(symbols.some(symbol => symbol.name === "increment"), "Expected an outline entry");

    const range = new vscode.Range(doc.positionAt(0), doc.positionAt(source.length));
    const hints = await execute("executeInlayHintProvider", range);
    const types = hints.filter(hint => hint.kind === vscode.InlayHintKind.Type);
    assert.equal(types.length, 1, "Only the unannotated binding should have a type hint");
    assert.equal(types[0].label, ": i64");
    assert.equal(doc.offsetAt(types[0].position), source.indexOf("inferred") + "inferred".length);

    const arg = source.indexOf("41");
    const help = await execute("executeSignatureHelpProvider", doc.positionAt(arg));
    assert.match(help.signatures[0].label, /increment.*i64/);
    assert.equal(help.activeParameter, 0);

    async function replace(start, length, text) {
        const range = new vscode.Range(doc.positionAt(start), doc.positionAt(start + length));
        assert.ok(await editor.edit(edit => edit.replace(range, text)));
    }
    await replace(arg, 2, "false");
    await expectError(uri, true);
    await replace(arg, 5, "41");
    await expectError(uri, false);
    await doc.save();

    await vscode.commands.executeCommand("some-lang.restartServer");
    const hovers = await execute("executeHoverProvider", call);
    assert.match(hovers[0].contents[0].value, /increment.*i64/);

    // The default mode must check the generated expression at its source site.
    await replace(0, source.length, transformed);
    const diagnostic = await expectError(uri, true);
    assert.equal(diagnostic.code, "T001");
    assert.equal(diagnostic.range.start.line, 2);
    await replace(transformed.indexOf("false"), 5, "42");
    await expectError(uri, false);
    await checkExpansions(editor, execute, replace);
    await replace(0, doc.getText().length, matrixExample);
    await doc.save();
    const matrix = await followBuiltin(doc, "try_row_layout", "matrix.lang");
    await expectError(uri, false);
    await followBuiltin(matrix, "RowLayout", "types.lang");
    await checkRouteInputs();
    await checkProofAction();
    console.log("some-lang VS Code integration passed");
};
