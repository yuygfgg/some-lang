import { execFile } from "node:child_process";
import { dirname } from "node:path";
import { promisify } from "node:util";
import {
    CodeAction, CodeActionKind, commands, ExtensionContext, languages, ProgressLocation,
    Position, TextDocument, Uri, ViewColumn, window, workspace,
} from "vscode";
import { proofAt, proofFiles, ProofKind } from "./proofFiles";
import { proofOptions } from "./server";

const command = "some-lang.addProofs";
const title = "Create or Update Lean Proofs";

function targetAt(document: TextDocument, at: Position) {
    return proofAt(document.lineAt(at.line).text, at.character);
}

async function addProofs(uri = window.activeTextEditor?.document.uri, preferred?: ProofKind) {
    if (!workspace.isTrusted || uri?.scheme !== "file" || !uri.path.endsWith(".lang")) {
        return;
    }
    const editor = window.activeTextEditor;
    if (!preferred && editor?.document.uri.fsPath === uri.fsPath) {
        preferred = targetAt(editor.document, editor.selection.active);
    }
    const proofs = proofFiles(uri.fsPath, preferred);
    const inputs = [uri.fsPath, ...proofs];
    const unsaved = workspace.textDocuments.find(doc =>
        doc.isDirty && doc.uri.scheme === "file" && inputs.includes(doc.uri.fsPath));
    if (unsaved) {
        void window.showWarningMessage(`Save ${unsaved.uri.fsPath} before generating Lean templates.`);
        return;
    }
    try {
        const settings = workspace.getConfiguration("some-lang");
        const options = await proofOptions(
            settings.get("compiler.path", ""), settings.get("server.path", ""),
            settings.get("server.stdRoot", ""), uri.fsPath,
        );
        const { stdout } = await window.withProgress(
            { location: ProgressLocation.Notification, title: "Inspecting some-lang proof obligations" },
            () => promisify(execFile)(options.command, options.args, { cwd: dirname(uri.fsPath) }),
        );
        if (stdout.trim()) {
            void window.showInformationMessage(stdout.trim());
        }
        for (const path of proofs) {
            const proof = Uri.file(path);
            if (await workspace.fs.stat(proof).then(() => true, () => false)) {
                await window.showTextDocument(proof, { viewColumn: ViewColumn.Beside, preview: false });
                break;
            }
        }
    } catch (error) {
        void window.showErrorMessage("some-lang: " + String(error));
    }
}

export function registerProofs(context: ExtensionContext) {
    context.subscriptions.push(
        commands.registerCommand(command, addProofs),
        languages.registerCodeActionsProvider({ language: "some-lang", scheme: "file" }, {
            provideCodeActions(document, range, context) {
                if (context.only && !context.only.contains(CodeActionKind.QuickFix)) {
                    return [];
                }
                const kind = targetAt(document, range.start);
                if (!kind) return [];
                const action = new CodeAction(title, CodeActionKind.QuickFix);
                action.command = { title, command, arguments: [document.uri, kind] };
                return [action];
            },
        }, { providedCodeActionKinds: [CodeActionKind.QuickFix] }),
    );
}
