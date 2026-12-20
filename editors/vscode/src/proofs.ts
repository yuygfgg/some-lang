import { execFile } from "node:child_process";
import { dirname } from "node:path";
import { promisify } from "node:util";
import {
    CodeAction, CodeActionKind, commands, ExtensionContext, languages, ProgressLocation,
    Uri, ViewColumn, window, workspace,
} from "vscode";
import { proofOptions } from "./server";

const command = "some-lang.addProofs";
const title = "Create or Update Lean Proofs";

async function addProofs(uri = window.activeTextEditor?.document.uri) {
    if (!workspace.isTrusted || uri?.scheme !== "file" || !uri.path.endsWith(".lang")) {
        return;
    }
    const proof = uri.with({ path: uri.path.slice(0, -5) + ".lean" });
    const paths = [uri.fsPath, proof.fsPath];
    if (workspace.textDocuments.some(doc => doc.isDirty && paths.includes(doc.uri.fsPath))) {
        void window.showWarningMessage("Save the source and its Lean proof before generating templates.");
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
        if (await workspace.fs.stat(proof).then(() => true, () => false)) {
            await window.showTextDocument(proof, { viewColumn: ViewColumn.Beside, preview: false });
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
                if (!/\bproof_assert\b/.test(document.lineAt(range.start.line).text)) {
                    return [];
                }
                const action = new CodeAction(title, CodeActionKind.QuickFix);
                action.command = { title, command, arguments: [document.uri] };
                return [action];
            },
        }, { providedCodeActionKinds: [CodeActionKind.QuickFix] }),
    );
}
