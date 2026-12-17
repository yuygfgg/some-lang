import { basename } from "node:path";
import { commands, ExtensionContext, Uri, ViewColumn, window, workspace } from "vscode";
import type { LanguageClient, Range } from "vscode-languageclient/node";

const scheme = "some-lang-expansion";
type Expansion = { name: string; expansion: string; range: Range };

export function registerExpansions(context: ExtensionContext, getClient: () => Promise<LanguageClient | undefined>) {
    // The editor owns each read-only snapshot once openTextDocument resolves.
    const opening = new Map<string, string>();
    let latest = 0;

    async function openSnapshot(uri: Uri, text: string) {
        const key = uri.toString();
        opening.set(key, text);
        try {
            return await workspace.openTextDocument(uri);
        } finally {
            opening.delete(key);
        }
    }

    async function show(wholeFile: boolean) {
        const editor = window.activeTextEditor;
        if (!editor || editor.document.uri.scheme !== "file" || editor.document.languageId !== "some-lang") {
            return;
        }
        const { document, selection } = editor;
        const version = document.version;
        const request = ++latest;
        const client = await getClient();
        const current = () => request === latest && client?.isRunning() &&
            window.activeTextEditor?.document === document && document.version === version;
        if (!client || !current()) {
            return;
        }

        try {
            const convert = client.code2ProtocolConverter;
            const params = wholeFile
                ? { textDocument: convert.asTextDocumentIdentifier(document) }
                : convert.asTextDocumentPositionParams(document, selection.active);
            const result = await client.sendRequest<Expansion | null>("some-lang/expandMacro", params);
            if (!current()) {
                return;
            }
            if (!result) {
                void window.showInformationMessage(wholeFile
                    ? "some-lang: No expanded source is available for this file."
                    : "some-lang: No expansion is available at the cursor.");
                return;
            }
            // A new URI also refreshes a preview after a dependency changes.
            const source = basename(document.fileName, ".lang");
            const line = wholeFile ? "" : `.${result.range.start.line + 1}`;
            const uri = Uri.from({ scheme, path: `/${source}${line}.expanded.lang`, query: String(request) });
            const preview = await openSnapshot(uri, result.expansion);
            if (current()) {
                await window.showTextDocument(preview, {
                    viewColumn: ViewColumn.Beside, preserveFocus: true, preview: true,
                });
            }
        } catch (error) {
            if (current()) {
                void window.showErrorMessage(`some-lang: Could not show expansion. ${String(error)}`);
            }
        }
    }

    context.subscriptions.push(
        workspace.registerTextDocumentContentProvider(scheme, {
            provideTextDocumentContent: uri => opening.get(uri.toString()),
        }),
        commands.registerCommand("some-lang.showExpansion", () => show(false)),
        commands.registerCommand("some-lang.showExpandedDocument", () => show(true)),
    );
}
