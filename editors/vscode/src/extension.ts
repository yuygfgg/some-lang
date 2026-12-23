import { commands, ExtensionContext, window, workspace } from "vscode";
import { LanguageClient, LanguageClientOptions } from "vscode-languageclient/node";
import { registerExpansions } from "./expansion";
import { registerProofs } from "./proofs";
import { serverOptions } from "./server";

let client: LanguageClient | undefined;
let pending = Promise.resolve();

export function activate(context: ExtensionContext) {
    if (!workspace.isTrusted) {
        return;
    }

    const files = workspace.createFileSystemWatcher("**/{*.lang,*.lean,some.toml}");
    const laws = workspace.createFileSystemWatcher("**/.some-build/lean/laws/*.json");
    const output = window.createOutputChannel("some-lang", { log: true });
    const options: LanguageClientOptions = {
        documentSelector: [{ scheme: "file", language: "some-lang" }],
        synchronize: { fileEvents: [files, laws] },
        outputChannel: output,
    };

    // Serialize changes so only one client owns the editor providers at a time.
    function restart() {
        pending = pending.then(async () => {
            await client?.dispose();
            client = undefined;
            const settings = workspace.getConfiguration("some-lang.server");
            const server = await serverOptions(
                settings.get("path", ""),
                settings.get("stdRoot", ""),
                settings.get("meta", "interpreted"),
            );
            output.info(`Starting ${server.command} ${server.args.join(" ")}`);
            const next = new LanguageClient("some-lang", "some-lang", server, options);
            try {
                await next.start();
                client = next;
            } catch {
                // The client displays the startup error and links to this output.
                output.info("Check some-lang.server.path and some-lang.server.stdRoot in User Settings.");
            }
        }).catch((error) => {
            output.error(error.message);
            void window.showErrorMessage(`some-lang: ${error.message}`, "Open User Settings").then(action => {
                if (action) {
                    void commands.executeCommand("workbench.action.openSettings", "@ext:some-lang.some-lang");
                }
            });
        });
        return pending;
    }

    registerProofs(context);
    registerExpansions(context, async () => {
        await pending;
        return client;
    });
    context.subscriptions.push(
        files,
        laws,
        output,
        commands.registerCommand("some-lang.restartServer", restart),
        workspace.onDidChangeConfiguration(event => {
            if (event.affectsConfiguration("some-lang.server")) {
                void restart();
            }
        }),
    );
    return restart();
}

export async function deactivate() {
    await pending;
    await client?.dispose();
}
