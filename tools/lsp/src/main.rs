//! Start a local language server over standard input and output.

mod expansion;
mod features;
mod highlight;
mod implementations;
mod index;
mod positions;
mod server;
mod signature;
mod symbols;

use std::{error::Error, path::PathBuf};

use lsp_server::Connection;
use serde_json::json;
use some_lang::driver::editor::{validate_std_root, MetaMode};

const USAGE: &str = "usage: some-lang-lsp --std-root DIR [--stdio] [--meta off|interpreted|full]";

fn main() -> Result<(), Box<dyn Error>> {
    let mut std_root = None;
    let mut meta = None;
    let mut args = std::env::args_os().skip(1);
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("--help" | "-h") => {
                println!("{USAGE}");
                return Ok(());
            }
            Some("--version") => {
                println!("some-lang-lsp {}", env!("CARGO_PKG_VERSION"));
                return Ok(());
            }
            Some("--stdio") => {}
            Some("--meta") if meta.is_none() => {
                meta = Some(match args.next().as_deref().and_then(|s| s.to_str()) {
                    Some("off") => MetaMode::Off,
                    Some("interpreted") => MetaMode::Interpreted,
                    Some("full") => MetaMode::Full,
                    _ => return Err(USAGE.into()),
                });
            }
            Some("--std-root") if std_root.is_none() => {
                std_root = Some(PathBuf::from(args.next().ok_or(USAGE)?));
            }
            _ => return Err(USAGE.into()),
        }
    }

    let std_root = std_root.ok_or(USAGE)?;
    let std_root = std_root
        .canonicalize()
        .map_err(|e| format!("--std-root {}: {e}", std_root.display()))?;
    validate_std_root(&std_root).map_err(|e| format!("--std-root: {e}"))?;

    let (connection, threads) = Connection::stdio();
    let (id, params) = connection.initialize_start()?;
    let refresh_tokens = params["capabilities"]["workspace"]["semanticTokens"]["refreshSupport"]
        .as_bool()
        .unwrap_or(false);
    connection.initialize_finish(
        id,
        json!({
            "serverInfo": {"name": "some-lang-lsp", "version": env!("CARGO_PKG_VERSION")},
            "capabilities": {
                "positionEncoding": "utf-16",
                "textDocumentSync": {"openClose": true, "change": 1, "save": true},
                "completionProvider": {"triggerCharacters": [".", ":", "#"]},
                "hoverProvider": true,
                "inlayHintProvider": true,
                "signatureHelpProvider": {"triggerCharacters": ["(", ",", "`"]},
                "definitionProvider": true,
                "implementationProvider": true,
                "experimental": {"expandMacro": true},
                "documentSymbolProvider": true,
                "semanticTokensProvider": {"legend": highlight::legend(), "full": true}
            }
        }),
    )?;
    server::run(
        connection,
        std_root,
        meta.unwrap_or_default(),
        refresh_tokens,
    )?;
    threads.join()?;
    Ok(())
}

#[cfg(test)]
mod tests;
