#!/bin/sh
set -eu

# Use the desktop executable. The "code" shell launcher can return before tests finish.
editor="${1:?Pass the absolute path to the VS Code desktop executable.}"
profile="$(mktemp -d)"
trap 'rm -r "$profile"' EXIT
export SOME_LANG_TEST_DIR="$profile"

cargo build --locked --no-default-features -p some-lang-lsp -p some-lang --target-dir ../../target
# Check the transformation libraries before starting the editor's diagnostic timer.
printf '%s\n' 'import /meta as m; import /string as str; fn main() -> void {}' > "$profile/prepare.lang"
../../target/debug/some-lang check "$profile/prepare.lang" --std-root "$(cd ../../std && pwd)"
mkdir -p "$profile/user/User"
node > "$profile/user/User/settings.json" <<'JS'
const { resolve } = require("node:path");
console.log(JSON.stringify({
    "some-lang.server.path": resolve("../../target/debug/some-lang-lsp"),
    "some-lang.server.stdRoot": resolve("../../std"),
}));
JS

if [ "$#" -eq 2 ]; then
    code --user-data-dir="$profile/user" --extensions-dir="$profile/extensions" --install-extension "$2"
    # VS Code requires a development target to run tests. Use an empty one so
    # the installed extension runs in production mode.
    extension="$profile/runner"
    mkdir "$extension"
    echo '{"name":"runner","publisher":"test","version":"1.0.0","engines":{"vscode":"^1.100.0"}}' > "$extension/package.json"
else
    extension="$PWD"
fi

"$editor" --new-window --skip-welcome --skip-release-notes --disable-telemetry \
    --user-data-dir="$profile/user" --extensions-dir="$profile/extensions" \
    --extensionDevelopmentPath="$extension" --extensionTestsPath="$PWD/test/vscode.js"
