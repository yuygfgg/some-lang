const assert = require("node:assert/strict");
const { join, resolve } = require("node:path");
const { test } = require("node:test");
const { serverOptions, proofOptions } = require("../dist/test/server");

const sdk = resolve(__dirname, "../../../std");
const executable = process.execPath;

test("passes the source as one argument to the configured proof generator", async () => {
    const source = resolve("some project", "name with spaces.lang");
    assert.deepEqual(await proofOptions(executable, "", sdk, source), {
        command: executable, args: ["proof", "add", source, "--std-root", sdk],
    });
    await assert.rejects(proofOptions("some-lang", executable, sdk, source), /compiler\.path/);
    await assert.rejects(proofOptions(executable, "", "", source), /server\.stdRoot/);
});

test("reports both missing paths in one settings message", async () => {
    await assert.rejects(serverOptions("", "", "off"), /User Settings.*server\.path.*server\.stdRoot/);
});

test("requires an absolute path to an executable file", async () => {
    for (const path of ["", "some-lang-lsp", "./some-lang-lsp", join(sdk, "missing"), sdk, join(sdk, "some.toml")]) {
        await assert.rejects(serverOptions(path, sdk, "off"), /server\.path/);
    }
});

test("requires a standard library directory with a manifest", async () => {
    for (const root of ["", "../../std", __dirname, join(sdk, "missing"), join(sdk, "some.toml")]) {
        await assert.rejects(serverOptions(executable, root, "off"), /server\.stdRoot/);
    }
});

test("passes the configured executable, standard library and transformation mode", async () => {
    for (const mode of ["interpreted", "off", "full"]) {
        assert.deepEqual(await serverOptions(executable, sdk, mode), {
            command: executable,
            args: ["--std-root", sdk, "--meta", mode],
        });
    }
});
