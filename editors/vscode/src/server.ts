import { constants } from "node:fs";
import { access, stat } from "node:fs/promises";
import { dirname, isAbsolute, join } from "node:path";

async function usableFile(path: string, mode: number, child?: string) {
    if (typeof path !== "string" || !isAbsolute(path)) {
        return false;
    }
    try {
        if (child && !(await stat(path)).isDirectory()) {
            return false;
        }
        const file = child ? join(path, child) : path;
        await access(file, mode);
        return (await stat(file)).isFile();
    } catch {
        return false;
    }
}

export async function serverOptions(command: string, stdRoot: string, meta: string) {
    const errors = [];
    if (!(await usableFile(command, constants.X_OK))) {
        errors.push("Set some-lang.server.path to an absolute executable path.");
    }
    if (!(await usableFile(stdRoot, constants.R_OK, "some.toml"))) {
        errors.push("Set some-lang.server.stdRoot to an absolute directory path with a readable some.toml.");
    }
    if (errors.length) {
        throw new Error(`Check User Settings. ${errors.join(" ")}`);
    }
    return { command, args: ["--std-root", stdRoot, "--meta", meta] };
}

export async function proofOptions(compiler: string, server: string, stdRoot: string, source: string) {
    const command = compiler || join(dirname(server), "some-lang");
    if (!await usableFile(command, constants.X_OK)) {
        throw new Error("Set some-lang.compiler.path to an absolute compiler path in User Settings.");
    }
    if (!await usableFile(stdRoot, constants.R_OK, "some.toml")) {
        throw new Error("Set some-lang.server.stdRoot to the standard library directory in User Settings.");
    }
    return { command, args: ["proof", "add", source, "--std-root", stdRoot] };
}
