const assert = require("node:assert/strict");
const { test } = require("node:test");
const { proofAt, proofFiles } = require("../dist/test/proofFiles");

test("the cursor selects the assertion or the external declaration on the line", () => {
    const line = 'export extern "C" fn read() -> u32; fn main() -> void { proof_assert(true); }';
    assert.equal(proofAt(line, 0), "foreign");
    assert.equal(proofAt(line, line.indexOf("read")), "foreign");
    assert.equal(proofAt(line, line.indexOf("proof_assert")), "assertion");
    assert.equal(proofAt("    proof_assert(true);", 0), "assertion");
    for (const marker of ["requires(n > 0)", "local_assert(ok)", "proof_reach()", "local_reach()"]) {
        assert.equal(proofAt(marker, 0), "assertion");
    }
    for (const other of ['extern "C" type Device;', 'extern "Rust" fn read()', "proof_assertion()"]) {
        assert.equal(proofAt(other, 0), undefined);
    }
});

test("the requested companion comes first, followed by the other file", () => {
    const source = "demo v2.0.lang";
    const files = ["demo v2.0.lean", "demo v2.0.ffi.lean"];
    assert.deepEqual(proofFiles(source), files);
    assert.deepEqual(proofFiles(source, "assertion"), files);
    assert.deepEqual(proofFiles(source, "foreign"), files.reverse());
});
