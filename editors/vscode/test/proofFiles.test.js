const assert = require("node:assert/strict");
const { test } = require("node:test");
const { proofAt, proofFiles } = require("../dist/test/proofFiles");

test("the cursor selects the assertion or the external declaration on the line", () => {
    const line = 'export extern "C" fn read() -> u32; fn main() -> void { #ok assert true; }';
    assert.equal(proofAt(line, 0), "foreign");
    assert.equal(proofAt(line, line.indexOf("read")), "foreign");
    assert.equal(proofAt(line, line.indexOf("#ok")), "assertion");
    assert.equal(proofAt("    #ok assert true;", 0), "assertion");
    for (const marker of ["requires(n > 0)", "#ok assert ready;", "#done;", "prove check {", "prove {", "prove Asc(u8, cmp);", "given Ord(T);"]) {
        assert.equal(proofAt(marker, 0), "assertion");
    }
    for (const other of ['extern "C" type Device;', 'extern "Rust" fn read()', "proof_assert(ok)", "local_assert(ok)", "proof_reach()", "local_reach()"]) {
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

test("law declarations offer the existing proof command only in proof syntax", () => {
    for (const line of ["import law ./Order;", "export import law /algorithm/Order as ord;",
        "import law library/Order;", "law Both(T) = Left(T) + Right(T);", "export law Check(T) = Left(T);"]) {
        assert.equal(proofAt(line, 0), "assertion");
    }
    for (const line of ["import law;", "import law as rules;", "import law/order;", "fn law() -> void {}"]) {
        assert.equal(proofAt(line, 0), undefined);
    }
});
