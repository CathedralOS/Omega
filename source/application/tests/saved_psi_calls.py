"""Cross-check ordinary saved inspection of a scalar call and its related wire rows."""

import struct


IDENTITY = "machine callee(x: u32) -> u32 { x }"
CALLER = "machine caller(x: u32) -> u32 { callee(x) }"
CASES = {
    "direct": ([CALLER, IDENTITY], 1),
    "callee-first": ([IDENTITY, CALLER], 1),
    "no-arguments": (["machine caller() -> u32 { callee() }",
                      "machine callee() -> u32 { 9u32 }"], 2),
    "two-arguments": (["machine caller(x: u64, y: u64) -> u64 { callee(x, y) }",
                       "machine callee(x: u64, y: u64) -> u64 { x +% y }"], 2),
    "call-result-add": (["machine caller(x: u32) -> u32 { callee(x) +% 1u32 }", IDENTITY], 3),
    "mixed-types": (["machine caller(x: u32, y: u64) -> u64 { callee(x) }",
                     "machine callee(x: u32) -> u64 { 42u64 }"], 2),
    "unused-result": (["machine caller(x: u32, y: u64) -> u64 { _ = callee(x); y }",
                       IDENTITY], 1),
}
OTHER_PROGRAMS = {
    "two-calls": ["machine caller(x: u32) -> u32 { callee(x) +% callee(x) }", IDENTITY],
    "call-chain": [CALLER, "machine callee(x: u32) -> u32 { third(x) }",
                   "machine third(x: u32) -> u32 { x }"],
}


def only(payload, encoded):
    if payload.count(encoded) != 1:
        raise AssertionError(f"expected one independently encoded record {encoded.hex()}")
    return payload.index(encoded)


def direct_call(payload):
    # Call(callee #2, [value #1], no erased arguments, proofs, obligations or crash continuations).
    return only(payload, struct.pack("<BQI", 33, 2, 1) + struct.pack("<Q", 1) + bytes(17))


def callee_commitment(payload):
    # The unary fixture has two checked declarations, each repeated in its own body.
    count = struct.unpack_from("<I", payload, 22)[0]
    start = 26
    for _ in range(count):
        start += 4 + struct.unpack_from("<I", payload, start)[0]
    start += 23 * 4 + 1  # empty catalogs and absent target before the proof scope
    if struct.unpack_from("<IB", payload, start) != (2, 2):
        raise AssertionError("expected two checked machine declarations")
    declaration_size = 12 + 4 + 4 + 8 + 32 + 3
    second = start + 5 + declaration_size + 1
    declaration = payload[second:second + declaration_size]
    if struct.unpack_from("<I", declaration, 12)[0] != 1 or payload.count(declaration) != 2:
        raise AssertionError("expected both copies of the callee's unary declaration")
    return payload.rindex(declaration) + declaration_size - 35


def check_direct_calls(producer, receiver, root, sources, run, inspected, republish):
    def publish(name, declarations):
        (sources / "main.omg").write_text("\n".join(declarations) + "\n")
        path = root / f"{name}.psi"
        run(producer, sources, ["psi", "inspect", "--machine", "caller", "--output", path, "main.omg"], 0)
        return path

    artifacts = {}
    for name, (declarations, operations) in CASES.items():
        path = publish(name, declarations)
        summary = inspected(producer, path)
        if (summary.count("\nmachine id="), summary.count("\noperation machine="),
            summary.count("kind=Call {"), summary.count("kind=Return {")) != (2, operations, 1, 2):
            raise AssertionError(f"unexpected {name} operation inventory")
        if inspected(receiver, path) != summary:
            raise AssertionError(f"saved {name} call summary differs across implementations")
        artifacts[name] = path.read_bytes()

    for name, declarations in OTHER_PROGRAMS.items():
        path = publish(name, declarations)
        inspected(producer, path)
        if receiver != producer:
            inspected(receiver, path, expected=1)

    def semantic(raw):
        return raw[35:35 + struct.unpack_from("<Q", raw, 10)[0]]

    def changed(name, raw, start, length, value, rust_exit=1):
        content = semantic(raw)
        path = root / f"changed-{name}.psi"
        path.write_bytes(republish(raw, content[:start] + value + content[start + length:]))
        inspected(producer, path, expected=rust_exit)
        if receiver != producer:
            inspected(receiver, path, expected=1)

    raw = artifacts["direct"]
    payload = semantic(raw)
    call = direct_call(payload)
    formation = only(payload, struct.pack("<QBBBIII", 1, 0, 0, 0, 0, 0, 1) +
                     struct.pack("<BQ", 0, 1) + bytes([0, 0, 0, 0, 0, 1, 0]) + bytes(12))
    behavior = only(payload, struct.pack("<IQIBQBQQQI", 2, 1, 1, 0, 1, 0, 1, 2, 2, 0))
    summary = only(payload, struct.pack("<12I", 2, 1, 1, 0, 2, 0, 0, 0, 0, 2, 0, 0))
    if payload[call + 38] != 2:
        raise AssertionError("expected a return terminator after the call")
    changed("absent-callee", raw, call + 1, 8, struct.pack("<Q", 99))
    changed("wrong-callee", raw, call + 1, 8, struct.pack("<Q", 1))
    changed("no-argument-for-unary-callee", raw, call + 9, 12, bytes(4))
    changed("zero-return-edge", raw, call + 39, 8, bytes(8))
    changed("absent-return-value", raw, call + 47, 8, struct.pack("<Q", 99))
    commitment = callee_commitment(payload)
    changed("callee-body-declaration", raw, commitment, 1, bytes([payload[commitment] ^ 1]))
    # Rust currently opens these disagreements among the call-scope summary,
    # authored formation, unoptimized behavior, and executable site. A later
    # Rust reader may also refuse them. Omega must refuse immediately.
    changed("scope-target", raw, summary + 16, 4, struct.pack("<I", 1), rust_exit=None)
    changed("behavior-block", raw, behavior + 17, 8, struct.pack("<Q", 2), rust_exit=None)
    changed("behavior-operation", raw, behavior + 26, 8, struct.pack("<Q", 2), rust_exit=None)
    changed("formation-edge", raw, formation + 23, 1, bytes([1]), rust_exit=None)
    changed("formation-operation", raw, formation + 24, 8, struct.pack("<Q", 2), rust_exit=None)
    raw = artifacts["mixed-types"]
    changed("argument-type", raw, direct_call(semantic(raw)) + 13, 8, struct.pack("<Q", 2))
    raw = artifacts["unused-result"]
    changed("unused-call-result-type", raw, direct_call(semantic(raw)) - 10, 2, struct.pack("<H", 64))
