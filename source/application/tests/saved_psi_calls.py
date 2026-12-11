"""Cross-check ordinary saved inspection of a scalar call and its related wire rows."""

import struct


IDENTITY = "machine callee(x: u32) -> u32 { x }"
CALLER = "machine caller(x: u32) -> u32 { callee(x) }"
CASES = {
    "direct": ([CALLER, IDENTITY], 1),
    "boolean-call": (["machine caller(x: bool) -> bool { callee(x) }",
                      "machine callee(x: bool) -> bool { x }"], 1),
    "comparison-call": (["machine caller(x: u32, y: u32) -> bool { callee(x == y) }",
                         "machine callee(x: bool) -> bool { x }"], 2),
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
GRAPHS = {
    "two-calls": (["machine caller(x: u32) -> u32 { callee(x) +% callee(x) }", IDENTITY], 3, 2),
    "call-chain": ([CALLER, "machine callee(x: u32) -> u32 { third(x) }",
                   "machine third(x: u32) -> u32 { x }"], 2, 2),
    "distinct-arguments": (["machine caller(x: u32, y: u32) -> u32 { callee(x) +% callee(y) }", IDENTITY], 3, 2),
    "prior-call-result": (["machine caller(x: u32) -> u32 { callee(callee(x)) }", IDENTITY], 2, 2),
    "diamond": (["machine caller(x: u32, y: u32) -> u32 { left(x) +% right(y) }",
                 "machine left(x: u32) -> u32 { leaf(x) }", "machine right(y: u32) -> u32 { leaf(y) }",
                 "machine leaf(x: u32) -> u32 { x }"], 5, 4),
    "unary-diamond": (["machine caller(x: u32) -> u32 { left(x) +% right(x) }",
                       "machine left(x: u32) -> u32 { leaf(x) }", "machine right(x: u32) -> u32 { leaf(x) }",
                       "machine leaf(x: u32) -> u32 { x }"], 5, 4),
    "shared-earlier-callee": (["machine caller(x: u32) -> u32 { early(x) +% later(x) }",
                               "machine early(x: u32) -> u32 { x }",
                               "machine later(x: u32) -> u32 { early(x) }"], 4, 3),
    "twelve-machines": (["machine caller(x: u32) -> u32 { step1(x) }"] +
                        [f"machine step{i}(x: u32) -> u32 {{ step{i+1}(x) }}" for i in range(1, 11)] +
                        ["machine step11(x: u32) -> u32 { x }"], 11, 11),
}
OTHER_PROGRAMS = {
    "conditional": ["machine caller(x: u32) -> u32 { match x == 0 { true -> 1u32, false -> callee(x) } }",
                    IDENTITY],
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
    programs = {name: (decls, ops, 1) for name, (decls, ops) in CASES.items()}
    for name, (declarations, operations, calls) in (programs | GRAPHS).items():
        path = publish(name, declarations)
        summary = inspected(producer, path)
        if (summary.count("\nmachine id="), summary.count("\noperation machine="),
            summary.count("kind=Call {"), summary.count("kind=Return {")) != (len(declarations), operations, calls, len(declarations)):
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

    # The direct target occurs twice in this body. Change only the second
    # encoded invocation, retaining the independently serialized first call.
    raw = artifacts["two-calls"]
    payload = semantic(raw)
    unary = struct.pack("<BQIQ", 33, 2, 1, 1) + bytes(17)
    if payload.count(unary) != 2:
        raise AssertionError("expected two identical target/argument encodings")
    second = payload.rindex(unary)
    changed("second-runtime-callee", raw, second + 1, 8, struct.pack("<Q", 99))
    changed("second-absent-argument", raw, second + 13, 8, struct.pack("<Q", 99))
    changed("second-uses-own-result", raw, second + 13, 8, struct.pack("<Q", 4), rust_exit=None)
    invocations = (struct.pack("<QIBQBQQ", 1, 2, 0, 1, 0, 1, 2) +
                   struct.pack("<BQBQQ", 0, 1, 0, 2, 2))
    duplicate_site = only(payload, invocations) + len(invocations) - 16
    changed("second-reuses-first-operation-id", raw, duplicate_site, 8, struct.pack("<Q", 1), rust_exit=None)
    # Rebind a valid operand to the previous call's result. The first call
    # must still display its original argument, and the second the new value.
    rewired = root / "previous-call-as-argument.psi"
    rewired.write_bytes(republish(raw, payload[:second + 13] + struct.pack("<Q", 3) + payload[second + 21:]))
    reference = inspected(producer, rewired)
    if reference.count("arguments: [ValueId(1)]") != 1 or reference.count("arguments: [ValueId(3)]") != 1:
        raise AssertionError("Rust did not reopen with two independent call argument lists")
    if inspected(receiver, rewired) != reference:
        raise AssertionError("reused a neighboring call's arguments")

    raw = artifacts["call-chain"]
    payload = semantic(raw)
    # The middle machine's checked scope, retained behavior and runtime call
    # all point to declaration #3. Redirect all three to #1, forming a cycle
    # and leaving #3 unreachable, while keeping each individual reference valid.
    scope = only(payload, struct.pack("<9I", 2, 1, 0, 3, 0, 0, 0, 0, 3))
    behavior = only(payload, struct.pack("<QIBQBQQ", 2, 1, 0, 1, 0, 1, 3))
    runtime = only(payload, struct.pack("<BQIQ", 33, 3, 1, 1) + bytes(17))
    changed("chain-target-other-machine", raw, runtime + 1, 8, struct.pack("<Q", 1))
    cycle = bytearray(payload)
    struct.pack_into("<I", cycle, scope + 12, 1)
    struct.pack_into("<Q", cycle, behavior + 30, 1)
    struct.pack_into("<Q", cycle, runtime + 1, 1)
    path = root / "cycle-with-empty-recursion-facts.psi"
    path.write_bytes(republish(raw, cycle))
    inspected(producer, path, expected=None)
    if receiver != producer:
        inspected(receiver, path, expected=1)

    # The diamond retains a second path to its shared leaf. Redirecting
    # machine 3 to the entry keeps every body reachable while introducing a cycle.
    raw = artifacts["unary-diamond"]
    payload = semantic(raw)
    scope = only(payload, struct.pack("<9I", 3, 1, 0, 4, 0, 0, 0, 0, 4))
    behavior = only(payload, struct.pack("<QIBQBQQ", 3, 1, 0, 1, 0, 1, 4))
    shared_leaf = struct.pack("<BQIQ", 33, 4, 1, 1) + bytes(17)
    if payload.count(shared_leaf) != 2:
        raise AssertionError("expected an invocation of the leaf in each branch")
    cycle = bytearray(payload)
    struct.pack_into("<I", cycle, scope + 12, 1)
    struct.pack_into("<Q", cycle, behavior + 30, 1)
    struct.pack_into("<Q", cycle, payload.rindex(shared_leaf) + 1, 1)
    path = root / "reachable-cycle.psi"
    path.write_bytes(republish(raw, cycle))
    inspected(producer, path, expected=None)
    if receiver != producer:
        inspected(receiver, path, expected=1)
    # Selecting the leaf in a valid acyclic graph leaves the other bodies
    # unreachable without introducing a cycle or changing any call record.
    changed("entry-leaves-unreachable-machines", raw, 14, 8, struct.pack("<Q", 4), rust_exit=None)

    # Rust accepts each of these genuine named publications. Its v3 envelope
    # carries the same semantic program without the optional v4 provenance
    # table, allowing the graph workspace to be qualified separately.
    for count in (64, 65, 128, 129):
        names = ["caller"] + [f"step{i}" for i in range(1, count)]
        declarations = [f"machine {a}(x: u32) -> u32 {{ {b}(x) }}" for a, b in zip(names, names[1:])]
        declarations.append(f"machine {names[-1]}(x: u32) -> u32 {{ x }}")
        path = publish(f"chain-{count}", declarations)
        reference = inspected(producer, path)
        if reference.count("kind=Call {") != count - 1 or reference.count("kind=Return {") != count:
            raise AssertionError(f"incomplete {count}-machine reference")
        raw = path.read_bytes()
        publication = 35 + sum(struct.unpack_from("<QQ", raw, 10))
        v3 = root / f"chain-{count}-unpublished.psi"
        v3.write_bytes(raw[:8] + struct.pack("<H", 3) + raw[10:27] + raw[35:publication])
        if inspected(producer, v3) != reference:
            raise AssertionError(f"v3 envelope changed the {count}-machine reference")
        for artifact, capacity in ((path, 64), (v3, 128)):
            if count <= capacity:
                if inspected(receiver, artifact) != reference:
                    raise AssertionError(f"lost {count}-machine program at {artifact.name}")
            elif receiver != producer:
                inspected(receiver, artifact, expected=1)

    # Rust's checked named envelope and machine body vectors use MachineId-1
    # as their actual coordinate. Changing every logical ID reference alone
    # must not make machine #97 valid in the two-element body vector.
    raw = artifacts["direct"]
    payload = semantic(raw)
    assoc = struct.pack("<IIBQIBQ", 2, 1, 1, 1, 2, 1, 2)
    retained = struct.pack("<IQIBQBQQQI", 2, 1, 1, 0, 1, 0, 1, 2, 2, 0)

    def envelope(mid):
        return struct.pack("<BQIIBBBI", 1, mid, 0, 0, 0, 0, 1, 0)

    table = only(payload, struct.pack("<I", 2) + envelope(1) + envelope(2))
    second_envelope = table + 4 + len(envelope(1))
    empty_callee_body = struct.pack("<QBBB6IQIQ4IIBQQI", 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                                    1, 1, 1, 0, 0, 0, 0, 0, 2, 1, 1, 0)
    noncontiguous = bytearray(payload)
    for offset in (only(payload, assoc) + len(assoc) - 8, only(payload, retained) + 34,
                   only(payload, retained) + 42, second_envelope + 1,
                   only(payload, empty_callee_body), direct_call(payload) + 1):
        if struct.unpack_from("<Q", payload, offset)[0] != 2:
            raise AssertionError("expected the original second machine's identity")
        struct.pack_into("<Q", noncontiguous, offset, 97)
    holes = bytearray(noncontiguous[:second_envelope] + bytes(95) + noncontiguous[second_envelope:])
    struct.pack_into("<I", holes, table, 97)
    for name, content in (("misplaced-named-envelope", noncontiguous), ("misplaced-machine-body", holes)):
        framed = republish(raw, content)
        end = 35 + sum(struct.unpack_from("<QQ", framed, 10))
        path = root / f"{name}.psi"
        path.write_bytes(framed[:8] + struct.pack("<H", 3) + framed[10:27] + framed[35:end])
        for compiler in (producer, receiver):
            inspected(compiler, path, expected=1)
