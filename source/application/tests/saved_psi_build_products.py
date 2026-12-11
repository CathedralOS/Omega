"""Open ordinary Rust-published Build products, including independent exports."""

import struct
from pathlib import Path

from saved_psi_calls import only


PACKAGE = 'builder.product = BuildProduct::Package { name: "saved_scalar" };'
LIBRARY = 'builder.product = BuildProduct::SharedLibrary { name: "saved_scalar" };'
PROBE = "public machine probe(x: u64) -> u64 { x +% 1u64 }"
CALLER = "public machine probe(x: u64) -> u64 { leaf(x) }"
LEAF = "public machine leaf(x: u64) -> u64 { x +% 1u64 }"
SECOND = "public machine second(y: u32) -> u32 { y }"


def library(exports, supplier=None):
    imports = "use main.omg;\n"
    registration = ""
    if supplier:
        imports = "use {omega}/build/dependency.omg;\nuse {checked}/main.omg as main;\n"
        registration = (
            f'mutable dep: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{supplier}" }});\n'
            '|dependency|::with_alias(@mutable dep, "checked");\n_ = Build::dependency(builder, dep);\n'
        )
    bindings = "".join(
        f'Build::export_native::<|main|::{name}>(builder, linux_x86_64, '
        f'|native|::ForeignExport::ElfVersioned {{ symbol: "{name}", version: "", section: "" }});\n'
        for name in exports
    )
    return ('use {omega}/language/core/process/external_binding.omg as native;\n'
            f'{imports}machine build(builder: @mutable BuildPlan) {{ {LIBRARY}\n{registration}{bindings}}}\n')


def check_build_products(producer, receiver, root, run, inspected, republish):
    package = f'machine build(builder: @mutable BuildPlan) {{ {PACKAGE} }}\n'
    products = [
        ("package", package, [PROBE], 2),
        ("export", library(["probe"]), [PROBE], 2),
        ("siblings", package, [SECOND, CALLER, LEAF], 3),
        ("exports", library(["probe", "second"]), [CALLER, LEAF, SECOND], 3),
    ]
    artifacts = {}
    for name, build, machines, operations in products:
        authored = root / f"build-{name}"
        authored.mkdir()
        (authored / "main.omg").write_text("\n".join(machines) + "\n")
        (authored / "build.omg").write_text(build)
        path = authored / "published.psi"
        run(producer, authored, ["--emit-psi", path, "--target", "linux_x86_64", "build.omg"], 0)
        reference = inspected(producer, path)
        if (not reference.startswith("psi selected_machine=artifact entry=None\n")
                or reference.count("\nmachine id=") != len(machines)
                or reference.count("\noperation machine=") != operations
                or reference.count("kind=Return {") != len(machines)
                or inspected(receiver, path) != reference):
            raise AssertionError(f"incomplete {name} Build inspection")
        raw = path.read_bytes()
        payload = raw[35:35 + struct.unpack_from("<Q", raw, 10)[0]]
        if payload[:8] != b"PSITERM\0" or payload[12] != 0:
            raise AssertionError(f"{name} expected no process entry")
        artifacts[name] = (raw, payload)

    def control(name, original, changed, rust_exit):
        path = root / f"build-{name}.psi"
        path.write_bytes(republish(original, changed))
        inspected(producer, path, expected=rust_exit)
        if receiver != producer:
            inspected(receiver, path, expected=1)

    # The library package in this checked-in dependency example publishes no
    # machines on its own. Its empty catalogs still have to be decoded in full.
    sample = Path(__file__).resolve().parents[3] / "samples/spec/packages/dependency_alias_reuse/shared"
    path = root / "existing-package.psi"
    run(producer, sample, ["--emit-psi", path, "--target", "linux_x86_64", "build.omg"], 0)
    reference = inspected(producer, path)
    if (reference.splitlines()[:1] != ["psi selected_machine=artifact entry=None"]
            or len(reference.splitlines()) != 2
            or not reference.splitlines()[1].startswith("psi program_fingerprint=")
            or inspected(receiver, path) != reference):
        raise AssertionError("empty saved Package differs from Rust")
    raw = path.read_bytes()
    payload = raw[35:35 + struct.unpack_from("<Q", raw, 10)[0]]
    if payload[-4:] != bytes(4):
        raise AssertionError("expected empty assembly linear disposals")
    control("empty-module-claims-missing-disposal", raw, payload[:-4] + struct.pack("<I", 1), 1)
    control("empty-module-has-no-entry", raw, payload[:12] + b"\1\1" + struct.pack("<Q", 1) + payload[13:], 1)

    raw, payload = artifacts["siblings"]
    # First component #1 has no calls. Turn the second component into a
    # self-cycle by consistently changing the declaration, behavior and body.
    scope = only(payload, struct.pack("<9I", 2, 1, 0, 3, 0, 0, 0, 0, 3))
    behavior = only(payload, struct.pack("<QIBQBQQ", 2, 1, 0, 1, 0, 1, 3))
    site = only(payload, struct.pack("<BQIQ", 33, 3, 1, 1) + bytes(17))
    cycle = bytearray(payload)
    struct.pack_into("<I", cycle, scope + 12, 2)
    struct.pack_into("<Q", cycle, behavior + 30, 2)
    struct.pack_into("<Q", cycle, site + 1, 2)
    control("cycle-in-later-component", raw, cycle, None)

    # Selecting #2 now leaves #1 unreachable. An absent MachineId or an
    # unknown entry tag must also refuse without printing a partial report.
    for name, tag in (("unreachable-sibling", b"\1\1" + struct.pack("<Q", 2)),
                      ("absent-machine", b"\1\1" + struct.pack("<Q", 99)),
                      ("unknown-entry-tag", b"\2")):
        control(name, raw, payload[:12] + tag + payload[13:], None if name == "unreachable-sibling" else 1)
    raw, payload = artifacts["exports"]
    edge = only(payload, struct.pack("<BQQI", 2, 1, 1, 0))
    control("absent-independent-return-value", raw, payload[:edge + 9] + struct.pack("<Q", 77) + payload[edge + 17:], 1)


def check_integer_equality(producer, receiver, root, run, inspected, republish):
    """Export an existing package function through its declared Build dependency."""
    supplier = Path(__file__).resolve().parents[3] / "samples/spec/support/checked_dependency_reuse"
    for name in ("equal", "count", "project"):
        authored = root / f"checked-export-{name}"
        authored.mkdir()
        (authored / "build.omg").write_text(library([name], supplier))
        path = authored / "published.psi"
        run(producer, authored, ["--emit-psi", path, "--target", "linux_x86_64", "build.omg"], 0)
        reference = inspected(producer, path)
        if name == "equal":
            if ("kind=IntegerEqual { left: ValueId(1), right: ValueId(3) }" not in reference
                    or reference.count("kind=Return {") != 1 or inspected(receiver, path) != reference):
                raise AssertionError("existing integer equality export differs from Rust")
            raw = path.read_bytes()
        elif receiver != producer:
            # These sibling exports have a nonempty postcondition and a structural result.
            inspected(receiver, path, expected=1)

    payload = raw[35:35 + struct.unpack_from("<Q", raw, 10)[0]]
    equal = only(payload, struct.pack("<BQQ", 11, 1, 3))
    bool_result = only(payload, struct.pack("<QBQ", 4, 1, 0))
    bool_formal = only(payload, struct.pack("<QBQ", 2, 1, 0))
    right = only(payload, struct.pack("<QBBHQ", 3, 2, 2, 64, 0))
    u1 = struct.pack("<BBH", 2, 2, 1)
    # The constant still fits in u32. Equality compares mathematical integer
    # values across carriers and has no common-width requirement.
    mixed = root / "checked-equal-mixed-width.psi"
    mixed.write_bytes(republish(raw, payload[:right + 10] + struct.pack("<H", 32) + payload[right + 12:]))
    if inspected(receiver, mixed) != inspected(producer, mixed):
        raise AssertionError("mixed-width comparison differs from Rust")

    for name, machine in (
        ("cross-width", "eq(a: u32, b: u64) -> bool { a == b }"),
        ("cross-sign", "eq(a: i32, b: u64) -> bool { a == b }"),
        ("unsigned-signed", "eq(a: u1, b: i16) -> bool { a == b }"),
        ("negative-constant", "eq(a: u64) -> bool { a == -1i32 }"),
        ("signed-minimum", "eq(a: u64) -> bool { a == -9223372036854775808i64 }"),
        ("one-bit-add", "sum(a: u1, b: u1) -> u1 { a +% b }"),
        ("boolean", "identity(a: bool) -> bool { a }"),
    ):
        authored = root / f"checked-scalar-{name}"
        authored.mkdir()
        (authored / "main.omg").write_text(f"public machine {machine}\n")
        (authored / "build.omg").write_text(f"machine build(builder: @mutable BuildPlan) {{ {PACKAGE} }}\n")
        path = authored / "published.psi"
        run(producer, authored, ["--emit-psi", path, "--target", "linux_x86_64", "build.omg"], 0)
        if inspected(receiver, path) != inspected(producer, path):
            raise AssertionError(f"{name} report differs from Rust")
        if name == "negative-constant" and receiver != producer:
            published = path.read_bytes()
            terminal = published[35:35 + struct.unpack_from("<Q", published, 10)[0]]
            literal = only(terminal, bytes([1, 1]) + bytes([255]) * 16)
            for label, value in (("below-i32", -(2**31) - 1), ("above-i64", 2**64)):
                changed = (terminal[:literal + 2] + value.to_bytes(16, "little", signed=True)
                           + terminal[literal + 18:])
                invalid = root / f"checked-equal-{label}.psi"
                invalid.write_bytes(republish(published, changed))
                inspected(receiver, invalid, expected=1)

    mutations = {
        "comparison-result-is-integer": (bool_result + 8, 1, u1),
        "formal-result-is-integer": (bool_formal + 8, 1, u1),
        "missing-comparison-operand": (equal + 9, 8, struct.pack("<Q", 99)),
        "integer-add-has-boolean-result": (equal, 1, bytes([3])),
    }
    for name, (at, size, replacement) in mutations.items():
        path = root / f"checked-equal-{name}.psi"
        path.write_bytes(republish(raw, payload[:at] + replacement + payload[at + size:]))
        # Older Rust producers can reopen malformed operations when the
        # returned value still agrees with the enclosing signature.
        rust_exit = 1 if name in ("comparison-result-is-integer", "formal-result-is-integer") else None
        inspected(producer, path, expected=rust_exit)
        if receiver != producer:
            inspected(receiver, path, expected=1)


def check_publication_encodings(producer, receiver, root, run, inspected):
    """Use historical publication records from two ordinary emits of the same fixture."""
    repo = Path(__file__).resolve().parents[3]
    compact_fixture = repo / "tests/fixtures/providers/pass/source_provider_choices/missing.psi"
    fixed_fixture = compact_fixture.with_name("missing.fixed-width.psi")

    def span(raw):
        if raw[:10] != b"PSIART\0\0\4\0" or raw[26] != 0:
            raise AssertionError("expected a debug-free v4 envelope")
        semantic, optimization = struct.unpack_from("<QQ", raw, 10)
        start = 35 + semantic + optimization
        length, = struct.unpack_from("<Q", raw, start)
        return start, start + 8 + length

    def metadata(raw):
        start, end = span(raw)
        return raw[start + 8:end]

    def replace(raw, replacement):
        start, end = span(raw)
        rewritten = bytearray(raw[:start] + struct.pack("<Q", len(replacement)) + replacement + raw[end:])
        publication_length, = struct.unpack_from("<Q", raw, 27)
        struct.pack_into("<Q", rewritten, 27, publication_length + len(rewritten) - len(raw))
        return rewritten

    compact_raw, fixed_raw = compact_fixture.read_bytes(), fixed_fixture.read_bytes()
    compact, fixed = metadata(compact_raw), metadata(fixed_raw)
    if replace(compact_raw, fixed) != fixed_raw:
        raise AssertionError("historical and current provider fixtures differ outside publication metadata")

    # The small scalar Package has the same complete metadata as the provider
    # artifact: machine 1 is named main, with no other publication rows.
    authored = root / "published-record-encodings"
    authored.mkdir()
    (authored / "main.omg").write_text("public machine main(value: u32) -> u32 { value +% 1u32 }\n")
    (authored / "build.omg").write_text(f"machine build(builder: @mutable BuildPlan) {{ {PACKAGE} }}\n")
    saved = authored / "compact.psi"
    run(producer, authored, ["--emit-psi", saved, "--target", "linux_x86_64", "build.omg"], 0)
    raw = saved.read_bytes()
    if metadata(raw) != compact:
        raise AssertionError("source-built scalar metadata differs from the authentic fixture")
    reference = inspected(producer, saved)
    if inspected(receiver, saved) != reference:
        raise AssertionError("compact publication changed the report")
    previous = authored / "fixed.psi"
    previous.write_bytes(replace(raw, fixed))
    if receiver != producer and inspected(receiver, previous) != reference:
        raise AssertionError("fixed-width publication changed the report")

    # Both layouts can encode this exact byte string. The fixed-width first
    # machine id and the compact machine id/name describe different subjects.
    ambiguous = bytearray(fixed)
    ambiguous[9] = len(fixed) - 17
    for name, changed in (("ambiguous", ambiguous), ("trailing", fixed + b"\0"),
                          ("mixed-name-length", fixed[:17] + fixed[24:])):
        bad = authored / f"{name}.psi"
        bad.write_bytes(replace(raw, changed))
        if receiver != producer:
            inspected(receiver, bad, expected=1)
