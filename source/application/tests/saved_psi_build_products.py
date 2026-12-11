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


def library(exports):
    bindings = "".join(
        f'Build::export_native::<|main|::{name}>(builder, linux_x86_64, '
        f'|native|::ForeignExport::ElfVersioned {{ symbol: "{name}", version: "", section: "" }});\n'
        for name in exports
    )
    return ('use {omega}/language/core/process/external_binding.omg as native;\nuse main.omg;\n'
            f'machine build(builder: @mutable BuildPlan) {{ {LIBRARY}\n{bindings}}}\n')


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
