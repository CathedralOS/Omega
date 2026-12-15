#!/usr/bin/env python3
"""Verify alpha_bootstrap Console/ProcessExit provider admission, Alpha tape
execution, Gen1 -> Gen2 -> Gen3 self-rebuild, and bit-for-bit repeat-output
identity for the Omega construction application."""
from __future__ import annotations

import argparse
import csv
import hashlib
import runpy
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import authored_build_sources as abs_mod  # noqa: E402

sys.path.insert(0, str(ROOT / "tests/bootstrap"))
import compiled  # noqa: E402
from independent.compiler_cases import fixture_rows  # noqa: E402

alpha_observe = runpy.run_path(
    str(ROOT / "tests/bootstrap/interpreted/alpha/reference/alpha_ref.py")
)["observe"]


def encode_packet(
    packages: list[tuple[str, int]],
    edges: list[tuple[int, int, str]],
    units: list[tuple[int, str, bytes]],
    entry_unit: int,
    entry_name: str,
    *,
    build_sources: list[tuple[int, str, bytes]] | None = None,
    build_entries: list[tuple[int, int]] | None = None,
    buffer_length_override: int | None = None,
) -> bytes:
    """Encode a closed source-set v1 or v2 packet."""
    buf = bytearray()

    def put_bytes(data: bytes) -> tuple[int, int]:
        start = len(buf)
        buf.extend(data)
        return start, len(buf)

    entry_start, entry_end = put_bytes(entry_name.encode("utf-8"))

    pkg_rows: list[int] = []
    for name, role in packages:
        ns, ne = put_bytes(name.encode("utf-8"))
        pkg_rows.extend((ns, ne, role))

    edge_rows: list[int] = []
    for req, tgt, alias in edges:
        as_, ae = put_bytes(alias.encode("utf-8"))
        edge_rows.extend((req, tgt, as_, ae))

    unit_rows: list[int] = []
    for owner, path, src in units:
        ss, se = put_bytes(src)
        ps, pe = put_bytes(path.encode("utf-8"))
        unit_rows.extend((owner, ss, se, ps, pe))

    build_entry_rows: list[int] = []
    build_file_rows: list[int] = []
    version = 1
    if build_sources is not None:
        version = 2
        assert build_entries is not None
        for req_ord, build_ord in build_entries:
            build_entry_rows.extend((req_ord, build_ord))
        for supplier, path, src in build_sources:
            ss, se = put_bytes(src)
            ps, pe = put_bytes(path.encode("utf-8"))
            build_file_rows.extend((supplier, ss, se, ps, pe))

    buf_len = len(buf) if buffer_length_override is None else buffer_length_override
    header = [
        0,
        version,
        len(packages),
        len(edges),
        len(units),
        entry_unit,
        entry_start,
        entry_end,
        buf_len,
    ]
    if version == 2:
        header.append(len(build_sources))

    words = header + pkg_rows + edge_rows + unit_rows + build_entry_rows + build_file_rows
    return struct.pack(f"<{len(words)}I", *words) + bytes(buf)


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def run_alpha_native(tape: bytes, stdin: bytes = b"") -> tuple[int, bytes]:
    with tempfile.TemporaryDirectory(prefix="omega-alpha-run-") as td:
        td_path = Path(td)
        tape_path = td_path / "prog.tape"
        exe_path = td_path / "prog"
        tape_path.write_bytes(tape)
        compiled.stamp(tape_path, exe_path)
        proc = subprocess.run([str(exe_path)], input=stdin, capture_output=True)
        assert proc.stderr == b"", f"Alpha seed wrote stderr: {proc.stderr!r}"
        return proc.returncode, proc.stdout


def verify_alpha_providers_native_and_psi(
    omega: Path, binary: Path, project_build: Path
) -> None:
    good_build = b"""
use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/process/process_exit.omg;

machine build(builder: @mutable BuildPlan) {
    Build::bind(builder, alpha_bootstrap::ProgramEntry, |app|::entry_start);
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let streams: [BoundaryServiceReference; 3] = [
        Build::service::<|process_authority|::StandardInput>(builder),
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, system, @streams[..]);
}
"""
    io_src = b"""
use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/process/process_exit.omg;
use {system}/console.omg;

machine entry_start()
reaches |process_exit|::ProcessExit + |process_authority|::StandardInput + |process_authority|::StandardOutput
blocks?
{
    let b: |console|::ByteRead = blocks? |console|::Console::read_byte();
    transition b {
        |console|::ByteRead::Byte { value } -> write_and_exit(value),
        _ -> |process_exit|::ProcessExit::exit_process(99)
    }
}

machine write_and_exit(v: i32)
reaches |process_exit|::ProcessExit + |process_authority|::StandardOutput
{
    |console|::Console::write_byte(v);
    |process_exit|::ProcessExit::exit_process(7);
}
"""
    cases: dict[str, tuple[bytes, int]] = {
        "alpha_io_connected": (
            encode_packet(
                [("app", 0)],
                [],
                [(0, "main.omg", io_src)],
                0,
                "entry_start",
                build_sources=[(0, "build.omg", good_build)],
                build_entries=[(0, 0)],
            ),
            0,
        ),
        "reject_missing_alpha_entry": (
            encode_packet(
                [("app", 0)],
                [],
                [(0, "main.omg", io_src)],
                0,
                "entry_start",
                build_sources=[
                    (0, "build.omg", good_build.replace(b"alpha_bootstrap::ProgramEntry", b"linux_x86_64::ProgramEntry"))
                ],
                build_entries=[(0, 0)],
            ),
            247,
        ),
        "reject_missing_exit_service": (
            encode_packet(
                [("app", 0)],
                [],
                [(0, "main.omg", io_src)],
                0,
                "entry_start",
                build_sources=[(0, "build.omg", good_build.replace(b"ProcessExit", b"OtherService"))],
                build_entries=[(0, 0)],
            ),
            247,
        ),
        "reject_missing_stdin_service": (
            encode_packet(
                [("app", 0)],
                [],
                [(0, "main.omg", io_src)],
                0,
                "entry_start",
                build_sources=[(0, "build.omg", good_build.replace(b"StandardInput", b"OtherService"))],
                build_entries=[(0, 0)],
            ),
            247,
        ),
        "reject_missing_stdout_service": (
            encode_packet(
                [("app", 0)],
                [],
                [(0, "main.omg", io_src)],
                0,
                "entry_start",
                build_sources=[(0, "build.omg", good_build.replace(b"StandardOutput", b"OtherService"))],
                build_entries=[(0, 0)],
            ),
            247,
        ),
        "reject_missing_system_provider": (
            encode_packet(
                [("app", 0)],
                [],
                [(0, "main.omg", io_src)],
                0,
                "entry_start",
                build_sources=[(0, "build.omg", good_build.replace(b'"system"', b'"other"'))],
                build_entries=[(0, 0)],
            ),
            247,
        ),
    }
    for label, spelling, status in (
        ("escaped_provider", br'"sys\x74em"', 247),
        ("escaped_quote", br'"sys\"tem"', 247),
        ("malformed_escape", br'"sys\qtem"', 251),
    ):
        cases[f"reject_{label}"] = (
            encode_packet(
                [("app", 0)], [], [(0, "main.omg", io_src)], 0, "entry_start",
                build_sources=[(0, "build.omg", good_build.replace(b'"system"', spelling))], build_entries=[(0, 0)],
            ),
            status,
        )
    for name, before, after in (
        ("system", b'"system"', b'"syzzzz"'),
        ("entry", b"alpha_bootstrap", b"alpha_bootstraP"),
        ("input", b"StandardInput", b"StandardInpuT"),
        ("output", b"StandardOutput", b"StandardOutpuT"),
        ("exit", b"ProcessExit", b"ProcessExiT"),
    ):
        assert before in good_build
        cases[f"reject_lookalike_{name}"] = (
            encode_packet(
                [("app", 0)], [], [(0, "main.omg", io_src)], 0, "entry_start",
                build_sources=[(0, "build.omg", good_build.replace(before, after))], build_entries=[(0, 0)],
            ),
            247,
        )
    # The first ByteRead arm must agree with the Unit result even when
    # the other arm exits the process. Exercise both emission paths.
    for label, pattern in (("byte", b"Byte { value }"), ("eof", b"Eof")):
        bad = io_src.replace(b"Byte { value } -> write_and_exit(value)", pattern + b" -> 7")
        cases[f"reject_{label}_result"] = (
            encode_packet(
                [("app", 0)], [], [(0, "main.omg", bad)], 0, "entry_start",
                build_sources=[(0, "build.omg", good_build)], build_entries=[(0, 0)],
            ),
            249,
        )
    expected = {name: status for name, (_, status) in cases.items()}

    with tempfile.TemporaryDirectory(prefix="omega-alpha-providers-") as td:
        td_path = Path(td)
        inputs_dir = td_path / "inputs"
        outputs_dir = td_path / "psi-outputs"
        inputs_dir.mkdir()
        for name, (packet, _) in cases.items():
            (inputs_dir / f"{name}.stdin").write_bytes(packet)

        psi_stdout, psi_stderr = abs_mod.run_psi_batch(
            omega, project_build, inputs_dir, outputs_dir, expected
        )

        for name, (packet, status) in cases.items():
            native = subprocess.run([str(binary)], input=packet, capture_output=True)
            assert native.returncode == status, (
                f"{name}: expected exit {status}, got {native.returncode}"
            )
            assert native.stdout == psi_stdout[name], f"{name}: native/Psi stdout mismatch"
            assert native.stderr == psi_stderr[name], f"{name}: native/Psi stderr mismatch"
            if status == 0:
                tape = native.stdout
                # Execute emitted Alpha tape on both alpha_ref.py and native Alpha seed.
                for stdin_bytes, exp_code, exp_out in [(b"Z", 7, b"Z"), (b"", 99, b"")]:
                    ref_code, ref_out = alpha_observe(tape, stdin_bytes)
                    assert (ref_code & 0xFF) == exp_code and ref_out == exp_out
                    nat_code, nat_out = run_alpha_native(tape, stdin_bytes)
                    assert nat_code == exp_code and nat_out == exp_out

    print(
        f"PASS: all {len(cases)} alpha_bootstrap provider/domain cases matched across native, Psi, alpha_ref, and host Alpha seed"
    )


def verify_constant_arithmetic(binary: Path, gen2: Path) -> None:
    directory = ROOT / "tests/fixtures/bootstrap/compiler_cases"
    cases = []
    # The constant folder handles one binary operation on literals
    # and preceding same-file constants. Two bare literals must divide exactly.
    division = {
        "byte", "word", "wide", "carry", "smaller", "equal", "thirds", "identity", "zero",
    }
    supported = division | {name + "-mod" for name in division} | {"stack"}
    failures = {"divzero": 249, "modzero": 249, "wrong": 249, "overflow": 249, "cycle": 248,
                "signed": 250, "address": 250, "nested": 250, "computed": 250}
    cases.extend((failures.get(row[0], 0), row)
                 for row in fixture_rows(directory / "unsigned_constant_division")
                 if row[0] in supported or row[0] in failures)
    cases.extend((249, row) for row in fixture_rows(directory / "unsigned_constant_words")
                 if row[0] in {
                     "exact-div", "typed-div", "typed-rem", "anon-rem", "anon-frac",
                     "lowcarry", "borrow", "order", "wide-product", "zero-product",
                     "over", "under", "under-high", "mul-over", "narrow-sum", "narrow-mul",
                 })
    # Consume every bit of the multiplier and check the full result,
    # including the high half that would disappear from an exit status.
    for bits in (8, 32, 64):
        maximum = (1 << bits) - 1
        source = f"""
const M:u{bits} = {maximum};
const P:u{bits} = 1 * M;
const Q:u{bits} = M - 1;
const R:u{bits} = Q + 1;
machine main()->u8 {{
    transition P == {maximum} && R == {maximum} {{ true -> 42, _ -> 1 }}
}}
"""
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(binary, gen2, packet, 0, 42, f"u{bits} maximum")
    for declarations, status in (
        ("const N:u8=6; const V:u8=N * 7;", 0),
        ("const V:u8=43 - 1;", 0),
        ("const V:u8=41 + 1u8;", 0),
        ("const V:u8=255 + 1;", 249),
        ("const V:u8=128 * 2;", 249),
        ("const V:u8=0 - 1;", 249),
        ("const V:u8=256 - 214;", 249),
        ("const V:u8=6 * 7u32;", 249),
        ("const V:u8=85u8 / 2;", 0),
        ("const V:u8=85 / 2u8;", 0),
        ("const V:u8=84 / 2;", 0),
        ("const V:u8=85 / 2;", 249),
        ("const V:u8=84 / 2u32;", 249),
        ("const V:u8=256u8 / 2;", 249),
        ("const D:u32=2; const V:u8=84 / D;", 249),
        ("const D:u8=0; const V:u8=7 % D;", 249),
        ("const true:u8=2; const V:u8=84 / true;", 249),
    ):
        source = (declarations + " machine main()->u8 {V}").encode()
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
        check_resolution(binary, gen2, packet, status, None if status else 42, declarations)

    for refusal, (name, packet, outcome, expected) in cases:
        status = refusal if outcome == "refuse" else 0
        check_resolution(binary, gen2, packet, status, None if status else expected, name)


def verify_division(binary: Path, gen2: Path) -> None:
    verify_constant_arithmetic(binary, gen2)

    def accepted(carrier, left, right, quotient, remainder, prefix=""):
        source = f"""
{prefix}
machine main() -> u8 {{
    let dividend: {carrier} = {left};
    let divisor: {carrier} = {right};
    let whole: {carrier} = dividend / divisor;
    let rest: {carrier} = dividend % divisor;
    transition whole == {quotient} && rest == {remainder} {{ true -> 42, _ -> 7 }}
}}
""".encode()
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
        tapes = []
        for compiler in (binary, gen2):
            result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=30)
            assert result.returncode == 0 and result.stdout and not result.stderr, (compiler, source)
            assert alpha_observe(result.stdout, b"") == (42, b""), (compiler, source)
            assert run_alpha_native(result.stdout) == (42, b""), (compiler, source)
            tapes.append(result.stdout)
        assert tapes[0] == tapes[1], source

    def refused(carrier, left, operation, declaration, divisor):
        source = f"""
machine main() -> u8 {{
    let dividend: {carrier} = {left};
    {declaration}
    let value: {carrier} = dividend {operation} {divisor};
    42
}}
""".encode()
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
        for compiler in (binary, gen2):
            result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=30)
            assert (result.returncode, result.stdout, result.stderr) == (249, b"", b""), (compiler, source)


    # Exercise the shared quotient/remainder routine twice per tape.
    # The host computes the expected words without a signed reinterpretation.
    high = 1 << 63
    maximum = 2 * high - 1
    for left, right in (
        (0, 1), (41, 7), (high - 1, high), (high, 1), (high, 2),
        (high, 3), (high + 1, 3), (high, high), (high, high + 1),
        (maximum, 1), (maximum, 2), (maximum, 3), (maximum, 256),
        (maximum, 1 << 32), (maximum, high - 1), (maximum, high),
        (maximum, high + 1), (maximum, maximum),
    ):
        quotient, remainder = divmod(left, right)
        accepted("u64", left, right, quotient, remainder)

    # Alpha divides signed words. Signed remainder follows the dividend.
    # The i32 minimum is valid with any nonzero divisor other than -1.
    minimum = -(1 << 31)
    accepted("u8", 255, 7, 36, 3)
    accepted("u32", 4294967295, 3, 1431655765, 0)
    accepted("u32", 4294967295, 2147483648, 1, 2147483647)
    accepted("i32", -7, 2, -3, -1)
    accepted("i32", 7, -2, -3, 1)
    accepted("i32", -7, -2, 3, -1)
    accepted("i32", -2147483647, -1, 2147483647, 0)
    accepted("i32", minimum, 1, minimum, 0)
    accepted("i32", minimum, -2, 1073741824, 0)
    accepted("i32", minimum, minimum, 1, 0)
    accepted("i32", minimum, "D", 715827882, -2, "const D: i32 = -3;")
    accepted("u32", 257, "D as u32", 85, 2, "const D: u8 = 3;")

    for operation in ("/", "%"):
        for carrier in ("u8", "i32", "u32", "u64"):
            other = "u8" if carrier == "u32" else "u32"
            for declaration, divisor in (
                ("", "0"), ("", "(-0)"), (f"let zero: {carrier} = 0;", "zero"),
                (f"let maybe: {carrier} = 2 - 2;", "maybe"),
                (f"mutable changed: {carrier} = 7; changed = 0;", "changed"),
                (f"let different: {other} = 2;", "different"),
            ):
                refused(carrier, 42, operation, declaration, divisor)
        refused("u64", maximum, operation, "let other: u32 = 256;", "other")
        refused("u8", 42, operation, "", "256")
        refused("i32", 42, operation, "", "2147483648")
        refused("i32", minimum, operation, "", "(-1)")
        refused("i32", minimum, operation, "let d: i32 = -1;", "d")
        refused("i32", minimum, operation, "let one: i32 = 1;", "(-one)")
        refused("i32", 42, operation, "let d: i32 = 0;", "(-d)")


def verify_integer_spellings(binary: Path, gen2: Path) -> None:
    """Keep the same magnitude checks for all bases and digit separators."""
    for spelling, status in (
        ("0x2Au8", 0), ("0B10_1010u8", 0), ("0o52u8", 0),
        ("4_2u8", 0), ("42_u8", 0), ("0X2_a__u8", 0),
        ("0x100u8", 249), ("0o400u8", 249), ("0b1_0000_0000u8", 249),
        ("4__2_", 0), ("0X_2a", 0), ("0x2_A", 0), ("0o52", 0),
        ("0B101_010", 0), ("0b101010", 0), ("0x01 + 0O51", 0),
        ("0xff - 0b11010101", 0),
        ("0x", 250), ("0b_", 250), ("0o", 250), ("0xG", 250),
        ("0o58", 250), ("0b102", 250), ("0x100", 249),
        ("0x1_0000_0000_0000_002a", 246), ("0b1" + "0" * 64, 246),
    ):
        source = f"machine main() -> u8 {{ {spelling} }}".encode()
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
        check_resolution(binary, gen2, packet, status, 42 if not status else None, spelling)

    # Compare both limbs, since process exit alone observes only the low byte.
    source = b"""
const N: u64 = 0xffff_ffff_ffff_ffff;
machine main() -> u8 {
    transition N == 18446744073709551615 { true -> 42, _ -> 3 }
}
"""
    packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
    check_resolution(binary, gen2, packet, 0, 42, "hexadecimal u64 maximum")


def verify_arithmetic_carriers(binary: Path, gen2: Path) -> None:
    # Comparing the result avoids relying on the binding or return type
    # to catch an incompatible operand. Test both declaration orders.
    helpers = """
const PAIR: u8 = 2;
machine take_byte(value: u8) -> u8 { value }
machine byte_value() -> u8 { 42 }
machine word_value() -> u32 { 42 }
machine predicate() -> bool { true }
machine action() {}
"""

    def check(expression, expected=None, *, forward=False):
        entry = f"""
machine main() -> u8 {{
    let small: u8 = 42;
    let alias: u8 = PAIR;
    mutable changing: u8 = 0;
    changing = 42;
    let signed: i32 = 42;
    let large: u32 = 42;
    let wide: u64 = 42;
    transition ({expression}) == {expected if expected is not None else 0} {{ true -> 42, _ -> 7 }}
}}
"""
        check_program(entry + helpers if forward else helpers + entry, expected is not None)

    def check_program(program, accepted=False):
        source = program.encode()
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
        tapes = []
        for compiler in (binary, gen2):
            result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=30)
            if not accepted:
                assert (result.returncode, result.stdout, result.stderr) == (249, b"", b""), (compiler, source)
            else:
                assert result.returncode == 0 and result.stdout and not result.stderr, (compiler, source)
                assert alpha_observe(result.stdout, b"") == (42, b""), (compiler, source)
                assert run_alpha_native(result.stdout) == (42, b""), (compiler, source)
                tapes.append(result.stdout)
        if tapes:
            assert tapes[0] == tapes[1], source

    for name in ("small", "signed", "large", "wide"):
        check(f"{name} + 0", 42)
        check(f"{name} - 0", 42)
        check(f"1 * {name}", 42)
    check("(small as u32) - large", 0)
    check("(large as u64) + (wide * 0)", 42)
    for spelling, status in (("42u8", 0), ("42 u8", 248), ("42/**/u8", 250), ("42u8x", 248)):
        source = f"machine main()->u8 {{ {spelling} }}".encode()
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
        check_resolution(binary, gen2, packet, status, 42 if not status else None, spelling)
    for spelling in ("42 u8", "42/**/u8", "42u8x"):
        source = f"const N: u8 = {spelling}; machine main()->u8 {{ N }}".encode()
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
        check_resolution(binary, gen2, packet, 250, None, spelling)

    check("255u8 - 213u8", 42)
    check("-0u8", 0)
    check("-1u8")
    check("256u8")
    check("18446744073709551615u8")
    check("large + 1u8")
    check_program("const N: u8 = 42u8; machine main()->u8 { N }", True)
    check_program("const N: u64 = 42u8; machine main()->u8 { 42 }")
    check_program("const N: i32 = -2147483648i32; machine main()->u8 { 42 }", True)
    check_program("const N: u32 = 4294967296u32; machine main()->u8 { 42 }")
    # A byte operation must fit at the point where it is evaluated.
    # Check the full word by comparison before a process exit can mask it.
    for pair in ("PAIR", "alias", "2u8", "(2 as u8)", "(small - 40)"):
        check(f"{pair} + 253", 255)
        check(f"253 + {pair}", 255)
        check(f"{pair} - 2", 0)
        check(f"{pair} * 127", 254)
        check(f"127 * {pair}", 254)
        check(f"{pair} + 254")
        check(f"254 + {pair}")
        check(f"{pair} - 3")
        check(f"1 - {pair}")
        check(f"{pair} * 128")
        check(f"128 * {pair}")
        check(f"({pair} + 254) - 1")
        check(f"({pair} * 128) / 2")
        check(f"({pair} - 3) * 0")
    # A wider type can negate even a known zero byte. Unsigned
    # negation itself still needs a directly written zero.
    check("-((small - small) as i32)", 0)
    check("-(small - small)")
    # Computed integer expressions can reach byte slots without a
    # typed operand. Exercise both call orders and explicit casts.
    for forward in (False, True):
        check("take_byte(255 / 5)", 51, forward=forward)
        check("take_byte(42 % 4)", 2, forward=forward)
        for expr in ("0 - 1", "255 + 1 + 0", "600 / 2"):
            check(f"take_byte({expr})", forward=forward)
            check(f"({expr}) as u8", forward=forward)
    for expr in ("0 - 1", "255 + 1 + 0", "600 / 2"):
        check_program(f"machine main() -> u8 {{ {expr} }}")
        check_program(f"machine main() -> u8 {{ let b: u8 = {expr}; 42 }}")
    check_program("machine main() -> u8 { let z: u8 = 0; let i: i32 = z as i32; let n: i32 = -i; 42 }", accepted=True)
    check("small + (212 + 1)", 255)
    check("small + (213 + 1)")
    check("small + (255 + 1)")
    check("(small + 213) - (small * 6)", 3)
    check("(small as u32) + 214", 256)
    check("small + 214")
    check("255 * (1 as u8)", 255)
    check("255 * (255 as u8)")
    # Calls and mutable locals can hold any byte. Do not assume that
    # their initializer or the callee's spelling describes their value.
    for unknown in ("changing", "byte_value()"):
        check(f"255 - {unknown}", 213)
        check(f"{unknown} * 0 + 255", 255)
        check(f"0 + {unknown}", 42)
        check(f"{unknown} - 0", 42)
        check(f"{unknown} * 1", 42)
        check(f"{unknown} + 1")
        check(f"{unknown} - 1")
        check(f"254 - {unknown}")
        check(f"2 * {unknown}")
        check(f"{unknown} + {unknown}")
    for operation in ("+", "-", "*"):
        for left, right in (
            ("small", "true"), ("false", "true"), ("small", "256"),
            ("signed", "2147483648"), ("large", "4294967296"),
            ("small", "large"), ("signed", "large"), ("large", "wide"),
            ("small", "(large * 0)"), ("small", "(42 as u32)"),
        ):
            check(f"{left} {operation} {right}")
            check(f"{right} {operation} {left}")
        for forward in (False, True):
            for other in ("word_value()", "predicate()", "action()"):
                check(f"byte_value() {operation} {other}", forward=forward)
                check(f"{other} {operation} byte_value()", forward=forward)
    for forward in (False, True):
        check("byte_value() + 0", 42, forward=forward)
        check("word_value() - 0", 42, forward=forward)
        check("1 * byte_value()", 42, forward=forward)


def verify_byte_requirements(binary: Path, gen2: Path, *, streaming: bool) -> None:
    directory = ROOT / "tests/fixtures/bootstrap/compiler_cases"
    # Check sealed immutable byte-view requirements. Runtime observation
    # guards need separate lowering and are outside this subset.
    views = {
        "relay", "empty", "escape", "backslash", "local-literal",
        "unguarded", "authored-guard", "hex-nul", "escaped-nul",
        "wrong-requirement", "unsupported-requirement",
    }
    for label, packet, outcome, expected in fixture_rows(directory / "byte_view_contracts"):
        if label in views:
            refusal = 246 if label == "unsupported-requirement" else 247
            check_resolution(binary, gen2, packet, 0 if outcome == "exit" else refusal,
                             expected if outcome == "exit" else None, label)
    module = "collections/byte_observation.omg"
    catalog = (ROOT / "source/library/core" / module).read_bytes()
    source = br'''
use {omega}/language/core/collections/byte_observation.omg as seen;
machine main() -> u8 { let saved: @[u8] = "x\\0"; use_bytes(0, saved) }
machine use_bytes(first: u8, bytes: @[u8]) -> u8 requires |seen|::no_nul(bytes) { 42 }
'''
    for label, role, path, provider, program, status in (
        ("forward to second parameter", 1, module, catalog, source, 0),
        ("copied NUL", 1, module, catalog, source.replace(br"x\\0", br"x\x00"), 247),
        ("wrong role", 2, module, catalog, source, 246),
        ("wrong path", 1, "other/byte_observation.omg", catalog, source, 246),
        ("changed core", 1, module, catalog + b"\n", source, 246),
    ):
        packet = encode_packet([("app", 0), ("omega_language_core", role)], [],
                               [(0, "main.omg", program), (1, path, provider)], 0, "main")
        check_resolution(binary, gen2, packet, status, None if status else 42, label)

    requirement = b"requires |seen|::no_nul(bytes)"
    for condition, clean, bad in (
        (b"requires ((|seen|::no_nul((bytes))))", 0, 247),
        (b"reaches none " + requirement, 0, 247),
        (requirement + b" reaches none", 0, 247),
        (b"requires bytes.length > 0 && |seen|::no_nul(bytes)", 246, 246),
        (requirement + b", bytes.length > 0", 246, 246),
    ):
        for literal, status in ((br"x\\0", clean), (br"x\0", bad)):
            program = source.replace(requirement, condition).replace(br"x\\0", literal)
            packet = encode_packet([("app", 0), ("omega_language_core", 1)], [],
                                   [(0, "main.omg", program), (1, module, catalog)], 0, "main")
            check_resolution(binary, gen2, packet, status, None if status else 42, repr(program))

    # Check parameter names only at a parameter boundary. A type name
    # can be the name of a later parameter.
    shadow = source.replace(b"bytes: @", b"u8: @").replace(b"no_nul(bytes)", b"no_nul(u8)")
    for label, program, status in (
        ("type as name", shadow, 0),
        ("type as name with NUL", shadow.replace(br"x\\0", br"x\0"), 247),
        ("missing separator", source.replace(b"u8, bytes:", b"u8 bytes:"), 247),
        ("adjacent observations", source.replace(requirement, requirement + b" no_nul(bytes)"), 246),
        ("unqualified observation", source.replace(b"|seen|::no_nul", b"no_nul"), 246),
    ):
        packet = encode_packet([("app", 0), ("omega_language_core", 1)], [],
                               [(0, "main.omg", program), (1, module, catalog)], 0, "main")
        check_resolution(binary, gen2, packet, status, None if status else 42, label)

    # Streaming compaction discards the provider body. Its path alone
    # cannot establish the primitive's identity, even for a clean literal.
    packet = encode_packet([("app", 0), ("omega_language_core", 1)], [],
                           [(0, "main.omg", source), (1, module, catalog),
                            (1, "padding.omg", b" " * (1024 * 1024))], 0, "main")
    if streaming:
        check_resolution(binary, gen2, packet, 246, None, "discarded core source")
    else:
        # The two-unit entry only reads packets that fit its retained buffer.
        result = subprocess.run([str(gen2)], input=packet, capture_output=True, timeout=60)
        assert (result.returncode, result.stdout, result.stderr) == (252, b"", b"")

    for other in ([], [(2, module, catalog)], [(2, "unused.omg", b"")]):
        packet = encode_packet([("app", 0), ("omega_language_core", 1), ("second_core", 1)], [],
                               [(0, "main.omg", source), (1, module, catalog), *other], 0, "main")
        check_resolution(binary, gen2, packet, 253, None, "two core roles")


def verify_expression_types(binary: Path, gen2: Path) -> None:
    verify_byte_requirements(binary, gen2, streaming=False)
    verify_integer_spellings(binary, gen2)
    verify_division(binary, gen2)
    verify_arithmetic_carriers(binary, gen2)
    # The bootstrap stages share source inputs. The construction application
    # reports type and effect errors directly and must never publish a partial tape.
    directory = ROOT / "tests/fixtures/bootstrap/compiler_cases"
    cases = []
    for suite in ("record_operands", "byte_call_results", "byte_bindings", "byte_literals",
                  "byte_arguments", "scalar_constants", "cast_operands", "boolean_values", "boolean_arguments",
                  "boolean_operands", "scalar_dispatch", "scalar_fields", "integer_signs", "integer_negation", "integer_casts",
                  "call_statements", "match_results", "array_elements", "scalar_comparisons"):
        cases.extend((249, row) for row in fixture_rows(directory / suite))
    # Only complete projections to scalar fields are supported. Passing
    # child loans and enforcing predicates on the child are separate work.
    projected = {
        "read": 0, "write": 0, "tail": 0, "deep": 0, "forward": 0,
        "unknown": 248, "shared": 247, "absent": 248, "duplicate": 248,
        "direct": 246, "loop": 246, "same": 246, "wrapped": 246, "copied": 246,
        "owned": 246, "returned": 246, "fixed": 246,
    }
    cases.extend((projected[row[0]], row)
                 for row in fixture_rows(directory / "nested_linear_loans") if row[0] in projected)
    cases.extend((251, row) for row in fixture_rows(directory / "directory_quoted"))
    # Escape spelling and UTF-8 source width both affect the decoded byte offset.
    spelling = br'\x2A\n\0\r\t\"\\' + "é".encode()
    decoded = b'*\n\0\r\t"\\' + "é".encode()
    for index, expected in enumerate(decoded):
        source = (
            b'machine main()->u8 { read("' + spelling + b'") }'
            + f'machine read(s:@[u8])->u8 {{ transition s.length=={len(decoded)} '
              f'{{ true -> s[{index}], _ -> 99 }} }}'.encode()
        )
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
        check_resolution(binary, gen2, packet, 0, expected, repr(source))
    for malformed in (br'\q', br'\u1234', br'\x', br'\x1', br'\xG1', br'\x1G',
                      b'\n', b'\r', b'\\', b'\xff', b'\xed\xa0\x80', b'\xf4\x90\x80\x80'):
        source = b'machine main()->u8 { read("' + malformed + b'") } machine read(s:@[u8])->u8 {42}'
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
        check_resolution(binary, gen2, packet, 251, None, repr(source))
    # Numeric addresses admit unsuffixed literals and explicit conversions.
    addresses = {
        "zero", "literal", "store", "high", "max", "compare", "high-order", "order", "equal-pair",
        "word-return", "default-zero", "constvalue", "u32", "upperload", "constmax",
        "high-cmp", "value-name", "narrow", "signed", "reference-cast", "signed-min",
        "ceiling", "boolcast", "implicit", "count", "boolean", "compareref",
        "narrow-implicit", "shadow", "add", "cmp",
    }
    cases.extend((248 if row[0] == "shadow" else 249, row)
                 for row in fixture_rows(directory / "address_values") if row[0] in addresses)
    for result, expression, status in (
        ("address", "r.base", 0), ("u64", "r.base as u64", 0),
        ("address", "r.length", 249), ("u64", "r.base", 249),
    ):
        source = f"""
data Region {{base:address; length:u64;}}
machine read(r:@Region)->{result} {{ {expression} }}
machine main()->u8 {{42}}
"""
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(binary, gen2, packet, status, 42 if not status else None, source)
    for value, status in (("18446744073709551615", 0), ("c as address", 0),
                          ("42u8 as address", 0), ("42u8", 249),
                          ("c", 249), ("1 + 2", 249), ("count()", 249)):
        entry = f"machine main()->u8 {{ let c:u64=42; let x:u8=take(9); take({value}) }}"
        helpers = "machine take(v:address)->u8{42} machine count()->u64{42}"
        for source in (entry + helpers, helpers + entry):
            packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
            check_resolution(binary, gen2, packet, status, 42 if not status else None, source)
    cases.extend((247, row) for row in fixture_rows(directory / "blocking_calls"))
    for name in ("crashes", "suspends"):
        # Effect words can also name a value in a predicate.
        source = f"""
machine main() -> u8 {{ 42 }}
machine read({name}: u8) -> u8 requires {name} < 255 ensures result <= {name} {{ {name} }}
"""
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(binary, gen2, packet, 0, 42, name)
    # Direct crash statements need lowering. For now check declarations
    # and the caller/callee relation, including nested terminal transfers.
    crash_refusals = {
        "must-may-return": 246, "must-wrong-cause": 246,
        "retired-empty": 250, "unknown-cause": 250,
    }
    cases.extend((crash_refusals.get(row[0], 247), row)
                 for row in fixture_rows(directory / "crash_routes")
                 if row[0] not in {"private-direct", "nested-direct", "unused-must-crash"})
    cases.extend((246, row) for row in fixture_rows(directory / "static_machine_parameters")
                 if row[0] in {"may-suspend", "must-suspend", "nested-suspension"})
    # The uninhabited result uses a data predicate outside this parser.
    cases.extend((250 if row[0] == "uninhabited-result-cycle" else 247, row)
                 for row in fixture_rows(directory / "invocation_cycles"))
    cases.extend((247, row) for row in fixture_rows(directory / "nested_calls") if "cycle" in row[0])
    # The direct rank check is narrower than general arithmetic descent.
    direct_ranks = {
        "u64", "zero", "u32-nested", "two-files", "helper-descent",
        "cross-package-cycle", "non-tail", "helper-advance", "helper-reverse-order",
        "different-argument-decreases", "signed-carrier", "equal-self", "zero-step",
        "wrong-subject", "wrong-view", "stalled-subcycle",
        "stale-decrement", "stale-inline-decrement", "stale-increment",
        "stale-nested-increment", "stale-inline-increment", "saved-inline-increment",
        "stale-limit", "stale-inline-limit", "difference-stale", "difference-step",
        "difference-inline",
        "max-distance-word", "max-distance-wide", "max-distance-unsuffixed",
        "max-distance-forward", "max-distance-helper",
        "max-distance-same", "max-distance-stall", "max-distance-decrement",
        "max-distance-wrong", "max-distance-wronghigh", "max-distance-near",
        "max-distance-extra", "max-distance-multiple",
    }
    cases.extend((246 if row[0] == "wrong-view" else 247, row)
                 for row in fixture_rows(directory / "natural_rank_cycles") if row[0] in direct_ranks)
    for refusal, (name, packet, outcome, expected) in cases:
        if outcome == "refuse":
            check_resolution(binary, gen2, packet, refusal, None, name, timeout=30)
        else:
            check_resolution(binary, gen2, packet, 0, expected, name, timeout=30)

    # Bare and grouped returns and final match arms can use Alpha calls
    # even though their source resumes no work after the transfer.
    for body, status in (
        ("count(n)", 0), ("(count(n))", 0),
        ("match n == 0 { true -> 42, _ -> count(n) }", 0),
        ("let v:u8=count(n); v", 247), ("count(n) as u8", 247),
        ("let v:u8=((count(n))); v", 247), ("(count(n)) as u8", 247),
        ("count(n) + 0", 247), ("ident(count(n))", 247),
        ("_ = count(n); 42", 247),
    ):
        source = f"""
machine count(n:u64)->u8 terminates by n {{
    transition n > 0 {{ true -> call(n - 1), _ -> 42 }}
}}
machine call(n:u64)->u8 terminates by n {{ {body} }}
machine ident(x:u8)->u8 {{x}}
machine main()->u8 {{count(3)}}
"""
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(binary, gen2, packet, status, 42 if not status else None, body)

    for guard in ("match count(n) { true -> true, _ -> false }",
                  "transition { count(n) -> true, _ -> false }"):
        source = f"""
machine count(n:u64)->bool terminates by n {{
    transition n > 0 {{ true -> call(n - 1), _ -> true }}
}}
machine call(n:u64)->bool terminates by n {{ {guard} }}
machine main()->u8 {{ match count(3) {{ true -> 42, _ -> 0 }} }}
"""
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(binary, gen2, packet, 247, None, guard)

    # Imports can be mutual while the calls between packages are acyclic.
    # A cycle with every member opting out needs no shared ranking proof.
    for clause, target in (("terminates by n", "42"), ("terminates ?", "|main|::count(n)")):
        app = (f"use {{peer}}/part1.omg; public machine count(n:u64)->u8 {clause} "
               "{ transition n>0 { true -> |part1|::step(n-1), _ -> 42 } } "
               "machine main()->u8 { count(3) }")
        peer = (f"use {{app}}/main.omg; public machine step(n:u64)->u8 {clause} "
                f"{{ transition {{ _ -> {target} }} }}")
        packet = encode_packet([("app", 0), ("peer", 0)], [(0, 1, "peer"), (1, 0, "app")],
                               [(0, "main.omg", app.encode()), (1, "part1.omg", peer.encode())], 0, "main")
        check_resolution(binary, gen2, packet, 0, 42, clause)

    # A write invalidates the step value before capture. A new binding
    # in a later arm must also forget the previous occupant of its slot.
    for body in (
        "mutable k:u64=0; k=1; transition n > 0 && k <= n && k >= 1 "
        "{ true -> { let saved:u64=n-k; step(saved) }, _ -> 42 }",
        "match n==0 { true -> { let first:u64=n; }, _ -> {} }; "
        "transition n > 0 { true -> { let other:u64=n-1; step(other) }, _ -> 42 }",
    ):
        source = f"machine main()->u8 {{ step(3) }} machine step(n:u64)->u8 terminates by n {{ {body} }}"
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(binary, gen2, packet, 0, 42, source)

    for args, status in (("i + 1, x", 0), ("i, x - 1", 0), ("i, x", 247)):
        source = f"""
machine main()->u8 {{ step(0, 3) }}
machine step(i:u64, x:u64)->u8 requires i <= x terminates by x - i {{
    transition i < x {{ true -> step({args}), _ -> 42 }}
}}
"""
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(binary, gen2, packet, status, 42 if not status else None, source)

    for measure, step, status in (
        ("(4294967295u32 - pos) * 1", "pos + 1", 0),
        ("(4294967295u32 - pos) * 2", "pos + 1", 247),
        ("1 * (4294967295u32 - pos)", "pos", 247),
        ("(4294967295u32 - pos) + 0", "pos + 1", 0),
        ("0 + (4294967295u32 - pos)", "pos + 0", 247),
        ("4294967295u32 - pos", "pos - 1", 247),
    ):
        source = f"""
machine walk(pos: u32, end: u32) -> u8 terminates by {measure} {{
    transition pos < end {{ true -> walk({step}, end), _ -> 42 }}
}}
machine main() -> u8 {{ walk(4294967293, 4294967295) }}
"""
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(binary, gen2, packet, status, 42 if not status else None, source)

    for measure, argument, status in (
        ("n", "(n)", 247),
        ("(n)", "n", 247),
        ("n", "((n) - 0)", 247),
        ("n", "(n) + (0)", 247),
        ("n", "n + 1", 247),
        ("", "n - 1", 250),
        ("n", "n - (1)", 0),
    ):
        source = f"""
machine main() -> u8 {{ step(3) }}
machine step(n: u64) -> u8 terminates by {measure} {{
    transition n > 0 {{ true -> step({argument}), _ -> 42 }}
}}
"""
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        for compiler in (binary, gen2):
            result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=30)
            assert not result.stderr and result.returncode == status, (measure, argument, compiler)
            if status:
                assert not result.stdout
            else:
                assert run_alpha_native(result.stdout) == (42, b"")

    # A typed zero must not hide a stalled recursive argument.
    source = b"""
machine main() -> u8 { step(3) }
machine step(n: u8) -> u8 terminates by n {
    transition n > 0 { true -> step((n) - (0u8)), _ -> 42 }
}
"""
    packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
    check_resolution(binary, gen2, packet, 247, None, "typed-zero-step")

    # Both calls return a value. The Rust checker requires a Unit
    # statement here, while Epsilon still accepts this implicit discard.
    source = b"""
machine main() -> u8 {
    match true { true -> fetch(), _ -> fetch() };
    42
}
machine fetch() -> u8 { 42 }
"""
    packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
    for compiler in (binary, gen2):
        result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=30)
        assert (result.returncode, result.stdout, result.stderr) == (249, b"", b""), compiler

    # An unsuffixed magnitude may still fit an integer type outside
    # the scalar table, even when the declaration follows the call.
    for kind, value, status in (("i16", "-1", 0), ("i64", "4294967296", 0),
                                ("u64", "-1", 249), ("i32", "4294967296", 249)):
        formal = f"machine f(n:{kind})->u8 {{42}} "
        caller = f"machine main()->u8 {{f({value})}} "
        for source in (formal + caller, caller + formal):
            packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
            check_resolution(binary, gen2, packet, status, 42 if not status else None, source)

    # A borrowed linear value cannot be created by this subset. Compare
    # the emitted machine with one that uses the same flattened layout.
    nested = """
data Part [linear] { pad:address; length:u64; }
data Pair [linear] { tag:u8; left:Part; right:Part; count:u64; }
data Box [linear] { prefix:address; pair:Pair; }
"""
    flat = """
data Box [linear] {
    prefix:address; tag:u8; lp:address; ll:u64; rp:address; rl:u64; count:u64;
}
"""
    def projection_packet(layout: str, body: str, result: str = "u64") -> bytes:
        source = (layout + f"machine probe(x:@mutable Box)->{result} {{ {body} }} "
                  "machine main()->u8 {42}")
        return encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")

    for body, equivalent, result in (
        ("x.pair.right.length=x.pair.left.length; x.pair.right.length", "x.rl=x.ll; x.rl", "u64"),
        ("x.pair.count=x.pair.left.length; x.pair.count", "x.count=x.ll; x.count", "u64"),
        ("x.pair.left.pad=x.pair.right.pad; x.pair.left.pad", "x.lp=x.rp; x.lp", "address"),
    ):
        for compiler in (binary, gen2):
            direct = compiled.execute(compiler, projection_packet(flat, equivalent, result), 30)
            path = compiled.execute(compiler, projection_packet(nested, body, result), 30)
            assert direct[0] == 0 and direct[1] and path == direct, (compiler, body)

    for body, result, status in (
        ("x.pair.left.length.extra", "u64", 248),
        ("x.pair.left.length", "address", 249),
        ("x.pair.right.pad", "u64", 249),
        ("x.pair.right.length=x.pair.left.pad; 0", "u64", 249),
        ('x.pair.right.length="bad"; 0', "u64", 249),
        ("x.pair.left.length", "@Part", 249),
        ("let k:@u64=x.pair.left.length; 0", "u64", 249),
        ("take(x.pair.left.length)", "u64", 249),
        ("x.pair.left.length", "i16", 249),
        ("let k:Missing=x.pair.left.length; 0", "u64", 249),
        ("narrow(x.pair.left.length)", "u64", 249),
    ):
        helpers = "machine take(n:@u64)->u64 {0} machine narrow(n:i16)->u64 {0}"
        packet = projection_packet(nested + helpers, body, result)
        check_resolution(binary, gen2, packet, status, None, body)

    # A packed record size must never spill into the type tag, even
    # after alignment or when Alpha treats the count as a negative word.
    for fields, code in (
        ("a: [u8; 999992];", 0),
        ("a: [u8; 999993];", 0),
        ("a: [u64; 125000];", 0),
        ("a: [u8; 1048568];", 0),
        ("a: [u64; 131071];", 0),
        ("a: [u8; 1048569];", 0),
        ("a: [u64; 131072];", 0),
        ("a: [u8; 1048561]; b: u8;", 0),
        ("a: [u8; 2097144];", 0),
        ("a: [u64; 262143];", 0),
        ("a: [u8; 2097145];", 252),
        ("a: [u64; 262144];", 252),
        ("a: [u8; 2097137]; b: u8;", 252),
        ("a: [u8; 18446744073709551615];", 252),
        ("a: [Cell; 2];", 246),
        ("a: @[u32];", 246),
    ):
        source = f"data Cell {{ {fields} }} machine main() -> u8 {{ 42 }}".encode()
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
        for compiler in (binary, gen2):
            result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=30)
            assert result.returncode == code and not result.stderr, (compiler, fields, result.returncode)
            if code:
                assert not result.stdout, (compiler, fields)
            else:
                assert run_alpha_native(result.stdout) == (42, b""), (compiler, fields)

    # A packed array can reach the last word after alignment. Exercise
    # both the maximum offset and a size that exceeded the old type tag.
    for width in (1000000, 1048559, 1048560, 1048576, 2097135, 2097136):
        source = (
            f"data Record {{ bytes: [u8; {width}]; last: u8; }} "
            "machine main()->u8 { mutable r: Record; r.last = 42; r.last }"
        )
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(binary, gen2, packet, 0, 42, source)

    # The bootstrap reference still refuses i32 against u64. Omega
    # compares their mathematical values, including equal bit patterns.
    for left, right in (("signed", "wide"), ("wide", "signed"),
                        ("(signed + 0)", "(wide + 0)"), ("(wide + 0)", "(signed + 0)")):
        for op, sign in (("==", False), ("!=", True), ("<", "signed" in left),
                         ("<=", "signed" in left), (">", "wide" in left), (">=", "wide" in left)):
            yes, no = (42, 0) if sign else (0, 42)
            source = f"""
machine main() -> u8 {{
    let signed: i32 = -1;
    let wide: u64 = 18446744073709551615;
    transition {left} {op} {right} {{ true -> {yes}, _ -> {no} }}
}}
""".encode()
            packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
            for compiler in (binary, gen2):
                result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=30)
                assert result.returncode == 0 and not result.stderr, (compiler, left, op)
                assert run_alpha_native(result.stdout) == (42, b""), (compiler, left, op)

    # Alpha uses signed division. Exercise literal encoding on both sides
    # of bit 63, including the two words that used to alias 254 and 255.
    for name, packet, outcome, expected in fixture_rows(directory / "word_immediates"):
        assert outcome == "exit"
        tapes = []
        for compiler in (binary, gen2):
            result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=30)
            assert result.returncode == 0 and not result.stderr, (name, compiler)
            assert run_alpha_native(result.stdout) == (expected, b""), (name, compiler)
            tapes.append(result.stdout)
        assert tapes[0] == tapes[1], name

    # Exact integers can exceed a machine word. Decline these inputs
    # before wrapping could manufacture a different literal.
    for name, packet, outcome, _ in fixture_rows(directory / "word_literal_overflow"):
        assert outcome == "refuse"
        for compiler in (binary, gen2):
            result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=30)
            assert (result.returncode, result.stdout, result.stderr) == (246, b"", b""), (name, compiler)

    # A Boolean identity cast can constrain a forward call. A later
    # integer cast of the same call must preserve that constraint.
    source = b"""
machine main() -> u8 {
    let ready: bool = flag(true) as bool;
    transition ready as bool { true -> flag(true) as u8, _ -> 0 }
}
machine flag(value: bool) -> bool { value as bool }
"""
    packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
    for compiler in (binary, gen2):
        result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=30, check=True)
        assert not result.stderr and run_alpha_native(result.stdout) == (1, b"")

    # A named reference can still be projected and forwarded after binding.
    source = b"""
data Cell { x: u8; }
machine read(input: @Cell) -> u8 { input.x }
machine main() -> u8 {
    mutable cell: Cell;
    cell.x = 42;
    let alias: @Cell = (@cell);
    transition alias.x == 42 { true -> read(alias), _ -> 0 }
}
"""
    packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
    for compiler in (binary, gen2):
        result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=30, check=True)
        assert not result.stderr and run_alpha_native(result.stdout) == (42, b"")


def verify_self_rebuild_and_repeat_outputs(binary: Path) -> None:
    construction_dir = ROOT / "source/application/construction"
    src = (construction_dir / "alpha_compiler.omg").read_bytes()
    core_src = (construction_dir / "alpha_compiler_core.omg").read_bytes()
    build_src = (construction_dir / "build.omg").read_bytes()
    packet = encode_packet(
        packages=[("omega_construction", 0)],
        edges=[],
        units=[
            (0, "alpha_compiler.omg", src),
            (0, "alpha_compiler_core.omg", core_src),
        ],
        entry_unit=0,
        entry_name="alpha_entry",
        build_sources=[(0, "build.omg", build_src)],
        build_entries=[(0, 0)],
    )

    # Generation 1: hosted native construction binary compiles alpha_compiler.omg -> gen1.tape
    r1 = subprocess.run([str(binary)], input=packet, capture_output=True)
    assert r1.returncode == 0 and len(r1.stdout) > 0 and r1.stderr == b"", (
        f"Gen1 failed: exit={r1.returncode}, out={len(r1.stdout)}B"
    )
    gen1_tape = r1.stdout
    r1_repeat = subprocess.run([str(binary)], input=packet, capture_output=True)
    assert r1_repeat.returncode == 0 and r1_repeat.stdout == gen1_tape, (
        "Gen1 repeat output differed on identical input"
    )

    with tempfile.TemporaryDirectory(prefix="omega-self-rebuild-") as td:
        td_path = Path(td)
        gen1_path = td_path / "gen1.tape"
        gen1_exe = td_path / "gen1"
        gen1_path.write_bytes(gen1_tape)
        compiled.stamp(gen1_path, gen1_exe)

        # Generation 2: gen1 Alpha compiler rebuilds alpha_compiler.omg -> gen2.tape
        r2 = subprocess.run([str(gen1_exe)], input=packet, capture_output=True)
        assert r2.returncode == 0 and len(r2.stdout) > 0 and r2.stderr == b"", (
            f"Gen2 failed: exit={r2.returncode}, out={len(r2.stdout)}B"
        )
        gen2_tape = r2.stdout
        r2_repeat = subprocess.run([str(gen1_exe)], input=packet, capture_output=True)
        assert r2_repeat.returncode == 0 and r2_repeat.stdout == gen2_tape, (
            "Gen2 repeat output differed on identical input"
        )

        # Generation 3: gen2 Alpha compiler rebuilds alpha_compiler.omg -> gen3.tape
        gen2_path = td_path / "gen2.tape"
        gen2_exe = td_path / "gen2"
        gen2_path.write_bytes(gen2_tape)
        compiled.stamp(gen2_path, gen2_exe)
        r3 = subprocess.run([str(gen2_exe)], input=packet, capture_output=True)
        assert r3.returncode == 0 and r3.stderr == b"", f"Gen3 failed: exit={r3.returncode}"
        gen3_tape = r3.stdout

        assert gen1_tape == gen2_tape == gen3_tape, (
            f"Self-rebuild mismatch: gen1={len(gen1_tape)}B, gen2={len(gen2_tape)}B, gen3={len(gen3_tape)}B"
        )

        # Exercise gen2 Alpha compiler on fresh positive and negative Omega programs.
        for val, expr in [(42, b"42"), (43, b"17 + 26")]:
            prog_pkt = encode_packet(
                [("app", 0)], [], [(0, "main.omg", b"machine main() -> u8 { " + expr + b" }\n")], 0, "main"
            )
            comp = subprocess.run([str(gen2_exe)], input=prog_pkt, capture_output=True)
            assert comp.returncode == 0 and len(comp.stdout) > 0
            ref_code, ref_out = alpha_observe(comp.stdout, b"")
            assert (ref_code & 0xFF) == val and ref_out == b""
            nat_code, nat_out = run_alpha_native(comp.stdout, b"")
            assert nat_code == val and nat_out == b""

        verify_entry_units(binary, gen2_exe)
        verify_service_imports(binary, gen2_exe)
        verify_file_calls(binary, gen2_exe)
        verify_pattern_constants(binary, gen2_exe)
        verify_linear_layouts(binary, gen2_exe)
        verify_file_records(binary, gen2_exe)
        verify_file_constants(binary, gen2_exe)
        verify_word_returns(binary, gen2_exe)
        verify_byte_guarantees(binary, gen2_exe)
        verify_expression_types(binary, gen2_exe)

        bad_type_pkt = encode_packet(
            [("app", 0)], [], [(0, "main.omg", b"machine main() -> u8 { true }\n")], 0, "main"
        )
        bad_res = subprocess.run([str(gen2_exe)], input=bad_type_pkt, capture_output=True)
        assert bad_res.returncode == 249 and bad_res.stdout == b""

        trailing_pkt = bad_type_pkt + b"\x00"
        trail_res = subprocess.run([str(gen2_exe)], input=trailing_pkt, capture_output=True)
        assert trail_res.returncode == 253 and trail_res.stdout == b""

        # Exercise multi-unit, multi-package, multi-record compilation with
        # colliding field names at distinct offsets and qualified |alias|:: paths
        # (entry unit 0 references types/consts/machines declared in unit 1).
        multi_main = b"""
use {lib}/types.omg as lib;
public machine main() -> u8 {
    mutable a: |lib|::First;
    mutable b: |lib|::Second;
    a.pad = 99;
    a.val = 20;
    b.val = 7;
    b.extra = 5;
    let total: u64 = |lib|::combine(@a, @mutable b) + |lib|::BIAS;
    total as u8
}
"""
        multi_lib = b"""
public const BIAS: u64 = 10;
public data First [copy] {
    pad: u64;
    val: u64;
}
public data Second {
    val: u64;
    extra: u64;
}
public machine combine(a: @First, b: @mutable Second) -> u64 {
    b.val = b.val + b.extra;
    a.val + b.val
}
"""
        multi_pkt = encode_packet(
            packages=[("app", 0), ("lib", 0)],
            edges=[(0, 1, "lib")],
            units=[(0, "main.omg", multi_main), (1, "types.omg", multi_lib)],
            entry_unit=0,
            entry_name="main",
        )
        m_nat = subprocess.run([str(binary)], input=multi_pkt, capture_output=True)
        m_gen2 = subprocess.run([str(gen2_exe)], input=multi_pkt, capture_output=True)
        assert m_nat.returncode == 0 and m_gen2.returncode == 0 and m_nat.stdout == m_gen2.stdout
        ref_code, ref_out = alpha_observe(m_gen2.stdout, b"")
        assert (ref_code & 0xFF) == 42 and ref_out == b""
        nat_code, nat_out = run_alpha_native(m_gen2.stdout, b"")
        assert nat_code == 42 and nat_out == b""

        # Negative twin: accessing a field owned by Second on a First variable
        # must fail resolution (exit 248) with zero stdout bytes.
        bad_field_pkt = encode_packet(
            packages=[("app", 0), ("lib", 0)],
            edges=[(0, 1, "lib")],
            units=[(0, "main.omg", multi_main.replace(b"a.val = 20;", b"a.extra = 20;")),
                   (1, "types.omg", multi_lib)],
            entry_unit=0,
            entry_name="main",
        )
        bf_res = subprocess.run([str(gen2_exe)], input=bad_field_pkt, capture_output=True)
        assert bf_res.returncode == 248 and bf_res.stdout == b""

        # Exercise nested machines (with colliding names across outer machines),
        # mutual tail-call jumps (200k iterations without call-stack growth),
        # integer-literal transition arms, and ByteRead::Eof via real
        # input.omg + input_reader.omg units.
        nested_src = b"""
machine classify(x: u64) -> u64 {
    transition x {
        0 -> step(10),
        7 -> step(20),
        _ -> step(3)
    }

    machine step(v: u64) -> u64 requires v <= 20 {
        v + 1
    }
}

machine bounce(n: u64, acc: u64) -> u64 terminates? {
    transition n == 0 {
        true -> acc,
        _ -> step(n - 1, acc + 1)
    }

    machine step(n: u64, acc: u64) -> u64 terminates? {
        transition { _ -> bounce(n, acc) }
    }
}

public machine main() -> u8 {
    let a: u64 = classify(0) + classify(7) + classify(9);
    let b: u64 = bounce(200000, 0) - 199990;
    (a + b) as u8
}
"""
        nested_pkt = encode_packet(
            packages=[("nested", 0)],
            edges=[],
            units=[(0, "main.omg", nested_src)],
            entry_unit=0,
            entry_name="main",
        )
        n_nat = subprocess.run([str(binary)], input=nested_pkt, capture_output=True)
        n_gen2 = subprocess.run([str(gen2_exe)], input=nested_pkt, capture_output=True)
        assert n_nat.returncode == 0 and n_gen2.returncode == 0 and n_nat.stdout == n_gen2.stdout
        nat_code, nat_out = run_alpha_native(n_gen2.stdout, b"")
        assert nat_code == 46 and nat_out == b""

        # The three call sites supply small values. The nested declaration
        # must still prove that adding one is safe for every admitted input.
        unbounded = nested_src.replace(b" requires v <= 20", b"")
        unbounded_pkt = encode_packet(
            [("nested", 0)], [], [(0, "main.omg", unbounded)], 0, "main"
        )
        check_resolution(binary, gen2_exe, unbounded_pkt, 247, None, "unbounded nested addition")

        # Negative twin: calling a nested machine from outside its enclosing machine
        # must fail resolution (exit 248) with zero stdout bytes.
        bad_scope_pkt = encode_packet(
            packages=[("nested", 0)],
            edges=[],
            units=[(0, "main.omg", nested_src.replace(b"classify(0)", b"step(0)"))],
            entry_unit=0,
            entry_name="main",
        )
        bs_res = subprocess.run([str(gen2_exe)], input=bad_scope_pkt, capture_output=True)
        assert bs_res.returncode == 248 and bs_res.stdout == b""

        # Compile and run the real input.omg + input_reader.omg
        # units together on Alpha, feeding both a valid packet and a truncated one.
        constr_dir = Path(__file__).resolve().parents[1]
        input_omg = (constr_dir / "input.omg").read_bytes()
        input_reader_omg = (constr_dir / "input_reader.omg").read_bytes()
        reader_driver = b"""
use input.omg as input_packet;
use input_reader.omg as reader;
public machine main() -> u8 {
    mutable packet: |input_packet|::ConstructionInput;
    blocks? |reader|::read_input(@mutable packet);
    (packet.package_count + packet.unit_count + packet.buffer_length) as u8
}
"""
        reader_pkt = encode_packet(
            packages=[("app", 0)],
            edges=[],
            units=[
                (0, "main.omg", reader_driver),
                (0, "input.omg", input_omg),
                (0, "input_reader.omg", input_reader_omg),
            ],
            entry_unit=0,
            entry_name="main",
        )
        r_nat = subprocess.run([str(binary)], input=reader_pkt, capture_output=True)
        r_gen2 = subprocess.run([str(gen2_exe)], input=reader_pkt, capture_output=True)
        assert r_nat.returncode == 0 and r_gen2.returncode == 0 and r_nat.stdout == r_gen2.stdout
        sample_in = encode_packet(
            packages=[("demo", 0)],
            edges=[],
            units=[(0, "m.omg", b"public machine main() -> u8 { 0 }")],
            entry_unit=0,
            entry_name="main",
        )
        # package_count=1, unit_count=1, buffer_length=len("demo"+"m.omg"+"main"+src)=4+5+4+33=46 -> 48
        expected_sum = (1 + 1 + 4 + 5 + 4 + len(b"public machine main() -> u8 { 0 }")) & 0xFF
        ref_code, ref_out = alpha_observe(r_gen2.stdout, sample_in)
        assert (ref_code & 0xFF) == expected_sum and ref_out == b""
        nat_code, nat_out = run_alpha_native(r_gen2.stdout, sample_in)
        assert nat_code == expected_sum and nat_out == b""
        # Trailing byte on stdin must trigger ByteRead::Eof negative arm -> exit 253.
        bad_code, bad_out = run_alpha_native(r_gen2.stdout, sample_in + b"\x00")
        assert bad_code == 253 and bad_out == b""

        # Compile and run the real build_sources.omg alongside
        # input.omg, and input_reader.omg on Alpha, exercising @[u8] slices,
        # @input.bytes[start..end], @path[start..index], .length, indexing,
        # and string literals (".", "..", "build.omg", "defaults/build.omg").
        build_sources_omg = (constr_dir / "build_sources.omg").read_bytes()
        bs_driver = b"""
use input.omg as input_packet;
use input_reader.omg as reader;
use build_sources.omg as bs;
public machine main() -> u8 {
    mutable packet: |input_packet|::ConstructionInput;
    blocks? |reader|::read_input(@mutable packet);
    |bs|::check_closed_input(@packet);
    mutable score: u64 = 0;
    match |bs|::relative_path_valid("a/b.omg") { true -> { score = score + 10; }, _ -> {} };
    match !|bs|::relative_path_valid("../x.omg") { true -> { score = score + 20; }, _ -> {} };
    match !|bs|::relative_path_valid("a//b.omg") { true -> { score = score + 40; }, _ -> {} };
    match |bs|::relative_path_valid("defaults/build.omg") { true -> { score = score + 5; }, _ -> {} };
    score as u8
}
"""
        bs_pkt = encode_packet(
            packages=[("app", 0)],
            edges=[],
            units=[
                (0, "main.omg", bs_driver),
                (0, "input.omg", input_omg),
                (0, "input_reader.omg", input_reader_omg),
                (0, "build_sources.omg", build_sources_omg),
            ],
            entry_unit=0,
            entry_name="main",
        )
        b_nat = subprocess.run([str(binary)], input=bs_pkt, capture_output=True)
        b_gen2 = subprocess.run([str(gen2_exe)], input=bs_pkt, capture_output=True)
        assert b_nat.returncode == 0 and b_gen2.returncode == 0 and b_nat.stdout == b_gen2.stdout
        ref_code, ref_out = alpha_observe(b_gen2.stdout, sample_in)
        assert (ref_code & 0xFF) == 75 and ref_out == b""
        nat_code, nat_out = run_alpha_native(b_gen2.stdout, sample_in)
        assert nat_code == 75 and nat_out == b""
        # Invalid parent-traversal unit path must be rejected by check_closed_input -> exit 253.
        bad_path_in = encode_packet(
            packages=[("demo", 0)],
            edges=[],
            units=[(0, "../escape.omg", b"public machine main() -> u8 { 0 }")],
            entry_unit=0,
            entry_name="main",
        )
        bp_code, bp_out = run_alpha_native(b_gen2.stdout, bad_path_in)
        assert bp_code == 253 and bp_out == b""

        # Negative twin: unknown property on a @[u8] slice must fail resolution (exit 248).
        bad_slice_pkt = encode_packet(
            packages=[("slice", 0)],
            edges=[],
            units=[(0, "main.omg", b"machine f(p: @[u8]) -> u64 { p.bogus }\npublic machine main() -> u8 { f(\"hi\") as u8 }\n")],
            entry_unit=0,
            entry_name="main",
        )
        bsl_res = subprocess.run([str(gen2_exe)], input=bad_slice_pkt, capture_output=True)
        assert bsl_res.returncode == 248 and bsl_res.stdout == b""

    print(
        f"PASS: Gen1 == Gen2 == Gen3 self-rebuild fixed point verified "
        f"({len(gen1_tape)} bytes, sha256={sha256_hex(gen1_tape)}) with bit-for-bit repeat identity"
    )


def verify_service_imports(native: Path, rebuilt: Path) -> None:
    """Resolve service calls through their actual file-local provider imports."""
    source = b"""
use {omega}/language/core/process/process_exit.omg as ender;
use {omega}/language/core/authority/process_authority.omg as cap;
use {system}/console.omg as io;
machine entry_start()
    reaches |cap|::StandardInput + |cap|::StandardOutput + |ender|::ProcessExit
    blocks?
{
    let b: |io|::ByteRead = blocks? |io|::Console::read_byte();
    |io|::Console::write_byte(65);
    transition b {
        |io|::ByteRead::Byte { value } -> |ender|::ProcessExit::exit_process(value),
        _ -> |ender|::ProcessExit::exit_process(9)
    }
}
"""
    app = [("app", 0)]
    units = [(0, "main.omg", source)]
    console = ROOT / "tests/fixtures/bootstrap/compiler_cases/construction_codegen/emit-and-reject/system/console.omg"
    core = ROOT / "source/library/core/process/process_exit.omg"
    installed = units + [(1, "console.omg", console.read_bytes()), (2, "process/process_exit.omg", core.read_bytes())]
    packages = app + [("vendor", 2), ("omega_language_core", 1)]
    edges = [(0, 1, "system")]
    # Only the standalone bootstrap adapter supplies services without a
    # Build. Resolving the same aliases in a graph does not grant them.
    authorized = [encode_packet(app, [], units, 0, "entry_start")]
    build = (ROOT / "source/application/construction/build.omg").read_bytes()
    for alias in ("system", "tools"):
        graph = [(0, 1, alias)]
        files = [(0, "main.omg", source.replace(b"{system}", b"{" + alias.encode() + b"}")), *installed[1:]]
        packet = encode_packet(packages, graph, files, 0, "entry_start")
        check_resolution(native, rebuilt, packet, 247, None, f"ungranted {alias}")
        authorized.append(
            encode_packet(
                packages, graph, files, 0, "entry_start",
                build_sources=[(0, "build.omg", build), (1, "build.omg", b""), (2, "build.omg", b"")],
                build_entries=[(0, 0), (1, 1), (2, 2)],
            )
        )
    for packet in authorized:
        tapes = []
        for compiler in (native, rebuilt):
            result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=60)
            assert (result.returncode, result.stderr) == (0, b""), compiler
            assert run_alpha_native(result.stdout, b"*") == (42, b"A")
            assert run_alpha_native(result.stdout) == (9, b"A")
            tapes.append(result.stdout)
        assert tapes[0] == tapes[1]

    for before, after in (
        (b"|io|::Console", b"|absent|::Console"),
        (b"{system}/console.omg", b"console.omg"),
        (b"{system}/console.omg", b"{system}/nested/console.omg"),
        (b"{omega}/language/core", b"{other}/language/core"),
        (b"::Console::", b"::ConsoLe::"),
        (b"::read_byte", b"::read_bytE"),
        (b"::write_byte", b"::w234567890"),
        (b"|ender|::ProcessExit::", b"|io|::ProcessExit::"),
        (b"::ProcessExit::", b"::ProcessExiT::"),
        (b"|io|::ByteRead::", b"|ender|::ByteRead::"),
        (b"::ByteRead::", b"::ByteRedd::"),
        (b"::Byte {", b"::Bite {"),
    ):
        assert before in source
        packet = encode_packet(app, [], [(0, "main.omg", source.replace(before, after))], 0, "entry_start")
        check_resolution(native, rebuilt, packet, 248, None, after.decode())
    for label, links, files in (
        ("missing edge", [], installed),
        ("wrong root", [(0, 1, "other")], installed),
        ("missing console", edges, [units[0], installed[2]]),
        ("missing exit", edges, installed[:2]),
    ):
        packet = encode_packet(packages, links, files, 0, "entry_start")
        check_resolution(native, rebuilt, packet, 248, None, label)

    # All subject declarations count, along with the helpers they call.
    pure = b"machine main() -> u8 { 42 }"
    reach = (
        b"use {omega}/language/core/authority/process_authority.omg as cap; "
        b"public machine send() reaches |cap|::StandardOutput "
    )
    halt = (
        b"use {omega}/language/core/process/process_exit.omg as ender; "
        b"machine halt() { |ender|::ProcessExit::exit_process(9); }"
    )
    read = (
        b"use {system}/console.omg as io; "
        b"machine read() blocks? { let b: |io|::ByteRead = blocks? |io|::Console::read_byte(); }"
    )
    write = b"use {system}/console.omg as io; " + reach + b"{ |io|::Console::write_byte(65); }"
    tools = b"use {tools}/helper.omg; "
    indirect = tools + b"machine other() { |helper|::send(); } " + pure
    indirect_entry = tools + b"machine main() -> u8 { |helper|::send(); 42 }"
    forwarded = write.replace(b"public machine send()", b"public machine send() { forward(); } machine forward()")
    controls = packages + [("tools", 0)]
    links = edges + [(0, 3, "tools"), (3, 1, "system")]
    for label, entry, supplier, helper, status in (
        ("unused subject", pure, 0, write, 247),
        ("unused dependency", pure, 3, write, 0),
        ("indirect subject", indirect, 3, write, 247),
        ("indirect entry", indirect_entry, 3, write, 247),
        ("forwarded service", indirect, 3, forwarded, 247),
        ("unused forwarder", pure, 3, forwarded, 0),
        ("ceiling alone", pure, 0, reach + b"{}", 0),
        ("hidden input", pure, 0, read, 247),
        ("hidden exit", pure, 0, halt, 247),
    ):
        files = [(supplier, "helper.omg", helper), (0, "main.omg", entry), *installed[1:]]
        packet = encode_packet(controls if supplier else packages, links if supplier else edges, files, 1, "main")
        check_resolution(native, rebuilt, packet, status, None if status else 42, label)


def check_resolution(
    native: Path, rebuilt: Path, packet: bytes, status: int, value: int | None, case: str, *, timeout: int = 60
) -> None:
    tapes = []
    for compiler in (native, rebuilt):
        result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=timeout)
        assert not result.stderr and result.returncode == status, (case, compiler, result.returncode, result.stderr)
        if status:
            assert not result.stdout, (case, compiler)
        else:
            assert result.stdout, (case, compiler)
            tapes.append(result.stdout)
    if tapes:
        # Both compilers must agree byte for byte. Stamp and execute their
        # common program once for this input, including the host seed check.
        assert tapes[0] == tapes[1], case
        assert run_alpha_native(tapes[0]) == (value, b""), case


def verify_ordered_returns(native: Path, rebuilt: Path) -> None:
    for bits in (32, 64):
        maximum = (1 << bits) - 1
        for clause, expression, expected in (
            ("x<y", "x+1", 3), ("y>x", "x+1", 3), ("x>y", "y+1", 3),
            ("x<=y", "x+1", None), ("y>=x", "x+1", None),
            ("x<y", "x+2", None), ("x<y", "y+1", None), ("x<y", "1+x", None),
            ("x<y", "y-1", 3), ("x<=y", "y-1", None), ("x<y", "x-1", None),
            ("x<y", "y-2", None), ("x<=y", "y-x", 2), ("x>=y", "x-y", 2),
            ("x<y", "x-y", None), ("x<y", "x+y", None), ("x<y", "x*y", None),
            ("x<y", "x*2", None), ("x<y", "x*0", 0), ("x<y", "1*x", 2),
            ("x<=y", "x-0", 2), ("x<y", "0+x", 2), ("x<y", "42-y", None),
            ("x<y", f"{maximum}-y", maximum - 4), ("x<y", "x as u8", None),
        ):
            result = "u8" if " as " in expression else f"u{bits}"
            args = "4,2" if clause.startswith("x>") else "2,4"
            source = (
                f"machine step(x:u{bits},y:u{bits})->{result} requires {clause} {{ {expression} }} "
                f"machine main()->u8 {{ let n:{result}=step({args}); "
                f"transition n == {expected or 0} {{ true -> 42, _ -> 7 }} }}"
            )
            packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
            if expected is None:
                check_resolution(native, rebuilt, packet, 247, None, source)
            else:
                check_resolution(native, rebuilt, packet, 0, 42, source)


def verify_forwarded_order(native: Path, rebuilt: Path) -> None:
    directory = ROOT / "tests/fixtures/bootstrap/compiler_cases/parameter_order"
    names = {
        "order-scalar-forward", "order-scalar-reverse-spelling",
        "order-scalar-strict-implies-inclusive", "order-scalar-reflexive",
        "order-scalar-reversed-actuals", "order-scalar-unproved",
        "order-scalar-negative-guard", "order-scalar-wrong-direction",
        "order-scalar-inclusive-is-not-strict", "order-scalar-effectful-argument",
        "order-cross-file", "order-cross-file-swapped",
        "order-u32-unit-limit", "order-u32-wrong-pair", "order-u8-unit-limit", "order-u8-wrong-pair",
    }
    for name, packet, outcome, value in fixture_rows(directory):
        if name in names:
            names.remove(name)
            if outcome == "exit":
                check_resolution(native, rebuilt, packet, 0, value, name)
            else:
                check_resolution(native, rebuilt, packet, 247, None, name)
    assert not names, names

    for kind in ("u8", "u32", "u64"):
        for guard, arm, requirement, args, status in (
            ("x<y", "true", "a<=b", "x,y", 0),
            ("y>x", "true", "b>a", "x,y", 0),
            ("x>=y", "false", "a<b", "x,y", 0),
            ("x>y", "false", "a<b", "x,y", 247),
            ("x>y", "false", "a<=b", "x,y", 0),
            ("x<y", "true", "a<=b", "x,x", 0),
            ("x<y", "true", "a<b", "x,x", 247),
            ("x<y", "true", "a<b", "x,copy(y)", 247),
            ("x<y", "true", "a<b", "copy(x),y", 247),
        ):
            source = (
                f"machine pass(x:{kind},y:{kind})->u8 {{ "
                f"transition {guard} {{ {arm} -> take({args}), _ -> 7 }} "
                f"machine take(a:{kind},b:{kind})->u8 requires {requirement} {{42}} "
                f"machine copy(i:{kind})->{kind} {{i}} }} "
                "machine main()->u8 { pass(0,1) }"
            )
            packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
            check_resolution(native, rebuilt, packet, status, 42 if not status else None, source)


def verify_subword_initializers(native: Path, rebuilt: Path) -> None:
    directory = ROOT / "tests/fixtures/bootstrap/compiler_cases/unsigned_subwords"
    names = {f"u{bits}-overflow" for bits in (1, 2, 7, 9, 13, 16, 24, 31)}
    names.add("small-fold-overflow")
    for name, packet, _, _ in fixture_rows(directory):
        if name in names:
            check_resolution(native, rebuilt, packet, 249, None, name)
            names.remove(name)
    assert not names, names

    def check(bits: int, expression: str, status: int) -> None:
        source = f"machine main()->u8 {{ let x:u{bits} = {expression}; 42 }}"
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(native, rebuilt, packet, status, None if status else 42, source)

    for bits in range(1, 32):
        if bits != 8:
            check(bits, str((1 << bits) - 1), 0)
            check(bits, f"(({1 << bits}))", 249)
    for bits, expression, status in (
        (1, "2-1", 0), (2, "4-1", 0), (2, "1+1+1", 0),
        (2, "-1", 249), (7, "127+1", 249), (7, "128-1", 0),
        (9, "0x1ff", 0), (9, "0x200", 249), (16, "255+1", 247),
        (31, "9223372036854775808", 249), (31, "18446744073709551615", 249),
    ):
        check(bits, expression, status)


def verify_byte_casts(native: Path, rebuilt: Path) -> None:
    directory = ROOT / "tests/fixtures/bootstrap/compiler_cases/boolean_integer_casts"
    packet = next(packet for name, packet, _, _ in fixture_rows(directory) if name == "unproved")
    check_resolution(native, rebuilt, packet, 247, None, "unproved byte cast")

    for bits in (32, 64):
        for clause, status in (
            ("", 247), ("requires n >= 0", 247), ("requires other <= 255", 247),
            ("requires n <= 255", 0), ("requires n < 256", 0),
            ("requires n <= 256", 247), ("requires n < 257", 247),
            ("requires n <= 300 && n <= 255", 0),
        ):
            source = (
                f"machine narrow(other:u{bits}, n:u{bits})->u8 {clause} {{ ((n) as u8) }} "
                "machine main()->u8 { narrow(0, 42) }"
            )
            packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
            check_resolution(native, rebuilt, packet, status, None if status else 42, source)


def verify_word_returns(native: Path, rebuilt: Path) -> None:
    verify_ordered_returns(native, rebuilt)
    verify_forwarded_order(native, rebuilt)
    verify_subword_initializers(native, rebuilt)
    verify_byte_casts(native, rebuilt)
    directory = ROOT / "tests/fixtures/bootstrap/compiler_cases"
    for suite, names in (
        ("parameter_order", {
            "unsupported-entry-predicate", "order-unsigned-carrier-mismatch",
            "order-u32-successor", "order-u32-successor-inclusive",
            "order-u32-successor-wrong-base", "order-u32-successor-two",
        }),
        ("exact_wide_arithmetic", {
            "bounded-product", "bounded-left-scale", "bounded-right-scale",
            "declared-upper-bound", "declared-lower-bound", "addition-ordinary",
            "addition-eventual", "addition-unrelated", "subtraction-ordinary",
            "subtraction-eventual", "subtraction-unrelated", "product-ordinary",
            "product-eventual", "product-unrelated", "overflowing-word-product",
            "unbounded-word-factor",
        }),
        ("unsigned_subtraction", {
            "ordered-u32", "ordered-u64", "unproved-u32", "unproved-u64",
            "strict-unsigned-floor", "strict-on-fallback", "strict-only-gives-one",
            "equal-unsigned-can-be-zero",
        }),
        ("word_bounds", {
            "inclusive-maximum", "different-variable", "larger-addend",
            "weaker-guard", "same-low-different-high",
        }),
        ("guarded_call_contracts", {"direct", "fallback", "swapped-branch", "wrong-operand"}),
        ("nested_statement_calls", {
            "nested-private-entry", "unproved-private-entry", "unproved-discarded-call",
        }),
        ("sibling_call_bounds", {"immutable-interval", "literal-interval", "unproved-interval"}),
    ):
        seen = set()
        for name, packet, outcome, value in fixture_rows(directory / suite):
            if name in names:
                accepted = outcome == "exit"
                check_resolution(native, rebuilt, packet, 0 if accepted else 247, value if accepted else None, name)
                seen.add(name)
        assert seen == names, (suite, names - seen)

    # Validate the declared parameter domain even if the body returns a
    # different type and no caller happens to use this machine.
    endpoints = [
        ("x:u32,y:u64", "(x as u64)<y", 0),
        ("x:u32,y:u64", "x<=3,y>0", 0),
        ("x:u32,y:u64", "x<5 && x<y", 247),
        ("x:u32,y:u64", "x<y,y>0", 247),
        ("x:u64,y:u64", "x+y<=4", 0),
        ("x:u64,y:u64", "x+1<=y", 0),
        ("x:u64,y:u64", "x<=y && y>4", 0),
        ("x:u64,y:u64", "x+1u64", 247),
        ("x:u64,y:u64", "x>0,x-1", 247),
        ("x:u64,y:u64", "x*y", 247),
        ("x:u8,y:u8", "x<y", 0),
        ("x:u8,y:u8", "x+y", 247),
        ("x:i32,n:u32", "x<0,n<123", 0),
        ("x:i32,n:u32", "x<0,n<0", 247),
        ("a:u32,b:u64", "a<=4294967295,b>0", 0),
        ("a:u32,b:u64", "a<=4294967295,b>18446744073709551615", 247),
        ("n:u32", "n < 4294967296", 247),
        ("n:u32", "n < 4294967296u32", 247),
        ("n:u64", "n < 4294967296", 0),
        ("n:u64", "n < 8u32", 247),
        ("n:u32", "n < 8u64", 247),
    ]
    for bits in (32, 64):
        maximum = (1 << bits) - 1
        endpoints.extend((f"n:u{bits}", rule, status) for rule, status in (
            ("n < 0", 247), (f"n > {maximum}", 247),
            (f"n > {maximum}u{bits}", 247), ("n > 2, n < 0", 247),
            ("n >= 0", 0), (f"n <= {maximum}", 0), ("n < 1", 0),
            ("n > 8 && n < 30", 0), ("n > 8 && n < 0", 247),
        ))
    endpoints.extend(("x:u32,y:u64", f"x{op}y", 247) for op in ("<", "<=", ">", ">=", "==", "!="))
    for params, rule, status in endpoints:
        source = f"machine read({params})->u8 requires {rule} {{42}} machine main()->u8 {{42}}"
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(native, rebuilt, packet, status, 42 if not status else None, source)

    # At the exact threshold a product fits. Increasing one operand by
    # one must fail even if the wrapped product would be small.
    for bits in (32, 64):
        limit = (1 << bits) - 1
        # A width suffix on the ceiling must preserve the call check.
        for value in (7, 8):
            source = (f"machine f(n:u{bits})->u8 requires n < 8u{bits} {{42}} "
                      f"machine main()->u8 {{f(({value}))}}")
            packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
            bad = value == 8
            check_resolution(native, rebuilt, packet, 247 if bad else 0, None if bad else 42, source)

        # A literal at the strict ceiling fails even when the declaration
        # is later in the packet. Also check a valid value in both orders.
        rule = f"public machine read(n:u{bits})->u8 requires n<{limit} {{42}}"
        for value in (limit - 1, limit):
            source = f"use helper.omg; machine main()->u8 {{|helper|::read(({value}))}}"
            units = [(0, "main.omg", source.encode()), (0, "helper.omg", rule.encode())]
            for entry in (0, 1):
                packet = encode_packet([("app", 0)], [], units, entry, "main")
                bad = value == limit
                check_resolution(native, rebuilt, packet, 247 if bad else 0, None if bad else 42, source)
                units.reverse()

        for factor in (2, 3, 1 << (bits // 2), limit):
            for excess in (0, 1):
                bound = limit // factor + excess
                source = (
                    f"machine scale(x:u{bits})->u{bits} requires x <= {bound} {{x * {factor}}} "
                    "machine main()->u8 {42}"
                )
                packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
                check_resolution(native, rebuilt, packet, 247 if excess else 0, None if excess else 42, source)


def verify_byte_guarantees(binary: Path, gen2: Path) -> None:
    """Check each known byte return against the machine's result bounds."""
    directory = ROOT / "tests/fixtures/bootstrap/compiler_cases/result_contracts"
    cases = {
        "equal-ceiling", "bounded-local", "floor-and-ceiling", "repeated-promises",
        "declaring-file", "promise-on-nested-state", "proved-from-input", "argument-length",
        "false-ceiling", "false-floor", "second-promise-false", "later-conjunct-false",
        "different-file-false", "shadow-does-not-prove", "transition-breaks-promise",
        "empty-unsigned-interval",
    }
    for name, packet, outcome, expected in fixture_rows(directory):
        if name in cases:
            status = 247 if outcome == "refuse" else 0
            check_resolution(binary, gen2, packet, status, expected if not status else None, name)

    for condition, body, status in (
        ("result <= 0x2au8", "0o52u8", 0),
        ("result <= 0x2au8", "0b101011u8", 247),
        ("result <= 42u8", "42u8", 0),
        ("result <= 42u8", "43u8", 247),
        ("result == 42u8", "41u8 + 1u8", 0),
        ("result <= 42u32", "42u8", 247),
        ("result <= 42 u8", "42u8", 247),
        ("result <= 42u9", "42u8", 247),
        ("result <= 42u8 + 0", "42u8", 247),
        ("result <= 42u8 terminates?", "42u8", 0),
        ("result <= 42u8 blocks false", "43u8", 247),
        ("result <= 42 ensures result < 44u8", "43u8", 247),
        ("result == 42", "42", 0),
        ("result == 42", "41 + 1", 0),
        ("result == 42", "43", 247),
        ("result == 41", "41 + 1", 247),
        ("result < 256", "42", 247),
        ("result > 255", "42", 247),
        ("result > 41", "(42)", 0),
        ("result > 42", "(42)", 247),
        ("result <= 42", "transition true { true -> 43, _ -> 42 }", 247),
        ("result <= 42", "transition true { true -> 42, _ -> 43 }", 247),
        ("result > 1 && result < 43", "transition true { true -> 42, _ -> 2 }", 0),
        ("result > 1 && result < 43", "transition true { true -> 42, _ -> 1 }", 247),
        ("result < 41", "let n: u8 = 42; 40", 0),
        ("result > 0", "0", 247),
        ("result <= 255", "255", 0),
        ("result > 254", "255", 0),
        ("result >= 1", "0", 247),
    ):
        source = f"machine main() -> u8 ensures {condition} {{ {body} }}"
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        value = 255 if body == "255" else 40 if body.endswith(" 40") else 42
        check_resolution(binary, gen2, packet, status, value if not status else None, source)

    # The first match arm can violate a promise even when the fallback
    # satisfies it. A match feeding a local binding is not a return.
    for body, status in (
        ("match true { true -> { 43 }, _ -> { 42 } }", 247),
        ("match false { true -> 43, _ -> 42 }", 247),
        ("match true { false -> 43, _ -> 42 }", 247),
        ("match true { true -> 42, _ -> 43 }", 247),
        ("match true { true -> 41 + 2, _ -> 42 }", 247),
        ("match false { true -> 1, _ -> 42 }", 0),
        ("match true { true -> { match false { true -> 43, _ -> 42 } }, _ -> 42 }", 247),
        ("match true { true -> 42, _ -> { match true { true -> 43, _ -> 42 } } }", 247),
        ("transition true { true -> { match false { true -> 43, _ -> 42 } }, _ -> 42 }", 247),
        ("let x: u8 = match true { true -> 43, _ -> 44 }; 42", 0),
        ("let x: u8 = match true { true -> { match true { true -> 43, _ -> 44 } }, _ -> 45 }; 42", 0),
        ("let x: u8 = match false { true -> 45, _ -> { match false { true -> 43, _ -> 44 } } }; 42", 0),
        ("match true { true -> { let x: u8 = 43; }, _ -> {} }; 42", 0),
        ("match true { true -> { let x: u8 = match true { true -> 43, _ -> 44 }; 42 }, _ -> 41 }", 0),
    ):
        source = f"machine main() -> u8 ensures result <= 42 {{ {body} }}"
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(binary, gen2, packet, status, 42 if not status else None, source)

    for body, status in (
        ("match 7u8 { |api|::N -> 43, _ -> 42 }", 247),
        ("match 7u8 { |api|::N -> { match false { true -> 43, _ -> 42 } }, _ -> 42 }", 247),
        ("match 7u8 { |api|::N -> 42, _ -> 1 }", 0),
        ("let a: u8 = match 7u8 { |api|::N -> { match true { true -> 43, _ -> 44 } }, _ -> 43 }; 42", 0),
    ):
        source = f"use api.omg; machine main() -> u8 ensures result <= 42 {{ {body} }}"
        units = [(0, "main.omg", source.encode()), (0, "api.omg", b"const N: u8 = 7;")]
        packet = encode_packet([("app", 0)], [], units, 0, "main")
        check_resolution(binary, gen2, packet, status, 42 if not status else None, source)


def verify_file_constants(native: Path, rebuilt: Path) -> None:
    """Keep private and public constants attached to their declaring files."""
    private = b"const N: u8 = 42;"
    for declaration, value, status in (
        ("use api.omg; const N: u8 = 7;", "|api|::N", 0),
        ("use api.omg as lib; const N: u8 = 7;", "|lib|::N", 0),
        ("use api.omg; const N: u8 = 7;", "N + 35", 0),
        ("use api.omg;", "N", 248),
        ("const N: u8 = 7;", "|missing|::N", 248),
        ("use api.omg; const M: u8 = 7;", "|api|::M", 248),
        ("const M: u8 = 7; const M: u8 = 42;", "42", 248),
    ):
        source = f"{declaration} machine main() -> u8 {{ {value} }}"
        files = [(0, "main.omg", source.encode()), (0, "api.omg", private)]
        for entry, ordered in enumerate((files, files[::-1])):
            packet = encode_packet([("app", 0)], [], ordered, entry, "main")
            check_resolution(native, rebuilt, packet, status, 42 if not status else None, source)

    for provider, expression, status in (
        (private, "|lib|::N", 248),
        (b"public " + private, "|lib|::N", 0),
        (b"public const FLAG: bool = true;", "match |lib|::FLAG { true -> 42, _ -> 7 }", 0),
        (b"public const OFFSET: i32 = -1;", "match |lib|::OFFSET == -1 { true -> 42, _ -> 7 }", 0),
    ):
        source = f"use {{vendor}}/api.omg as lib; const N: u8 = 7; machine main() -> u8 {{ {expression} }}"
        packet = encode_packet([("app", 0), ("dep", 0)], [(0, 1, "vendor")], [
            (0, "main.omg", source.encode()), (1, "api.omg", provider)
        ], 0, "main")
        check_resolution(native, rebuilt, packet, status, 42 if not status else None, source)


def verify_linear_layouts(native: Path, rebuilt: Path) -> None:
    """Check borrowed uses separately from owned values and whole-child copies."""
    directory = ROOT / "tests/fixtures/bootstrap/compiler_cases"
    selected = {
        "data_multiplicity": {"linear-record-declaration"},
        "extent_fields": {"borrow-only"},
        "linear_loans": {
            "read", "view", "exclusive", "forward", "call", "nested",
            "zero", "wrap", "empty", "bad", "unsafe", "shadow",
        },
        "nested_linear_loans": {"same", "lifetime", "wrapped", "copied", "returned", "zero"},
    }
    for suite, names in selected.items():
        seen = set()
        for name, packet, outcome, value in fixture_rows(directory / suite):
            if name in names:
                seen.add(name)
                status = 0 if outcome == "exit" else 248 if name in ("bad", "shadow") else 246
                check_resolution(native, rebuilt, packet, status, value if not status else None, name)
        assert seen == names, (suite, names - seen)

    # The entry cannot construct a linear value. Compare the generated
    # load and store against an equivalent flat layout to check offsets.
    child = "data Child [linear] { first: u8; second: u64; }"
    flat = "data Parent [linear] { tag: u8; first: u8; second: u64; last: u64; }"
    nested = "data Parent [linear] { tag: u8; value: Child; last: u64; }"
    for operation in ("value.last", "value.last = 42; value.last"):
        tail = (
            "machine read(value: @mutable Parent) -> u64 { " + operation + " } "
            "machine main() -> u8 { 42 }"
        )
        outputs = []
        for layout in (flat, child + nested, nested + child):
            source = (layout + tail).encode()
            packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
            for compiler in (native, rebuilt):
                result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=30)
                assert result.returncode == 0 and result.stdout and not result.stderr, (compiler, source)
                outputs.append(result.stdout)
        assert all(output == outputs[0] for output in outputs), operation
        assert run_alpha_native(outputs[0]) == (42, b"")


def verify_file_records(native: Path, rebuilt: Path) -> None:
    """Keep the declaring file as part of a record's identity and layout."""
    cell = "data Cell { value: u8; }"
    padded = "data Cell { pad: u8; value: u8; }"
    reader = "machine get(c: @Cell) -> u8 { c.value }"
    for owner, declaration, local, kind, body, status in (
        (0, cell, cell, "Cell", "|api|::get(@c)", 249),
        (0, cell, cell, "|api|::Cell", "|api|::get(@c)", 0),
        (0, padded, cell, "Cell", "|api|::get(@c)", 249),
        (0, padded, cell, "|api|::Cell", "|api|::get(@c)", 0),
        (0, cell, padded, "Cell", "c.value", 0),
        (0, cell, cell, "|absent|::Cell", "c.value", 248),
        (0, cell, "", "Cell", "c.value", 248),
        (0, cell, cell + cell, "Cell", "c.value", 248),
        (1, cell, cell, "|api|::Cell", "c.value", 248),
        (1, "public " + padded, cell, "|api|::Cell", "|api|::get(@c)", 0),
    ):
        packages = [("app", 0), ("dep", 0)] if owner else [("app", 0)]
        edges = [(0, 1, "lib")] if owner else []
        path = "{lib}/api.omg" if owner else "api.omg"
        source = f"use {path}; {local} machine main() -> u8 {{ mutable c: {kind}; c.value = 42; {body} }}"
        api = declaration + (" public " if owner and declaration.startswith("public ") else " ") + reader
        files = [(0, "main.omg", source.encode()), (owner, "api.omg", api.encode())]
        for entry, ordered in enumerate((files, files[::-1])):
            packet = encode_packet(packages, edges, ordered, entry, "main")
            check_resolution(native, rebuilt, packet, status, 42 if not status else None, source)


def verify_pattern_constants(native: Path, rebuilt: Path) -> None:
    """Resolve integer patterns by file, visibility and declared scalar type."""
    directory = ROOT / "tests/fixtures/bootstrap/compiler_cases/transition_constants"
    refusals = {
        "bare": 249, "boolean": 249, "narrow": 249, "private": 248, "missing": 248,
        "unknown": 248, "nofallback": 250, "cycle": 248, "bad": 249, "constname": 248,
    }
    for name, packet, outcome, expected in fixture_rows(directory):
        # Computed constant declarations are a separate feature.
        if name == "expression":
            continue
        status = refusals[name] if outcome == "refuse" else 0
        check_resolution(native, rebuilt, packet, status, expected if not status else None, name)

    for form, subject, arms, status in (
        ("transition", "7", "|api|::W -> 42, _ -> 3", 249),
        ("transition", "7", "|api|::N -> 42, |api|::W -> 2, _ -> 3", 249),
        ("transition", "256", "|api|::W -> 42, _ -> 3", 249),
        ("transition", "7 as u32", "|api|::W -> 42, _ -> 3", 0),
        ("match", "7", "|api|::N -> 42, _ -> 3", 249),
        ("match", "6 + 1", "|api|::N -> 42, _ -> 3", 249),
        ("match", "7u8", "|api|::N -> 42, _ -> 3", 0),
        ("match", "7", "|api|::W -> 42, _ -> 3", 249),
        ("transition", "7", "|api|::N -> 42, _ -> 3", 0),
        ("transition", "7 as u8", "|api|::N -> 42, _ -> 3", 0),
        ("transition", "7 as u32", "|api|::N -> 42, _ -> 3", 249),
        ("transition", "7 as u8", "6 -> 2, |api|::N -> 42, _ -> 3", 0),
        ("transition", "7 as u8", "6 -> 2, |api|::OTHER -> 42, _ -> 3", 248),
        ("transition", "7 as u8", "|api|::N -> 42, |api|::OTHER -> 2, _ -> 3", 248),
        ("match", "7 as u8", "|api|::N -> 42, _ -> 3", 0),
        ("match", "7 as u8", "|api|::N -> 42, false -> 3", 250),
        ("match", "7 as u8", "|api|::N -> 42, true -> 3", 250),
        ("match", "7 as u8", "|api|::N -> 42", 250),
    ):
        source = f"use api.omg; const N: u8 = 6; machine main() -> u8 {{ {form} {subject} {{ {arms} }} }}"
        files = [(0, "main.omg", source.encode()), (0, "api.omg", b"const N: u8 = 7; const W: u32 = 7;")]
        for entry, ordered in enumerate((files, files[::-1])):
            packet = encode_packet([("app", 0)], [], ordered, entry, "main")
            check_resolution(native, rebuilt, packet, status, 42 if not status else None, source)


def verify_file_calls(native: Path, rebuilt: Path) -> None:
    """Bind qualified calls to the named file in the caller's package scope."""
    directory = ROOT / "tests/fixtures/bootstrap/compiler_cases"
    for suite in ("directory_aliases", "directory_members", "directory_layouts"):
        for name, packet, outcome, expected in fixture_rows(directory / suite):
            # These cases also require record literals or borrowed fixed arrays.
            if name in ("copy-stem", "copy-alias", "shared-array-forward", "shared-array-wrong-extent"):
                continue
            status = 248 if outcome == "refuse" else 0
            check_resolution(native, rebuilt, packet, status, expected if not status else None, name)

    private = b"machine value() -> u8 { 42 }"
    for imports, expression, status in (
        ("use dir/api.omg;", "|api|::value()", 0),
        ("use dir/api.omg as one; use dir/api.omg as two;",
         "match |one|::value() == 42 { true -> |two|::value(), _ -> 0 }", 0),
        ("use dir/api.omg;", "value()", 248),
        ("use dir/api.omg;", "|wrong|::value()", 248),
        ("use api.omg;", "|api|::value()", 248),
        ("use dir/api.omg; use dir/api.omg;", "42", 248),
        ("use dir/../api.omg;", "42", 250),
        ("use dir/api;", "42", 250),
        ("public use dir/api.omg;", "42", 250),
        ("use dir/api. omg;", "42", 250),
        ("use dir/a pi.omg as api;", "42", 250),
        ("use dir/my-api.omg;", "42", 250),
    ):
        source = f"{imports} machine main() -> u8 {{ {expression} }}"
        packet = encode_packet([("app", 0)], [], [
            (0, "src/main.omg", source.encode()), (0, "dir/api.omg", private)
        ], 0, "main")
        check_resolution(native, rebuilt, packet, status, 42 if not status else None, source)

    for path in ("dir/18446744073709551616.omg", "18446744073709551616/api.omg"):
        source = f"use {path} as api; machine main() -> u8 {{ |api|::value() }}"
        packet = encode_packet([("app", 0)], [], [
            (0, "main.omg", source.encode()), (0, path, private)
        ], 0, "main")
        check_resolution(native, rebuilt, packet, 0, 42, path)

    for count in (512, 513):
        imports = "".join(f"use api.omg as file{i};\n" for i in range(count))
        source = imports + "machine main() -> u8 { |file511|::value() }"
        packet = encode_packet([("app", 0)], [], [
            (0, "main.omg", source.encode()), (0, "api.omg", private)
        ], 0, "main")
        status = 0 if count == 512 else 252
        check_resolution(native, rebuilt, packet, status, 42 if not status else None, f"{count} aliases")

    packages = [("app", 0), ("vendor", 0)]
    public = b"public " + private
    # Moving the edge to the bridge package must hide it from the application.
    for root, requester, provider, status in (
        ("lib", 0, public, 0),
        ("vendor", 0, public, 248),
        ("lib", 2, public, 248),
        ("lib", 0, private, 248),
    ):
        source = f"use {{{root}}}/dir/my-api.omg as api; machine main() -> u8 {{ |api|::value() }}".encode()
        edges = [(0, 2, "bridge"), (requester, 1, "lib")]
        packet = encode_packet(packages + [("bridge", 0)], edges, [
            (0, "main.omg", source), (1, "dir/my-api.omg", provider),
            (2, "bridge.omg", b"machine other() -> u8 { 7 }")
        ], 0, "main")
        case = f"root={root} requester={requester} provider={provider!r}"
        check_resolution(native, rebuilt, packet, status, 42 if not status else None, case)

    for target, root in ((0, "lib"), (1, "app"), (1, "1lib"), (1, "bad-root")):
        source = b"machine main() -> u8 { 42 }"
        if root in ("lib", "app"):
            source = f"use {{{root}}}/api.omg; machine main() -> u8 {{ |api|::value() }}".encode()
        packet = encode_packet(packages, [(0, target, root)], [
            (0, "main.omg", source), (0, "api.omg", private), (1, "api.omg", public)
        ], 0, "main")
        check_resolution(native, rebuilt, packet, 248, None, f"target={target} root={root}")

    for first, second in ((1, 2), (2, 1), (1, 1)):
        source = b"use {lib}/api.omg; machine main() -> u8 { |api|::value() }"
        packet = encode_packet(packages + [("other", 0)], [(0, first, "lib"), (0, second, "lib")], [
            (0, "main.omg", source), (1, "api.omg", public),
            (2, "api.omg", b"public machine value() -> u8 { 7 }")
        ], 0, "main")
        check_resolution(native, rebuilt, packet, 248, None, f"duplicate dependency root {first} {second}")

    # The two imports use identical logical paths under different package roots.
    source = b"""
use dir/api.omg as sibling;
use {lib}/dir/api.omg as external;
machine main() -> u8 {
    match |sibling|::value() == 7 { true -> |external|::value(), _ -> 1 }
}
"""
    local = (0, "dir/api.omg", b"machine value() -> u8 { 7 }")
    foreign = (1, "dir/api.omg", public)
    for first, second in ((local, foreign), (foreign, local)):
        packet = encode_packet(packages, [(0, 1, "lib")], [
            (0, "main.omg", source), first, second
        ], 0, "main")
        check_resolution(native, rebuilt, packet, 0, 42, f"first owner={first[0]}")


def verify_entry_units(native: Path, rebuilt: Path) -> None:
    """The selected packet row must define the top-level entry itself."""
    seven = b"machine main() -> u8 { 7 }"
    answer = b"public machine main() -> u8 { 42 }"
    helper = b"machine helper() -> u8 { 1 }"
    via_import = b"use other.omg; machine caller() -> u8 { |other|::main() }"
    nested = b"machine outer() -> u8 { 1 machine main() -> u8 { 42 } }"
    parameter = b"machine main(x: u8) -> u8 { x }"
    for first, second, entry, status, value in (
        (seven, answer, 0, 0, 7),
        (seven, answer, 1, 0, 42),
        (via_import, answer, 0, 248, None),
        (via_import, answer, 1, 0, 42),
        (answer, helper, 1, 248, None),
        (nested, answer, 0, 248, None),
        (seven + answer, helper, 0, 248, None),
        (parameter, helper, 0, 249, None),
        (seven + b" machine caller() -> u8 { main() }", answer, 0, 0, 7),
    ):
        packet = encode_packet([("app", 0)], [], [
            (0, "main.omg", first), (0, "other.omg", second)
        ], entry, "main")
        check_resolution(native, rebuilt, packet, status, value, f"entry={entry} first={first!r}")


def verify_short_circuit_calls(native: Path, rebuilt: Path) -> None:
    # Check both the Boolean result and the number of calls. Neither
    # operand may be evaluated twice, even when a chain is nested.
    helpers = """
data Cell { count:u8; }
machine bump(cell:@mutable Cell, answer:bool)->bool {
    match cell.count == 0 {
        true -> { cell.count=1; },
        _ -> {
            match cell.count == 1 {
                true -> { cell.count=2; },
                _ -> { cell.count=99; }
            };
        }
    };
    answer
}
"""
    for operator in ("&&", "||"):
        for mask in range(8):
            left, middle, right = (bool(mask & bit) for bit in (4, 2, 1))
            if operator == "&&":
                calls = int(left) + int(left and middle)
                result = left and middle and right
            else:
                calls = int(not left) + int(not (left or middle))
                result = left or middle or right
            expression = (
                f"{str(left).lower()} {operator} bump(@mutable cell,{str(middle).lower()}) "
                f"{operator} bump(@mutable cell,{str(right).lower()})"
            )
            source = helpers + f"""
machine main()->u8 {{
    mutable cell:Cell;
    cell.count=0;
    let answer:bool={expression};
    transition answer == {str(result).lower()} {{ true -> cell.count, _ -> 99 }}
}}
"""
            packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
            check_resolution(native, rebuilt, packet, 0, calls, expression)


def verify_comparison_arms(native: Path, rebuilt: Path) -> None:
    # Check both branch polarities and both sides of a short-circuit
    # join. An earlier jump to that join must still test register zero.
    for expr, value in (
        ("a == b", False), ("a != b", True), ("a < b", True),
        ("a >= b", False), ("b > a", True), ("b <= a", False),
        ("false && a < b", False), ("true || a == b", True),
        ("true && a == b", False), ("false || a < b", True),
    ):
        for pattern in ("true", "false", "guard"):
            subject = "" if pattern == "guard" else expr
            test = expr if pattern == "guard" else pattern
            hit = value == (pattern != "false")
            arms = f"{test} -> {42 if hit else 1}, _ -> {1 if hit else 42}"
            source = f"""
machine main() -> u8 {{
    let a:u8 = 6;
    let b:u8 = 7;
    transition {subject} {{ {arms} }}
}}
"""
            packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
            check_resolution(native, rebuilt, packet, 0, 42, f"{expr} {pattern}")


def verify_wrapping_bytes(binary: Path, rebuilt: Path) -> None:
    # A wrapping operator needs a typed carrier and the suffix must
    # touch the operator. The next ordinary operation is still exact.
    supported = {
        "u8-wrap-add", "u8-wrap-subtract", "u8-wrap-multiply", "untyped-left",
        "untyped-right", "precedence", "left-associative", "right-call-mutates-left",
    }
    failures = {"needs-one-typed-operand": 249, "whitespace-breaks-suffix": 250, "boolean": 249}
    seen = set()
    directory = ROOT / "tests/fixtures/bootstrap/compiler_cases/wrapping_operators"
    for name, packet, outcome, expected in fixture_rows(directory):
        if name in supported or name in failures:
            status = failures.get(name, 0)
            assert (outcome == "exit") == (status == 0)
            check_resolution(binary, rebuilt, packet, status, None if status else expected, name)
            seen.add(name)
    assert seen == supported | set(failures)

    for expression, status, value in (
        ("0u8 -% 255", 0, 1), ("1 -% 255u8", 0, 2),
        ("17u8 *% (0u8 -% 1)", 0, 239),
        ("255u8 +% 256", 249, None), ("0u8 *% 256", 249, None),
        ("1u8 +% 2u8 + 255u8", 249, None),
        ("(1u8 as + Wrapping) +% 41u8", 246, None),
        ("1u8 +% (41u8 as + Wrapping)", 246, None),
        ("(1u8 +% 41u8) as + Wrapping", 246, None),
    ):
        source = f"machine main()->u8 {{ {expression} }}"
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(binary, rebuilt, packet, status, value, expression)


def verify_record_capacity(native: Path, rebuilt: Path) -> None:
    # Former scalar tags must not alias a record of the same number.
    # Include both declaration orders and exercise the last table slot.
    for count in (16, 17, 19, 21, 25, 26, 28, 30, 64, 65):
        records = "".join(f"data Cell{i} {{ x: u8; }}\n" for i in range(count))
        last = f"Cell{count - 1}"
        read = f"machine read(input: @{last}) -> u8 {{ input.x }}\n"

        def check(kind: str, arg: str, status: int, forward: bool) -> None:
            main = f"machine main()->u8 {{ mutable c: {kind}; c.x = 42; read({arg}) }}\n"
            source = records + (main + read if forward else read + main)
            packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
            check_resolution(native, rebuilt, packet, status, None if status else 42, source)

        check(last, "@c", 0 if count <= 64 else 252, True)
        if count <= 64:
            check(last, "c", 0, False)
            check("Cell0", "@c", 249, False)
            check(last, "42", 249, True)

    # A forwarded exclusive reference may be shared by two readers.
    # The later declaration must retain both call-site constraints.
    records = "".join(f"data R{i} {{ x:u8; }}\n" for i in range(64))
    for second, status in (("@R63", 0), ("@mutable R63", 247)):
        source = records + f"""
machine run(c: @mutable R63) -> u8 {{ both(c, c) }}
machine both(a: @R63, b: {second}) -> u8 {{ b.x }}
machine main() -> u8 {{ mutable c: R63; c.x = 42; run(@mutable c) }}
"""
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(native, rebuilt, packet, status, None if status else 42, second)


def verify_u16_fields(native: Path, rebuilt: Path) -> None:
    directory = ROOT / "tests/fixtures/bootstrap/compiler_cases/unsigned_subwords"
    for name, packet, _, _ in fixture_rows(directory):
        if name == "arena":
            check_resolution(native, rebuilt, packet, 0, 42, name)
        elif name in {"u16-overflow", "wrong-carrier", "unbounded-narrow"}:
            check_resolution(native, rebuilt, packet, 249, None, name)

    # A reference retains the field carrier across a call. Both typed
    # and bare return literals must work when a caller discards a result.
    for suite, cases in (
        ("forwarded_borrows", {"resume-owning-loan", "nested-shared-transfer", "shared-siblings"}),
        ("nested_statement_calls", {"discarded-helper-still-runs", "discarded-import-still-runs"}),
    ):
        for name, packet, _, _ in fixture_rows(directory.parent / suite):
            if name in cases:
                check_resolution(native, rebuilt, packet, 0, 42, name)

    # An out-of-bounds index could otherwise reach the following field.
    # Test both the load and the store at the last word and across it.
    for index, status in (("1", 0), ("2", 247), ("18446744073709551615", 247)):
        for access in (f"c.a[{index}] = 42u16;", f"c.b = c.a[{index}];"):
            source = f"""
data Cell {{ a: [u16; 2]; b: u16; }}
machine main()->u8 {{
    mutable c:Cell;
    c.a[1] = 42;
    c.b = 42;
    {access}
    transition c.a[1] == 42 && c.b == 42 {{ true -> 42, _ -> 1 }}
}}
"""
            packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
            check_resolution(native, rebuilt, packet, status, None if status else 42, access)

    for value, expected in (
        ("0u16", 0), ("300", 300), ("65535", 65535), ("65535u16", 65535),
        ("-1u16", None), ("65536u16", None), ("65536", None),
        ("18446744073709551615u16", None), ("42u8", None), ("true", None),
    ):
        source = f"""
data Cell {{ a: [u16; 1]; b: u16; }}
machine main()->u8 {{
    mutable c:Cell;
    c.a[0] = {value};
    c.b = c.a[0];
    transition c.b == {expected or 0} {{ true -> 42, _ -> 1 }}
}}
"""
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        status = 249 if expected is None else 0
        check_resolution(native, rebuilt, packet, status, None if status else 42, value)

    # Immutable call results must retain their carrier. Untyped
    # comparisons and arguments must fit, in either order.
    for tail, status in (
        ("let y:u16=x; transition y==65535 {true->42,_->1}", 0),
        ("let y:u16=false as u16; transition 0==y {true->42,_->1}", 0),
        ("let y:u8=x;42", 249), ("x", 249),
        ("(x as u32) as u8", 249), ("let y:u32=x as u13;42", 249),
        ("let y:bool=x==65536;42", 249), ("let y:bool=-1<x;42", 249),
        ("let y:u16=x as + Wrapping;42", 246),
    ):
        source = f"machine f()->u16 {{65535u16}} machine main()->u8 {{let x:u16=f(); {tail}}}"
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(native, rebuilt, packet, status, None if status else 42, tail)

    for first, last, status in ((256, 65535, 0), (256, 65536, 249), (65536, 256, 249)):
        callee = "machine accept(n:u16)->u8 {42}"
        caller = f"machine main()->u8 {{ _=accept({first}); accept({last}) }}"
        for source in (caller + callee, callee + caller):
            packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
            check_resolution(native, rebuilt, packet, status, None if status else 42, source)

    source = b"machine main()->u16 {65535u16}"
    packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
    check_resolution(native, rebuilt, packet, 247, None, "u16 entry")


def verify_stack_adjustments(native: Path, rebuilt: Path) -> None:
    # An immediate or constant move between a push and its matching
    # pop only writes r0. Save the left operand in r1 without touching SP.
    for expression in ("49 - 7", "43 - 1", "42 + 0", "6 * 7"):
        source = f"machine main() -> u8 {{ {expression} }}"
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(native, rebuilt, packet, 0, 42, expression)
        result = subprocess.run([str(rebuilt)], input=packet, capture_output=True, timeout=30, check=True)
        assert bytes((2, 1, 0)) in result.stdout, expression
        assert bytes((11, 253, 0)) not in result.stdout, expression
        assert bytes((10, 1, 253)) not in result.stdout, expression

    # An intervening call can clobber r1. A nested push and a local load
    # can also need that register, even though all results fit in a byte.
    for expression in (
        "49 > seven()", "49 - (3 + 4) == 42", "49 - y == 42", "49 - y > seven()",
    ):
        source = (
            "machine seven() -> u8 { 3 + 4 } "
            f"machine main() -> u8 {{ let x:u8=49; let y:u8=7; "
            f"transition {expression} {{ true -> 42, _ -> 7 }} }}"
        )
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(native, rebuilt, packet, 0, 42, expression)

    # The first argument must survive a call with no arguments of its own,
    # even when short-circuiting skips the call on one of the two paths.
    helpers = """
machine test() -> bool { let n: u64 = 6 * 7; n == 42 }
machine take(n: u8, ok: bool) -> u8 { transition ok { true -> n, _ -> 7 } }
"""
    for expression in (
        "take(42, test())",
        "take(42, true || test())",
        "take(42, false || test())",
        "take(42, !(false && test()))",
        "take(42, true && test())",
        "take(42, (6 * 7 == 42) && (4 + 5 == 9))",
        "take(take(42, test()), take(1, test()) == 1)",
    ):
        source = helpers + f"machine main() -> u8 {{ {expression} }}"
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(native, rebuilt, packet, 0, 42, expression)

    # The last argument stays in register zero across frame adjustment.
    # Nest a single-argument call inside another call with a pending value.
    for expression in ("pick(7, identity(42))", "pick(7, pick(1, 42))",
                       "pick(identity(7), pick(identity(1), identity(42)))"):
        source = f"""
machine identity(n: u8) -> u8 {{ n }}
machine pick(first: u8, last: u8) -> u8 {{ last }}
machine main() -> u8 {{ let n: u8 = {expression}; n }}
"""
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(native, rebuilt, packet, 0, 42, expression)

    source = b"machine identity(n: u8) -> u8 { n } machine main() -> u8 { identity(42) }"
    packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
    for compiler in (native, rebuilt):
        result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=30)
        assert result.returncode == 0 and not result.stderr
        assert run_alpha_native(result.stdout) == (42, b"")
        assert bytes((11, 253, 0)) not in result.stdout  # STORE SP, r0
        assert bytes((10, 0, 253)) not in result.stdout  # LOAD r0, SP

    # A leaf binary expression needs a store and load, but no motion
    # of the temporary stack pointer (register 253).
    source = b"machine main() -> u8 { 40 + 2 }"
    packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
    for compiler in (native, rebuilt):
        result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=30)
        assert result.returncode == 0 and not result.stderr
        assert run_alpha_native(result.stdout) == (42, b"")
        for opcode in (3, 4):
            assert bytes((opcode, 253, 252)) not in result.stdout


def verify_shared_constants(native: Path, rebuilt: Path) -> None:
    # Fill all 244 available registers in unreachable machines. Every
    # assigned literal must be initialized before the entry executes.
    lines = [f"machine pad{i}_{n}() -> u8 {{ {i} }}" for i in range(2, 248) for n in range(3)]
    lines.append("machine pass(n: u8) -> u8 { n }")
    lines.append("machine main() -> u8 { pass(pass(246)) }")
    data = encode_packet([("app", 0)], [], [(0, "main.omg", "\n".join(lines).encode())], 0, "main")
    tapes = []
    for compiler in (native, rebuilt):
        result = subprocess.run([str(compiler)], input=data, capture_output=True, timeout=60)
        assert result.returncode == 0 and not result.stderr
        assert run_alpha_native(result.stdout) == (246, b"")
        # Eight already lives in the word-size register. The next distinct
        # value after the last free register still needs a full immediate.
        for reg, value in enumerate((v for v in range(2, 247) if v != 8), 5):
            assert result.stdout.count(struct.pack("<BBQ", 1, reg, value)) == 1, (reg, value)
        assert result.stdout.count(struct.pack("<BBQ", 1, 0, 247)) == 3
        tapes.append(result.stdout)
    assert tapes[0] == tapes[1]

    # 1063 and 42 select the same bucket. A collision must never replace
    # an assigned register, even when both values cross a call.
    source = b"""
machine a() -> u8 { 42 }
machine b() -> u8 { 42 }
machine read_shared() -> u8 { 42 }
machine c() -> u64 { 1063 }
machine main() -> u8 {
    transition c() == 1063 && a() == read_shared() && c() == 1063 { true -> read_shared(), _ -> 0 }
}
"""
    data = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
    check_resolution(native, rebuilt, data, 0, 42, "constant bucket collision")


def verify_shared_offsets(native: Path, rebuilt: Path) -> None:
    """Use the full register range and larger offsets on both sides of calls."""
    # Slot zero is already addressed by FP. A forwarded record first
    # loads the reference, while an owned record still needs its address.
    for source, load in (
        (b"machine main() -> u8 { let x: u8 = 42; x }", 0),
        (b"machine take(head: u8, tail: u8) -> u8 { transition tail == 7 { true -> head, _ -> 0 } } "
         b"machine main() -> u8 { take(42, 7) }", 0),
        (b"data Cell { v: u8; } machine get(c: @Cell) -> u8 { c.v } "
         b"machine main() -> u8 { mutable c: Cell; c.v = 42; get(@c) }", 1),
    ):
        data = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
        for compiler in (native, rebuilt):
            result = subprocess.run([str(compiler)], input=data, capture_output=True, timeout=30)
            assert result.returncode == 0 and not result.stderr
            assert bytes((11, 254, 0)) in result.stdout
            assert bytes((10, load, 254)) in result.stdout
            assert run_alpha_native(result.stdout) == (42, b"")

    def packet(arity: int) -> bytes:
        parameters = ", ".join(f"v{index}: u8" for index in range(arity))
        arguments = ", ".join(str(index + 1) for index in range(arity))
        checks = " && ".join(f"v{index} == {index + 1}" for index in range(18))
        lines = [
            "machine main() -> u8 { run399() }",
            f"machine check({parameters}) -> u8 {{ transition {checks} {{ true -> 42, _ -> 0 }} }}",
        ]
        lines.extend(
            f"machine run{index}() -> u8 {{ let result: u8 = check({arguments}); result }}"
            for index in range(400)
        )
        source = ("\n".join(lines) + "\n").encode()
        return encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")

    # Repeated offsets used to exhaust the output buffer at 24 arguments.
    # A genuinely oversized output must still fail without emitting a prefix.
    for arity in (24, 48):
        data = packet(arity)
        tapes = []
        for compiler in (native, rebuilt):
            result = subprocess.run([str(compiler)], input=data, capture_output=True, timeout=60)
            assert not result.stderr
            if arity == 48:
                assert (result.returncode, result.stdout) == (252, b"")
            else:
                assert result.returncode == 0 and run_alpha_native(result.stdout) == (42, b"")
                tapes.append(result.stdout)
        if tapes:
            assert tapes[0] == tapes[1]


def verify_machine_limits(native: Path, rebuilt: Path) -> None:
    """Exercise the last parameter of the last machine and both overflow edges."""
    def packet(count: int, supplied: str, expected: str, arity: int = 48) -> bytes:
        # Intern the forward callee after every other declaration. Its last
        # parameter then occupies the final slot in the constraint table.
        args = ", ".join(["1"] * (arity - 1) + [supplied])
        params = ", ".join([f"a{i}: u8" for i in range(47)] + [f"cell: {expected}"])
        lines = ["data Cell { x: u8; }", "data Other { x: u8; }"]
        lines += [f"machine pad{i}() -> u8 {{ 0 }}" for i in range(count - 2)]
        lines += [
            "machine main() -> u8 { mutable value: Cell; value.x = 42; last(" + args + ") }",
            "machine last(" + params + ") -> u8 { cell.x }",
        ]
        source = ("\n".join(lines) + "\n").encode()
        return encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")

    # Aa and BB collide in the base-31 index. Reach the oldest and
    # newest declaration and miss in the same chain.
    def collision(name: str) -> bytes:
        source = f"""
machine AaAa() -> u8 {{ 42 }}
machine AaBB() -> u8 {{ 1 }}
machine BBAa() -> u8 {{ AaAa() }}
machine main() -> u8 {{ {name}() }}
"""
        return encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")

    check_resolution(native, rebuilt, collision("BBAa"), 0, 42, "colliding machine names")
    check_resolution(native, rebuilt, collision("BBBB"), 248, None, "missing colliding name")

    # A second, exclusive argument imposes no restriction. It must leave
    # the earlier shared argument's constraint in force at the declaration.
    mixed_calls = b"""
data Cell { x: u8; }
machine main() -> u8 {
    mutable cell: Cell;
    cell.x = 42;
    _ = read(@cell);
    read(@mutable cell)
}
machine read(value: @mutable Cell) -> u8 { value.x }
"""
    mixed = encode_packet([("app", 0)], [], [(0, "main.omg", mixed_calls)], 0, "main")
    for data, status in (
        (mixed, 247),
        (packet(1024, "@value", "@Cell"), 0),
        (packet(1024, "@mutable value", "@mutable Cell"), 0),
        (packet(1024, "@mutable value", "@Cell"), 0),
        (packet(1024, "@value", "@mutable Cell"), 247),
        (packet(1024, "@value", "@Other"), 249),
        (packet(1025, "@value", "@Cell"), 252),
        (packet(2, "@value", "@Cell", arity=47), 249),
        (packet(2, "@value", "@Cell", arity=49), 252),
    ):
        for compiler in (native, rebuilt):
            result = subprocess.run([str(compiler)], input=data, capture_output=True, timeout=30)
            assert not result.stderr and result.returncode == status, (compiler, status, result.returncode)
            if status:
                assert not result.stdout
            else:
                assert run_alpha_native(result.stdout) == (42, b"")


def verify_call_storage(native: Path, rebuilt: Path) -> None:
    """Check the final graph link and both bytes of a pending destination."""
    for calls, status in ((5120, 0), (5121, 252)):
        source = b"machine noop() {} machine main()->u8{ " + b"noop();" * calls + b"42 }"
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source)], 0, "main")
        check_resolution(native, rebuilt, packet, status, 42 if not status else None, f"{calls} calls")

    # The final parameter of the last declaration has a zero low byte.
    # Losing its high byte would drop the type check on the nested call.
    padding = "".join(f"machine unused{i}() {{}}\n" for i in range(1021))
    params = ", ".join(f"a{i}: u8" for i in range(48))
    args = "1, " * 47 + "source()"
    for result, status in (("u8 { 42 }", 0), ("bool { true }", 249)):
        source = (
            f"machine source() -> {result}\n{padding}"
            f"machine main() -> u8 {{ last({args}) }}\n"
            f"machine last({params}) -> u8 {{ a47 }}"
        )
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(native, rebuilt, packet, status, 42 if not status else None, result)


def verify_default_locals(native: Path, rebuilt: Path) -> None:
    # Two calls in one expression reuse the frame. The second call
    # reads its own default value before doing any writes.
    for kind, place, value in (
        ("u8", "x", "7"), ("bool", "x", "true"), ("u64", "x", "7"),
        ("Pair", "x.last", "7"), ("Buffer", "x.bytes[12]", "7"),
    ):
        source = f"""
data Pair {{ first: u8; last: u64; }}
data Buffer {{ bytes: [u8; 13]; }}
machine read(fill: bool) -> bool {{
    mutable x: {kind};
    match fill {{ true -> {{ {place} = {value}; }}, _ -> {{}} }};
    {place} == {value}
}}
machine main() -> u8 {{
    transition read(true) && !read(false) {{ true -> 42, _ -> 7 }}
}}
"""
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(native, rebuilt, packet, 0, 42, source)

    # The byte loop must terminate for packed sizes and skip empty arrays.
    for size in (0, 1, 7, 8, 9, 257):
        source = f"machine main()->u8 {{ let keep:u8=42; mutable scratch:[u8; {size}]; keep }}"
        packet = encode_packet([("app", 0)], [], [(0, "main.omg", source.encode())], 0, "main")
        check_resolution(native, rebuilt, packet, 0, 42, source)


def verify_field_limits(native: Path, rebuilt: Path) -> None:
    """Keep field offsets and owners distinct at the end of the shared table."""
    for count in (129, 256, 257):
        # The same name appears on both owners. The final u8 is after a
        # full word on Cell and at offset zero on Padding.
        padding = "data Padding { answer: u8; " + "".join(f"f{i}: u8; " for i in range(count - 3)) + "}"
        cell = "data Cell { word: u64; answer: u8; }"
        main = """
machine main() -> u8 {
    mutable value: Cell;
    value.word = 7;
    value.answer = 42;
    transition value.word == 7 { true -> value.answer, _ -> 0 }
}
"""
        packet = encode_packet([("app", 0)], [], [
            (0, "pad.omg", padding.encode()), (0, "main.omg", (cell + "\n" + main).encode())
        ], 1, "main")
        for compiler in (native, rebuilt):
            result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=60)
            assert not result.stderr, (compiler, count)
            if count == 257:
                assert (result.returncode, result.stdout) == (252, b""), compiler
            else:
                assert result.returncode == 0 and run_alpha_native(result.stdout) == (42, b"")


def verify_constant_limits(native: Path, rebuilt: Path) -> None:
    """Resolve the final constant across units and refuse the next declaration."""
    # Exercise the high bit of the 18-bit start and lengths above one byte.
    # The last two names agree through the entire shared prefix.
    prefix = "C" + "x" * 256
    declarations = "".join(f"const C{i}: u8 = 7;\n" for i in range(222)).encode()
    declarations = declarations.ljust(1 << 17)
    last = f"const {prefix}A: u64 = 256;\nconst {prefix}B: u8 = 42;\n".encode()
    main = f"use last.omg; machine main() -> u8 {{ |last|::{prefix}B }}\n".encode()
    for extra, expected in ((b"", 0), (b"const EXTRA: u8 = 0;\n", 252)):
        packet = encode_packet([("app", 0)], [], [
            (0, "first.omg", declarations), (0, "last.omg", last + extra), (0, "main.omg", main)
        ], 2, "main")
        for compiler in (native, rebuilt):
            result = subprocess.run([str(compiler)], input=packet, capture_output=True, timeout=120)
            assert not result.stderr and result.returncode == expected, (compiler, expected, result.returncode)
            if expected:
                assert not result.stdout
            else:
                assert run_alpha_native(result.stdout) == (42, b"")


def verify_stream_limit(native: Path, rebuilt: Path) -> None:
    """Skip bundled bytes before the entry source without enlarging retained storage."""
    limit = 8 * 1024 * 1024
    main = b"public machine main() -> u8 { 42 }\n"

    def packet(padding: int) -> bytes:
        return encode_packet(
            packages=[("sized", 0), ("core", 1)],
            edges=[],
            units=[(1, "extra.omg", b" " * padding), (0, "main.omg", main)],
            entry_unit=1,
            entry_name="main",
        )

    overhead = struct.unpack_from("<I", packet(0), 32)[0]
    at_limit = packet(limit - overhead)
    over_limit = packet(limit - overhead + 1)
    tapes = []
    for compiler in (native, rebuilt):
        result = subprocess.run([str(compiler)], input=at_limit, capture_output=True, timeout=120)
        assert result.returncode == 0 and result.stdout and not result.stderr, (compiler, result.returncode)
        tapes.append(result.stdout)
        result = subprocess.run([str(compiler)], input=over_limit, capture_output=True, timeout=120)
        assert (result.returncode, result.stdout, result.stderr) == (252, b"", b""), compiler
    assert tapes[0] == tapes[1]
    assert run_alpha_native(tapes[0]) == (42, b"")

    # Fill every table and compact the first unit. The last selected
    # Build path ends at the final word of the row buffer.
    units = [(1, "padding.omg", b" " * (1024 * 1024))]
    units.extend((1, f"p{i}.omg", b"") for i in range(510))
    units.append((0, "main.omg", main))
    builds = [(1, f"b{i}.omg", b"") for i in range(448)]
    builds.extend((i, "build.omg", b" ") for i in range(64))
    full = encode_packet(
        packages=[(f"pkg{i}", int(i == 1)) for i in range(64)],
        edges=[(0, 1, f"dep{i}") for i in range(256)],
        units=units, entry_unit=511, entry_name="main",
        build_sources=builds, build_entries=[(i, 448 + i) for i in range(64)],
    )
    check_resolution(native, rebuilt, full, 0, 42, "full compacted tables")
    assert full.endswith(b"build.omg")
    check_resolution(native, rebuilt, full[:-1] + b"x", 253, None, "last Build path")


def verify_source_limits(native: Path, rebuilt: Path, build: bytes) -> None:
    """Reach both source limits together, then exceed each independently."""
    unit_limit = 256 * 1024
    retained_limit = 512 * 1024
    helper = b"public machine helper() -> u8 { 1 }\n"
    main = b"public machine main() -> u8 { 42 }\n"

    def packet(first: bytes, second: bytes, extra: int = 0) -> bytes:
        # The final byte belongs to the selected Build path. Its lookup must
        # accept an exclusive end offset equal to the retained capacity.
        units = [(0, "helper.omg", first), (0, "main.omg", second)]
        units.extend((0, f"extra{i}.omg", b"\n") for i in range(extra))
        return encode_packet(
            packages=[("sized", 0)],
            edges=[],
            units=units,
            entry_unit=1,
            entry_name="main",
            build_sources=[(0, "build.omg", build)],
            build_entries=[(0, 0)],
        )

    # The ninth header word includes names, paths and Build bytes.
    overhead = struct.unpack_from("<I", packet(b"", b""), 32)[0]
    first = helper.ljust(unit_limit)
    second = main.rjust(retained_limit - overhead - unit_limit)
    assert len(second) > len(main)
    at_limit = packet(first, second)
    over_unit = packet(first + b" ", second[1:])
    over_total = packet(first, b" " + second)
    at_count = packet(helper, main, extra=62)
    over_count = packet(helper, main, extra=63)
    for limit, data in (("bytes", at_limit), ("unit count", at_count)):
        tapes = []
        for compiler in (native, rebuilt):
            result = subprocess.run([str(compiler)], input=data, capture_output=True)
            assert result.returncode == 0 and result.stdout and not result.stderr, (
                f"{compiler} rejected the exact {limit} limit with exit {result.returncode}"
            )
            tapes.append(result.stdout)
        assert tapes[0] == tapes[1]
        assert run_alpha_native(tapes[0]) == (42, b"")

    for limit, data in (("unit", over_unit), ("aggregate", over_total), ("unit count", over_count)):
        for compiler in (native, rebuilt):
            result = subprocess.run([str(compiler)], input=data, capture_output=True)
            assert result.returncode == 252 and not result.stdout and not result.stderr, (
                f"{compiler} returned exit {result.returncode} for an over-limit {limit}"
            )


def verify_full_multi_unit_self_compilation(binary: Path) -> None:
    """Compile all six authored units of source/application/construction/
    (main.omg, alpha_compiler.omg, alpha_compiler_core.omg, build_sources.omg,
    input.omg, input_reader.omg) with entry `entry_start` and
    verify a FullGen1 == FullGen2 == FullGen3 Alpha fixed point plus end-to-end
    Build validation and fresh compilation on FullGen2."""
    constr_dir = Path(__file__).resolve().parents[1]
    full_pkt = encode_packet(
        packages=[("omega_construction", 0)],
        edges=[],
        units=[
            (0, "main.omg", (constr_dir / "main.omg").read_bytes()),
            (0, "alpha_compiler.omg", (constr_dir / "alpha_compiler.omg").read_bytes()),
            (0, "alpha_compiler_core.omg", (constr_dir / "alpha_compiler_core.omg").read_bytes()),
            (0, "build_sources.omg", (constr_dir / "build_sources.omg").read_bytes()),
            (0, "input.omg", (constr_dir / "input.omg").read_bytes()),
            (0, "input_reader.omg", (constr_dir / "input_reader.omg").read_bytes()),
        ],
        entry_unit=0,
        entry_name="entry_start",
        build_sources=[
            (0, "build.omg", (constr_dir / "build.omg").read_bytes()),
        ],
        build_entries=[(0, 0)],
    )

    r1 = subprocess.run([str(binary)], input=full_pkt, capture_output=True)
    assert r1.returncode == 0 and len(r1.stdout) > 0 and r1.stderr == b"", (
        f"FullGen1 failed: exit={r1.returncode}, out={len(r1.stdout)}B"
    )
    gen1_tape = r1.stdout

    with tempfile.TemporaryDirectory(prefix="omega-full-self-rebuild-") as td:
        td_path = Path(td)
        g1_tape_path = td_path / "full_gen1.tape"
        g1_exe = td_path / "full_gen1"
        g1_tape_path.write_bytes(gen1_tape)
        compiled.stamp(g1_tape_path, g1_exe)

        r2 = subprocess.run([str(g1_exe)], input=full_pkt, capture_output=True)
        assert r2.returncode == 0 and r2.stderr == b"", f"FullGen2 failed: exit={r2.returncode}"
        gen2_tape = r2.stdout
        assert gen1_tape == gen2_tape, (
            f"FullGen1 != FullGen2: {len(gen1_tape)}B vs {len(gen2_tape)}B"
        )

        g2_tape_path = td_path / "full_gen2.tape"
        g2_exe = td_path / "full_gen2"
        g2_tape_path.write_bytes(gen2_tape)
        compiled.stamp(g2_tape_path, g2_exe)

        r3 = subprocess.run([str(g2_exe)], input=full_pkt, capture_output=True)
        assert r3.returncode == 0 and r3.stderr == b"", f"FullGen3 failed: exit={r3.returncode}"
        assert r3.stdout == gen2_tape, "FullGen2 != FullGen3"

        # Verify FullGen2 enforces closed-input Build validation (exit 253 on
        # parent-traversal path) and reproduces native output on fresh code.
        bad_build_pkt = encode_packet(
            packages=[("demo", 0)],
            edges=[],
            units=[(0, "../bad.omg", b"public machine main() -> u8 { 0 }")],
            entry_unit=0,
            entry_name="main",
        )
        bb = subprocess.run([str(g2_exe)], input=bad_build_pkt, capture_output=True)
        assert bb.returncode == 253 and bb.stdout == b""

        fresh_pkt = encode_packet(
            packages=[("fresh", 0)],
            edges=[],
            units=[(0, "main.omg", b"public machine main() -> u8 { (19 + 23) as u8 }\n")],
            entry_unit=0,
            entry_name="main",
        )
        f_nat = subprocess.run([str(binary)], input=fresh_pkt, capture_output=True)
        f_g2 = subprocess.run([str(g2_exe)], input=fresh_pkt, capture_output=True)
        assert f_nat.returncode == 0 and f_g2.returncode == 0 and f_nat.stdout == f_g2.stdout
        nat_code, nat_out = run_alpha_native(f_g2.stdout, b"")
        assert nat_code == 42 and nat_out == b""

        verify_entry_units(binary, g2_exe)
        verify_service_imports(binary, g2_exe)
        verify_file_calls(binary, g2_exe)
        verify_pattern_constants(binary, g2_exe)
        verify_linear_layouts(binary, g2_exe)
        verify_file_records(binary, g2_exe)
        verify_file_constants(binary, g2_exe)
        verify_byte_guarantees(binary, g2_exe)
        verify_byte_requirements(binary, g2_exe, streaming=True)
        verify_machine_limits(binary, g2_exe)
        verify_call_storage(binary, g2_exe)
        verify_default_locals(binary, g2_exe)
        verify_field_limits(binary, g2_exe)
        verify_constant_limits(binary, g2_exe)
        verify_short_circuit_calls(binary, g2_exe)
        verify_comparison_arms(binary, g2_exe)
        verify_wrapping_bytes(binary, g2_exe)
        verify_record_capacity(binary, g2_exe)
        verify_u16_fields(binary, g2_exe)
        verify_stack_adjustments(binary, g2_exe)
        verify_shared_offsets(binary, g2_exe)
        verify_shared_constants(binary, g2_exe)
        verify_stream_limit(binary, g2_exe)
        verify_source_limits(binary, g2_exe, (constr_dir / "build.omg").read_bytes())

    print(
        f"PASS: Full 6-unit FullGen1 == FullGen2 == FullGen3 fixed point verified "
        f"({len(gen1_tape)} bytes, sha256={sha256_hex(gen1_tape)})"
    )

    # Verify streaming compaction on the complete construction closure.
    from independent import construct as construct_mod  # noqa: E402

    prod_pkt, _ = construct_mod.compiler_input(with_build_sources=True)
    assert struct.unpack_from("<I", prod_pkt, 32)[0] > 512 * 1024
    p1 = subprocess.run([str(binary)], input=prod_pkt, capture_output=True)
    assert p1.returncode == 0 and len(p1.stdout) > 0 and p1.stderr == b"", (
        f"ProductGen1 failed: exit={p1.returncode}, out={len(p1.stdout)}B"
    )
    p2_rc, p2_tape = run_alpha_native(p1.stdout, prod_pkt)
    assert p2_rc == 0 and p2_tape == p1.stdout, (
        f"ProductGen1 != ProductGen2: rc={p2_rc}, {len(p1.stdout)}B vs {len(p2_tape)}B"
    )
    p3_rc, p3_tape = run_alpha_native(p2_tape, prod_pkt)
    assert p3_rc == 0 and p3_tape == p2_tape, "ProductGen2 != ProductGen3"

    print(
        f"PASS: Full {len(prod_pkt)}-byte un-stubbed product.bin ProductGen1 == ProductGen2 == ProductGen3 "
        f"verified ({len(p1.stdout)} bytes, sha256={sha256_hex(p1.stdout)})"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--omega", type=Path, required=True, help="path to omega compiler binary")
    parser.add_argument("--binary", type=Path, required=True, help="path to built native construction binary")
    parser.add_argument(
        "--project-build",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "build.omg",
        help="path to construction build.omg",
    )
    args = parser.parse_args()

    verify_alpha_providers_native_and_psi(
        args.omega.resolve(), args.binary.resolve(), args.project_build.resolve()
    )
    verify_self_rebuild_and_repeat_outputs(args.binary.resolve())
    verify_full_multi_unit_self_compilation(args.binary.resolve())


if __name__ == "__main__":
    main()
