#!/usr/bin/env python3
"""Probe compiler package closures with a native construct_omega (route.py subject.elf)."""
import argparse
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiled import execute, run_alpha_tape
from independent import construct


def standalone_request_check():
    """Check the sealed application request and the exact OCOUT V1 malformed-request frame."""
    request = (construct.ROOT / "tests/bootstrap/interpreted/omega-request/request.bin").read_bytes()
    values = ", ".join(f"{n}u8" for n in request)
    # HALT_REJECT, SPACE_REQUEST, malformed_request at byte 3, no resource limits.
    expected = struct.pack("<8sBB2xIQQQ", b"\xffOCOUT\x01\x00", 1, 1, 1, 3, 0, 0)
    sentinel = ", ".join(["170u8"] * len(expected))
    frame = " &&\n        ".join(f"response[{i}] == {n}u8" for i, n in enumerate(expected))
    return f"""mutable request: [u8; {len(request)}] = [{values}];
    let valid: |subject|::RequestStructureResult = |subject|::check_ocreq_structure(@request[..]);
    let bound: |subject|::Binding = |subject|::check_commitment(@request[..], valid);
    request[{len(request) - 1}] = {request[-1] ^ 1}u8;
    let mismatch: bool8 = match |subject|::check_commitment(@request[..], valid) {{
        |subject|::Binding::Mismatch {{ offset }} -> offset == {len(request) - 1}u64,
        _ -> false
    }};
    request[{len(request) - 1}] = {request[-1]}u8;
    request[3] = 88u8;
    let bad: |subject|::RequestStructureResult = |subject|::check_ocreq_structure(@request[..]);
    mutable response: [u8; {len(expected)}] = [{sentinel}];
    let result: |subject|::OcoutEncodeResult = |subject|::encode_ocout_frame(
        @mutable response[..], bad.outcome_tag, bad.outcome_space, bad.outcome_code,
        bad.malformed_offset, 0u32, 0u32, 0u64, 0u64);
    match valid.complete && valid.package_count == 1u32 && valid.root_role == |subject|::ROLE_APPLICATION &&
        valid.product == |subject|::PRODUCT_ALPHA_BOOTSTRAP_TAPE &&
        bound in |subject|::Binding::Bound && mismatch &&
        !bad.complete && bad.has_malformed_offset && bad.malformed_offset == 3u64 &&
        result.encoded && result.length == {len(expected)}u64 &&
        {frame}"""


# Hosted package name, imported unit, live Alpha check, and optional second unit.
LADDER = (
    ("omega_source_text", "source_text.omg",
     "match |subject|::span_len(|subject|::span_new(1u64, 43u64)) == 42u64"),
    ("standalone_request", "standalone_request.omg", standalone_request_check),
    ("psi_wire_native_layouts", "native_layouts.omg",
     """mutable ids: [u64; 2] = [1u64, 2u64];
    match |subject|::validate_ordered_record_inventory(@ids[0..2], @ids[0..2]) == 0u32"""),
    ("psi_wire_callable_contracts", "callable_contracts.omg",
     """mutable ids: [u64; 2] = [1u64, 2u64];
    mutable selected: [bool8; 1] = [false];
    mutable scratch: [u64; 1];
    match |subject|::validate_body_decl_contract_disjointness(
        @ids[0..1], @selected[0..1], @ids[1..2], @mutable scratch[0..1]) == 0u32"""),
    ("compiler_driver_product_declarations", "product_declarations.omg",
     "match |subject|::operation_admitted_here(2u8) && !|subject|::operation_admitted_here(4u8)"),
    ("bound_framed_machine", "issuer.omg",
     "match |subject|::issuer_is_valid(|subject|::binder())"),
    ("backend_isa_alpha", "tape.omg",
     """mutable out: [u8; 31];
    out[0] = 77u8;
    let invalid: |encoding|::Outcome = |encoding|::encode_entry_stub(10u64, @mutable out[..]);
    let short: |encoding|::Outcome = |encoding|::encode_entry_stub(513u64, @mutable out[..30]);
    let untouched: bool8 = out[0] == 77u8;
    out[29] = 77u8;
    out[30] = 77u8;
    let ready: bool8 = match |encoding|::encode_entry_stub(513u64, @mutable out[..]) {
        |encoding|::Outcome::Ready { length } -> length == 31u64,
        _ -> false
    };
    match |subject|::RET == 20u8 && invalid in |encoding|::Outcome::Unsupported &&
        short in |encoding|::Outcome::BufferTooSmall && untouched &&
        ready && out[0] == 1u8 && out[1] == 1u8 && out[10] == 1u8 && out[11] == 2u8 &&
        out[20] == 19u8 && out[21] == 1u8 && out[22] == 2u8 &&
        out[29] == 0u8 && out[30] == 0u8""",
     "encoding.omg"),
    ("compiler_source_to_psi", "source-syntax/source_syntax.omg",
     """mutable workspace: |subject|::ParsedText;
    let source: @[u8] = "machine answer() -> u8 { 42u8 }";
    let parsed: |subject|::ParseResult = |subject|::parse_scalar_page(source, 0u32, 1u32, @mutable workspace);
    match parsed in |subject|::ParseResult::Complete"""),
    ("alpha_entry", "alpha_entry.omg", "match |subject|::ALPHA_EXIT_COMPLETE == 0i32"),
    ("lowered_program_names", "values/names.omg",
     """mutable text: [u8; 3] = [77u8, 0u8, 0u8];
    mutable spans: [|subject|::NameSpan; 1];
    let stored: |subject|::PushTextEntryOutcome =
        |subject|::push_name(@mutable text[..], 1u64, @mutable spans[..], 0u64, "ok");
    let full: |subject|::InternTextOutcome = |subject|::intern_text(@mutable text[..], 2u64, "no");
    mutable pieces: [|subject|::ClausePiece; 1] = [|subject|::ClausePiece::Formal { position: 0u32 }];
    mutable output: [u8; 2];
    let rendered: |subject|::RenderClauseOutcome = |subject|::render_authored(
        @text[..], 3u64, @spans[..], 1u64, @pieces[..], 1u64, @mutable output[..]);
    match stored.ok && stored.next_count == 1u64 && stored.next_text_len == 3u64 &&
        rendered.ok && rendered.len == 2u64 && output[0] == 111u8 && output[1] == 107u8 &&
        spans[0].start == 1u32 && spans[0].len == 2u32 && !full.ok &&
        text[0] == 77u8 && text[1] == 111u8 && text[2] == 107u8"""),
    ("psi_artifact_wire", "verification/operation_evidence.omg",
     """mutable sites: |subject|::SiteMatches;
    sites.owner = 7u64;
    sites.work.limit = 2u64;
    |subject|::observe_operation(@mutable sites, 64u64, 0u64);
    let word: |subject|::OperationWord = sites.dense_operations[1u64];
    match word.owner == 7u64 && word.present == 1u64 && word.sealed == 0u64 && sites.work.used == 1u64"""),
)
ROOTS = {name: (Path(root), role) for name, root, role in construct.CLI_PACKAGES}


def packet(subject, filename, check, second_unit=None):
    if callable(check):
        check = check()
    extra_import = f"use {{subject}}/{second_unit};\n" if second_unit else ""
    effect = " crashes? Trap" if subject == "compiler_source_to_psi" else ""
    driver = f"""use {{subject}}/{filename} as subject;
{extra_import}public machine main() -> u8{effect} {{
    {check} {{ true -> 42u8, _ -> 1u8 }}
}}
"""
    packages = [("app", 0)]
    edges = [(0, 1, "subject")]
    units = [(0, driver.encode())]
    paths = ["main.omg"]
    origins = ["<driver>"]
    imports = construct.deployment_origins.hosted_imports(construct.ROOT, None)
    # Assign ordinals on first visit, preserving the hosted dependency order.
    pending = [subject]
    # Bundled core is implicit in the hosted graph. These closures import it
    # through {omega}/language/core/ without a named dependency edge.
    if subject in ("standalone_request", "bound_framed_machine", "backend_isa_alpha",
                   "lowered_program_names", "compiler_source_to_psi", "alpha_entry", "psi_artifact_wire"):
        pending.append("omega_language_core")
    indices = {name: index for index, name in enumerate(pending, 1)}
    for owner, name in enumerate(pending, 1):
        root, role = ROOTS[name]
        packages.append((name, construct.product_role(role)))
        for alias in construct.CLI_DEPENDENCIES.get(name, ()):
            if alias not in indices:
                pending.append(alias)
                indices[alias] = len(pending)
            edges.append((owner, indices[alias], alias))
        extra = imports.get(root.as_posix().encode(), ())
        for path, data in construct.working_sources(construct.ROOT, root, extra):
            if path.name == "build.omg" or path.name.endswith("_test.omg"):
                continue
            units.append((owner, data))
            paths.append(path.as_posix())
            origins.append((root / path).as_posix())
    wire, _, _, rows = construct.encode(packages, edges, units, 0, b"main", paths=paths)
    locations = [(start, end, path) for (_, start, end, _, _), path in zip(rows, origins, strict=True)]
    return wire, len(packages), locations


@dataclass(frozen=True)
class Result:
    compiler: str
    alpha: str = "-"
    offset: int | None = None


def probe(constructor, wire, work, seconds):
    try:
        status, output = execute(constructor, wire, seconds)
        if status:
            return Result(f"FAIL(host={status})")
        tape, outcome = construct.epsilon_tape(output)
        code = outcome.get("epsilon_exit")
        if "source_offset" in outcome or (code == 3 and len(output) == 5):
            return Result(f"FAIL({code})", offset=outcome.get("source_offset"))
        if not tape:
            return Result(f"ERROR({output[:9].hex() or 'empty'})")
    except subprocess.TimeoutExpired:
        return Result("TIMEOUT")
    except AssertionError as error:
        print(f"constructor stderr: {error}", file=sys.stderr)
        return Result("ERROR(stderr)")
    path = work / "program.tape"
    path.write_bytes(tape)
    try:
        status, stdout = run_alpha_tape(path, work / "program", timeout=seconds)
    except subprocess.TimeoutExpired:
        return Result("PASS", "TIMEOUT")
    except (AssertionError, subprocess.CalledProcessError) as error:
        print(f"Alpha execution: {error}", file=sys.stderr)
        return Result("PASS", "ERROR")
    if (status, stdout) == (42, b""):
        return Result("PASS", "PASS(42)")
    return Result("PASS", f"FAIL(exit={status},stdout={len(stdout)}B)")


def report(constructor, cases, seconds):
    histogram = Counter()
    passed = compiled = 0
    print(f"{'package':24} {'pkgs':>4} {'units':>5} {'bytes':>9} {'compile':15} {'Alpha':15} offset  source:byte")
    for case in cases:
        name = ROOTS[case[0]][0].name
        wire, packages, locations = packet(*case)
        with tempfile.TemporaryDirectory() as directory:
            result = probe(constructor, wire, Path(directory), seconds)
        offset = result.offset
        sources = []
        if offset is not None:
            histogram[offset] += 1
            sources = [f"{path}:{offset - start}" for start, end, path in locations
                       if start <= offset <= end]
        compiled += result.compiler == "PASS"
        passed += result.alpha == "PASS(42)"
        print(f"{name:24} {packages:4} {len(locations):5} {len(wire):9} {result.compiler:15} {result.alpha:15} "
              f"{offset if offset is not None else '-':>6}  {', '.join(sources) or '-'}", flush=True)
    print(f"Compiled {compiled}/{len(cases)}  Alpha passed {passed}/{compiled}")
    print("Blocker offset  Count")
    if not histogram:
        print("No offsets reported")
    for offset, count in sorted(histogram.items()):
        print(f"{offset:14}  {count:5}")
    return int(passed != len(cases))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--constructor", type=Path, required=True)
    ladder = {ROOTS[case[0]][0].name: case for case in LADDER}
    parser.add_argument("--package", action="append", choices=ladder, help="repeat to select rungs")
    parser.add_argument("--seconds", type=int, default=90, help="per process timeout (default 90)")
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")
    cases = [ladder[name] for name in args.package] if args.package else LADDER
    return report(args.constructor.resolve(strict=True), cases, args.seconds)


if __name__ == "__main__":
    sys.exit(main())
