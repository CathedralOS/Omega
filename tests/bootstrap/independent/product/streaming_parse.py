#!/usr/bin/env python3
"""Verify per-file/per-item streaming syntax tables and ? operational modality
using a seed-built Epsilon evaluator."""
import argparse
import hashlib
from pathlib import Path
import struct
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/bootstrap"))
from compiled import add_invocation_budget, execute, pack, stamp
from conformance.vectors import epsilon_request

PARSER_FILES = [
    "bootstrap/omega/compiler/representations.epsilon",
    "bootstrap/omega/compiler/request/request_and_utf8.epsilon",
    "bootstrap/omega/compiler/source-to-tokens/byte_classes.epsilon",
    "bootstrap/omega/compiler/source-to-tokens/scan.epsilon",
    "bootstrap/omega/compiler/parser/parser.epsilon",
    "bootstrap/omega/compiler/packages/source_set.epsilon",
    "bootstrap/omega/compiler/parser/file_imports.epsilon",
    "bootstrap/omega/compiler/parser/type_operands.epsilon",
    "bootstrap/omega/compiler/parser/integer_literals.epsilon",
]

PRODUCT_UNITS = [
    ("never.omg", "source/library/core/types/never.omg"),
    ("codec.omg", "source/foundation/wire/codec.omg"),
]

EXTRA_PRODUCT_UNITS = [
    ("process_authority.omg", "source/library/core/authority/process_authority.omg"),
    ("process_exit_native.omg", "source/library/core/process/process_exit_native.omg"),
    ("process_exit.omg", "source/library/core/process/process_exit.omg"),
    ("console/platforms/alpha_bootstrap/console.omg", "source/library/system/console/platforms/alpha_bootstrap/console.omg"),
]


def build_product_stdin(units):
    arena = bytearray(b"prod")
    pkg_start, pkg_end = 0, len(arena)
    rows = []
    for logical, rel in units:
        p_start = len(arena)
        arena.extend(logical.encode("utf-8"))
        p_end = len(arena)
        s_start = len(arena)
        arena.extend((ROOT / rel).read_bytes())
        s_end = len(arena)
        rows.append((p_start, p_end, s_start, s_end))
    header = bytearray(struct.pack("<III", len(rows), pkg_start, pkg_end))
    for row in rows:
        header.extend(struct.pack("<IIII", *row))
    return bytes(header + arena)


def run_parser(evaluator, units, timeout):
    with tempfile.TemporaryDirectory(prefix="omega-streaming-parser-") as td:
        work = Path(td)
        closure = pack("bootstrap/epsilon/interpreter/epsilon_compiler.delta.sources", work / "epsilon.delta")
        parser_src = b"".join((ROOT / p).read_bytes() + b"\n" for p in PARSER_FILES)
        entry = (ROOT / "tests/bootstrap/independent/epsilon/programs/streaming_parse_parser.epsilon").read_bytes()
        source = parser_src + entry
        stdin = build_product_stdin(units)
        request = epsilon_request(closure, source, stdin)
        print(
            f"streaming_parse --parser: {len(source)} Epsilon bytes, {len(units)} real product units "
            f"({len(stdin)} stdin bytes)",
            flush=True,
        )
        started = time.monotonic()
        status, observation = execute(evaluator, request, timeout)
        elapsed = time.monotonic() - started
        if status != 0 or observation != bytes(5) + b"P":
            raise SystemExit(
                f"streaming_parse --parser failed in {elapsed:.2f}s: host_exit={status}, "
                f"obs={observation[:32].hex()} (len={len(observation)})"
            )
        print(
            f"streaming_parse --parser PASSED in {elapsed:.2f}s: "
            f"{len(units)} real product units parsed and >16,384 streaming/single-unit controls passed",
            flush=True,
        )


def run_compiler(evaluator, mode, timeout):
    assert mode in ("p", "n")
    with tempfile.TemporaryDirectory(prefix=f"omega-streaming-compiler-{mode}-") as td:
        work = Path(td)
        closure = pack("bootstrap/epsilon/interpreter/epsilon_compiler.delta.sources", work / "epsilon.delta")
        compiler = pack("bootstrap/omega/compiler/omega_compiler.epsilon.sources", work / "omega_compiler.epsilon")
        entry = (ROOT / "tests/bootstrap/independent/epsilon/programs/streaming_parse_compiler.epsilon").read_bytes()
        source = compiler + entry
        request = epsilon_request(closure, source, mode.encode("ascii"))
        label = "positive" if mode == "p" else "negatives"
        print(f"streaming_parse --compiler-{label}: {len(source)} Epsilon bytes", flush=True)
        started = time.monotonic()
        status, observation = execute(evaluator, request, timeout)
        elapsed = time.monotonic() - started
        if mode == "n":
            if status != 0 or observation != bytes(5) + b"N":
                raise SystemExit(
                    f"streaming_parse --compiler-negatives failed in {elapsed:.2f}s: host_exit={status}, "
                    f"obs={observation[:32].hex()} (len={len(observation)})"
                )
            print(
                f"streaming_parse --compiler-negatives PASSED in {elapsed:.2f}s: "
                f"per-file unacknowledged blocks? and reaches-none refusals verified",
                flush=True,
            )
            return
        if status != 0 or observation[:6] != bytes(5) + b"S":
            raise SystemExit(
                f"streaming_parse --compiler-positive failed in {elapsed:.2f}s: host_exit={status}, "
                f"obs_prefix={observation[:32].hex()} (len={len(observation)})"
            )
        tape = observation[6:]
        assert len(tape) > 0, "empty emitted tape"
        tape_path = work / "per_file_effects.tape"
        exe_path = work / "per_file_effects"
        tape_path.write_bytes(tape)
        stamp(tape_path, exe_path)
        guest_status, guest_out = execute(exe_path, timeout=timeout)
        assert (guest_status, guest_out) == (42, b""), (guest_status, guest_out)
        print(
            f"streaming_parse --compiler-positive PASSED in {elapsed:.2f}s: "
            f"terminates?? refusal + per-file boundary-trait/reaches/blocks?/terminates? tape "
            f"({len(tape)} B, sha256={hashlib.sha256(tape).hexdigest()}) exited 42 on Alpha seed",
            flush=True,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evaluator", type=Path, help="seed-built Alpha-compiled Epsilon evaluator")
    parser.add_argument("--parser", action="store_true", help="run parser-only streaming & boundary checks")
    parser.add_argument("--compiler-pos", action="store_true", help="run terminates?? refusal + positive 3-unit per-file compilation")
    parser.add_argument("--compiler-neg", action="store_true", help="run multi-unit per-file blocks?/reaches negative controls")
    parser.add_argument("--all-units", action="store_true", help="include larger core/console product files")
    parser.add_argument("--controls-b", action="store_true", help="run omega-controls (controls_b.epsilon) baseline")
    parser.add_argument("--omega-ocreq", action="store_true", help="run OCREQ V1 omega customer (program.omg -> exit 42)")
    add_invocation_budget(parser)
    args = parser.parse_args()
    evaluator = args.evaluator.resolve()
    if args.controls_b or args.omega_ocreq:
        import compiled
        work = evaluator.parent
        compiled.pack("bootstrap/epsilon/interpreter/epsilon_compiler.delta.sources", work / "epsilon.delta")
        if args.controls_b:
            compiled.omega_customer(work, timeout=args.seconds, controls=True)
        if args.omega_ocreq:
            compiled.omega_customer(work, timeout=args.seconds, controls=False)
        return
    units = PRODUCT_UNITS + (EXTRA_PRODUCT_UNITS if args.all_units else [])
    run_all = not (args.parser or args.compiler_pos or args.compiler_neg)
    if args.parser or run_all:
        run_parser(evaluator, units, args.seconds)
    if args.compiler_pos or run_all:
        run_compiler(evaluator, "p", args.seconds)
    if args.compiler_neg or run_all:
        run_compiler(evaluator, "n", args.seconds)


if __name__ == "__main__":
    main()
