"""Build the authored Delta interpreter on one Gamma host and run sealed inputs."""
import argparse
import hashlib
from itertools import chain
from pathlib import Path
import struct
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from compiled import (
    ROOT, add_invocation_budget, execute, gamma_program, gamma_request as frame, pack, reconstruct, shell,
)
from conformance.vectors import epsilon_observations, epsilon_request, epsilon_syntax_controls
from independent.product.product_wire import declarations
from interpreted.delta.character_literals import character_programs, invalid_characters

HERE = Path(__file__).resolve().parent
DELTA = ROOT / "bootstrap/delta"
PROFILE_MEMBERS = {
    "conformance": "interpreter/conformance.gamma",
    "construction": "interpreter/construction.gamma",
    "epsilon-deployment": "interpreter/epsilon_deployment.gamma",
}
DOUBLER = b"(def main ((source Bytes)) Bytes (bytes_concat source source))\n"


def materialize(work, profile="conformance"):
    listing = DELTA / "interpreter/sources.list"
    members = listing.read_text().splitlines()
    selector = members.index(PROFILE_MEMBERS["conformance"])
    members[selector] = PROFILE_MEMBERS[profile]
    paths = [DELTA / member for member in members]
    source = b"\n".join(path.read_bytes() for path in paths)
    (work / "interpreter.gamma").write_bytes(source)
    print(f"Interpreter: {len(source)} Gamma bytes, sha256 {hashlib.sha256(source).hexdigest()}", flush=True)
    return source


def failure(status, space, code, offset, limit=0, requested=0):
    return status, b"\xffDCOUT\x01\x00" + struct.pack("<BBHIQQQ", status, space, 0, code, offset, limit, requested)


def observations(profile="conformance"):
    for payload in (b"", b"A\x00B", bytes(range(256))):
        yield f"doubler {len(payload)} input bytes", frame(DOUBLER, payload), (0, payload * 2)
    values = (HERE / "interpreter_values.delta").read_bytes()
    for payload in (b"", b"\x00\xff"):
        yield f"nominal matches and mutual recursion {len(payload)} input bytes", frame(values, payload), (
            0, b"+" + payload[-1:] + b'\n\\"')
    characters, _, expected = character_programs()
    yield "quoted ASCII integers", frame(characters), (0, expected)
    for source, code, offset in invalid_characters():
        yield f"invalid character {source!r}", frame(source), failure(1, 1, code, offset)
    # Sibling scopes may reuse a spelling; equal-length and prefix-related
    # names in one active scope still refer to their distinct bindings.
    scopes = b"""(def main ((scope Bytes)) Bytes
      (let scope_a Bytes "a" (let scope_b Bytes "b" (if (bytes_length scope)
        (let result Bytes scope_b (bytes_concat result scope_a))
        (let result Bytes scope_a (bytes_concat result scope_b))))))"""
    yield "sibling scope left", frame(scopes, b"x"), (0, b"ba")
    yield "sibling scope right", frame(scopes), (0, b"ab")
    # Only the complete, case-sensitive spelling reserves the builtin name.
    lookalike = b'(def bytes_geT ((x Bytes)) Bytes x)\n(def main ((s Bytes)) Bytes (bytes_geT s))'
    for word in (b"bytes_geT", b"bytes_ge", b"bytes_getx"):
        program = lookalike.replace(b"bytes_geT", word)
        yield f"builtin lookalike {word!r}", frame(program, b"A\x00B"), (0, b"A\x00B")
    reserved = lookalike.replace(b"bytes_geT", b"bytes_get")
    yield "builtin as function name", frame(reserved), failure(1, 1, 4, reserved.index(b"bytes_get"))
    # A newly bound callee parameter must never shadow a later operand's caller local.
    arguments = b"""(data Values (Both Int Int))
(def emit ((first Int) (second Int)) Bytes
  (match (Both first second)
    ((Both left right) (bytes_concat (bytes_single left) (bytes_single right)))))
(def main ((input Bytes)) Bytes
  (let first Int (bytes_get input 0) (emit (+ first 1) first)))"""
    yield "operands stay in caller scope", frame(arguments, b"A"), (0, b"BA")
    strict = b"(def drop ((unused Int)) Bytes \"ok\")\n(def main ((x Bytes)) Bytes (drop (/ 1 0)))"
    yield "unused strict argument traps", frame(strict), (249, b"")
    for expression in (b"(+ 9223372036854775807 1)", b"(- -9223372036854775808 1)",
                       b"(* -1 -9223372036854775808)", b"(* 4611686018427387904 4)",
                       b"(/ -9223372036854775808 -1)", b"(% 1 0)", b"(bytes_get x 1)", b"256"):
        source = b"(def main ((x Bytes)) Bytes (bytes_single " + expression + b"))"
        yield f"trap {expression.decode()}", frame(source), (249, b"")
    # Publish a shared rope containing a sealed input, literals and empty wrappers.
    shared = b"""(def wrap ((n Int) (x Bytes)) Bytes
      (if (eq n 0) x (wrap (- n 1) (bytes_concat (bytes_empty) x))))
    (def double ((n Int) (x Bytes)) Bytes
      (if (eq n 0) x (double (- n 1) (bytes_concat x x))))
    (def main ((x Bytes)) Bytes
      (double 6 (wrap 32 (bytes_concat (bytes_concat "[" x) "]"))))"""
    yield "shared output with sealed input", frame(shared, b"\0A"), (0, b"[\0A]" * 64)
    # A shallow rope can cross either the publication limit or the signed
    # logical-length limit without materializing its exponentially many bytes.
    extents = b"""(def grow ((n Int) (x Bytes)) Bytes
      (if (eq 0 n) x (grow (- n 1) (bytes_concat x x))))
    (def main ((x Bytes)) Bytes (grow (bytes_get x 0) "a"))"""
    yield "output extent", frame(extents, bytes([23 if profile == "conformance" else 28])), (254, b"")
    yield "logical length overflow", frame(extents, bytes([63])), (249, b"")
    yield "short header", b"\x03", failure(1, 4, 1, 1)
    yield "short source", struct.pack("<I", 9) + b"abc", failure(1, 4, 1, 7)
    source_limit = (4 if profile == "conformance" else 64) * 1024 * 1024
    yield "source extent", struct.pack("<I", source_limit + 1), failure(2, 4, 1, 0, source_limit, source_limit + 1)
    if profile != "conformance":
        # This frame is inside the construction source limit but lacks its body.
        yield "larger source admitted", struct.pack("<I", 4194305), failure(1, 4, 1, 4)
        maximum = (8 if profile == "construction" else 64) * 1024 * 1024
        peek = b"(def main ((x Bytes)) Bytes (bytes_single (bytes_get x (- (bytes_length x) 1))))"
        yield "last admitted guest byte", frame(peek, bytes(maximum - 1) + b"X"), (0, b"X")
        yield "guest input extent", frame(peek, bytes(maximum + 1)), (253, b"")

    mismatch = b"(def bad () Bytes 42)\n" + DOUBLER
    missing = b"(data Bit (Zero) (One))\n(def main ((x Bytes)) Bytes (match One (One x)))"
    entry = b"(def main ((x Int)) Int x)"
    duplicate = b'(def main ((input Bytes)) Bytes (let input Bytes "" input))'
    unbound = b"(def main ((input Bytes)) Bytes (let bound Bytes input missing))"
    for label, source, code, offset in (
        ("duplicate active binding", duplicate, 9, duplicate.index(b"input", duplicate.index(b"(let"))),
        ("unbound local", unbound, 14, unbound.index(b"missing")),
        ("bad source byte", DOUBLER + b"\x00", 3, len(DOUBLER)),
        ("unused function result type", mismatch, 15, mismatch.index(b"42")),
        ("incomplete match", missing, 18, missing.index(b"(match")),
        ("invalid application entry", entry, 20, entry.index(b"main")),
    ):
        yield label, frame(source), failure(1, 1, code, offset)


def checked_evaluator(work):
    shell('''. "$OMEGA_REPO_ROOT/tools/bootstrap/paths.sh"
        . "$OMEGA_REPO_ROOT/tools/bootstrap/delta/compiler_env.sh"
        . "$OMEGA_REPO_ROOT/tools/bootstrap/epsilon/evaluator_env.sh"
        require_epsilon_evaluator_entry_identity''')
    closure = pack("bootstrap/epsilon/interpreter/epsilon_compiler.delta.sources", work / "epsilon.delta")
    entry = (ROOT / "bootstrap/epsilon/interpreter.delta").read_bytes()
    return closure, closure + entry


def epsilon_cases(work):
    closure, evaluator = checked_evaluator(work)
    for name, payload, expected in (*epsilon_observations(closure), *epsilon_syntax_controls(closure)):
        yield name, frame(evaluator, payload), expected


def source_payload_case(closure, product):
    if len(product) < 40 or product[:8] != struct.pack("<II", 0, 2):
        raise ValueError("expected a complete version-two deployment header")
    _, _, packages, edges, units, _, _, _, arena_size, builds = struct.unpack_from("<10I", product)
    if arena_size == 0 or len(product) != 40 + 20 * (packages + units + builds) + 16 * edges + arena_size:
        raise ValueError("expected complete row tables and a nonempty deployment arena")
    checks = declarations(ROOT / "bootstrap/omega/construct_omega.epsilon",
                          ["machine Main::source_payload_fits(", "machine Main::matches_space_runs("])
    probe = (HERE / "deployment_input.epsilon").read_bytes() + b"\n".join(checks) + b"\n"
    small = int(arena_size <= 128 * 1024 * 1024)
    expected = struct.pack("<BiI", 0, 42, len(product)) + bytes([product[4], product[0], product[-1]])
    expected += bytes([1, small, small, small, 0, 0, 0])
    if not small:
        expected += bytes([1, 0, 1])
    return "deployment stdin view, read and constructor arena admission", epsilon_request(closure, probe, product), (0, expected)


def evaluator_deployment_cases(closure, prepared):
    # Bind the controls to the checked interpreter and a whole_request.py deployment.
    if (prepared / "evaluator.delta").read_bytes() != closure:
        raise ValueError("prepared deployment and repository evaluator closures differ")
    product = (prepared / "product.bin").read_bytes()
    source = (prepared / "whole.epsilon").read_bytes()
    request = (prepared / "whole.eereq").read_bytes()
    if product[:8] != struct.pack("<II", 0, 2) or request != epsilon_request(closure, source, product):
        raise ValueError("expected a matching version-two deployment and Epsilon evaluator request")
    yield source_payload_case(closure, product)

    altered = bytearray(request)
    altered[20] ^= 1
    refusal = b"\xffEEOUT\x01\x00" + struct.pack("<BBHIQQQ", 1, 1, 0, 5, 20, 0, 0)
    yield "deployment evaluator identity", altered, (0, refusal)


def deployment_observations(work, prepared):
    closure, evaluator = checked_evaluator(work)
    for label, request, expected in evaluator_deployment_cases(closure, prepared):
        yield label, frame(evaluator, request), expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--host", choices=("gamma", "alpha", "linux"), required=True)
    parser.add_argument("--runner", type=Path, help="already constructed Gamma compiler for Alpha or Linux")
    add_invocation_budget(parser)
    parser.add_argument("--epsilon", action="store_true", help="run the checked Delta-written Epsilon evaluator")
    parser.add_argument("--epsilon-case", help="run one named portable Epsilon observation")
    parser.add_argument("--profile", choices=PROFILE_MEMBERS, default="conformance")
    parser.add_argument("--source", type=Path, help="execute this Delta program and write guest.output")
    parser.add_argument("--stdin", type=Path, help="guest input file for --source (default empty)")
    parser.add_argument("--deployment-controls", type=Path, metavar="PREPARED",
                        help="exercise the Epsilon input view and evaluator identity on a prepared v2 deployment")
    args = parser.parse_args()
    if args.stdin and not args.source:
        parser.error("--stdin requires --source")
    if args.source and (args.epsilon or args.epsilon_case or args.deployment_controls):
        parser.error("choose --source or the Epsilon observations")
    if (args.runner is None) != (args.host == "gamma"):
        parser.error("--runner is required only for the Alpha and Linux compiler hosts")
    work = args.directory.resolve()
    work.mkdir(parents=True)
    source = materialize(work, args.profile)
    if args.host == "gamma":
        reconstruct(work, seconds=args.seconds)
        host_runner = work / "reference"
        artifact = None
    else:
        host_runner = args.runner.resolve()
        artifact = work / ("interpreter.tape" if args.host == "alpha" else "interpreter.elf")
    runner, prefix = gamma_program(args.host, host_runner, source, artifact, args.seconds)
    if args.source:
        payload = args.stdin.read_bytes() if args.stdin else b""
        request = frame(args.source.read_bytes(), payload)
        status, output = execute(runner, prefix + request, args.seconds)
        (work / "guest.output").write_bytes(output)
        print(f"Wrote {len(output)} guest bytes with interpreter exit {status}", flush=True)
        raise SystemExit(status)
    cases = observations(args.profile)
    if args.epsilon or args.epsilon_case:
        epsilon = list(epsilon_cases(work))
        if args.epsilon_case:
            epsilon = [case for case in epsilon if case[0] == args.epsilon_case]
            if not epsilon:
                parser.error("unknown --epsilon-case")
        cases = chain(cases, epsilon)
    if args.deployment_controls:
        cases = chain(cases, deployment_observations(work, args.deployment_controls))
    for label, request, expected in cases:
        started = time.monotonic()
        try:
            actual = execute(runner, prefix + request, args.seconds)
        except subprocess.TimeoutExpired:
            sys.exit(f"{label}: reached the {args.seconds}s wall limit")
        if actual != expected:
            sys.exit(f"{label}: expected {expected!r}, observed {actual!r}")
        print(f"{label}: passed ({time.monotonic() - started:.3f}s)", flush=True)


if __name__ == "__main__":
    main()
