#!/usr/bin/env python3
"""Run the Omega construction application on its own frozen input on Alpha."""
import argparse
from functools import partial
import json
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tests/bootstrap"))
from compiled import gamma_request, pack
from conformance.vectors import epsilon_request
from independent.compiler_cases import application_packet, fixture_rows
from independent.deployment_origins import check_revision
from independent.whole_request import constructor_source, deployment_constructor
from route import save_report

constructor = runpy.run_path(str(ROOT / "tests/bootstrap/independent/construct.py"))
digest = constructor["digest"]


def verify_receipt(packet, receipt, tape, producer_hash):
    # construct.py records both the outer process exit and the Epsilon guest exit.
    framed = bytes(5) + tape
    expected = {
        "compiler_kind": "epsilon-executable", "compiler_sha256": producer_hash,
        "runner_sha256": producer_hash, "inputs_unchanged": True,
        "published": True, "exit": 0, "epsilon_exit": 0,
        "input_sha256": digest(packet), "tape_bytes": len(tape), "tape_sha256": digest(tape),
        "stdout_bytes": len(framed), "stdout_sha256": digest(framed),
    }
    require_fields(receipt, expected, "first-generation receipt")
    if not tape:
        raise ValueError("first-generation tape is empty")


def require_fields(record, expected, name):
    if not isinstance(record, dict):
        raise ValueError(f"{name} must be an object")
    for key, value in expected.items():
        actual = record.get(key)
        if type(actual) is not type(value) or actual != value:
            raise ValueError(f"{name} disagrees at {key}")


def verify_rebuild(prior, report, tape):
    # Only reuse a directly observed constructor run. A replay starts with
    # the controls, so it cannot stand in for the original observation.
    require_fields(prior, {
        "verified": True, "input_sha256": report["input_sha256"],
        "source_revision": report.get("source_revision"),
        "closed_set_version": report["closed_set_version"],
        "units": report["units"], "build_units": report["build_units"],
        "first_generation": report["first_generation"],
        "epsilon_compiler_sha256": report["epsilon_compiler_sha256"],
        "first_tape_sha256": digest(tape),
    }, "prior rebuild")
    stages = prior.get("stages")
    if not isinstance(stages, list) or not stages or not tape:
        raise ValueError("missing first-generation observation or tape")
    framed = bytes(5) + tape
    require_fields(stages[0], {
        "stage": "build-omega-1", "runner_sha256": report["epsilon_compiler_sha256"],
        "input_sha256": report["input_sha256"], "exit": 0, "epsilon_exit": 0,
        "stdout_bytes": len(framed), "stdout_sha256": digest(framed),
        "stderr_bytes": 0, "stderr_sha256": digest(b""),
    }, "constructor observation")


def observe(directory, report, runner, packet, label):
    runner_hash = digest(runner.read_bytes())
    stage = {"stage": label, "runner_sha256": runner_hash, "input_sha256": digest(packet)}
    report["stages"].append(stage)
    save_report(directory, report)
    start = time.monotonic()
    result = subprocess.run([str(runner)], input=packet, capture_output=True)
    stage.update(exit=result.returncode, elapsed_seconds=time.monotonic() - start,
                 stdout_sha256=digest(result.stdout), stdout_bytes=len(result.stdout),
                 stderr_sha256=digest(result.stderr), stderr_bytes=len(result.stderr))
    save_report(directory, report)
    if digest(runner.read_bytes()) != runner_hash:
        raise ValueError(f"{label} executable changed during the run")
    if result.stderr:
        raise ValueError(f"{label} wrote to stderr")
    return result.returncode, result.stdout


def checked_output(run, runner, packet, label):
    status, tape = run(runner, packet, label)
    if status != 0 or not tape:
        raise ValueError(f"{label} exited {status} and wrote {len(tape)} bytes")
    return tape


def executable(directory, name, tape):
    path = directory / (name + ".tape")
    path.write_bytes(tape)
    runner = directory / name
    constructor["stamp_constructor"](path, runner)
    return runner


def previous_compiler(previous, directory):
    """Bind the local Alpha runner to both self-builds of a trusted prior run."""
    receipt = (previous / "result.json").read_bytes()
    prior = json.loads(receipt)
    first, second, third = ((previous / f"omega-{number}.tape").read_bytes() for number in (1, 2, 3))
    if not first or not second or second != third:
        raise ValueError("missing or unequal predecessor tapes")
    require_fields(prior, {"verified": True, "first_tape_sha256": digest(first),
                           "reproduced_tape_sha256": digest(second)}, "predecessor")
    packet = prior.get("input_sha256")
    if not isinstance(packet, str) or len(packet) != 64 or any(c not in "0123456789abcdef" for c in packet):
        raise ValueError("invalid predecessor input digest")
    stages = prior.get("stages")
    if not isinstance(stages, list) or not all(isinstance(stage, dict) for stage in stages):
        raise ValueError("invalid predecessor observations")
    builds = [stage for stage in stages if stage.get("stage") in ("omega-1-self-build", "omega-2-self-build")]
    if len(builds) != 2 or builds[-1] is not stages[-1]:
        raise ValueError("expected both predecessor self-builds ending at the fixed point")

    # Never run a supplied executable from the prior directory. Stamp both
    # tapes with the verified local seed and check the observed runner hashes.
    # macOS ad hoc signing derives the identifier from the executable name.
    # Recreate both names in isolation so the new build can reuse them.
    with TemporaryDirectory(dir=directory) as temporary:
        initial = executable(Path(temporary), "omega-1", first)
        producer = executable(Path(temporary), "omega-2", second)
        for number, runner in enumerate((initial, producer), 1):
            require_fields(builds[number - 1], {
                "stage": f"omega-{number}-self-build", "runner_sha256": digest(runner.read_bytes()),
                "input_sha256": packet, "exit": 0, "stdout_bytes": len(second),
                "stdout_sha256": digest(second), "stderr_bytes": 0, "stderr_sha256": digest(b""),
            }, "predecessor self-build")
        producer.with_suffix(".tape").replace(directory / "previous-omega.tape")
        producer = producer.replace(directory / "previous-omega")
    return producer, {"previous_report_sha256": digest(receipt), "previous_input_sha256": packet,
                      "previous_tape_sha256": digest(second), "runner_sha256": builds[-1]["runner_sha256"]}


# Shared fixture manifests describe the Epsilon compiler's refusals.
# Here the same sources exercise the construction compiler's exit codes.
CONSTRUCTION_REFUSALS = {
    "record_operands": 249,
    "byte_call_results": 249,
    "byte_bindings": 249,
    "byte_arguments": 249,
    "scalar_constants": 249,
    "cast_operands": 249,
    "boolean_values": 249,
    "boolean_arguments": 249,
    "boolean_operands": 249,
    "scalar_dispatch": 249,
    "scalar_fields": 249,
    "integer_signs": 249,
    "integer_negation": 249,
    "integer_casts": 249,
    "call_statements": 249,
    "match_results": 249,
    "array_elements": 249,
    "scalar_comparisons": 249,
    "byte_literals": 249,
    "word_immediates": 249,
    "word_literal_overflow": 246,
    "blocking_calls": 247,
    "construction_codegen": 247,
    "directory_aliases": 248,
}


def compiler_cases(suites):
    # Freeze the controls before running either generation.
    answer = application_packet("machine main() -> u8 { 42 }\n")
    cases = [
        ("return-42", answer, 42, ()),
        ("return-43", application_packet("machine main() -> u8 { 43 }\n"), 43, ()),
        ("trailing-byte", answer + b"\x00", None, (253,)),
        ("wrong-return-type", application_packet("machine main() -> u8 { true }\n"), None, (249, 247)),
    ]
    for suite in suites:
        directory = ROOT / "tests/fixtures/bootstrap/compiler_cases" / suite
        for name, packet, outcome, expected in fixture_rows(directory):
            label = f"{suite}-{name}"
            if outcome == "exit":
                cases.append((label, packet, expected, ()))
            else:
                cases.append((label, packet, None, (CONSTRUCTION_REFUSALS[suite],)))
    return cases


def check_compiler(directory, runner, run, cases, previous=None):
    observed = {}
    for suffix, packet, expected, refusals in cases:
        label = runner.name + "-" + suffix
        if expected is None:
            status, output = run(runner, packet, label)
            if status not in refusals or output:
                raise ValueError(f"{label} exited {status} and wrote {len(output)} bytes")
        else:
            status = 0
            output = checked_output(run, runner, packet, label)
            program = executable(directory, label, output)
            if run(program, b"", label + "-run") != (expected, b""):
                raise ValueError(f"{label} did not return {expected} silently")
        observed[suffix] = status, output
        if previous is not None and previous[suffix] != observed[suffix]:
            raise ValueError(f"{label} compiler exit or output differs from generation one")
    return observed


def interpreter_input(directory, mode, packet, manifest, report, source_root):
    if manifest.get("closed_set_version") == 2:
        if not manifest.get("source_revision"):
            raise ValueError("an interpreted v2 process deployment requires an immutable source revision")
        source = deployment_constructor(directory, packet, manifest, source_root)
    else:
        source = constructor_source(directory, source_root)
    closure = pack(source_root / "bootstrap/epsilon/interpreter/epsilon_compiler.delta.sources", directory / "evaluator.delta")
    evaluator = closure + (source_root / "bootstrap/epsilon/interpreter.delta").read_bytes()
    envelope = epsilon_request(closure, source, packet)
    report["first_generation"].update(constructor_source_sha256=digest(source),
                                      evaluator_program_sha256=digest(evaluator),
                                      epsilon_request_sha256=digest(envelope))
    return gamma_request(evaluator, envelope) if mode == "direct-delta" else envelope


def first_input(directory, mode, packet, manifest, report, bootstrap_revision=None):
    if mode in ("constructor", "omega"):
        return packet
    if not bootstrap_revision:
        return interpreter_input(directory, mode, packet, manifest, report, ROOT)
    check_revision(ROOT, bootstrap_revision)
    # Product revision and compiler revision are independent. Reproduce the
    # exact historical source closures without changing the active checkout.
    with TemporaryDirectory(dir=directory) as temp:
        root = Path(temp)
        archive = root / "bootstrap.tar"
        with archive.open("wb") as stream:
            subprocess.run(["git", "--no-replace-objects", "-C", ROOT, "archive", bootstrap_revision,
                            "bootstrap/omega", "bootstrap/epsilon/interpreter", "bootstrap/epsilon/interpreter.delta"],
                           stdout=stream, check=True)
        with tarfile.open(archive) as source:
            source.extractall(root, filter="data")
        report["first_generation"]["bootstrap_revision"] = bootstrap_revision
        return interpreter_input(directory, mode, packet, manifest, report, root)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="product.bin captured by construct.py")
    parser.add_argument("first_runner", type=Path, help="first executable, or a verified rebuild directory for --first-route omega")
    parser.add_argument("output", type=Path, help="fresh directory for tapes and evidence")
    reuse = parser.add_mutually_exclusive_group()
    reuse.add_argument("--reuse-tape", type=Path,
                       help="reuse a previous --epsilon-compiler output and its matching input.result.json")
    reuse.add_argument("--reuse-rebuild", type=Path, metavar="DIRECTORY",
                       help="reuse omega-1.tape from a verified native constructor run in this directory")
    parser.add_argument("--deployment-revision", metavar="COMMIT",
                        help="check a v2 packet against this immutable production source revision")
    parser.add_argument("--first-route", choices=("constructor", "epsilon-evaluator", "direct-delta", "omega"),
                        dest="first_mode", default="constructor",
                        help="select a constructor, an interpreter or a previously reproduced Omega compiler")
    parser.add_argument("--bootstrap-revision", metavar="COMMIT",
                        help="assemble interpreted compiler sources from this immutable Git revision")
    parser.add_argument("--compiler-cases", action="append", default=[], choices=CONSTRUCTION_REFUSALS,
                        help="also check this shared source suite on both Omega generations (repeatable)")
    args = parser.parse_args()
    if len(set(args.compiler_cases)) != len(args.compiler_cases):
        parser.error("select each --compiler-cases suite only once")
    if args.bootstrap_revision and args.first_mode in ("constructor", "omega"):
        parser.error("--bootstrap-revision applies only to interpreted source")
    if (args.reuse_tape or args.reuse_rebuild) and args.first_mode != "constructor":
        parser.error("first-generation reuse requires the native constructor route")
    cases = compiler_cases(args.compiler_cases)
    packet = args.input.read_bytes()
    # Reconstruct the selected source tree once to rule out a substitute customer.
    # Every actual compiler invocation below receives the frozen packet.
    if packet.startswith(struct.pack("<II", 0, 2)):
        canonical, manifest = constructor["compiler_input"](with_build_sources=True, revision=args.deployment_revision)
    else:
        if args.deployment_revision:
            parser.error("--deployment-revision requires a v2 deployment")
        canonical, manifest = constructor["compiler_input"]()
    if canonical != packet:
        raise ValueError("input differs from the full product closure in the selected source tree")
    producer = args.first_runner.resolve(strict=True)
    directory = args.output.resolve()
    directory.mkdir(parents=True)
    if args.first_mode == "omega":
        producer, identity = previous_compiler(producer, directory)
    else:
        identity = {"runner_sha256": digest(producer.read_bytes())}
    producer_hash = identity["runner_sha256"]
    report = {"input_sha256": digest(packet), "units": len(manifest["units"]),
              "first_generation": {"route": args.first_mode, **identity},
              "stages": [], "verified": False}
    if args.first_mode == "constructor":
        report["epsilon_compiler_sha256"] = producer_hash
    if args.deployment_revision:
        report["source_revision"] = args.deployment_revision
    report["closed_set_version"] = manifest.get("closed_set_version", 1)
    report["build_units"] = len(manifest.get("build_units", []))
    report["compiler_cases"] = [name for name, *_ in cases]
    run = partial(observe, directory, report)
    try:
        if args.reuse_rebuild:
            prior_bytes = (args.reuse_rebuild / "result.json").read_bytes()
            prior = json.loads(prior_bytes)
            first = (args.reuse_rebuild / "omega-1.tape").read_bytes()
            verify_rebuild(prior, report, first)
            report["reused_rebuild_sha256"] = digest(prior_bytes)
        elif args.reuse_tape:
            first = args.reuse_tape.read_bytes()
            receipt_path = args.input.with_suffix(".result.json")
            receipt_bytes = receipt_path.read_bytes()
            verify_receipt(packet, json.loads(receipt_bytes), first, producer_hash)
            report["reused_epsilon_receipt_sha256"] = digest(receipt_bytes)
        else:
            request = first_input(directory, args.first_mode, packet, manifest, report, args.bootstrap_revision)
            status, observation = run(producer, request, "build-omega-1")
            if report["stages"][-1]["runner_sha256"] != producer_hash:
                raise ValueError("first-generation runner changed after capture")
            if args.first_mode == "omega":
                if status != 0 or not observation:
                    raise ValueError(f"previous Omega exited {status} and wrote {len(observation)} bytes")
                first = observation
            else:
                first, outcome = constructor["construction_observation"](observation, packet, manifest)
                report["stages"][-1].update(outcome)
                if status != 0 or not first or outcome.get("epsilon_exit") != 0:
                    raise ValueError(f"Epsilon construction failed with process exit {status}, guest {outcome}")
        report["first_tape_sha256"] = digest(first)
        previous = first
        observations = None
        for number in (1, 2):
            runner = executable(directory, f"omega-{number}", previous)
            observations = check_compiler(directory, runner, run, cases, observations)
            rebuilt = checked_output(run, runner, packet, f"omega-{number}-self-build")
            if number == 2:
                (directory / "omega-3.tape").write_bytes(rebuilt)
                if rebuilt != previous:
                    raise ValueError("Omega generations two and three differ")
            previous = rebuilt
        if args.reuse_rebuild and prior.get("reproduced_tape_sha256") != digest(previous):
            raise ValueError("reproduced tape differs from the prior rebuild")
        report.update(verified=True, reproduced_tape_sha256=digest(previous))
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        report["failure"] = str(error)
        raise
    finally:
        save_report(directory, report)
    print(f"Omega reproduced {len(previous)} bytes, SHA-256 {digest(previous)}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
