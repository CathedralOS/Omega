#!/usr/bin/env python3
"""Publish a seed-derived Epsilon compiler or its generated application with the deployed input budget."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from compiled import ROOT, delta_request, execute, gamma_program, pack, produce
from independent.construct import digest
from independent.native.linux_image_compiler import DEPLOYMENT_INPUT_LIMIT
from independent.delta.delta_literal_compiler import build_packed_delta
from independent.epsilon.composition import compiler_source, linked_program
from independent.epsilon.deployment_evaluator import deployment_input_gamma, deployment_input_limit


# Only the published application consumes the complete uncompressed packet.
# The Epsilon compiler itself still receives a bounded source literal.
APPLICATION_INPUT_LIMIT = 128 << 20


def compile_controls(stock, deployed, limit):
    console = (ROOT / "tests/bootstrap/independent/epsilon/console.epsilon").read_bytes()
    source = console + b"data Main {console: Console;} machine Main::main(@mutable self) {self.console.exit_process(42);}\n"
    expected = execute(stock, source)
    if expected[0] != 0 or not linked_program(expected[1]):
        raise ValueError("stock Epsilon compiler did not emit a linkable module")
    # Trailing whitespace keeps all declaration coordinates stable.
    invalid = b"\xff"
    rejected = execute(stock, invalid)
    if rejected[0] != 0 or not rejected[1].startswith(b"rejected "):
        raise ValueError("expected an Epsilon source diagnostic")
    for name, prefix, size, normal, selected in [
        ("short compiler source", source, len(source), expected, expected),
        ("padded compiler source", source, (8 << 20) + 1, expected, expected),
        ("exact deployment limit", invalid, limit, rejected, rejected),
        ("over deployment limit", invalid, limit + 1, rejected, (253, b"")),
        ("exact stock limit", invalid, APPLICATION_INPUT_LIMIT, rejected, (253, b"")),
        ("over stock limit", invalid, APPLICATION_INPUT_LIMIT + 1, (253, b""), (253, b"")),
    ]:
        data = prefix.ljust(size, b" ")
        if execute(stock, data) != normal or execute(deployed, data) != selected:
            raise ValueError(f"{name}: compiler or adapter result differs")
        yield {"case": name, "input_bytes": len(data), "deployed_exit": selected[0],
               "deployed_output_sha256": digest(selected[1])}


def check_application(compiler, delta, gamma, support, work):
    console = (ROOT / "tests/bootstrap/independent/epsilon/console.epsilon").read_bytes()
    source = console + b"""data Main { console: Console; }
machine Main::main(@mutable self) {
    let marker: @[u8] = "\\x00abcdefg\\xff";
    self.console.write_byte(marker[0]);
    self.console.write_byte(marker[6]);
    self.console.write_byte(marker[7]);
    self.console.write_byte(marker[8]);
    self.finish(self.console.remaining_input);
}
machine Main::finish(@mutable self, input: @[u8]) {
    transition input.len > 0 {
        true -> self.console.exit_process(input[input.len - 1])
        _ -> self.console.exit_process(0)
    }
}
"""
    status, observation = execute(compiler, source)
    if status:
        raise ValueError(f"application source compiler exited {status}")
    original = produce(delta, delta_request(linked_program(observation), support, profile=2),
                       work / "customer.gamma", None)
    stock, _ = gamma_program("linux", gamma, original, work / "customer-stock", None)
    deployed, _ = gamma_program("linux", gamma, deployment_input_gamma(original, APPLICATION_INPUT_LIMIT),
                                work / "customer-deployed", None)
    for size, byte in [(1, 7), (8 << 20, 42), ((8 << 20) + 1, 19),
                       (deployment_input_limit() + 1, 41), (APPLICATION_INPUT_LIMIT, 23)]:
        data = bytes(size - 1) + bytes([byte])
        expected = (0, bytes([0, byte, 0, 0, 0]) + b"\x00fg\xff")
        if execute(deployed, data) != expected or execute(stock, data) != expected:
            raise ValueError(f"generated Epsilon application did not observe guest byte {size - 1}")
        yield {"input_bytes": size, "guest_exit": byte}
    if execute(deployed, bytes(APPLICATION_INPUT_LIMIT + 1)) != (253, b""):
        raise ValueError("expected over-limit refusal before application output")
    yield {"input_bytes": APPLICATION_INPUT_LIMIT + 1, "deployed_exit": 253}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stages", type=Path, help="offline Linux directory with program and gamma-compiler")
    parser.add_argument("output", type=Path, help="new output directory")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--source", type=Path, help="also compile and link this complete Epsilon source")
    mode.add_argument("--application", type=Path, help="publish this generated profile-2 Gamma application instead")
    parser.add_argument("--full-input", action="store_true",
                        help="use the Linux deployment compiler for a 192 MiB application input")
    parser.add_argument("--compact-ropes", action="store_true",
                        help="build the deployed compiler with packed profile-2 byte trees")
    args = parser.parse_args()
    if args.full_input and not args.application:
        parser.error("--full-input requires --application")
    if args.application and args.compact_ropes:
        parser.error("--compact-ropes selects a compiler build and cannot change an existing --application")
    work = args.output.resolve()
    work.mkdir(parents=True)
    if args.full_input:
        gamma = (args.stages / "gamma-deployment-compiler").resolve(strict=True)
        limit = DEPLOYMENT_INPUT_LIMIT
    else:
        gamma = (args.stages / "gamma-compiler").resolve(strict=True)
        limit = APPLICATION_INPUT_LIMIT if args.application else deployment_input_limit()
    report = {"gamma_compiler_sha256": digest(gamma.read_bytes()), "deployed_input_limit": limit}
    if args.application:
        original = args.application.read_bytes()
    else:
        delta = (args.stages / "program").resolve(strict=True)
        source = compiler_source()
        support = pack("bootstrap/delta/compiler/support/support.gamma.sources", work / "support.bin")
        if args.compact_ropes:
            delta, support, report["packed_delta"] = build_packed_delta(work, gamma, delta, support, compact_ropes=True)
        request = delta_request(source, support, profile=2)
        original = produce(delta, request, work / "compiler.gamma", None)
        report.update(delta_compiler_sha256=digest(delta.read_bytes()), epsilon_compiler_source_sha256=digest(source),
                      delta_request_sha256=digest(request))
    selected = deployment_input_gamma(original, limit)
    (work / "deployed.gamma").write_bytes(selected)
    product, _ = gamma_program("linux", gamma, selected, work / "deployed", None)
    report.update(original_gamma_sha256=digest(original), deployed_gamma_sha256=digest(selected),
                  executable_sha256=digest(product.read_bytes()))
    if not args.application:
        stock, _ = gamma_program("linux", gamma, original, work / "stock", None)
        report["stock_sha256"] = digest(stock.read_bytes())
        report["controls"] = list(compile_controls(stock, product, limit))
        report["application_input_limit"] = APPLICATION_INPUT_LIMIT
        report["application_controls"] = list(check_application(product, delta, gamma, support, work))
    if args.source:
        data = args.source.read_bytes()
        outcome, observation = execute(product, data)
        (work / "module.out").write_bytes(observation)
        report.update(customer_source_sha256=digest(data), customer_source_bytes=len(data), customer_exit=outcome,
                      customer_observation_sha256=digest(observation))
    (work / "result.json").write_text(json.dumps(report, indent=2) + "\n")
    if args.source:
        if outcome:
            raise SystemExit(f"Epsilon compiler exited {outcome}; see result.json")
        try:
            program = linked_program(observation)
        except ValueError as error:
            raise SystemExit(f"Epsilon compiler did not publish a module: {error}; see module.out") from error
        (work / "linked.delta").write_bytes(program)


if __name__ == "__main__":
    main()
