#!/usr/bin/env python3
"""Compile the Epsilon evaluator with the deployed-input budget using seed-built Linux stages."""
import argparse
import json
from itertools import chain
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from compiled import ROOT, delta_request, execute, gamma_program, pack, produce
from conformance.vectors import epsilon_literal_index_cases
from independent.construct import digest
from independent.epsilon.wide_output import compact_construction_support, replace_member
from interpreted.delta.interpreter import checked_evaluator, evaluator_deployment_cases, source_payload_case


def deployment_input_limit():
    config = (ROOT / "bootstrap/delta/interpreter/epsilon_deployment.gamma").read_bytes()
    limits = re.findall(rb"^\(def di_input_limit \(\) Int ([0-9]+)\)$", config, re.MULTILINE)
    if len(limits) != 1:
        raise ValueError("expected one application input extent in the Epsilon deployment profile")
    return int(limits[0])


def deployment_input_gamma(program, limit):
    # Keep the checked Delta subject and its output budget. Only the complete
    # generated application input guard is replaced at this optional edge.
    helper = (ROOT / "bootstrap/delta/compiler/support/construction.gamma").read_bytes()
    if helper not in program:
        helper = compact_construction_support(ROOT / "bootstrap/delta/compiler", helper)
    replacement = replace_member(helper, b"(lt 134217728 (input))", f"(lt {limit} (input))".encode("ascii"))
    return replace_member(program, helper, replacement)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stages", type=Path, help="offline Linux bootstrap directory with Delta and Gamma compilers")
    parser.add_argument("output", type=Path, help="fresh directory for the source, executables and receipt")
    parser.add_argument("--deployment-controls", type=Path, metavar="PREPARED_OR_PACKET", action="append",
                        help="verify both executables on a prepared v2 deployment or its packet bytes (repeatable)")
    args = parser.parse_args()
    work = args.output.resolve()
    work.mkdir(parents=True)
    delta = (args.stages / "program").resolve(strict=True)
    gamma = (args.stages / "gamma-compiler").resolve(strict=True)
    closure, evaluator = checked_evaluator(work)
    support = pack("bootstrap/delta/compiler/support/support.gamma.sources", work / "support.bin")
    request = delta_request(evaluator, support, profile=2)
    original = produce(delta, request, work / "evaluator.gamma", None)

    limit = deployment_input_limit()
    selected = deployment_input_gamma(original, limit)
    (work / "deployed-evaluator.gamma").write_bytes(selected)
    stock, _ = gamma_program("linux", gamma, original, work / "evaluator", None)
    wide, _ = gamma_program("linux", gamma, selected, work / "deployed-evaluator", None)

    report = {"delta_sha256": digest(delta.read_bytes()), "gamma_sha256": digest(gamma.read_bytes()),
              "evaluator_program_sha256": digest(evaluator), "delta_request_sha256": digest(request),
              "evaluator_gamma_sha256": digest(original), "deployed_gamma_sha256": digest(selected),
              "evaluator_sha256": digest(stock.read_bytes()), "deployed_evaluator_sha256": digest(wide.read_bytes())}
    if args.deployment_controls:
        controls = []
        deployments = (evaluator_deployment_cases(closure, path) if path.is_dir() else
                       [source_payload_case(closure, path.read_bytes())] for path in args.deployment_controls)
        cases = chain(chain.from_iterable(deployments), epsilon_literal_index_cases(closure, 586))
        for label, envelope, expected in cases:
            if len(envelope) > limit:
                raise ValueError(f"{label}: request exceeds the selected deployment input budget")
            baseline = (253, b"") if len(envelope) > 134217728 else expected
            if execute(stock, envelope) != baseline or execute(wide, envelope) != expected:
                raise ValueError(f"{label}: compiled Epsilon evaluator observation differs")
            controls.append({"case": label, "input_sha256": digest(envelope), "stdout_sha256": digest(expected[1])})
        report["controls"] = controls
    (work / "result.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
