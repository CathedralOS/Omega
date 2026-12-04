#!/usr/bin/env python3
"""Verify closed source-set authored Build validation in the hosted construction
application across native and Psi execution with exact agreement."""
from __future__ import annotations

import argparse
import csv
import subprocess
import tempfile
from pathlib import Path


STATUS_OK = 0
STATUS_CAPACITY = 252
STATUS_MALFORMED = 253


EXPECTED = {
    "valid_authored_build": STATUS_OK,
    "valid_core_default_fallback": STATUS_OK,
    "valid_v1_no_build_sources": STATUS_OK,
    "reject_foreign_build_owner": STATUS_MALFORMED,
    "reject_nested_build_path_selection": STATUS_MALFORMED,
    "reject_non_build_filename_selection": STATUS_MALFORMED,
    "reject_default_when_local_build_exists": STATUS_MALFORMED,
    "reject_default_from_non_core": STATUS_MALFORMED,
    "reject_default_with_duplicate_core": STATUS_MALFORMED,
    "reject_duplicate_build_file_path": STATUS_MALFORMED,
    "reject_parent_traversal_build_path": STATUS_MALFORMED,
    "reject_leading_slash_build_path": STATUS_MALFORMED,
    "reject_backslash_build_path": STATUS_MALFORMED,
    "reject_out_of_order_requester": STATUS_MALFORMED,
    "reject_trailing_bytes": STATUS_MALFORMED,
    "reject_over_capacity_buffer": STATUS_CAPACITY,
}


def generate_inputs(omega: Path, directory: Path, inputs: Path) -> None:
    selectors = directory / "selectors"
    selectors.mkdir()
    for name in EXPECTED:
        (selectors / f"{name}.stdin").write_bytes(name.encode("ascii"))
    outputs = directory / "generated"
    generator = Path(__file__).with_name("authored_packets") / "build.omg"
    subprocess.run([omega, "run", "--inputs", selectors, "--outputs", outputs, generator],
                   stdin=subprocess.DEVNULL, check=True)
    with (outputs / "results.tsv").open(newline="") as report:
        produced = list(csv.DictReader(report, delimiter="\t"))
    assert [row["case"] for row in produced] == sorted(EXPECTED), produced
    for row in produced:
        name = row["case"]
        assert (row["termination"], row["detail"]) == ("exit", "0"), row
        assert not (outputs / f"{name}.stderr").read_bytes(), f"generator stderr for {name}"
        (outputs / f"{name}.stdout").rename(inputs / f"{name}.stdin")


def run_psi_batch(
    omega: Path,
    project_build: Path,
    inputs_dir: Path,
    outputs_dir: Path,
    expected: dict[str, int],
) -> tuple[dict[str, bytes], dict[str, bytes]]:
    subprocess.run(
        [
            str(omega),
            "run",
            "--psi-work-budget",
            "5000000",
            "--inputs",
            str(inputs_dir),
            "--outputs",
            str(outputs_dir),
            str(project_build),
        ],
        stdin=subprocess.DEVNULL,
        check=True,
    )
    with (outputs_dir / "results.tsv").open(newline="") as report:
        rows = list(csv.DictReader(report, delimiter="\t"))
    observed_names = [row["case"] for row in rows]
    assert observed_names == sorted(expected), (observed_names, sorted(expected))

    stdout_by_case: dict[str, bytes] = {}
    stderr_by_case: dict[str, bytes] = {}
    for row in rows:
        name = row["case"]
        status = str(expected[name])
        assert (row["termination"], row["detail"]) == ("exit", status), (
            f"Psi case {name}: expected exit {status}, got {row}"
        )
        stdout_bytes = (outputs_dir / f"{name}.stdout").read_bytes()
        if expected[name] == STATUS_OK:
            assert len(stdout_bytes) > 0, f"Psi case {name} emitted empty tape"
        else:
            assert stdout_bytes == b"", f"Psi case {name} emitted {len(stdout_bytes)} stdout bytes"
        stdout_by_case[name] = stdout_bytes
        stderr_by_case[name] = (outputs_dir / f"{name}.stderr").read_bytes()
    return stdout_by_case, stderr_by_case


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

    omega = args.omega.resolve()
    binary = args.binary.resolve()
    project_build = args.project_build.resolve()

    with tempfile.TemporaryDirectory(prefix="omega-construction-test-") as tmp:
        tmp_path = Path(tmp)
        inputs_dir = tmp_path / "inputs"
        outputs_dir = tmp_path / "psi-outputs"
        inputs_dir.mkdir()
        generate_inputs(omega, tmp_path, inputs_dir)

        psi_stdout, psi_stderr = run_psi_batch(omega, project_build, inputs_dir, outputs_dir, EXPECTED)

        for name, status in EXPECTED.items():
            packet = (inputs_dir / f"{name}.stdin").read_bytes()
            native = subprocess.run([str(binary)], input=packet, capture_output=True)
            assert native.returncode == status, (
                f"Native case {name}: expected exit {status}, got {native.returncode} (stderr={native.stderr!r})"
            )
            if status == STATUS_OK:
                assert len(native.stdout) > 0, f"Native case {name} emitted empty tape"
            else:
                assert native.stdout == b"", (
                    f"Native case {name} emitted {len(native.stdout)} stdout bytes before refusal/stop"
                )
            assert native.stdout == psi_stdout[name], (
                f"Native/Psi stdout mismatch on {name}: native={len(native.stdout)}B vs psi={len(psi_stdout[name])}B"
            )
            assert native.stderr == psi_stderr[name], (
                f"Native/Psi stderr mismatch on {name}: native={native.stderr!r} vs psi={psi_stderr[name]!r}"
            )

    print(f"PASS: all {len(EXPECTED)} closed source-set authored Build cases matched across native and Psi")


if __name__ == "__main__":
    main()
