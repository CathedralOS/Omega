"""Run the frozen pump cases on a native build and the Linux x86-64 Psi interpreter."""

import argparse
import csv
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


PROJECT = Path(__file__).resolve().parents[1]


def frozen_cases():
    data = PROJECT / "data"
    digest, filename = (data / "freeze.sha256").read_text().split()
    contents = (data / "expected.json").read_bytes()
    if filename != "expected.json" or hashlib.sha256(contents).hexdigest() != digest:
        raise ValueError("expected.json differs from its frozen digest")
    return json.loads(contents)["cases"]


def check_cases(omega, native, scratch):
    inputs = scratch / "inputs"
    outputs = scratch / "psi"
    inputs.mkdir()
    cases = frozen_cases()
    for index, case in enumerate(cases):
        stdin = case["input"].encode()
        (inputs / f"{index}.stdin").write_bytes(stdin)
        result = subprocess.run([native], input=stdin, capture_output=True, timeout=60)
        if (result.returncode, result.stdout, result.stderr) != (
            case["exit"], case["stdout"].encode(), b"",
        ):
            raise ValueError(f"{case['name']}: native exit {result.returncode}, "
                             f"stdout {result.stdout!r}, stderr {result.stderr!r}")

    subprocess.run(
        [omega, "run", "--target", "linux_x86_64", "--inputs", inputs,
         "--outputs", outputs, PROJECT / "build.omg"],
        cwd=scratch, stdin=subprocess.DEVNULL, check=True,
    )
    with (outputs / "results.tsv").open(newline="") as report:
        rows = list(csv.DictReader(report, delimiter="\t"))
    by_id = {row["case"]: row for row in rows}
    if len(rows) != len(cases) or by_id.keys() != {str(i) for i in range(len(cases))}:
        raise ValueError("Psi did not report each frozen case exactly once")
    for index, case in enumerate(cases):
        row = by_id[str(index)]
        stdout = (outputs / f"{index}.stdout").read_bytes()
        stderr = (outputs / f"{index}.stderr").read_bytes()
        if (row["termination"], row["detail"], stdout, stderr) != (
            "exit", str(case["exit"]), case["stdout"].encode(), b"",
        ):
            raise ValueError(f"{case['name']}: Psi {row}, stdout {stdout!r}, stderr {stderr!r}")
    print(f"{len(cases)} frozen pump cases passed on native and Psi")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path, help="the project's published executable")
    parser.add_argument("--omega", default="omega", help="compiler command or absolute path")
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        check_cases(args.omega, args.native.resolve(strict=True), Path(directory))
