"""Compare native and saved Psi results with the frozen localization fixtures."""

import argparse
import csv
import hashlib
import json
from pathlib import Path
import subprocess


DATA = Path(__file__).resolve().parents[1] / "data"


def verify_hash(path, digest):
    contents = path.read_bytes()
    if hashlib.sha256(contents).hexdigest() != digest:
        raise ValueError(f"{path.name} differs from its frozen hash")
    return contents


def fixtures():
    geometry = json.loads((DATA / "oracle_manifest.json").read_text())
    inputs = json.loads(verify_hash(DATA / "cases.json", geometry["cases_sha256"]))
    input_bytes = {row["name"]: row["input"].encode() for row in inputs}
    protocol = json.loads((DATA / "protocol_manifest.json").read_text())
    wide = json.loads((DATA / "wide_bands.oracle.json").read_text())
    cases = {}
    for row in [*geometry["cases"], *protocol["cases"], wide]:
        name = row["name"]
        if name in cases:
            raise ValueError(f"duplicate fixture {name}")
        path = DATA / f"{name}.stdin"
        if "input_sha256" in row:
            stdin = verify_hash(path, row["input_sha256"])
        else:
            stdin = path.read_bytes()
            if stdin != input_bytes[name]:
                raise ValueError(f"{name}: stdin differs from cases.json")
        stdout = verify_hash(DATA / f"{name}.stdout", row["stdout_sha256"])
        cases[name] = (stdin, stdout, row["exit"])
    if cases.keys() != {p.stem for p in DATA.glob("*.stdin")}:
        raise ValueError("the frozen manifests and stdin files cover different cases")
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path)
    parser.add_argument("psi_output", type=Path)
    args = parser.parse_args()
    native = args.native.resolve(strict=True)
    cases = fixtures()
    with (args.psi_output / "results.tsv").open(newline="") as report:
        rows = list(csv.DictReader(report, delimiter="\t"))
    if sorted(row["case"] for row in rows) != sorted(cases):
        raise ValueError("Psi results must cover every frozen case exactly once")
    for row in rows:
        name = row["case"]
        stdin, stdout, status = cases[name]
        result = subprocess.run([native], input=stdin, capture_output=True)
        if (result.returncode, result.stdout, result.stderr) != (status, stdout, b""):
            raise ValueError(f"{name}: native output or exit differs from the frozen result")
        if (row["termination"], row["detail"]) != ("exit", str(status)):
            raise ValueError(f"{name}: expected Psi exit {status}, got {row}")
        psi_stdout = (args.psi_output / f"{name}.stdout").read_bytes()
        psi_stderr = (args.psi_output / f"{name}.stderr").read_bytes()
        if (psi_stdout, psi_stderr) != (stdout, b""):
            raise ValueError(f"{name}: Psi output differs from the frozen result")
    print(f"{len(rows)} localization cases passed on native and Psi")


if __name__ == "__main__":
    main()
