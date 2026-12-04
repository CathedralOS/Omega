"""Check the same private-lock programs with both hosted compilers.

Run through mbx exec with the Rust CLI and Omega-written CLI paths, in that order.
"""
import argparse
import csv
import subprocess
import tempfile
from pathlib import Path


FIXTURES = Path(__file__).resolve().parents[3] / "tests/fixtures/synchronization/run"


# Released controls either check or run. Held controls must report a definite deadlock.
GENERATED = {
    "held": "deadlock",
    "flag-helper": "run",
    "held-flag-helper": "deadlock",
    "release-in-flag-helper": "run",
    "prior-helper": "run",
    "held-prior-helper": "deadlock",
    "release-in-prior-helper": "run",
    "repeated": "run",
    "held-after-repeat": "deadlock",
    "many-borrows": "check",
    "held-after-borrows": "deadlock",
    "conditional-release": "check",
    "conditional-held": "deadlock",
    "nested": "run",
    "held-after-nested": "deadlock",
    "release-after-resume": "run",
    "forwarded": "run",
    "held-after-forward": "deadlock",
}


def generate(rust, root, released):
    project = FIXTURES.parent / "authoring/private_atomic_retry/build.omg"
    inputs, outputs = root / "selectors", root / "programs"
    inputs.mkdir()
    selectors = [*GENERATED, "released"]
    for name in selectors:
        (inputs / f"{name}.stdin").write_bytes(name.encode("ascii"))
    subprocess.run(
        [rust, "run", "--inputs", inputs, "--outputs", outputs, project],
        stdin=subprocess.DEVNULL, check=True,
    )
    with (outputs / "results.tsv").open(newline="") as report:
        rows = list(csv.DictReader(report, delimiter="\t"))
    assert sorted(row["case"] for row in rows) == sorted(selectors), rows
    sources = {}
    for row in rows:
        name = row["case"]
        assert (row["termination"], row["detail"]) == ("exit", "0"), (name, row)
        stderr = (outputs / f"{name}.stderr").read_bytes()
        assert not stderr, (name, stderr)
        source = (outputs / f"{name}.stdout").read_bytes()
        assert source, name
        sources[name] = source
    # The other variants edit this same lock protocol. Keep its authored
    # baseline tied to the shared single-worker program used by both CLIs.
    assert sources.pop("released") == released, "generated lock differs from private_atomic_lock/main.omg"
    return sources


def check(rust, omega, directory, source, held):
    (directory / "main.omg").write_bytes(source)
    native = subprocess.run(
        [rust, "--check", "main.omg"], cwd=directory, stdin=subprocess.DEVNULL,
        capture_output=True, text=True, timeout=120,
    )
    if native.returncode != int(held) or (held and "synchronization deadlock" not in native.stderr):
        raise AssertionError(f"Rust CLI exited {native.returncode}\n{native.stdout}{native.stderr}")

    hosted = subprocess.run(
        [omega], cwd=directory, input="check main.omg\n",
        capture_output=True, text=True, timeout=120, check=True,
    )
    lines = hosted.stdout.splitlines()
    if held:
        valid = (
            len(lines) == 1
            and lines[0].startswith("FAIL check main.omg err=234 stage=check ")
            and "synchronization deadlock" in lines[0]
        )
    else:
        valid = lines == ["OK check main.omg"]
    if not valid:
        raise AssertionError(f"Omega-written CLI\n{hosted.stdout}{hosted.stderr}")


def run_single_worker(rust, omega, directory):
    interpreted = subprocess.run(
        [rust, "run", "main.omg"], cwd=directory, stdin=subprocess.DEVNULL,
        capture_output=True, text=True, timeout=120, check=True,
    )
    if "Psi exit 0" not in (interpreted.stdout + interpreted.stderr).splitlines():
        raise AssertionError(f"Rust CLI run\n{interpreted.stdout}{interpreted.stderr}")
    hosted = subprocess.run(
        [omega], cwd=directory, input="run main.omg\n",
        capture_output=True, text=True, timeout=120, check=True,
    )
    if hosted.stdout.splitlines() != ["OK run main.omg exit=0"]:
        raise AssertionError(f"Omega-written CLI run\n{hosted.stdout}{hosted.stderr}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rust", type=Path)
    parser.add_argument("omega", type=Path)
    args = parser.parse_args()
    rust, omega = args.rust.resolve(strict=True), args.omega.resolve(strict=True)
    released = (FIXTURES / "private_atomic_lock/main.omg").read_bytes()
    with tempfile.TemporaryDirectory(prefix="omega-atomic-programs-") as generated:
        programs = generate(rust, Path(generated), released)
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        ordered = (FIXTURES / "sequential_lock_orders/main.omg").read_bytes()
        check(rust, omega, directory, ordered, False)
        run_single_worker(rust, omega, directory)
        check(rust, omega, directory, released, False)
        for name, expected in GENERATED.items():
            check(rust, omega, directory, programs[name], held=expected == "deadlock")
            if expected == "run":
                run_single_worker(rust, omega, directory)
        observed = (FIXTURES / "observed_private_atomic_cells/main.omg").read_bytes()
        check(rust, omega, directory, observed, False)
        run_single_worker(rust, omega, directory)


if __name__ == "__main__":
    main()
