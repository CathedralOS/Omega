"""Compare domain-carrier checks in built Rust and Omega CLIs."""
import argparse
import subprocess
import tempfile
from pathlib import Path


CORE = Path(__file__).resolve().parents[3] / "samples/cli/facts/core"


def check(rust, omega, directory, mismatch=False):
    for compiler, diagnostic in (
        (rust, "domain declared on another carrier"),
        (omega, "err=51, stage=lower"),
    ):
        result = subprocess.run(
            [compiler, "--check", "--target", "windows_x86_64", "main.omg"],
            cwd=directory, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=120,
        )
        if result.returncode != int(mismatch) or (mismatch and diagnostic not in result.stderr):
            raise AssertionError(
                f"{compiler} on {directory}: exit {result.returncode}\n{result.stdout}{result.stderr}"
            )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rust", type=Path)
    parser.add_argument("omega", type=Path)
    args = parser.parse_args()
    rust, omega = args.rust.resolve(strict=True), args.omega.resolve(strict=True)

    for fixture, mismatch in (("other_state", False), ("invalid_other_state", True)):
        original = CORE / "domain_carrier_identity" / fixture
        check(rust, omega, original, mismatch)
        # Exercise the carrier-qualified spelling with the same operands.
        source = (original / "main.omg").read_text()
        assert source.count("requires value in Small") == 1
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / "main.omg").write_text(
                source.replace("requires value in Small", "requires value in u16::Small")
            )
            check(rust, omega, directory, mismatch)

    for fixture in ("const_name", "field", "local", "match_join", "other_state", "parameter"):
        check(rust, omega, CORE / "additional_input_domain_mutation" / fixture)


if __name__ == "__main__":
    main()
