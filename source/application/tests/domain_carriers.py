"""Compare domain-carrier checks in built Rust and Omega CLIs."""
import argparse
import subprocess
import tempfile
from pathlib import Path


REPO = Path(__file__).resolve().parents[3]
CORE = REPO / "samples/cli/facts/core"
DOMAINS = REPO / "tests/fixtures/domains"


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

    for tier, mismatch in (("pass", False), ("fail", True)):
        qualified = DOMAINS / tier / "qualified_scalar_contract"
        check(rust, omega, qualified, mismatch)
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            source = (qualified / "main.omg").read_bytes()
            spelling = b"requires value in u16::Small"
            assert source.count(spelling) == 1
            (directory / "main.omg").write_bytes(source.replace(spelling, b"requires value in Small"))
            check(rust, omega, directory, mismatch)

    check(rust, omega, CORE / "additional_input_domain_mutation" / "local")

    for group in (("projected_record_contract",), ("array_extent_contract", "slice_contract")):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            for name in group:
                for tier in ("pass", "fail"):
                    (directory / "main.omg").write_bytes((DOMAINS / tier / name / "main.omg").read_bytes())
                    check(rust, omega, directory, mismatch=tier == "fail")


if __name__ == "__main__":
    main()
