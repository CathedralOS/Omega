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


    # An identically shaped record projected from the same position still has
    # its own nominal carrier. Check the valid and invalid programs in tandem.
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for carrier in ("Cell", "Other"):
            (directory / "main.omg").write_text(
                "data Cell { value: u32; }\n"
                "data Other { value: u32; }\n"
                f"data Holder {{ item: {carrier}; }}\n"
                "domain Cell::Before requires self.value == 0;\n"
                f"machine overwrite(item: @write {carrier}) requires item in Before "
                "{ item.value = 1; }\n"
                "machine main() { let mutable h: Holder = Holder { item: "
                f"{carrier} {{ value: 0 }} }}; overwrite(@write h.item); }}\n"
            )
            check(rust, omega, directory, mismatch=carrier != "Cell")

    # The array's extent and its element type are part of the carrier.
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for domain, formal, mismatch in (
            ("[u8; 32]", "@mutable [u8; 32]", False),
            ("[u8; 32]", "@mutable [u8; 3]", True),
            ("[u8]", "@[u8]", False),
            ("[u8; 32]", "@[u8]", True),
        ):
            (directory / "main.omg").write_text(
                f"domain {domain}::Ascii; "
                f"machine copy(buffer: {formal}) requires buffer in Ascii {{}} "
                "machine main() {}"
            )
            check(rust, omega, directory, mismatch)


if __name__ == "__main__":
    main()
