"""Check source diagnostics at a trait operation's parameter and result."""

import argparse
import subprocess
import tempfile
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    compiler = parser.parse_args().compiler.resolve(strict=True)
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / "main.omg"
        for form in ("act(value: @{})", "act() -> {}"):
            for name in ("Known", "Missing"):
                signature = form.format(name)
                text = (
                    "public data Known {}\n"
                    "public boundary trait Reader {\n"
                    f"    machine {signature} reaches none;\n"
                    "}\nmachine main() {}\n"
                )
                source.write_text(text, encoding="utf-8")
                result = subprocess.run(
                    [compiler, "--check", source.name], cwd=directory,
                    capture_output=True, text=True, stdin=subprocess.DEVNULL, timeout=120,
                )
                expected = int(name == "Missing")
                assert result.returncode == expected, (signature, result.returncode, result.stderr)
                if expected:
                    line = text.splitlines()[2]
                    location = f"main.omg:3:{line.index(name) + 1}"
                    assert name in result.stderr and location in result.stderr, (signature, result.stderr)


if __name__ == "__main__":
    main()
