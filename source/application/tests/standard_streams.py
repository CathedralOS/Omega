"""Build a program with the Omega-written compiler and observe its two output streams."""

import argparse
import os
from pathlib import Path
import platform
import stat
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[3]
SOURCE = """use {omega}/language/core/authority/process_authority.omg as process;
use {system}/console.omg;
use {system}/stderr.omg;

machine main() reaches |process|::StandardOutput + |process|::StandardError {
    |console|::Console::write("out");
    |stderr|::ErrorConsole::write("err");
    lines("-line", "-line");
}

machine lines(output: @[u8], error: @[u8]) reaches |process|::StandardOutput + |process|::StandardError {
    |console|::Console::write_line(output);
    |stderr|::ErrorConsole::write_line(error);
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--target", choices=["linux_x86_64", "windows_x86_64"])
    parser.add_argument("--runner", type=Path, help="optional runner for the emitted executable")
    args = parser.parse_args()
    target = args.target
    if target is None:
        if platform.machine().lower() not in ("x86_64", "amd64") or platform.system() not in ("Windows", "Linux"):
            parser.error("select a target and runner on this host")
        target = "windows_x86_64" if os.name == "nt" else "linux_x86_64"
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        directory = Path(tmp)
        source = directory / "streams.omg"
        source.write_text(SOURCE, encoding="utf-8")
        output = directory / ("streams.exe" if target == "windows_x86_64" else "streams")
        subprocess.run(
            [args.compiler.resolve(), "build", "--target", target, "-o",
             output.relative_to(ROOT), source.relative_to(ROOT)],
            cwd=ROOT, check=True, timeout=60,
        )
        if target == "linux_x86_64" and os.name == "posix":
            output.chmod(output.stat().st_mode | stat.S_IXUSR)
        command = [args.runner.resolve(), output] if args.runner else [output]
        result = subprocess.run(command, cwd=directory, capture_output=True, timeout=15)
        assert (result.returncode, result.stdout, result.stderr) == (0, b"out-line\n", b"err-line\n"), result


if __name__ == "__main__":
    main()
