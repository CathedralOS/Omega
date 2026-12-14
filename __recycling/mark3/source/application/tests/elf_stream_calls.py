"""Check Linux x86-64 native requirements in resident and streamed projects."""

import argparse
import subprocess
import tempfile
from pathlib import Path


BUILD = """use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "native_probe" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
"""
BIND = """    Build::bind_native::<|app|::Distance::absolute>(builder, linux_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::ElfVersioned {
            object: "libc.so.6", symbol: "abs", version: "GLIBC_2.2.5"
        } });
"""
MAIN = """public boundary trait Distance {
    machine absolute(value: i32) -> i32 reaches Distance;
}
machine entry_start() crashes? Trap reaches Distance {
    let seen: i32 = Distance::absolute(-73);
    transition seen == 73 { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"""


def run(directory, args):
    return subprocess.run(
        args, cwd=directory, stdin=subprocess.DEVNULL, capture_output=True, timeout=90
    )


def check(compiler, directory, mode, padding):
    (directory / "main.omg").write_text(MAIN + "\n" * padding)
    target = ["--target", "linux_x86_64"]
    for name, binding in (
        ("absent", ""),
        ("other target", BIND.replace("linux_x86_64", "linux_arm64")),
        ("unknown operation", BIND.replace("::absolute>", "::missing>")),
        ("duplicate", BIND + BIND),
        ("bound", BIND),
    ):
        (directory / "build.omg").write_text(BUILD + binding + "}\n")
        result = run(directory, [compiler, "--check", *target, "build.omg"])
        expected = 0 if name == "bound" else 1
        assert result.returncode == expected, (mode, name, result.returncode, result.stderr)
    result = run(directory, [compiler, "build", "--timings", *target, "-o", mode, "build.omg"])
    assert result.returncode == 0 and f"mode={mode}".encode() in result.stderr, result.stderr
    image = directory / mode
    data = image.read_bytes()
    assert all(value in data for value in (b"libc.so.6\0", b"abs\0", b"GLIBC_2.2.5\0")), mode
    launched = run(directory, [image])
    assert (launched.returncode, launched.stdout, launched.stderr) == (0, b"", b""), launched


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path, help="Omega-written Linux x86-64 compiler")
    compiler = parser.parse_args().compiler.resolve(strict=True)
    for mode, padding in (("direct", 0), ("stream", 300000)):
        with tempfile.TemporaryDirectory() as temp:
            check(compiler, Path(temp), mode, padding)


if __name__ == "__main__":
    main()
