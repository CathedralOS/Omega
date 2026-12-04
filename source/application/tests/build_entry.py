"""Check Build entry selection through a built Omega CLI."""

import argparse
import shutil
import subprocess
import tempfile
from pathlib import Path


FIXTURES = Path(__file__).resolve().parents[3] / "samples/cli/facts/extended/required_output_path"
ENTRY = """use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "example" };
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
}
"""


def check(compiler, directory, diagnostic=None):
    result = subprocess.run(
        [compiler, "--check", "--target", "windows_x86_64", "build.omg"],
        cwd=directory, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=120,
    )
    if result.returncode != int(diagnostic is not None) or (diagnostic and diagnostic not in result.stderr):
        raise AssertionError(f"{directory.name}: exit {result.returncode}\n{result.stdout}{result.stderr}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    compiler = parser.parse_args().compiler.resolve(strict=True)
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        for name, build, diagnostic in (
            ("valid", ENTRY + "machine helper() { machine build(x: u8) {} }\n", None),
            ("ambiguous", ENTRY + "machine build(other: @mutable BuildPlan) {}\n", "multiple free build machines"),
            ("long_valid", ENTRY.replace("\n}\n", "\n" + " " * 9000 + "}\n"), None),
            ("long_ambiguous", ENTRY + " " * 9000 + "machine build(other: @mutable BuildPlan) {}\n", "multiple free build machines"),
            ("extra_parameter", ENTRY.replace("plan: @mutable BuildPlan", "plan: @mutable BuildPlan, other: u8"), "one original BuildPlan parameter"),
            ("default", "machine main() {}\n", None),
        ):
            directory = root / name
            directory.mkdir()
            (directory / "build.omg").write_text(build)
            (directory / "main.omg").write_text("machine main() {}\n")
            check(compiler, directory, diagnostic)

        successor = root / "successor"
        successor.mkdir()
        (successor / "build.omg").write_text(
            'machine build(plan: @mutable BuildPlan) {\n'
            '    plan.product = BuildProduct::InterpretedBuild { entry: "next.omg" };\n}\n'
        )
        (successor / "next.omg").write_text("machine main() {}\n")
        check(compiler, successor, "declares no free build machine")

        for placement in ("local", "other_machine", "target_body"):
            directory = root / placement
            shutil.copytree(FIXTURES / placement, directory, ignore=shutil.ignore_patterns("build"))
            check(compiler, directory)


if __name__ == "__main__":
    main()
