"""Check Build entry selection through a built Omega CLI."""

import argparse
import shutil
import subprocess
import tempfile
from pathlib import Path


FIXTURES = Path(__file__).resolve().parents[3] / "samples/spec/language/required_output_path"
ENTRY = """use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "example" };
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
}
"""


def check(compiler, directory, diagnostic=None, source="build.omg"):
    result = subprocess.run(
        [compiler, "--check", "--target", "windows_x86_64", source],
        cwd=directory, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=120,
    )
    if result.returncode != int(diagnostic is not None) or (diagnostic and diagnostic not in result.stderr):
        raise AssertionError(f"{directory.name}: exit {result.returncode}\n{result.stdout}{result.stderr}")


def check_source_paths(compiler, root):
    directory = root / "source files"
    directory.mkdir()
    valid = directory / "valid input.omg"
    valid.write_text("machine main() {}\n")
    check(compiler, root, source=str(valid.relative_to(root)))

    invalid = directory / "invalid input.omg"
    invalid.write_text("machine inspect(v: u16) requires v != 0 {} machine main() { inspect(0u16); }\n")
    check(compiler, root, "callee requires precondition not proved", source=str(invalid.relative_to(root)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    compiler = parser.parse_args().compiler.resolve(strict=True)
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        check_source_paths(compiler, root)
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

        named = root / "named"
        named.mkdir()
        (named / "main.omg").write_text("machine main() {}\n")
        (named / "build.omg").write_text("machine build(left: u8, right: u8) {}\n")
        selected = named / "release.omg"
        selected.write_text(ENTRY)
        check(compiler, root, source="named/release.omg")
        selected.write_text("machine main() { machine build(ignored: u8) {} }\n")
        check(compiler, named, source=selected.name)
        selected.write_text("machine main() {}\nmachine build(left: u8, right: u8) {}\n")
        check(compiler, named, "one original BuildPlan parameter", selected.name)
        # The two free declarations fall in different source windows.
        selected.write_text(ENTRY + " " * 240000 + "machine build(other: @mutable BuildPlan) {}\n")
        check(compiler, named, "multiple free build machines", selected.name)
        selected.write_text(" " * 240000 + "machine main() {}\n")
        check(compiler, named, source=selected.name)

        # The apparent Build begins in a line comment opened in the previous window.
        selected.write_text("//" + " " * 240000 + "machine build(left: u8, right: u8) {}\nmachine main() {}\n")
        check(compiler, named, source=selected.name)

        # Only the explicitly selected Build can supply the meter package.
        meter = named / "meter"
        meter.mkdir()
        (meter / "build.omg").write_text(
            'machine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "meter" }; }\n'
        )
        (meter / "reading.omg").write_text("public machine reading() -> u8 { 7 }\n")
        selected.write_text("use {meter}/reading.omg as meter;\nmachine main() { let value: u8 = |meter|::reading(); }\n")
        (named / "build.omg").write_text(
            "use {omega}/build/dependency.omg;\n" + ENTRY.replace("main.omg", "release.omg").replace(
                "    Build::bind", '    _ = Build::dependency(plan, |dependency|::from_source(Source::Path { location: "meter" }));\n    Build::bind'
            )
        )
        check(compiler, named, "unresolved package dependency", selected.name)
        check(compiler, named)

        successor = root / "successor"
        successor.mkdir()
        (successor / "build.omg").write_text(
            'machine build(plan: @mutable BuildPlan) {\n'
            '    plan.product = BuildProduct::InterpretedBuild { entry: "next.omg" };\n}\n'
        )
        (successor / "next.omg").write_text("machine main() {}\n")
        check(compiler, successor, "declares no free build machine")

        required_output = root / "required_output"
        shutil.copytree(FIXTURES / "local", required_output, ignore=shutil.ignore_patterns("build"))
        check(compiler, required_output)
        (required_output / "build.omg").rename(required_output / "publish.omg")
        check(compiler, required_output, source="publish.omg")


if __name__ == "__main__":
    main()
