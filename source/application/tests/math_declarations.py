"""Check mathematical declarations before running or publishing a source product."""
import argparse
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[3]
BUILD = """use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "checked_math" };
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
}
"""
IDENTITY = """use {omega}/language/core/proof/foundation.omg as proof;
public let id(A: |proof|::Type<0>, x: A): A = x;
"""


def check_project(compiler, root, padding):
    (root / "build.omg").write_text(BUILD)
    (root / "manifest").write_text("build.omg\n")

    def run(*args):
        return subprocess.run(
            [compiler, *args], cwd=root, stdin=subprocess.DEVNULL,
            capture_output=True, text=True, timeout=90,
        )

    for body, valid in [("id(A, x)", True), ("A", False)]:
        (root / "main.omg").write_text(
            IDENTITY + padding + f"public let again(A: |proof|::Type<0>, x: A): A = {body};\n"
            + "machine main() {}\n"
        )
        for command in [["--check"], ["build", "-o", "image"]]:
            result = run(*command, "--target", "linux_x86_64", "build.omg")
            assert (result.returncode == 0) == valid, (command, result)
            if not valid:
                assert "math kernel" in result.stderr, result
        if valid:
            subprocess.run([root / "image"], cwd=root, stdin=subprocess.DEVNULL, check=True, timeout=10)
            (root / "image").unlink()
        else:
            assert not (root / "image").exists()
        result = run("batch-check", "manifest")
        expected = "OK check 0" if valid else "FAIL check"
        assert expected in result.stdout, result
        if not padding:
            for command in [["run"], ["--emit-psi", "image.psi"]]:
                result = run(*command, "--target", "linux_x86_64", "build.omg")
                assert (result.returncode == 0) == valid, (command, result)
                if not valid:
                    assert "math kernel" in result.stderr, result
            assert (root / "image.psi").exists() == valid
            (root / "image.psi").unlink(missing_ok=True)


def check_imports(compiler, root, padding):
    (root / "build.omg").write_text(BUILD)
    (root / "helper.omg").write_text("let keep(x: bool): bool = x;\n")
    (root / "unrelated.omg").write_text("public let other(x: bool): bool = x;\n")
    for application, valid in [
        ("|witness|::keep(x)", True),
        ("|decoy|::keep(x)", False),
        ("|witness|::keep(bool)", False),
        ("keep(x)", False),
    ]:
        (root / "main.omg").write_text(
            "use helper.omg as witness;\nuse unrelated.omg as decoy;\n" + padding
            + f"public let chosen(x: bool): bool = {application};\nmachine main() {{}}\n"
        )
        result = subprocess.run(
            [compiler, "--check", "--target", "linux_x86_64", "build.omg"],
            cwd=root, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=90,
        )
        assert (result.returncode == 0) == valid, (application, result)
        if not valid:
            assert "math kernel" in result.stderr, (application, result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    compiler = parser.parse_args().compiler.resolve(strict=True)
    with tempfile.TemporaryDirectory() as working:
        root = Path(working)
        (root / "source").symlink_to(ROOT / "source", target_is_directory=True)
        check_project(compiler, root, "")
        streamed = "// separated declarations\n" * 11000
        check_project(compiler, root, streamed)
        check_imports(compiler, root, "")
        check_imports(compiler, root, streamed)


if __name__ == "__main__":
    main()
