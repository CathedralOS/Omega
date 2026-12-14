"""Check the origin and message of failures in a streamed source project."""
import argparse
import subprocess
import tempfile
from pathlib import Path


def check(compiler, project, body, expected):
    source = f"machine eval(x: u64) -> u64 {{ {body} }}\nmachine entry_start() {{ _ = eval(0); }}\n"
    imports = "".join(f"use chunk{i}.omg;\n" for i in range(10))
    (project / "main.omg").write_text(imports + source)
    commands = [
        (["--check", "--timings", "--target", "linux_x86_64", "build.omg"], "mode=stream", "fail_file=main.omg"),
        (["scan", "build.omg", "--verbose"], "note: scan files_ok=", "scan_fail: main.omg"),
    ]
    for arguments, marker, failure in commands:
        run = subprocess.run(
            [compiler, *arguments], cwd=project, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True, timeout=120,
        )
        assert run.returncode == int(expected is not None), (run.returncode, run.stdout)
        assert marker in run.stdout, run.stdout
        if expected:
            stage, message = expected
            row, = (line for line in run.stdout.splitlines() if failure in line)
            assert f"stage={stage} " in row and f"msg={message}" in row, row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("omega", type=Path)
    compiler = parser.parse_args().omega.resolve(strict=True)
    with tempfile.TemporaryDirectory() as temporary:
        project = Path(temporary)
        # Select streaming while keeping each individual input small.
        for i in range(10):
            (project / f"chunk{i}.omg").write_text(
                f"public machine item_{i}() -> u32 {{ 3 }}\n" + ("//" + "." * 60 + "\n") * 510
            )
        (project / "build.omg").write_text(
            'use main.omg as app;\nmachine build(plan: @mutable BuildPlan) {\n'
            '    plan.product = BuildProduct::Application { name: "diagnostics" };\n'
            '    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::entry_start);\n}\n'
        )
        check(compiler, project, "x", None)
        check(compiler, project, "(x == 0) || false",
              ("lower", "could not lower the expression with the expected type"))
        check(compiler, project,
              "transition x == 0 { true -> { let 7: u64 = 0; x }, _ -> x }",
              ("lower", "could not lower the statement in this block"))
        check(compiler, project, "10u64 / 0u64",
              ("check", "division or remainder by zero not ruled out"))


if __name__ == "__main__":
    main()
