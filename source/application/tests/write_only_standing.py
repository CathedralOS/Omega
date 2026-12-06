"""Check standing data invariants after field stores through `@write` borrows."""
import argparse
import os
import subprocess
import tempfile
from pathlib import Path


def host_target():
    if os.name == "nt":
        return "windows_x86_64"
    return "linux_x86_64"


def check(compilers, directory, entry, label, accepted, phrases=()):
    target = host_target()
    for compiler in compilers:
        result = subprocess.run(
            [str(compiler), "--check", "--target", target, entry],
            cwd=directory,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=120,
        )
        output = result.stdout + result.stderr
        if accepted and result.returncode != 0:
            raise AssertionError(f"{label} ({compiler}): expected accept, got {result.returncode}\n{output}")
        if not accepted and result.returncode == 0:
            raise AssertionError(f"{label} ({compiler}): unexpectedly accepted")
        if not accepted and phrases and not any(p in output for p in phrases):
            raise AssertionError(
                f"{label} ({compiler}): diagnostic did not match {phrases!r}\n{output}"
            )


def run_psi(compilers, directory, entry, label):
    target = host_target()
    for compiler in compilers:
        result = subprocess.run(
            [str(compiler), "run", "--target", target, entry],
            cwd=directory,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=120,
        )
        output = result.stdout + result.stderr
        if result.returncode != 0:
            raise AssertionError(f"{label} run ({compiler}): expected exit 0, got {result.returncode}\n{output}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rust", type=Path)
    parser.add_argument("omega", type=Path)
    args = parser.parse_args()
    compilers = [args.rust.resolve(strict=True), args.omega.resolve(strict=True)]
    repository = Path(__file__).resolve().parents[3]
    write_only = repository / "samples/spec/language/data_where_standing/write_only"
    controls = write_only / "controls"

    invariant_phrases = ("cannot prove that this write preserves invariant",)
    write_only_read_phrases = (
        "cannot read stored contents through write-only access",
        "read through write-only borrow",
    )

    # Core write-only standing data invariant controls.
    for name in ("direct_field", "relational_window"):
        check(compilers, controls / name, "build.omg", f"control {name}", True)
        run_psi(compilers, controls / name, "build.omg", f"control {name}")

    for name in ("invalid_store", "relational_debt"):
        check(compilers, controls / name, "build.omg", f"control {name}", False, invariant_phrases)

    # Explicit user read through @write must stay rejected.
    check(compilers, controls / "forbidden_read", "build.omg", "control forbidden_read", False, write_only_read_phrases)

    # Synthesized controls: explicit body reads, multi-branch windows, and premature handoff.
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)

        cases = [
            (
                "read of just-written field through @write rejected",
                "data Counter [copy] requires self.value <= 60 && self.peer <= 60 { value: i32; peer: i32; }\n"
                "machine fill(counter: @write Counter, replacement: i32) requires replacement <= 60 {\n"
                "    counter.value = replacement;\n"
                "    let leaked: i32 = counter.value;\n"
                "}\n"
                "machine main() {}\n",
                False,
                write_only_read_phrases,
            ),
            (
                "branching restoration window closes on both paths",
                "data Counter [copy] requires self.value <= 60 && self.peer <= 60 { value: i32; peer: i32; }\n"
                "machine fill(counter: @write Counter, flag: bool, replacement: i32) requires replacement <= 60 {\n"
                "    transition flag { true -> left(counter, replacement), false -> right(counter) }\n"
                "    machine left(c: @write Counter, r: i32) requires r <= 60 {\n"
                "        c.value = 61;\n"
                "        c.value = r;\n"
                "    }\n"
                "    machine right(c: @write Counter) {\n"
                "        c.value = 10;\n"
                "    }\n"
                "}\n"
                "machine main() {}\n",
                True,
                (),
            ),
            (
                "one-sided relational write without peer update rejected",
                "data Counter [copy] requires self.value <= 60 && self.value == self.peer { value: i32; peer: i32; }\n"
                "machine fill(counter: @write Counter, flag: bool, replacement: i32) requires replacement <= 60 {\n"
                "    transition flag { true -> bad_branch(counter, replacement), false -> ok_branch() }\n"
                "    machine bad_branch(c: @write Counter, r: i32) requires r <= 60 {\n"
                "        c.value = r;\n"
                "    }\n"
                "    machine ok_branch() {}\n"
                "}\n"
                "machine main() {}\n",
                False,
                invariant_phrases,
            ),
            (
                "premature reborrow before restoring standing invariant rejected",
                "data Counter [copy] requires self.value <= 60 && self.peer <= 60 { value: i32; peer: i32; }\n"
                "machine helper(c: @write Counter) { c.value = 0; }\n"
                "machine fill(counter: @write Counter, replacement: i32) requires replacement <= 60 {\n"
                "    counter.value = 61;\n"
                "    helper(@write $counter);\n"
                "    counter.value = replacement;\n"
                "}\n"
                "machine main() {}\n",
                False,
                invariant_phrases,
            ),
        ]

        for label, source, accepted, phrases in cases:
            (directory / "main.omg").write_text(source)
            check(compilers, directory, "main.omg", label, accepted, phrases)

    print("write_only_standing: all checks passed")


if __name__ == "__main__":
    main()
