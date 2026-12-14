"""Check forwarding of proof-only mathematical applications in clauses."""
import argparse
import os
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]


def host_target():
    if os.name == "nt":
        return "windows_x86_64"
    return "linux_x86_64"


def check(compilers, entry, label, accepted, phrases=()):
    target = host_target()
    for compiler in compilers:
        result = subprocess.run(
            [str(compiler), "--check", "--target", target, str(entry)],
            cwd=ROOT,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=120,
        )
        output = result.stdout + result.stderr
        if accepted and result.returncode != 0:
            raise AssertionError(
                f"{label} ({compiler}): expected accept, got {result.returncode}\n{output}"
            )
        if not accepted and result.returncode == 0:
            raise AssertionError(f"{label} ({compiler}): unexpectedly accepted")
        if not accepted and phrases and not any(p in output for p in phrases):
            raise AssertionError(
                f"{label} ({compiler}): diagnostic did not match {phrases!r}\n{output}"
            )


def run_psi(compilers, entry, label):
    target = host_target()
    for compiler in compilers:
        result = subprocess.run(
            [str(compiler), "run", "--target", target, str(entry)],
            cwd=ROOT,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=120,
        )
        output = result.stdout + result.stderr
        if result.returncode != 0:
            raise AssertionError(
                f"{label} run ({compiler}): expected exit 0, got {result.returncode}\n{output}"
            )


def build_and_run_omega(compiler, entry, directory, label):
    target = host_target()
    suffix = ".exe" if os.name == "nt" else ""
    out = directory / f"out{suffix}"
    result = subprocess.run(
        [str(compiler), "build", "--target", target, "-o", str(out), str(entry)],
        cwd=ROOT,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=120,
    )
    output = result.stdout + result.stderr
    if result.returncode != 0 or not out.exists():
        raise AssertionError(
            f"{label} build ({compiler}): expected exit 0, got {result.returncode}\n{output}"
        )
    run = subprocess.run(
        [str(out)],
        cwd=directory,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=30,
    )
    if run.returncode != 0:
        raise AssertionError(
            f"{label} native exec ({compiler}): expected exit 0, got {run.returncode}\n"
            f"{run.stdout}{run.stderr}"
        )


def make_build_plan(target):
    return (
        "use main.omg as app;\n"
        "machine build(plan: @mutable BuildPlan) {\n"
        '    plan.product = BuildProduct::Application { name: "math_app_forwarding" };\n'
        f"    Build::bind(plan, {target}::ProgramEntry, |app|::entry_start);\n"
        "}\n"
    )


EXTENT_POSITIVE = """use {omega}/language/core/memory/extent.omg;
use {omega}/language/core/numeric/numeric_policy.omg;

machine geometry(base: address, length: u64)
requires |extent|::no_wrap(base, length)
{}

machine forwarded(base: address, length: u64)
requires |extent|::no_wrap(base, length)
{
    geometry(base, length);
}

data Main { hits: i32 in |numeric_policy|::Wrapping; }

machine exercise(main: @mutable Main) { main.hits = (1i32) as + |numeric_policy|::Wrapping; }

machine entry_start() {
    mutable entry_storage: Main;
    exercise(@mutable entry_storage);
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rust", type=Path)
    parser.add_argument("omega", type=Path)
    args = parser.parse_args()
    rust = args.rust.resolve(strict=True)
    omega = args.omega.resolve(strict=True)
    compilers = [rust, omega]
    target = host_target()

    precond_phrases = (
        "cannot prove requires contract",
        "callee requires precondition not proved",
        "precondition not proved",
    )

    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        build_path = directory / "build.omg"
        main_path = directory / "main.omg"
        build_path.write_text(make_build_plan(target), encoding="utf-8")

        # 1. Frozen extent_no_wrap_denotation probe: positive --check, Rust Psi run,
        #    and Omega native build/run, plus negative controls.
        main_path.write_text(EXTENT_POSITIVE, encoding="utf-8")
        check(compilers, main_path, "extent_no_wrap positive", True)
        run_psi([rust], build_path, "extent_no_wrap positive")
        build_and_run_omega(omega, build_path, directory, "extent_no_wrap positive")

        extent_no_premise = EXTENT_POSITIVE.replace(
            "machine forwarded(base: address, length: u64)\nrequires |extent|::no_wrap(base, length)\n",
            "machine forwarded(base: address, length: u64)\n",
        )
        main_path.write_text(extent_no_premise, encoding="utf-8")
        check(
            compilers,
            main_path,
            "extent_no_wrap missing caller premise",
            False,
            precond_phrases,
        )

        # Wrong-typed argument for address parameter and executable-position call must both be refused.
        extent_lit_addr = EXTENT_POSITIVE.replace(
            "machine forwarded(base: address, length: u64)\nrequires |extent|::no_wrap(base, length)\n{\n    geometry(base, length);\n}",
            "machine forwarded(length: u64)\nrequires |extent|::no_wrap(0u64, length)\n{}",
        )
        main_path.write_text(extent_lit_addr, encoding="utf-8")
        check(compilers, main_path, "extent_no_wrap u64 literal for address", False)

        extent_exec = EXTENT_POSITIVE.replace(
            "geometry(base, length);",
            "let _b: bool = |extent|::no_wrap(base, length); geometry(base, length);",
        )
        main_path.write_text(extent_exec, encoding="utf-8")
        check(compilers, main_path, "extent_no_wrap in executable position", False)

        # 2. Local mathematical-let clause forwarding and sound refusal controls.
        cases = [
            (
                "local forwarding through copy bindings",
                "use {omega}/language/core/proof/foundation.omg as proof;\n"
                "let ordered(a: u64, b: u64): |proof|::Strict<0> = embed(a) <= embed(b);\n"
                "machine callee(a: u64, b: u64) requires ordered(a, b) {}\n"
                "machine caller(a: u64, b: u64) requires ordered(a, b) {\n"
                "    let x: u64 = a;\n"
                "    let y: u64 = b;\n"
                "    callee(x, y);\n"
                "}\n"
                "machine entry_start() {}\n",
                True,
                (),
            ),
            (
                "swapped arguments rejected",
                "use {omega}/language/core/proof/foundation.omg as proof;\n"
                "let ordered(a: u64, b: u64): |proof|::Strict<0> = embed(a) <= embed(b);\n"
                "machine callee(a: u64, b: u64) requires ordered(a, b) {}\n"
                "machine caller(a: u64, b: u64) requires ordered(a, b) {\n"
                "    callee(b, a);\n"
                "}\n"
                "machine entry_start() {}\n",
                False,
                precond_phrases,
            ),
            (
                "local overwrite invalidates forwarded premise",
                "use {omega}/language/core/proof/foundation.omg as proof;\n"
                "let ordered(a: u64, b: u64): |proof|::Strict<0> = embed(a) <= embed(b);\n"
                "machine callee(a: u64, b: u64) requires ordered(a, b) {}\n"
                "machine caller(a: u64, b: u64) requires ordered(a, b) && a < 100 {\n"
                "    mutable x: u64 = a;\n"
                "    x = x + 1;\n"
                "    callee(x, b);\n"
                "}\n"
                "machine entry_start() {}\n",
                False,
                precond_phrases,
            ),
            (
                "mutable borrow mutation invalidates forwarded premise",
                "use {omega}/language/core/proof/foundation.omg as proof;\n"
                "let ordered(a: u64, b: u64): |proof|::Strict<0> = embed(a) <= embed(b);\n"
                "machine bump(p: @mutable u64) { $p = 999; }\n"
                "machine callee(a: u64, b: u64) requires ordered(a, b) {}\n"
                "machine caller(a: u64, b: u64) requires ordered(a, b) {\n"
                "    mutable x: u64 = a;\n"
                "    bump(@mutable x);\n"
                "    callee(x, b);\n"
                "}\n"
                "machine entry_start() {}\n",
                False,
                precond_phrases,
            ),
            (
                "branch-only mutation invalidates premise after join",
                "use {omega}/language/core/proof/foundation.omg as proof;\n"
                "let ordered(a: u64, b: u64): |proof|::Strict<0> = embed(a) <= embed(b);\n"
                "machine callee(a: u64, b: u64) requires ordered(a, b) {}\n"
                "machine caller(a: u64, b: u64, flag: bool) requires ordered(a, b) {\n"
                "    mutable x: u64 = a;\n"
                "    match flag { true -> { x = 999; }, false -> {} };\n"
                "    callee(x, b);\n"
                "}\n"
                "machine entry_start() {}\n",
                False,
                precond_phrases,
            ),
            (
                "mismatched local declaration rejected",
                "use {omega}/language/core/proof/foundation.omg as proof;\n"
                "let p(a: u64, b: u64): |proof|::Strict<0> = embed(a) <= embed(b);\n"
                "let q(a: u64, b: u64): |proof|::Strict<0> = embed(a) <= embed(b) + 1;\n"
                "machine callee(a: u64, b: u64) requires p(a, b) {}\n"
                "machine caller(a: u64, b: u64) requires q(a, b) {\n"
                "    callee(a, b);\n"
                "}\n"
                "machine entry_start() {}\n",
                False,
                precond_phrases,
            ),
            (
                "unrelated record field mutation preserves premise",
                "use {omega}/language/core/proof/foundation.omg as proof;\n"
                "data Span [copy] { base: address; length: u64; tag: u64; }\n"
                "let ok(b: address, l: u64): |proof|::Strict<0> = embed(b) + embed(l) <= address::Bound;\n"
                "machine callee(b: address, l: u64) requires ok(b, l) {}\n"
                "machine caller(s: Span) requires ok(s.base, s.length) {\n"
                "    mutable m: Span = s;\n"
                "    m.tag = 9;\n"
                "    callee(m.base, m.length);\n"
                "}\n"
                "machine entry_start() {}\n",
                True,
                (),
            ),
            (
                "argument record field mutation invalidates premise",
                "use {omega}/language/core/proof/foundation.omg as proof;\n"
                "data Span [copy] { base: address; length: u64; tag: u64; }\n"
                "let ok(b: address, l: u64): |proof|::Strict<0> = embed(b) + embed(l) <= address::Bound;\n"
                "machine callee(b: address, l: u64) requires ok(b, l) {}\n"
                "machine caller(s: Span) requires ok(s.base, s.length) {\n"
                "    mutable m: Span = s;\n"
                "    m.length = 2;\n"
                "    callee(m.base, m.length);\n"
                "}\n"
                "machine entry_start() {}\n",
                False,
                precond_phrases,
            ),
        ]

        for label, source, accepted, phrases in cases:
            main_path.write_text(source, encoding="utf-8")
            check(compilers, main_path, label, accepted, phrases)

        # 3. Cross-file imported mathematical declarations with identical names
        #    in distinct modules must NOT alias each other.
        (directory / "left.omg").write_text(
            "use {omega}/language/core/proof/foundation.omg as proof;\n"
            "public let ok(a: u64, b: u64): |proof|::Strict<0> = embed(a) <= embed(b);\n",
            encoding="utf-8",
        )
        (directory / "right.omg").write_text(
            "use {omega}/language/core/proof/foundation.omg as proof;\n"
            "public let ok(a: u64, b: u64): |proof|::Strict<0> = embed(a) <= embed(b) + 1;\n",
            encoding="utf-8",
        )
        main_path.write_text(
            "use left.omg;\n"
            "use right.omg;\n"
            "machine callee(a: u64, b: u64) requires |left|::ok(a, b) {}\n"
            "machine caller(a: u64, b: u64) requires |left|::ok(a, b) { callee(a, b); }\n"
            "machine entry_start() {}\n",
            encoding="utf-8",
        )
        check(compilers, build_path, "cross-file same declaration accepted", True)
        run_psi(compilers, build_path, "cross-file same declaration")

        main_path.write_text(
            "use left.omg;\n"
            "use right.omg;\n"
            "machine callee(a: u64, b: u64) requires |left|::ok(a, b) {}\n"
            "machine caller(a: u64, b: u64) requires |right|::ok(a, b) { callee(a, b); }\n"
            "machine entry_start() {}\n",
            encoding="utf-8",
        )
        check(
            compilers,
            build_path,
            "cross-file different module same name rejected",
            False,
            precond_phrases,
        )

    print("math_app_forwarding: all checks passed")


if __name__ == "__main__":
    main()
