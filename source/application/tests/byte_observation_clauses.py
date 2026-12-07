"""Verify byte-observation clauses over actual views in both Rust and Omega CLIs.

Covers the four SELFHOST-SAMPLE-VERDICTS targets (`text_greeting`, `status_report`,
`utf8_arrival`, and `utf8_literal_views`) plus positive and negative pairs for
literal views, guarded/branched views, local aliases, hereditary vs non-hereditary
subslices, `ascii_only => valid_utf8`, qualified array/slice casts, and
mutable-storage invalidation.
"""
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


def build_and_run_native(compiler, entry, directory, label, expected_exit=0, stdin_text="", expect_substr=None):
    target = host_target()
    suffix = ".exe" if os.name == "nt" else ""
    out_dir = directory / f"native_{label}"
    out_dir.mkdir(parents=True, exist_ok=True)
    result = subprocess.run(
        [str(compiler), "build", "--target", target, "--build-dir", str(out_dir), str(entry)],
        cwd=ROOT,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=180,
    )
    output = result.stdout + result.stderr
    if result.returncode != 0:
        raise AssertionError(
            f"{label} native build ({compiler}): expected exit 0, got {result.returncode}\n{output}"
        )
    if suffix:
        exes = [p for p in out_dir.iterdir() if p.is_file() and p.suffix.lower() == suffix]
    else:
        exes = [
            p for p in out_dir.iterdir()
            if p.is_file() and os.access(p, os.X_OK) and not p.name.startswith(".") and not p.name.endswith(".tsv")
        ]
    if not exes:
        raise AssertionError(f"{label} native build ({compiler}): no executable produced in {out_dir}")
    run = subprocess.run(
        [str(exes[0])],
        cwd=directory,
        input=stdin_text,
        capture_output=True,
        text=True,
        timeout=60,
    )
    if run.returncode != expected_exit:
        raise AssertionError(
            f"{label} native run ({compiler}): expected exit {expected_exit}, got {run.returncode}\n"
            f"{run.stdout}{run.stderr}"
        )
    if expect_substr and expect_substr not in run.stdout:
        raise AssertionError(
            f"{label} native run ({compiler}): expected {expect_substr!r} in stdout\n{run.stdout}"
        )


def make_build_plan(name, target, entry_name="entry_start"):
    return (
        "use main.omg as app;\n"
        "machine build(plan: @mutable BuildPlan) {\n"
        f'    plan.product = BuildProduct::Application {{ name: "{name}" }};\n'
        f"    Build::bind(plan, {target}::ProgramEntry, |app|::{entry_name});\n"
        "}\n"
    )


UTF8_ARRIVAL = """use {omega}/language/core/byte_observation/byte_observation.omg as bytes;

data Main {
    buffer: [u8; 8];
    result: u64;
}

machine exercise(main: @mutable Main) {
    main.buffer[0] = 65;
    main.result = 0;
    let view: @[u8] = @main.buffer[0..1];
    observe(@mutable main.result, view);
}

machine observe(result: @mutable u64, view: @[u8]) {
    transition |bytes|::valid_utf8(view) {
        true -> checked(result, view),
        false -> bad()
    }
    machine checked(result: @mutable u64, view: @[u8])
    requires
        |bytes|::valid_utf8(view)
    {
        $result = view.length;
    }
    machine bad() { }
}

public machine entry_start() crashes? Trap {
    mutable entry_storage: Main;
    exercise(@mutable entry_storage);
    transition entry_storage.result == 1 { true -> passed(), _ -> failed() }
    machine passed() {}
    machine failed() crashes Trap { crash Trap; }
}
"""


UTF8_LITERAL_VIEWS = """use {omega}/language/core/byte_observation/byte_observation.omg as bytes;
use {omega}/language/core/numeric_policy/numeric_policy.omg;

domain [u8]::Utf8
requires
    |bytes|::valid_utf8(@self[..]);

machine classify(text: @[u8] in Utf8) -> u64 in |numeric_policy|::Wrapping {
    transition (text as -Utf8) == "quit" {
        true -> matched(text),
        _ -> other(text)
    }
    machine matched(text: @[u8] in Utf8) -> u64 in |numeric_policy|::Wrapping {
        70u64 as + |numeric_policy|::Wrapping
    }
    machine other(text: @[u8] in Utf8) -> u64 in |numeric_policy|::Wrapping {
        71u64 as + |numeric_policy|::Wrapping
    }
}

data Main {
    hits: i32 in |numeric_policy|::Wrapping;
}

machine exercise(main: @mutable Main) {
    main.hits = (0i32) as + |numeric_policy|::Wrapping;
    let classification: u64 in |numeric_policy|::Wrapping = classify("quit" as +Utf8);
    transition (classification as - |numeric_policy|::Wrapping) == 70 {
        true -> pass(main),
        _ -> fail(main)
    }
    machine pass(main: @mutable Main) { main.hits = (1i32) as + |numeric_policy|::Wrapping; }
    machine fail(main: @mutable Main) { main.hits = (-1i32) as + |numeric_policy|::Wrapping; }
}

public machine entry_start() crashes? Trap {
    mutable entry_storage: Main;
    exercise(@mutable entry_storage);
    transition (entry_storage.hits as - |numeric_policy|::Wrapping) == 1 { true -> passed(), _ -> failed() }
    machine passed() {}
    machine failed() crashes Trap { crash Trap; }
}
"""


PRECOND_PHRASES = (
    "cannot prove requires",
    "callee requires precondition not proved",
)

DOMAIN_PHRASES = (
    "cannot prove",
    "domain predicate",
    "ensures postcondition not proved",
)

BOBS = "use {omega}/language/core/byte_observation/byte_observation.omg as bytes;\n"


def check_cases(compilers, directory):
    cases = [
        # Guarded / branched views & negative twins
        (
            "utf8_arrival unguarded call",
            BOBS
            + "machine observe(result: @mutable u64, view: @[u8]) {\n"
            + "    checked(result, view);\n"
            + "    machine checked(result: @mutable u64, view: @[u8]) requires |bytes|::valid_utf8(view) { $result = view.length; }\n"
            + "}\nmachine main() {}\n",
            False,
            PRECOND_PHRASES,
        ),
        (
            "utf8_arrival false branch",
            BOBS
            + "machine observe(result: @mutable u64, view: @[u8]) {\n"
            + "    transition |bytes|::valid_utf8(view) { true -> bad(), false -> checked(result, view) }\n"
            + "    machine checked(result: @mutable u64, view: @[u8]) requires |bytes|::valid_utf8(view) { $result = view.length; }\n"
            + "    machine bad() {}\n"
            + "}\nmachine main() {}\n",
            False,
            PRECOND_PHRASES,
        ),
        # Local view copy aliases (both directions) & reassignment rejection
        (
            "local view alias after guard on original",
            BOBS
            + "machine checked(view: @[u8]) -> u64 requires |bytes|::valid_utf8(view) { view.length }\n"
            + "machine observe(view: @[u8]) -> u64 {\n"
            + "    let alias: @[u8] = view;\n"
            + "    transition |bytes|::valid_utf8(view) { true -> checked(alias), false -> 0 }\n"
            + "}\nmachine main() {}\n",
            True,
            (),
        ),
        (
            "original view after guard on local alias",
            BOBS
            + "machine checked(view: @[u8]) -> u64 requires |bytes|::valid_utf8(view) { view.length }\n"
            + "machine observe(view: @[u8]) -> u64 {\n"
            + "    let alias: @[u8] = view;\n"
            + "    transition |bytes|::valid_utf8(alias) { true -> checked(view), false -> 0 }\n"
            + "}\nmachine main() {}\n",
            True,
            (),
        ),
        # Logical implications: ascii_only => valid_utf8, never reverse / no_nul / non_empty
        (
            "ascii_only implies valid_utf8",
            BOBS
            + "machine checked(view: @[u8]) -> u64 requires |bytes|::valid_utf8(view) { view.length }\n"
            + "machine observe(view: @[u8]) -> u64 requires |bytes|::ascii_only(view) { checked(view) }\n"
            + "machine main() {}\n",
            True,
            (),
        ),
        (
            "ascii domain cast to utf8 domain",
            BOBS
            + "domain [u8]::Ascii requires |bytes|::ascii_only(@self[..]);\n"
            + "domain [u8]::Utf8 requires |bytes|::valid_utf8(@self[..]);\n"
            + "machine take(s: @[u8] in Utf8) -> u64 { s.length }\n"
            + "machine forward(s: @[u8] in Ascii) -> u64 { take((s as -Ascii) as +Utf8) }\n"
            + "machine main() {}\n",
            True,
            (),
        ),
        (
            "valid_utf8 does not imply ascii_only",
            BOBS
            + "machine need_ascii(v: @[u8]) requires |bytes|::ascii_only(v) {}\n"
            + "machine observe(v: @[u8]) requires |bytes|::valid_utf8(v) { need_ascii(v); }\n"
            + "machine main() {}\n",
            False,
            PRECOND_PHRASES,
        ),
        (
            "ascii_only does not imply no_nul",
            BOBS
            + "machine need_nonul(v: @[u8]) requires |bytes|::no_nul(v) {}\n"
            + "machine observe(v: @[u8]) requires |bytes|::ascii_only(v) { need_nonul(v); }\n"
            + "machine main() {}\n",
            False,
            PRECOND_PHRASES,
        ),
        (
            "ascii_only does not imply non_empty",
            BOBS
            + "machine need_ne(v: @[u8]) requires |bytes|::non_empty(v) {}\n"
            + "machine observe(v: @[u8]) requires |bytes|::ascii_only(v) { need_ne(v); }\n"
            + "machine main() {}\n",
            False,
            PRECOND_PHRASES,
        ),
        # Hereditary vs non-hereditary subslices over byte-view parameters
        (
            "nested subslice preserves ascii_only and implies valid_utf8",
            BOBS
            + "machine checked(view: @[u8]) -> u64 requires |bytes|::valid_utf8(view) { view.length }\n"
            + "machine observe(view: @[u8]) -> u64 requires |bytes|::ascii_only(view) && view.length >= 4 {\n"
            + "    let sub1: @[u8] = @view[1..4];\n"
            + "    let sub2: @[u8] = @sub1[0..2];\n"
            + "    checked(sub2)\n"
            + "}\nmachine main() {}\n",
            True,
            (),
        ),
        (
            "subslice preserves no_nul",
            BOBS
            + "machine checked(view: @[u8]) -> u64 requires |bytes|::no_nul(view) { view.length }\n"
            + "machine observe(view: @[u8]) -> u64 requires |bytes|::no_nul(view) && view.length >= 2 {\n"
            + "    let sub: @[u8] = @view[0..1];\n"
            + "    checked(sub)\n"
            + "}\nmachine main() {}\n",
            True,
            (),
        ),
        (
            "subslice does not preserve valid_utf8",
            BOBS
            + "machine checked(view: @[u8]) -> u64 requires |bytes|::valid_utf8(view) { view.length }\n"
            + "machine observe(view: @[u8]) -> u64 requires |bytes|::valid_utf8(view) && view.length >= 2 {\n"
            + "    let sub: @[u8] = @view[0..1];\n"
            + "    checked(sub)\n"
            + "}\nmachine main() {}\n",
            False,
            PRECOND_PHRASES,
        ),
        (
            "subslice does not preserve non_empty",
            BOBS
            + "machine checked(view: @[u8]) -> u64 requires |bytes|::non_empty(view) { view.length }\n"
            + "machine observe(view: @[u8]) -> u64 requires |bytes|::non_empty(view) && view.length >= 2 {\n"
            + "    let sub: @[u8] = @view[0..1];\n"
            + "    checked(sub)\n"
            + "}\nmachine main() {}\n",
            False,
            PRECOND_PHRASES,
        ),
        # Literal views: valid & invalid UTF-8, ASCII, no_nul, non_empty
        (
            "valid multi-byte utf8 literal",
            BOBS
            + "domain [u8]::Utf8 requires |bytes|::valid_utf8(@self[..]);\n"
            + "machine take(t: @[u8] in Utf8) -> u64 { t.length }\n"
            + 'machine main() { _ = take("\\xE2\\x82\\xAC" as +Utf8); }\n',
            True,
            (),
        ),
        (
            "invalid 0xFF utf8 literal",
            BOBS
            + "domain [u8]::Utf8 requires |bytes|::valid_utf8(@self[..]);\n"
            + "machine take(t: @[u8] in Utf8) -> u64 { t.length }\n"
            + 'machine main() { _ = take("\\xFF" as +Utf8); }\n',
            False,
            DOMAIN_PHRASES,
        ),
        (
            "overlong utf8 literal rejected",
            BOBS
            + "domain [u8]::Utf8 requires |bytes|::valid_utf8(@self[..]);\n"
            + "machine take(t: @[u8] in Utf8) -> u64 { t.length }\n"
            + 'machine main() { _ = take("\\xC0\\xAF" as +Utf8); }\n',
            False,
            DOMAIN_PHRASES,
        ),
        (
            "surrogate utf8 literal rejected",
            BOBS
            + "domain [u8]::Utf8 requires |bytes|::valid_utf8(@self[..]);\n"
            + "machine take(t: @[u8] in Utf8) -> u64 { t.length }\n"
            + 'machine main() { _ = take("\\xED\\xA0\\x80" as +Utf8); }\n',
            False,
            DOMAIN_PHRASES,
        ),
        (
            "non-ascii utf8 literal rejected for Ascii",
            BOBS
            + "domain [u8]::Ascii requires |bytes|::ascii_only(@self[..]);\n"
            + "machine take(t: @[u8] in Ascii) -> u64 { t.length }\n"
            + 'machine main() { _ = take("\\xE2\\x82\\xAC" as +Ascii); }\n',
            False,
            DOMAIN_PHRASES,
        ),
        (
            "non-empty literal accepted for non_empty precondition",
            BOBS
            + "machine take(v: @[u8]) -> u64 requires |bytes|::non_empty(v) { v.length }\n"
            + 'machine main() { _ = take("a"); }\n',
            True,
            (),
        ),
        (
            "empty literal rejected for non_empty precondition",
            BOBS
            + "machine take(v: @[u8]) -> u64 requires |bytes|::non_empty(v) { v.length }\n"
            + 'machine main() { _ = take(""); }\n',
            False,
            PRECOND_PHRASES,
        ),
        (
            "nul literal rejected for NoNul",
            BOBS
            + "domain [u8]::NoNul requires |bytes|::no_nul(@self[..]);\n"
            + "machine take(t: @[u8] in NoNul) -> u64 { t.length }\n"
            + 'machine main() { _ = take("a\\0b" as +NoNul); }\n',
            False,
            DOMAIN_PHRASES,
        ),
        # Qualified fixed-array parameters & mutable-storage invalidation
        (
            "shared qualified array parameter subslice preserves Ascii",
            BOBS
            + "domain [u8; 4]::Ascii requires |bytes|::ascii_only(@self[..]);\n"
            + "domain [u8]::Ascii requires |bytes|::ascii_only(@self[..]);\n"
            + "machine take(s: @[u8] in Ascii) -> u64 { s.length }\n"
            + "machine run(a: @[u8; 4] in Ascii) -> u64 {\n"
            + "    let p: @[u8] = @(a as -Ascii)[0..2];\n"
            + "    take(p as +Ascii)\n"
            + "}\nmachine main() {}\n",
            True,
            (),
        ),
        (
            "mutable qualified array parameter subslice preserves Ascii",
            BOBS
            + "domain [u8; 4]::Ascii requires |bytes|::ascii_only(@self[..]);\n"
            + "domain [u8]::Ascii requires |bytes|::ascii_only(@self[..]);\n"
            + "machine take(s: @[u8] in Ascii) -> u64 { s.length }\n"
            + "machine use_mut(b: @mutable [u8; 4] in Ascii) -> u64 ensures b in Ascii {\n"
            + "    let p: @[u8] = @(b as -Ascii)[0..2];\n"
            + "    take(p as +Ascii)\n"
            + "}\nmachine main() {}\n",
            True,
            (),
        ),
        (
            "mutable qualified array subslice rejected after non-ASCII write",
            BOBS
            + "domain [u8; 4]::Ascii requires |bytes|::ascii_only(@self[..]);\n"
            + "domain [u8]::Ascii requires |bytes|::ascii_only(@self[..]);\n"
            + "machine take(s: @[u8] in Ascii) -> u64 { s.length }\n"
            + "machine use_mut(b: @mutable [u8; 4] in Ascii) -> u64 {\n"
            + "    (b as -Ascii)[0] = 255u8;\n"
            + "    let p: @[u8] = @(b as -Ascii)[0..2];\n"
            + "    take(p as +Ascii)\n"
            + "}\nmachine main() {}\n",
            False,
            DOMAIN_PHRASES,
        ),
        (
            "saved ascii_only verdict survives disjoint write",
            BOBS
            + "machine inspect(v: @[u8]) -> u8 requires |bytes|::ascii_only(v) && v.length >= 1 { v[0] }\n"
            + "machine test_it() -> u8 {\n"
            + "    mutable buf: [u8; 1] = [65u8];\n"
            + "    mutable other: [u8; 1] = [65u8];\n"
            + "    let view: @mutable [u8] = @mutable buf[0..1];\n"
            + "    let saved: bool = |bytes|::ascii_only(view);\n"
            + "    other[0] = 255u8;\n"
            + "    transition saved { true -> inspect(view), false -> 0u8 }\n"
            + "}\nmachine main() { _ = test_it(); }\n",
            True,
            (),
        ),
        (
            "saved ascii_only verdict retired by overlapping write",
            BOBS
            + "machine inspect(v: @[u8]) -> u8 requires |bytes|::ascii_only(v) && v.length >= 1 { v[0] }\n"
            + "machine test_it() -> u8 {\n"
            + "    mutable buf: [u8; 1] = [65u8];\n"
            + "    let view: @mutable [u8] = @mutable buf[0..1];\n"
            + "    let saved: bool = |bytes|::ascii_only(view);\n"
            + "    view[0] = 255u8;\n"
            + "    transition saved { true -> inspect(view), false -> 0u8 }\n"
            + "}\nmachine main() { _ = test_it(); }\n",
            False,
            PRECOND_PHRASES,
        ),
        (
            "saved ascii_only verdict retired by mutable call",
            BOBS
            + "machine scribble(v: @mutable [u8]) requires v.length >= 1 { v[0] = 255u8; }\n"
            + "machine inspect(v: @[u8]) -> u8 requires |bytes|::ascii_only(v) && v.length >= 1 { v[0] }\n"
            + "machine test_it() -> u8 {\n"
            + "    mutable buf: [u8; 1] = [65u8];\n"
            + "    let view: @mutable [u8] = @mutable buf[0..1];\n"
            + "    let saved: bool = |bytes|::ascii_only(view);\n"
            + "    scribble(view);\n"
            + "    transition saved { true -> inspect(view), false -> 0u8 }\n"
            + "}\nmachine main() { _ = test_it(); }\n",
            False,
            PRECOND_PHRASES,
        ),
        (
            "non-ASCII literal rejected for text_greeting name field",
            BOBS
            + "domain [u8; 3]::Ascii requires |bytes|::ascii_only(@self[..]);\n"
            + "data Main { name: [u8; 3] in Ascii; }\n"
            + 'machine f(m: @mutable Main) { m.name = "Ad\\xFF" as +Ascii; }\n'
            + "machine main() {}\n",
            False,
            DOMAIN_PHRASES,
        ),
        (
            "non-ASCII write breaks Ascii ensures on mutable buffer",
            BOBS
            + "domain [u8; 4]::Ascii requires |bytes|::ascii_only(@self[..]);\n"
            + "machine bad(buf: @mutable [u8; 4] in Ascii) ensures buf in Ascii {\n"
            + "    (buf as -Ascii)[0] = 200u8;\n"
            + "}\nmachine main() {}\n",
            False,
            DOMAIN_PHRASES,
        ),
        (
            "nonzero write preserves NoNul ensures",
            BOBS
            + "domain [u8; 4]::NoNul requires |bytes|::no_nul(@self[..]);\n"
            + "machine ok(buf: @mutable [u8; 4] in NoNul) ensures buf in NoNul {\n"
            + "    (buf as -NoNul)[0] = 65u8;\n"
            + "}\nmachine main() {}\n",
            True,
            (),
        ),
        (
            "zero write breaks NoNul ensures",
            BOBS
            + "domain [u8; 4]::NoNul requires |bytes|::no_nul(@self[..]);\n"
            + "machine bad(buf: @mutable [u8; 4] in NoNul) ensures buf in NoNul {\n"
            + "    (buf as -NoNul)[0] = 0u8;\n"
            + "}\nmachine main() {}\n",
            False,
            DOMAIN_PHRASES,
        ),
        (
            "single-byte write breaks Utf8 ensures",
            BOBS
            + "domain [u8; 4]::Utf8 requires |bytes|::valid_utf8(@self[..]);\n"
            + "machine bad(buf: @mutable [u8; 4] in Utf8) ensures buf in Utf8 {\n"
            + "    (buf as -Utf8)[0] = 65u8;\n"
            + "}\nmachine main() {}\n",
            False,
            DOMAIN_PHRASES,
        ),
    ]
    entry = directory / "main.omg"
    for label, source, accepted, phrases in cases:
        entry.write_text(source)
        check(compilers, entry, label, accepted, phrases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rust", type=Path)
    parser.add_argument("omega", type=Path)
    args = parser.parse_args()
    rust = args.rust.resolve(strict=True)
    omega = args.omega.resolve(strict=True)
    compilers = [rust, omega]
    target = host_target()

    # 1. Repository samples: text_greeting and status_report (check + native execution).
    tg = ROOT / "samples" / "programs" / "basics" / "text_greeting" / "build.omg"
    sr = ROOT / "samples" / "programs" / "systems" / "status_report" / "build.omg"
    check(compilers, tg, "text_greeting", True)
    check(compilers, sr, "status_report", True)
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        for idx, compiler in enumerate(compilers):
            build_and_run_native(
                compiler, tg, tmp, f"text_greeting_{idx}",
                expected_exit=70, stdin_text="\n", expect_substr="Hello, Ada!",
            )
            build_and_run_native(
                compiler, sr, tmp, f"status_report_{idx}",
                expected_exit=70, stdin_text="\n", expect_substr="ALERT temp",
            )

    # 2. UTF-8 arrival and literal views probes (check + native execution).
    for probe_name, probe_src in (
        ("utf8_arrival", UTF8_ARRIVAL),
        ("utf8_literal_views", UTF8_LITERAL_VIEWS),
    ):
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            (tmp / "main.omg").write_text(probe_src)
            (tmp / "build.omg").write_text(make_build_plan(probe_name, target))
            check(compilers, tmp / "build.omg", probe_name, True)
            for idx, compiler in enumerate(compilers):
                build_and_run_native(compiler, tmp / "build.omg", tmp, f"{probe_name}_{idx}", expected_exit=0)

    # 3. Positive and negative byte-observation clause pairs.
    with tempfile.TemporaryDirectory() as td:
        check_cases(compilers, Path(td))

    print("byte_observation_clauses.py: all checks passed")


if __name__ == "__main__":
    main()
