"""Exercise runtime byte-observation primitives in both the Rust and Omega-written CLIs."""
import argparse
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from spec_parity import (
    RUST_ERROR_LOCATION_RE, SOURCE_COMPILER_ERR_RE, detect_host_target, first_error_line, unjudged_refusal,
)


FIXTURE = Path(__file__).resolve().parent / "fixtures" / "byte_observation"
REPO_ROOT = Path(__file__).resolve().parents[3]


def scratch_dir():
    base = REPO_ROOT / "target"
    base.mkdir(exist_ok=True)
    return tempfile.TemporaryDirectory(prefix="byte-obs-", dir=base)


def run_psi(compiler, directory, entry, *options, expected_exit=0):
    result = subprocess.run(
        [str(compiler), "run", "--target", "linux_x86_64", *options, entry],
        cwd=directory,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=120,
    )
    if result.returncode != expected_exit:
        raise AssertionError(
            f"Psi {entry} ({compiler}): expected exit {expected_exit}, got {result.returncode}\n"
            f"{result.stdout}{result.stderr}"
        )
    return result


def check_flipped_witness(rust, omega, directory):
    # Recording a completed Rust Psi run returns success even when the guest traps.
    with tempfile.TemporaryDirectory(dir=directory) as tmp:
        outputs = Path(tmp) / "outputs"
        run_psi(rust, directory, "build.omg", "--outputs", str(outputs))
        termination = outputs / "termination.tsv"
        rows = termination.read_text().splitlines() if termination.is_file() else []
        if rows != ["psi\tcrash\tTrap"]:
            raise AssertionError(f"flipped UTF-8 witness ({rust}): expected crash Trap, got {rows!r}")

    # The Omega-written interpreter reports a guest crash as an interpreter fault.
    result = run_psi(omega, directory, "build.omg", expected_exit=1)
    errors = [line.strip() for line in result.stderr.splitlines() if line.lstrip().startswith("error:")]
    diagnostics = result.stderr + "\n" + result.stdout
    if errors != ["error: run build.omg: psi interpreter faulted"] or unjudged_refusal(diagnostics):
        raise AssertionError(f"flipped UTF-8 witness ({omega}): expected a Psi runtime fault\n{diagnostics}")


def run_psi_roundtrip(omega, directory):
    artifact = directory / "program.psi"
    build = subprocess.run(
        [str(omega), "build", "--target", "linux_x86_64", "--emit-psi", str(artifact), "build.omg"],
        cwd=directory,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=120,
    )
    if build.returncode != 0 or not artifact.is_file():
        raise AssertionError(
            f"emit-psi ({omega}): exit {build.returncode}\n{build.stdout}{build.stderr}"
        )
    run_psi(omega, directory, artifact.name)


def run_native(compiler, directory, target, expected_exit=0):
    # Both compiler binaries can be named omega. Give each build its own output directory.
    build_dir = Path(tempfile.mkdtemp(prefix="native-", dir=directory))
    build = subprocess.run(
        [str(compiler), "build", "--target", target, "--build-dir", str(build_dir), "build.omg"],
        cwd=directory,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=180,
    )
    if build.returncode != 0:
        raise AssertionError(
            f"native build ({compiler}): exit {build.returncode}\n{build.stdout}{build.stderr}"
        )
    if os.name == "nt":
        exes = [p for p in build_dir.iterdir() if p.is_file() and p.suffix.lower() == ".exe"]
    else:
        exes = [
            p for p in build_dir.iterdir()
            if p.is_file() and os.access(p, os.X_OK) and not p.name.startswith(".") and not p.name.endswith(".tsv")
        ]
    if not exes:
        raise AssertionError(f"native build ({compiler}): no executable produced in {build_dir}")
    run = subprocess.run(
        [str(exes[0])],
        cwd=directory,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=60,
    )
    if expected_exit == 0 and run.returncode != 0:
        raise AssertionError(
            f"native run ({compiler}): expected exit 0, got {run.returncode}\n{run.stdout}{run.stderr}"
        )
    if expected_exit != 0 and run.returncode == 0:
        raise AssertionError(
            f"native run ({compiler}): expected non-zero trap exit, got 0"
        )


SCALAR_ARGUMENT_RULE = "argument for a borrowed formal that is not a borrow"
SCALAR_ARGUMENT_LIMIT = "not supported yet: call " + SCALAR_ARGUMENT_RULE


def byte_call_outcome(result, rust_reason, lowering_code):
    primary = first_error_line(result.stderr)
    if result.returncode != 1 or not primary:
        return None
    diagnostics = result.stderr + "\n" + result.stdout
    if "Traceback (most recent call last):" in diagnostics:
        return None

    message = RUST_ERROR_LOCATION_RE.sub("", primary).removeprefix("error:").lstrip()
    if rust_reason == SCALAR_ARGUMENT_RULE and message.startswith(SCALAR_ARGUMENT_LIMIT):
        # Older Rust compilers explicitly declined to judge this argument. Report
        # that limitation only if the compiler reported no other failure.
        rest = diagnostics.replace(primary, "", 1)
        if not first_error_line(rest) and not unjudged_refusal(rest):
            return "checker limitation"
        return None
    if unjudged_refusal(diagnostics):
        return None
    if source := SOURCE_COMPILER_ERR_RE.fullmatch(primary):
        if (source["cmd"], source["path"], source["stage"], int(source["code"])) == (
            "check", "main.omg", "lower", lowering_code
        ):
            return "refused"
    elif message.startswith(rust_reason):
        return "refused"
    return None


def check_rejection_pair(compilers, directory, label, invalid, repaired, rust_reason, lowering_code):
    entry = directory / "main.omg"
    for source, should_pass in ((invalid, False), (repaired, True)):
        entry.write_text(source)
        for compiler in compilers:
            result = subprocess.run(
                [str(compiler), "--check", "--target", "linux_x86_64", entry.name],
                cwd=directory, stdin=subprocess.DEVNULL, capture_output=True,
                text=True, timeout=120,
            )
            output = result.stderr + "\n" + result.stdout
            if should_pass:
                if result.returncode == 0:
                    continue
                expected = "the repaired program to check"
            else:
                outcome = byte_call_outcome(result, rust_reason, lowering_code)
                if outcome == "checker limitation":
                    print(f"{label} ({compiler}): {outcome}: {SCALAR_ARGUMENT_LIMIT}", flush=True)
                if outcome:
                    continue
                expected = f"the byte-call refusal ({rust_reason} or lower {lowering_code})"
            raise AssertionError(f"{label} ({compiler}): expected {expected}, exit {result.returncode}\n{output}")


def check_lookup_and_argument_pairs(compilers, root):
    (root / "other.omg").write_text("public machine unrelated() -> bool { true }\n")
    byte_import = "use {omega}/language/core/byte_observation/byte_observation.omg as bytes;\n"
    view = "machine main() { let a: [u8; 1] = [65]; let _x: bool = "

    def call(alias, member):
        return f"{view}|{alias}|::{member}(@a[..]); }}\n"

    unknown_call = "this call has no visible declaration in its source scope"
    good_utf8 = byte_import + call("bytes", "valid_utf8")
    cases = [
        (
            "unknown core byte_observation name", byte_import + call("bytes", "bogus"),
            good_utf8, unknown_call, 142,
        ),
        (
            "unknown module alias for valid_utf8", call("missing", "valid_utf8"),
            byte_import.replace("as bytes", "as missing") + call("missing", "valid_utf8"),
            unknown_call, 142,
        ),
    ]
    for member in ("valid_utf8", "no_nul"):
        cases.append((
            f"unrelated module alias for {member}", "use other.omg as bytes;\n" + call("bytes", member),
            byte_import + call("bytes", member), unknown_call, 142,
        ))
    scalar = byte_import + "machine main() { let x: u64 = 65; let _b: bool = |bytes|::valid_utf8(x); }\n"
    cases.append((
        "non-slice argument to valid_utf8", scalar, scalar.replace("valid_utf8(x)", 'valid_utf8("A")'),
        SCALAR_ARGUMENT_RULE, 165,
    ))
    for label, invalid, repaired, rust_reason, lowering_code in cases:
        check_rejection_pair(compilers, root, label, invalid, repaired, rust_reason, lowering_code)


def check_literal_proofs(compiler, directory, cases):
    for name, setup, argument, predicate, truth in cases:
        for required in (True, False):
            condition = "result" if required else "!result"
            (directory / "main.omg").write_text(
                "use {omega}/language/core/byte_observation/byte_observation.omg as bytes;\n"
                f"machine proof(value: u8) -> bool ensures {condition} {{ {setup} |bytes|::{predicate}({argument}) }}\n"
                "machine main() { let ignored: bool = proof(65); }\n"
            )
            result = subprocess.run(
                [str(compiler), "--check", "--target", "linux_x86_64", "main.omg"],
                cwd=directory, capture_output=True, text=True, timeout=120,
            )
            output = result.stdout + result.stderr
            accepted = truth is not None and required == truth
            if result.returncode != int(not accepted) or (
                not accepted and "cannot prove ensures" not in output and "postcondition not proved" not in output
            ):
                raise AssertionError(f"{name}, ensures {condition} ({compiler}): exit {result.returncode}\n{output}")


def write_build(directory, target_entry_target):
    (directory / "build.omg").write_text(
        "use main.omg as app;\n\n"
        "machine build(builder: @mutable BuildPlan) {\n"
        '    builder.product = BuildProduct::Application { name: "byte_obs_test" };\n'
        f"    Build::bind(builder, {target_entry_target}::ProgramEntry, |app|::main);\n"
        "}\n"
    )


def comprehensive_program():
    return """use {omega}/language/core/byte_observation/byte_observation.omg as obs;
use {omega}/language/core/byte_observation/byte_observation.omg;
use shadow.omg as fake;

machine check_utf8_cases() -> bool {
    let empty: [u8; 1] = [65];
    let ok_ascii: [u8; 1] = [65];
    let ok_nul: [u8; 1] = [0];
    let ok_2: [u8; 2] = [195, 169];
    let ok_3_min: [u8; 3] = [224, 160, 128];
    let ok_3_euro: [u8; 3] = [226, 130, 172];
    let ok_3_d7ff: [u8; 3] = [237, 159, 191];
    let ok_4_min: [u8; 4] = [240, 144, 128, 128];
    let ok_4_emoji: [u8; 4] = [240, 159, 152, 128];
    let ok_4_max: [u8; 4] = [244, 143, 191, 191];

    let bad_ff: [u8; 1] = [255];
    let bad_cont: [u8; 1] = [128];
    let bad_over2: [u8; 2] = [192, 175];
    let bad_over2b: [u8; 2] = [193, 191];
    let bad_trunc2: [u8; 1] = [195];
    let bad_over3: [u8; 3] = [224, 159, 191];
    let bad_surr_lo: [u8; 3] = [237, 160, 128];
    let bad_surr_hi: [u8; 3] = [237, 191, 191];
    let bad_trunc3: [u8; 2] = [226, 130];
    let bad_over4: [u8; 4] = [240, 143, 191, 191];
    let bad_hi4: [u8; 4] = [244, 144, 128, 128];
    let bad_f5: [u8; 4] = [245, 128, 128, 128];
    let bad_trunc4: [u8; 3] = [240, 159, 152];

    |obs|::valid_utf8(@empty[0..0])
        && |obs|::valid_utf8(@ok_ascii[..])
        && |byte_observation|::valid_utf8(@ok_nul[..])
        && |obs|::valid_utf8(@ok_2[..])
        && |obs|::valid_utf8(@ok_3_min[..])
        && |obs|::valid_utf8(@ok_3_euro[..])
        && |obs|::valid_utf8(@ok_3_d7ff[..])
        && |obs|::valid_utf8(@ok_4_min[..])
        && |obs|::valid_utf8(@ok_4_emoji[..])
        && |obs|::valid_utf8(@ok_4_max[..])
        && !|obs|::valid_utf8(@bad_ff[..])
        && !|obs|::valid_utf8(@bad_cont[..])
        && !|obs|::valid_utf8(@bad_over2[..])
        && !|obs|::valid_utf8(@bad_over2b[..])
        && !|obs|::valid_utf8(@bad_trunc2[..])
        && !|obs|::valid_utf8(@bad_over3[..])
        && !|obs|::valid_utf8(@bad_surr_lo[..])
        && !|obs|::valid_utf8(@bad_surr_hi[..])
        && !|obs|::valid_utf8(@bad_trunc3[..])
        && !|obs|::valid_utf8(@bad_over4[..])
        && !|obs|::valid_utf8(@bad_hi4[..])
        && !|obs|::valid_utf8(@bad_f5[..])
        && !|obs|::valid_utf8(@bad_trunc4[..])
}

machine check_other_preds() -> bool {
    let buf: [u8; 4] = [65, 0, 127, 255];
    let ascii_ok: [u8; 3] = [0, 65, 127];
    let ascii_bad: [u8; 2] = [65, 128];
    let nonul_ok: [u8; 2] = [1, 255];
    let nul_only: [u8; 1] = [0];
    let s_empty: @[u8] = @buf[0..0];
    let s_ascii: @[u8] = @ascii_ok[..];
    let s_nonascii: @[u8] = @ascii_bad[..];
    let s_nonul: @[u8] = @nonul_ok[..];
    let s_hasnul: @[u8] = @buf[0..2];
    let s_one: @[u8] = @buf[0..1];

    |obs|::no_nul(s_empty)
        && |obs|::no_nul(s_nonul)
        && !|obs|::no_nul(@nul_only[..])
        && !|obs|::no_nul(s_hasnul)
        && |obs|::ascii_only(s_empty)
        && |obs|::ascii_only(s_ascii)
        && !|obs|::ascii_only(s_nonascii)
        && !|obs|::ascii_only(@buf[2..4])
        && !|obs|::non_empty(s_empty)
        && |obs|::non_empty(s_one)
        && |obs|::non_empty(@nul_only[..])
        && |obs|::valid_utf8("hello")
        && |obs|::ascii_only("hello")
        && |obs|::no_nul("hello")
        && |obs|::non_empty("hello")
        && !|fake|::valid_utf8(s_one)
}

machine main() crashes? Trap {
    transition check_utf8_cases() && check_other_preds() {
        true -> ok(),
        _ -> bad()
    }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"""


def check_qualified_prefixes(compilers):
    cases = [
        ("ascii_only", "storage", "buffer.used", True),
        ("ascii_only", "storage", "4", True),
        ("no_nul", "storage", "buffer.used", True),
        ("ascii_only", "neighbor", "buffer.used", False),
        ("valid_utf8", "storage", "buffer.used", False),
        ("non_empty", "storage", "buffer.used", False),
    ]
    with scratch_dir() as tmp:
        root = Path(tmp)
        for primitive, field, end, permitted in cases:
            (root / "main.omg").write_text(f"""use {{omega}}/language/core/byte_observation/byte_observation.omg as bytes;
domain [u8; 32]::Policy requires |bytes|::{primitive}(@self[..]);
data Buffer requires used <= 32 {{ storage: [u8; 32] in Policy; neighbor: [u8; 32]; used: u64; }}
machine witness(buffer: @Buffer) -> bool ensures result {{
    let prefix: @[u8] = @(@buffer.{field}{' as -Policy' if field == 'storage' else ''})[..{end}];
    |bytes|::{primitive}(prefix)
}}
machine main() {{}}
""")
            for compiler in compilers:
                result = subprocess.run([compiler, "--check", "--target", "linux_x86_64", "main.omg"],
                                        cwd=root, capture_output=True, text=True, timeout=120)
                output = result.stdout + result.stderr
                if result.returncode != int(not permitted) or (
                    not permitted and "cannot prove ensures" not in output and "postcondition not proved" not in output
                ):
                    raise AssertionError(f"{primitive} on {field}[..{end}] ({compiler}): {result.returncode}\n{output}")


def check_qualified_storage(compilers):
    prelude = """use {omega}/language/core/byte_observation/byte_observation.omg as bytes;
domain [u8; 4]::Text requires |bytes|::ascii_only(@self[..]);
data Owner { text: [u8; 4] in Text; raw: [u8; 4]; }
machine overwrite(raw: @mutable [u8; 4]) { raw[0] = 255; }
"""
    assignments = [
        ('owner.text = "good" as +Text;', True),
        ('owner.text = "good";', False),
        (r'owner.text = "\xFFxyz" as +Text;', False),
        ('owner.text = "abc" as +Text;', False),
        ('owner.raw = "longer";', False),
        ('owner.raw = "abcd";', True),
        ('overwrite(@mutable owner.raw);', True),
        ('overwrite(@mutable owner.text);', False),
        ('overwrite(@mutable owner.text as -Text);', False),
    ]
    loans = [
        ("ensures value in Text", 65, True),
        ("ensures value in Text", 255, False),
        ("", 255, False),
    ]
    subjects = [(body, prelude, permitted) for body, permitted in assignments]
    restore = """machine restore(value: @mutable [u8; 4])
    requires value in Text ensures value in Text { value[0] = 65; }
"""
    subjects.append(("restore(@mutable owner.text as -Text);", prelude + restore, True))
    for guarantee, octet, permitted in loans:
        helper = f"machine fill(value: @mutable [u8; 4] in Text) {guarantee} {{ (value as -Text)[0] = {octet}; }}\n"
        subjects.append(("fill(@mutable owner.text);", prelude + helper, permitted))
    for guarantee, octet, permitted in [("ensures value in Text", 65, True), ("", 255, False)]:
        helper = f"""machine write(value: @mutable [u8; 4] in Text) {guarantee} {{ (value as -Text)[0] = {octet}; }}
machine maybe_write(value: @mutable [u8; 4] in Text, change: bool) ensures value in Text {{
    transition change {{ true -> write(value), _ -> done() }}
    machine done() {{}}
}}
"""
        subjects.append(("maybe_write(@mutable owner.text, true); maybe_write(@mutable owner.text, false);", prelude + helper, permitted))
    with scratch_dir() as tmp:
        root = Path(tmp)
        for body, declarations, permitted in subjects:
            (root / "main.omg").write_text(declarations + "machine assign(owner: @mutable Owner) { " + body + " }\nmachine main() {}\n")
            for compiler in compilers:
                result = subprocess.run([compiler, "--check", "--target", "linux_x86_64", "main.omg"],
                                        cwd=root, capture_output=True, text=True, timeout=120)
                if result.returncode != int(not permitted):
                    raise AssertionError(f"{declarations}{body} ({compiler}): exit {result.returncode}\n{result.stdout}{result.stderr}")


def check_contracts(compilers):
    prelude = """use {omega}/language/core/byte_observation/byte_observation.omg as bytes;
machine consume(view: @[u8]) requires |bytes|::ascii_only(view) {}
machine non_ascii(view: @[u8]) requires !|bytes|::ascii_only(view) {}
"""
    cases = [
        ("forwarded requirement", "requires |bytes|::ascii_only(view)", "consume(view);", True),
        ("successful guard", "", "match |bytes|::ascii_only(view) { true -> { consume(view); }, _ -> {} };", True),
        ("guard proves its negation", "", "match |bytes|::ascii_only(view) { true -> {}, _ -> { non_ascii(view); } };", True),
        ("ignored observation", "", "let ignored: bool = |bytes|::ascii_only(view); consume(view);", False),
        ("false arm", "", "match |bytes|::ascii_only(view) { true -> {}, _ -> { consume(view); } };", False),
        ("unchecked join", "", "match |bytes|::ascii_only(view) { true -> {}, _ -> {} }; consume(view);", False),
        (
            "observation on only one incoming path", "",
            "let allowed: bool = match other.length == 0 { true -> |bytes|::ascii_only(view), _ -> true }; "
            "match allowed { true -> { consume(view); }, _ -> {} };", False,
        ),
        (
            "surviving guard path", "crashes? Trap",
            "match |bytes|::ascii_only(view) { true -> {}, _ -> { crash Trap; } }; consume(view);", True,
        ),
        (
            "refusal path can bypass the guard", "crashes? Trap",
            "match other.length == 0 { true -> { match |bytes|::ascii_only(view) "
            "{ true -> {}, _ -> { crash Trap; } }; }, _ -> {} }; consume(view);", False,
        ),
        ("different view", "requires |bytes|::ascii_only(other)", "consume(view);", False),
        ("justified postcondition", "requires |bytes|::ascii_only(view) ensures |bytes|::ascii_only(view)", "", True),
        ("unjustified postcondition", "ensures |bytes|::ascii_only(view)", "", False),
        ("different predicate", "requires |bytes|::no_nul(view)", "consume(view);", False),
    ]
    with scratch_dir() as tmp:
        directory = Path(tmp)
        for label, clause, body, accepted in cases:
            (directory / "main.omg").write_text(
                prelude + f"machine caller(view: @[u8], other: @[u8]) {clause} {{ {body} }}\n"
            )
            for compiler in compilers:
                run = subprocess.run(
                    [str(compiler), "--check", "--target", "linux_x86_64", "main.omg"],
                    cwd=directory, capture_output=True, text=True, timeout=120,
                )
                output = run.stdout + run.stderr
                messages = ("cannot prove ensures", "ensures postcondition not proved") if clause.startswith("ensures") else (
                    "cannot prove requires", "callee requires precondition not proved",
                )
                if run.returncode != int(not accepted) or (not accepted and not any(msg in output for msg in messages)):
                    raise AssertionError(f"{label} ({compiler}): exit {run.returncode}\n{output}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rust", type=Path)
    parser.add_argument("omega", type=Path)
    args = parser.parse_args()
    rust = args.rust.resolve(strict=True)
    omega = args.omega.resolve(strict=True)
    compilers = [rust, omega]
    native_tgt = detect_host_target()
    check_qualified_prefixes(compilers)
    check_qualified_storage(compilers)
    check_contracts(compilers)

    # 1. Existing UTF-8 witness fixture must exit 0 under both CLIs (Psi + .psi replay).
    for compiler in compilers:
        run_psi(compiler, FIXTURE, "build.omg")
    with scratch_dir() as tmp:
        copy = shutil.copytree(FIXTURE, Path(tmp) / "witness")
        run_psi_roundtrip(omega, copy)
        # Deliberately flip the negative assertion: must trap in Psi under both CLIs.
        main_p = copy / "main.omg"
        main_p.write_text(main_p.read_text().replace("!|bytes|::valid_utf8(b)", "|bytes|::valid_utf8(b)"))
        check_flipped_witness(rust, omega, copy)

    # 2. Comprehensive positive/negative runtime checks for all 4 primitives in Psi and native.
    with scratch_dir() as tmp:
        root = Path(tmp)
        (root / "shadow.omg").write_text("public machine valid_utf8(bytes: @[u8]) -> bool { false }\n")
        (root / "main.omg").write_text(comprehensive_program())

        write_build(root, "linux_x86_64")
        for compiler in compilers:
            run_psi(compiler, root, "build.omg")
        run_psi_roundtrip(omega, root)

        write_build(root, native_tgt)
        for compiler in compilers:
            run_native(compiler, root, native_tgt, expected_exit=0)

    # A predicate with constant input proves its computed Boolean independently of a branch.
    with scratch_dir() as tmp:
        root = Path(tmp)
        literals = [
            ("ascii in a packed literal", "", '"sixteen-ascii-bytes"', "ascii_only", True),
            ("bad continuation", "", r'"a\xff"', "valid_utf8", False),
            ("embedded NUL", "", r'"a\0b"', "no_nul", False),
            ("empty literal", "", '""', "non_empty", False),
        ]
        for compiler in compilers:
            check_literal_proofs(compiler, root, literals)
        array = r'let octets: [u8; 5] = "A\xE2\x82\xAC!";'
        check_literal_proofs(omega, root, [
            ("complete UTF-8 scalar", array, "@octets[1..4]", "valid_utf8", True),
            ("slice through a scalar", array, "@octets[1..3]", "valid_utf8", False),
            ("empty window", array, "@octets[3..3]", "non_empty", False),
            ("overwritten byte", 'mutable octets: [u8; 1] = "A"; octets[0] = 255;', "@octets[..]", "ascii_only", False),
            ("unknown replacement", 'mutable octets: [u8; 1] = "A"; octets[0] = value;', "@octets[..]", "ascii_only", None),
        ])

    # Both returned literals remain live across the second call.
    with scratch_dir() as tmp:
        root = Path(tmp)
        first = "A" * 257
        second = "B" * 257
        (root / "main.omg").write_text(
            f'machine first() -> @[u8] {{ "{first}" }}\n'
            f'machine second() -> @[u8] {{ "{second}" }}\n'
            """machine main() crashes? Trap {
    let a: @[u8] = first();
    let b: @[u8] = second();
    transition a.length == 257 && b.length == 257 {
        true -> { transition a[0] == 65 && b[0] == 66 { true -> {}, _ -> fail() } },
        _ -> fail()
    }
    machine fail() crashes Trap { crash Trap; }
}
"""
        )
        write_build(root, native_tgt)
        for compiler in compilers:
            run_native(compiler, root, native_tgt)

    with scratch_dir() as tmp:
        check_lookup_and_argument_pairs(compilers, Path(tmp))



if __name__ == "__main__":
    main()
