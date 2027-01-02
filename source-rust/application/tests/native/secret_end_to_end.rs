// End-to-end verification of first-class constant-time secret handling (`#30775`,
// owner decision `#30622`, `wiki/spec/language/secret_data.md`,
// `wiki/spec/language/effects.md#declassification`).
//
// Exercises the production `omega` CLI and saved Format 341 Psi across:
// - one generic algorithm parameterized by `const S: Secrecy` covering unsized
//   and sized Booleans, ordinary public loops over secret slices, `select`,
//   erased contracts, released comparison, public callers needing no release,
//   and dependency audit deltas for `Declassification`;
// - negative twins (invalid mutable reclassification, secret address, secret
//   trap, hidden release under `reaches none`, release isolation preserving
//   secrecy of the original operand, and unadmitted foreign contracts);
// - saved Format 341 Psi reopened without source, interpreted and lowered to
//   supported native products (`linux_x86_64`, `linux_arm64`, `macos_arm64`)
//   with `--every-validator`, native execution on host, and fail-closed refusal
//   of unsupported targets (`wasm32_freestanding`).

#[path = "../support/project.rs"]
mod project;

use std::fs;
use std::process::{Command, Stdio};
use terminal_codec::CanonicalTerminalArtifact;
use terminal_psi::{OperationKind, Terminator};

const GENERIC_ALGORITHM_LIBRARY: &str = r#"use {omega}/language/core/secret.omg as secret;

// Generic data-oblivious slice comparison + selection parameterized by `S: Secrecy`.
public machine equal_bytes<const S: |secret|::Secrecy>(
    left: @[|secret|::Classified<u8, S>],
    right: @[|secret|::Classified<u8, S>]
) -> |secret|::Classified<bool, S>
    reaches none
    requires left.length == right.length
{
    let zero_u8: u8 = 0u8;
    let init: |secret|::Classified<u8, S> = zero_u8 as |secret|::Classified<u8, S>;
    step(left, right, 0u64, init) == init

    machine step(
        left: @[|secret|::Classified<u8, S>],
        right: @[|secret|::Classified<u8, S>],
        index: u64,
        acc: |secret|::Classified<u8, S>
    ) -> |secret|::Classified<u8, S>
        reaches none
        requires left.length == right.length
        requires index <= left.length
        terminates by left.length - index
    {
        transition index < left.length {
            true -> advance(left, right, index, acc),
            false -> done(acc)
        }
    }

    machine advance(
        left: @[|secret|::Classified<u8, S>],
        right: @[|secret|::Classified<u8, S>],
        index: u64,
        acc: |secret|::Classified<u8, S>
    ) -> |secret|::Classified<u8, S>
        reaches none
        requires left.length == right.length
        requires index < left.length
        terminates by left.length - index
    {
        let diff: |secret|::Classified<u8, S> = left[index] ^ right[index];
        step(left, right, index + 1u64, acc | diff)
    }

    machine done(acc: |secret|::Classified<u8, S>) -> |secret|::Classified<u8, S>
        reaches none
    {
        acc
    }
}

public machine select_sized_flag<const S: |secret|::Secrecy>(
    left: @[|secret|::Classified<u8, S>],
    right: @[|secret|::Classified<u8, S>],
    when_equal: |secret|::Classified<u32, S>,
    when_diff: |secret|::Classified<u32, S>
) -> |secret|::Classified<u32, S>
    reaches none
    requires left.length == right.length
    ensures result == when_equal || result == when_diff
{
    let eq_unsized: |secret|::Classified<bool, S> = equal_bytes::<S>(left, right);
    let eq_sized: |secret|::Classified<bool8, S> = eq_unsized as |secret|::Classified<bool8, S>;
    |secret|::select(eq_sized, when_equal, when_diff)
}

public machine public_caller(
    a: @[u8],
    b: @[u8],
    when_equal: u32,
    when_diff: u32
) -> u32
    reaches none
    requires a.length == b.length
{
    select_sized_flag::<|secret|::Secrecy::Public>(a, b, when_equal, when_diff)
}

public machine secret_only_caller(
    a: @[u8],
    b: @[u8],
    when_equal: |secret|::Secret<u32>,
    when_diff: |secret|::Secret<u32>
) -> |secret|::Secret<u32>
    reaches none
    requires a.length == b.length
{
    let sa: @[|secret|::Secret<u8>] = a as @[|secret|::Secret<u8>];
    let sb: @[|secret|::Secret<u8>] = b as @[|secret|::Secret<u8>];
    select_sized_flag::<|secret|::Secrecy::Secret>(sa, sb, when_equal, when_diff)
}
"#;

const RELEASING_CALLER_EXTENSION: &str = r#"
public machine secret_releasing_caller(
    a: @[u8],
    b: @[u8],
    when_equal: u32,
    when_diff: u32
) -> u32
    reaches |secret|::Declassification
    requires a.length == b.length
{
    let sa: @[|secret|::Secret<u8>] = a as @[|secret|::Secret<u8>];
    let sb: @[|secret|::Secret<u8>] = b as @[|secret|::Secret<u8>];
    let chosen: |secret|::Secret<u32> = select_sized_flag::<|secret|::Secrecy::Secret>(
        sa,
        sb,
        when_equal as |secret|::Secret<u32>,
        when_diff as |secret|::Secret<u32>,
    );
    |secret|::declassify(chosen)
}
"#;

fn run_omega_with_lib(working_dir: &std::path::Path, args: &[&str]) -> std::process::Output {
    let lib = project::library_root_directory();
    project::omega_with_env(
        working_dir,
        args,
        &[("OMEGA_LIBRARY_ROOT", lib.to_str().unwrap())],
    )
}

#[test]
fn generic_public_and_secret_compare_tests_and_dependency_audit_delta() {
    let main_with_tests = format!(
        r#"{GENERIC_ALGORITHM_LIBRARY}{RELEASING_CALLER_EXTENSION}
public trait SecretE2eTests {{
    machine run()
        reaches |secret|::Declassification
        crashes? Trap;
}}

machine assert_true(cond: bool)
    ensures cond
    crashes? Trap
{{
    transition cond {{
        true -> {{}},
        false -> {{ crash Trap; }}
    }}
}}

machine zero_byte(target: @mutable u8)
    reaches none
{{
    $target = 0u8;
}}

machine zero_bytes(buf: @mutable [u8], remaining: u64)
    requires remaining <= buf.length
    terminates by remaining
    reaches none
{{
    transition remaining > 0u64 {{
        false -> {{}},
        true -> step(buf, remaining)
    }}
    machine step(buf: @mutable [u8], remaining: u64)
        requires remaining > 0u64 && remaining <= buf.length
        terminates by remaining
    {{
        let idx: u64 = remaining - 1u64;
        zero_byte(@mutable buf[idx]);
        zero_bytes(buf, idx)
    }}
}}

public machine test_public_and_secret_parity()
    satisfies SecretE2eTests::run
    reaches |secret|::Declassification
    crashes? Trap
{{
    // Matching public inputs (length 4, fallback words 111/222), differing
    // sensitive inputs (equal vs differing byte 0 vs differing byte 3).
    let a: [u8; 4] = [0x10u8, 0x20u8, 0x30u8, 0x40u8];
    let b_same: [u8; 4] = [0x10u8, 0x20u8, 0x30u8, 0x40u8];
    let b_diff_head: [u8; 4] = [0x99u8, 0x20u8, 0x30u8, 0x40u8];
    let b_diff_tail: [u8; 4] = [0x10u8, 0x20u8, 0x30u8, 0xFFu8];
    assert_true(public_caller(@a[..], @b_same[..], 111u32, 222u32) == 111u32);
    assert_true(public_caller(@a[..], @b_diff_head[..], 111u32, 222u32) == 222u32);
    assert_true(public_caller(@a[..], @b_diff_tail[..], 111u32, 222u32) == 222u32);
    assert_true(secret_releasing_caller(@a[..], @b_same[..], 111u32, 222u32) == 111u32);
    assert_true(secret_releasing_caller(@a[..], @b_diff_head[..], 111u32, 222u32) == 222u32);
    assert_true(secret_releasing_caller(@a[..], @b_diff_tail[..], 111u32, 222u32) == 222u32);
    // Verify `[Secret<u8>; 4]` supports direct element stores and forms a typed
    // `@mutable [Secret<u8>]` element view even when public `[u8; 4]` coexists.
    mutable secret_buf: [|secret|::Secret<u8>; 4];
    secret_buf[1u64] = 0xA5u8 as |secret|::Secret<u8>;
    let sec_view: @mutable [|secret|::Secret<u8>] = @mutable secret_buf[..];
    sec_view[0u64] = 0x5Au8 as |secret|::Secret<u8>;
    assert_true(|secret|::declassify(secret_buf[0u64]) == 0x5Au8);
    assert_true(|secret|::declassify(secret_buf[1u64]) == 0xA5u8);
    // Verify `@mutable u8` borrowed byte-element calls coexist with `@[Secret<u8>]`
    // in the same module without triggering primitive-carrier ambiguity in target lowering.
    mutable scratch: [u8; 4] = [0x11u8, 0x22u8, 0x33u8, 0x44u8];
    zero_bytes(@mutable scratch[..], 4u64);
    assert_true(scratch[0u64] == 0u8 && scratch[3u64] == 0u8);
}}
"#
    );

    let pkg_dir = project::stage(
        "secret-e2e-generic",
        &[
            (
                "build.omg",
                r#"use {omega}/language/core/hardware/aarch64.omg as arm;
use main.omg as main;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "secret_e2e" };
    builder.cpu_features.linux_arm64[0] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Dit,
        policy: CpuFeaturePolicy::Guaranteed
    };
    builder.cpu_features.linux_arm64[1] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Sb,
        policy: CpuFeaturePolicy::Guaranteed
    };
    builder.cpu_features.macos_arm64[0] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Dit,
        policy: CpuFeaturePolicy::Guaranteed
    };
    builder.cpu_features.macos_arm64[1] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Sb,
        policy: CpuFeaturePolicy::Guaranteed
    };
    _ = builder.tests.group::<|main|::SecretE2eTests::run>();
}
"#,
            ),
            ("main.omg", &main_with_tests),
        ],
    );

    // 1. Source check passes cleanly.
    let check_out = run_omega_with_lib(pkg_dir.path(), &["--check", "build.omg"]);
    assert!(
        check_out.status.success(),
        "omega --check failed:\n{}",
        project::combined_output(&check_out)
    );

    // 2. Compare-tests executes both the Psi interpreter and compiled native
    // host executable on identical public inputs and differing secret inputs.
    let compare_out = run_omega_with_lib(
        pkg_dir.path(),
        &["build", "--offline", "--compare-tests", "build.omg"],
    );
    let compare_text = project::combined_output(&compare_out);
    assert!(
        compare_out.status.success(),
        "omega build --compare-tests failed:\n{compare_text}"
    );
    assert!(
        compare_text.contains("passed on Psi interpreter, native; native/Psi comparison agrees"),
        "expected interpreter/native agreement, got:\n{compare_text}"
    );

    // 3. Dependency audit delta: v1 (public + pure secret, zero declassify) vs
    // v2 (adds `secret_releasing_caller` reaching Core `Declassification`).
    let audit_build = r#"use {omega}/language/core/secret.omg as secret;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "secret_audit_pkg" };
    Build::audit_service::<|secret|::Declassification>(builder);
}
"#;
    let v1_dir = project::stage(
        "secret-e2e-audit-v1",
        &[
            ("build.omg", audit_build),
            ("main.omg", GENERIC_ALGORITHM_LIBRARY),
        ],
    );
    let v1_audit = run_omega_with_lib(
        v1_dir.path(),
        &[
            "packages",
            "audit",
            "--target",
            "linux_x86_64",
            "--details",
            "--offline",
        ],
    );
    let v1_stdout = String::from_utf8_lossy(&v1_audit.stdout);
    assert_eq!(
        v1_audit.status.code(),
        Some(3),
        "v1 with registered audit_service should complete analysis:\n{v1_stdout}{}",
        String::from_utf8_lossy(&v1_audit.stderr)
    );
    assert!(
        v1_stdout.contains("  dangerous-authority 0 ("),
        "v1 without declassify must have zero dangerous-authority findings:\n{v1_stdout}"
    );
    for callable in [
        "equal_bytes",
        "select_sized_flag",
        "public_caller",
        "secret_only_caller",
    ] {
        let heading =
            format!(r#"  callable "secret_audit_pkg"::"main.omg::{callable}" role Public"#);
        let section = v1_stdout
            .split_once(&heading)
            .unwrap_or_else(|| panic!("missing callable `{callable}` in v1 audit:\n{v1_stdout}"))
            .1;
        let next_row = section.split("\n  callable ").next().unwrap();
        assert!(
            next_row.contains("checked-reach []"),
            "expected empty checked-reach for `{callable}` in v1, got:\n{next_row}"
        );
    }

    let v2_source = format!("{GENERIC_ALGORITHM_LIBRARY}{RELEASING_CALLER_EXTENSION}");
    let v2_dir = project::stage(
        "secret-e2e-audit-v2",
        &[("build.omg", audit_build), ("main.omg", &v2_source)],
    );
    let v2_audit = run_omega_with_lib(
        v2_dir.path(),
        &[
            "packages",
            "audit",
            "--target",
            "linux_x86_64",
            "--details",
            "--offline",
        ],
    );
    let v2_stdout = String::from_utf8_lossy(&v2_audit.stdout);
    assert_eq!(
        v2_audit.status.code(),
        Some(3),
        "v2 adding declassify must trigger Declassification audit finding (exit 3):\n{v2_stdout}{}",
        String::from_utf8_lossy(&v2_audit.stderr)
    );
    assert!(
        v2_stdout.contains("ConsumerAudit") && v2_stdout.contains(r#"::"Declassification""#),
        "expected ConsumerAudit finding for authentic Core Declassification in v2:\n{v2_stdout}"
    );
    let release_section = v2_stdout
        .split_once(
            r#"  callable "secret_audit_pkg"::"main.omg::secret_releasing_caller" role Public"#,
        )
        .expect("missing secret_releasing_caller in v2 audit")
        .1
        .split("\n  callable ")
        .next()
        .unwrap();
    assert!(
        release_section.contains(r#"::"Declassification""#),
        "expected secret_releasing_caller to publish Declassification reach:\n{release_section}"
    );
    let public_section = v2_stdout
        .split_once(r#"  callable "secret_audit_pkg"::"main.omg::public_caller" role Public"#)
        .expect("missing public_caller in v2 audit")
        .1
        .split("\n  callable ")
        .next()
        .unwrap();
    assert!(
        public_section.contains("checked-reach []"),
        "public_caller must still require zero Declassification reach:\n{public_section}"
    );
}

#[test]
fn negative_twins_and_release_isolation_fail_closed() {
    let build_pkg = r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "secret_neg" };
}
"#;

    let cases: &[(&str, &str)] = &[
        (
            "invalid mutable public-to-secret reclassification",
            r#"use {omega}/language/core/secret.omg as secret;
public machine bad_mut_reclassify(buf: @mutable [u8]) -> @mutable [|secret|::Secret<u8>] {
    buf as @mutable [|secret|::Secret<u8>]
}
"#,
        ),
        (
            "invalid mutable secret-to-public reclassification",
            r#"use {omega}/language/core/secret.omg as secret;
public machine bad_mut_declassify(buf: @mutable [|secret|::Secret<u8>]) -> @mutable [u8] {
    buf as @mutable [u8]
}
"#,
        ),
        (
            "secret address indexing",
            r#"use {omega}/language/core/secret.omg as secret;
public machine bad_secret_index(table: @[u8; 4], idx: |secret|::Secret<u64>) -> u8 {
    table[idx]
}
"#,
        ),
        (
            "secret trapping division",
            r#"use {omega}/language/core/secret.omg as secret;
public machine bad_secret_div(a: |secret|::Secret<u32>, b: |secret|::Secret<u32>) -> |secret|::Secret<u32> {
    a / b
}
"#,
        ),
        (
            "secret trapping exact addition",
            r#"use {omega}/language/core/secret.omg as secret;
public machine bad_secret_exact_add(a: |secret|::Secret<u32>, b: |secret|::Secret<u32>) -> |secret|::Secret<u32> {
    a + b
}
"#,
        ),
        (
            "hidden release under reaches none",
            r#"use {omega}/language/core/secret.omg as secret;
machine helper(x: |secret|::Secret<u32>) -> u32 {
    |secret|::declassify(x)
}
public machine hidden_release(x: |secret|::Secret<u32>) -> u32
    reaches none
{
    helper(x)
}
"#,
        ),
        (
            "valid release must not expose original secret operand",
            r#"use {omega}/language/core/secret.omg as secret;
public machine release_does_not_leak_source(
    x: |secret|::Secret<u32>,
    mask: |secret|::Secret<u32>
) -> u32
    reaches |secret|::Declassification
{
    let released: u32 = |secret|::declassify(x ^ mask);
    let _check: u32 = match released == 0u32 {
        true -> 1u32,
        false -> 2u32,
    };
    // Original operand `x` remains Secret and cannot control a branch.
    transition x == (0u32 as |secret|::Secret<u32>) {
        true -> 10u32,
        false -> 20u32,
    }
}
"#,
        ),
        (
            "unadmitted foreign boundary taking secret scalar",
            r#"use {omega}/language/core/secret.omg as secret;
public boundary trait OpaqueCrypto {
    machine raw_mix(x: |secret|::Secret<u32>) -> |secret|::Secret<u32>;
}
public machine call_opaque(x: |secret|::Secret<u32>) -> |secret|::Secret<u32> {
    OpaqueCrypto::raw_mix(x)
}
"#,
        ),
    ];

    for (label, source) in cases {
        let dir = project::stage(
            "secret-e2e-neg",
            &[("build.omg", build_pkg), ("main.omg", source)],
        );
        let out = run_omega_with_lib(dir.path(), &["--check", "build.omg"]);
        assert!(
            !out.status.success(),
            "expected fail-closed refusal for `{label}`, but omega --check succeeded:\n{}",
            project::combined_output(&out)
        );
    }

    // Positive control for release isolation: releasing a derived value and
    // branching ONLY on the released public copy succeeds cleanly.
    let positive_release = r#"use {omega}/language/core/secret.omg as secret;
public machine release_copy_branch_ok(
    x: |secret|::Secret<u32>,
    mask: |secret|::Secret<u32>
) -> u32
    reaches |secret|::Declassification
{
    let released: u32 = |secret|::declassify(x ^ mask);
    transition released == 0u32 {
        true -> 1u32,
        false -> 2u32,
    }
}
"#;
    let pos_dir = project::stage(
        "secret-e2e-release-pos",
        &[("build.omg", build_pkg), ("main.omg", positive_release)],
    );
    let pos_out = run_omega_with_lib(pos_dir.path(), &["--check", "build.omg"]);
    assert!(
        pos_out.status.success(),
        "expected positive release-isolation twin to pass:\n{}",
        project::combined_output(&pos_out)
    );
}

#[test]
fn saved_psi_and_cross_target_native_products_with_validators_and_refusals() {
    let app_main = format!(
        r#"{GENERIC_ALGORITHM_LIBRARY}{RELEASING_CALLER_EXTENSION}
public machine main()
    reaches |secret|::Declassification
    crashes? Trap
{{
    let a: [u8; 4] = [0x11u8, 0x22u8, 0x33u8, 0x44u8];
    let b_same: [u8; 4] = [0x11u8, 0x22u8, 0x33u8, 0x44u8];
    let b_diff: [u8; 4] = [0x11u8, 0x22u8, 0x99u8, 0x44u8];
    let pub_eq: u32 = public_caller(@a[..], @b_same[..], 101u32, 202u32);
    let pub_ne: u32 = public_caller(@a[..], @b_diff[..], 101u32, 202u32);
    let sec_eq: u32 = secret_releasing_caller(@a[..], @b_same[..], 101u32, 202u32);
    let sec_ne: u32 = secret_releasing_caller(@a[..], @b_diff[..], 101u32, 202u32);
    transition pub_eq == 101u32 && pub_ne == 202u32 && sec_eq == 101u32 && sec_ne == 202u32 {{
        true -> {{}},
        false -> {{ crash Trap; }}
    }}
}}
"#
    );
    let app_build = r#"use {omega}/language/core/hardware/aarch64.omg as arm;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "secret_app" };
    builder.cpu_features.linux_arm64[0] = CpuFeatureSetting::<|arm|::Feature>::Set { feature: |arm|::Feature::Dit, policy: CpuFeaturePolicy::Guaranteed };
    builder.cpu_features.linux_arm64[1] = CpuFeatureSetting::<|arm|::Feature>::Set { feature: |arm|::Feature::Sb, policy: CpuFeaturePolicy::Guaranteed };
    builder.cpu_features.macos_arm64[0] = CpuFeatureSetting::<|arm|::Feature>::Set { feature: |arm|::Feature::Dit, policy: CpuFeaturePolicy::Guaranteed };
    builder.cpu_features.macos_arm64[1] = CpuFeatureSetting::<|arm|::Feature>::Set { feature: |arm|::Feature::Sb, policy: CpuFeaturePolicy::Guaranteed };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, wasm32_freestanding::ProgramEntry, |app|::main);
}
"#;

    let app_dir = project::stage(
        "secret-e2e-app",
        &[("build.omg", app_build), ("main.omg", &app_main)],
    );

    // 1. Supported DIT/DOIT native targets build cleanly with --every-validator
    // and emit byte-for-byte identical binaries compared to ordinary builds.
    for target in ["linux_x86_64", "linux_arm64", "macos_arm64"] {
        let norm_dir = format!("out_norm_{target}");
        let norm_out = run_omega_with_lib(
            app_dir.path(),
            &[
                "build",
                "--offline",
                "--target",
                target,
                "--build-dir",
                &norm_dir,
                "build.omg",
            ],
        );
        let norm_text = project::combined_output(&norm_out);
        assert!(
            norm_out.status.success(),
            "expected ordinary native build to pass for `{target}`, got:\n{norm_text}"
        );

        let out_dir = format!("out_{target}");
        let build_out = run_omega_with_lib(
            app_dir.path(),
            &[
                "build",
                "--offline",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                &out_dir,
                "build.omg",
            ],
        );
        let text = project::combined_output(&build_out);
        assert!(
            build_out.status.success(),
            "expected native build + --every-validator to pass for `{target}`, got:\n{text}"
        );
        assert!(
            text.contains("TargetOperationCorrespondence")
                && text.contains("FixedFrameCorrespondence")
                && text.contains("FactTransportAccounting"),
            "expected full stage validator roster for `{target}`, got:\n{text}"
        );
        let norm_bytes = fs::read(app_dir.path().join(&norm_dir).join("secret_app")).unwrap();
        let val_bytes = fs::read(app_dir.path().join(&out_dir).join("secret_app")).unwrap();
        assert_eq!(
            norm_bytes, val_bytes,
            "ordinary and --every-validator native builds must be byte-for-byte identical for secret program on `{target}`"
        );
    }

    // 2. Unsupported WebAssembly target fails closed on secret data.
    let wasm_out = run_omega_with_lib(
        app_dir.path(),
        &[
            "build",
            "--offline",
            "--target",
            "wasm32_freestanding",
            "--build-dir",
            "out_wasm32",
            "build.omg",
        ],
    );
    let wasm_text = project::combined_output(&wasm_out);
    assert!(
        !wasm_out.status.success(),
        "expected wasm32_freestanding secret build to fail closed, got:\n{wasm_text}"
    );
    assert!(
        wasm_text.contains("DIT/DOIT") || wasm_text.contains("WebAssembly"),
        "expected DIT/DOIT timing-model refusal for wasm32_freestanding, got:\n{wasm_text}"
    );

    // 3. Emit Format 341 saved Psi for all 3 DIT/DOIT targets, delete ALL
    // source files, then reopen, verify, interpret, and build native binaries
    // without source.
    let emit_out = run_omega_with_lib(
        app_dir.path(),
        &[
            "--emit-psi",
            "saved.psi",
            "--target",
            "linux_x86_64",
            "--target",
            "linux_arm64",
            "--target",
            "macos_arm64",
            "build.omg",
        ],
    );
    let emit_text = project::combined_output(&emit_out);
    assert!(
        emit_out.status.success(),
        "omega --emit-psi failed:\n{emit_text}"
    );
    let manifest = emit_text
        .lines()
        .find_map(|line| line.strip_prefix("Psi manifest "))
        .map(str::trim)
        .expect("emit-psi should print Psi manifest digest")
        .to_owned();

    // Remove all source files so subsequent steps cannot touch source.
    fs::remove_file(app_dir.path().join("main.omg")).unwrap();
    fs::remove_file(app_dir.path().join("build.omg")).unwrap();

    // Reopen saved Format 341 Psi directly and verify structural/secret invariants.
    let saved_bytes = fs::read(app_dir.path().join("saved.psi")).unwrap();
    let reopened = CanonicalTerminalArtifact::from_bytes(&saved_bytes)
        .expect("saved Format 341 secret Psi must reopen cleanly without source");
    assert_eq!(reopened.to_bytes(), saved_bytes);
    let module = reopened.semantic_module();
    let mut saw_select = false;
    let mut saw_declassify = false;
    let mut saw_reclassify = false;
    for machine in &module.machines {
        let mut secret_vals = std::collections::HashSet::new();
        for param in &machine.contract.parameters {
            if param.secrecy.is_secret() {
                secret_vals.insert(param.id);
            }
        }
        for block in &machine.blocks {
            for param in &block.parameters {
                if param.secrecy.is_secret() {
                    secret_vals.insert(param.id);
                }
            }
            for op in &block.operations {
                if let Some(res) = op.result.scalar()
                    && res.secrecy.is_secret()
                {
                    secret_vals.insert(res.id);
                }
                match op.kind {
                    OperationKind::ScalarSelect { .. } => saw_select = true,
                    OperationKind::ScalarDeclassify { .. } => saw_declassify = true,
                    OperationKind::ReclassifyStorage { .. } => saw_reclassify = true,
                    _ => {}
                }
            }
            if let Terminator::Conditional { condition, .. } = block.terminator {
                assert!(
                    !secret_vals.contains(&condition),
                    "saved Psi must never branch on a secret Boolean (machine {:?}, block {:?})",
                    machine.id,
                    block.id
                );
            }
        }
    }
    assert!(
        saw_select && saw_declassify && saw_reclassify,
        "saved Format 341 Psi must retain secret ops (select={saw_select}, declassify={saw_declassify}, reclassify={saw_reclassify})"
    );

    // Interpret saved Psi without source.
    let host_target = project::host_target_name();
    let run_target = if ["linux_x86_64", "linux_arm64", "macos_arm64"].contains(&host_target) {
        host_target
    } else {
        "linux_x86_64"
    };
    let run_saved = project::omega(
        app_dir.path(),
        &[
            "run",
            "--target",
            run_target,
            "--trusted-artifact",
            &manifest,
            "saved.psi",
        ],
    );
    assert!(
        run_saved.status.success(),
        "omega run on saved Psi without source failed:\n{}",
        project::combined_output(&run_saved)
    );

    // Compile saved Psi to native executables across all 3 DIT/DOIT targets
    // without source, and execute the host binary natively.
    for target in ["linux_x86_64", "linux_arm64", "macos_arm64"] {
        let from_psi_dir = format!("from_psi_{target}");
        let build_saved = project::omega(
            app_dir.path(),
            &[
                "--trusted-artifact",
                &manifest,
                "--target",
                target,
                "--build-dir",
                &from_psi_dir,
                "saved.psi",
            ],
        );
        assert!(
            build_saved.status.success(),
            "native build from saved Psi failed for `{target}`:\n{}",
            project::combined_output(&build_saved)
        );
        let exe = app_dir.path().join(&from_psi_dir).join("omega-program");
        assert!(
            exe.is_file(),
            "expected native executable at {}",
            exe.display()
        );
        if matches!(target, "linux_arm64" | "macos_arm64") {
            let exe_bytes = fs::read(&exe).unwrap();
            let has_word = |word: u32| exe_bytes.windows(4).any(|w| w == word.to_le_bytes());
            assert!(
                has_word(0xd53b_42a9)
                    && has_word(0xd503_415f)
                    && has_word(0xd503_30ff)
                    && has_word(0xd51b_42a9),
                "saved-Psi AArch64 binary for `{target}` must emit automatic DIT+SB frame from persisted Build CPU feature policy"
            );
            assert!(
                !has_word(0xd503_405f),
                "saved-Psi AArch64 binary for `{target}` must never emit `msr DIT, #0`"
            );
        }
        if target == host_target {
            let native_run = Command::new(&exe)
                .stdin(Stdio::null())
                .output()
                .expect("native executable runs on host");
            assert!(
                native_run.status.success(),
                "native executable built from saved Psi failed on host `{host_target}`:\n{}",
                project::combined_output(&native_run)
            );
        }
    }
}

#[test]
fn aarch64_automatic_dit_and_sb_lowering_and_policy_controls() {
    let secret_source = r#"use {omega}/language/core/secret.omg as secret;

public machine mix<const S: |secret|::Secrecy>(
    left: |secret|::Classified<u32, S>,
    right: |secret|::Classified<u32, S>
) -> |secret|::Classified<u32, S>
    reaches none
{
    (left ^ right) +% (42u32 as |secret|::Classified<u32, S>)
}

public machine main()
    reaches |secret|::Declassification
    crashes? Trap
{
    let pub_res: u32 = mix::<|secret|::Secrecy::Public>(0x1234_5678u32, 0x9abc_def0u32);
    let sec_a: |secret|::Secret<u32> = 0x1234_5678u32 as |secret|::Secret<u32>;
    let sec_b: |secret|::Secret<u32> = 0x9abc_def0u32 as |secret|::Secret<u32>;
    let sec_res: u32 = |secret|::declassify(mix::<|secret|::Secrecy::Secret>(sec_a, sec_b));
    match pub_res == sec_res && sec_res == ((0x1234_5678u32 ^ 0x9abc_def0u32) +% 42u32) {
        true -> {},
        false -> fail()
    };

    machine fail()
        crashes Trap
    {
        crash Trap;
    }
}
"#;

    let public_only_source = r#"public machine mix_pub(
    left: u32,
    right: u32
) -> u32
    reaches none
{
    (left ^ right) +% 42u32
}

public machine main()
    crashes? Trap
{
    let pub_res: u32 = mix_pub(0x1234_5678u32, 0x9abc_def0u32);
    match pub_res == ((0x1234_5678u32 ^ 0x9abc_def0u32) +% 42u32) {
        true -> {},
        false -> fail()
    };

    machine fail()
        crashes Trap
    {
        crash Trap;
    }
}
"#;

    let make_build = |policies: &[(&str, &str)], disable_all_opts: bool| -> String {
        let mut s = String::from(
            r#"use {omega}/language/core/hardware/aarch64.omg as arm;
use main.omg as app;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "dit_test" };
"#,
        );
        if disable_all_opts {
            s.push_str("    Optimizations::disable_all(@mutable plan.optimizations);\n");
        }
        for (idx, (feat, pol)) in policies.iter().enumerate() {
            s.push_str(&format!(
                "    plan.cpu_features.macos_arm64[{idx}] = CpuFeatureSetting::<|arm|::Feature>::Set {{ feature: |arm|::Feature::{feat}, policy: CpuFeaturePolicy::{pol} }};\n"
            ));
            s.push_str(&format!(
                "    plan.cpu_features.linux_arm64[{idx}] = CpuFeatureSetting::<|arm|::Feature>::Set {{ feature: |arm|::Feature::{feat}, policy: CpuFeaturePolicy::{pol} }};\n"
            ));
        }
        s.push_str("    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);\n");
        s.push_str("    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);\n");
        s.push_str("}\n");
        s
    };

    let contains_word =
        |bytes: &[u8], word: u32| -> bool { bytes.windows(4).any(|w| w == word.to_le_bytes()) };

    // 1. Positive controls (both default optimizations and Optimizations::disable_all):
    //    Guaranteed Dit + Sb emits mrs x9, DIT / msr DIT, #1 / sb / msr DIT, x9
    //    and never msr DIT, #0, passing --every-validator across macos_arm64 & linux_arm64.
    for disable_all_opts in [false, true] {
        let build_src = make_build(
            &[("Dit", "Guaranteed"), ("Sb", "Guaranteed")],
            disable_all_opts,
        );
        let dir = project::stage(
            if disable_all_opts {
                "aarch64-dit-guaranteed-noopt"
            } else {
                "aarch64-dit-guaranteed"
            },
            &[("main.omg", secret_source), ("build.omg", &build_src)],
        );
        for target in ["macos_arm64", "linux_arm64"] {
            let out_dir = format!("out_{target}");
            let out = run_omega_with_lib(
                dir.path(),
                &[
                    "build",
                    "--offline",
                    "--every-validator",
                    "--target",
                    target,
                    "--build-dir",
                    &out_dir,
                    "build.omg",
                ],
            );
            let text = project::combined_output(&out);
            assert!(
                out.status.success(),
                "AArch64 guaranteed Dit+Sb build failed for `{target}` (disable_all={disable_all_opts}):\n{text}"
            );
            let bin = dir.path().join(&out_dir).join("dit_test");
            let bytes = fs::read(&bin).unwrap();
            assert!(
                contains_word(&bytes, 0xd53b_42a9),
                "expected `mrs x9, DIT` in emitted `{target}` secret binary"
            );
            assert!(
                contains_word(&bytes, 0xd503_415f),
                "expected `msr DIT, #1` in emitted `{target}` secret binary"
            );
            assert!(
                contains_word(&bytes, 0xd503_30ff),
                "expected `sb` barrier in emitted `{target}` secret binary"
            );
            assert!(
                contains_word(&bytes, 0xd51b_42a9),
                "expected `msr DIT, x9` restore in emitted `{target}` secret binary"
            );
            assert!(
                !contains_word(&bytes, 0xd503_405f),
                "secret binary must never emit `msr DIT, #0`"
            );
            #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
            if target == "macos_arm64" {
                let run_out = Command::new(&bin)
                    .stdin(Stdio::null())
                    .output()
                    .expect("run native Apple Silicon DIT secret binary");
                assert!(
                    run_out.status.success(),
                    "native Apple Silicon DIT secret binary failed:\n{}",
                    project::combined_output(&run_out)
                );
            }
        }
    }

    // 2. Public-only twin under the same Guaranteed Dit+Sb build emits ZERO DIT/SB transitions.
    let pub_build = make_build(&[("Dit", "Guaranteed"), ("Sb", "Guaranteed")], false);
    let pub_dir = project::stage(
        "aarch64-dit-public-twin",
        &[("main.omg", public_only_source), ("build.omg", &pub_build)],
    );
    let pub_out = run_omega_with_lib(
        pub_dir.path(),
        &[
            "build",
            "--offline",
            "--target",
            "macos_arm64",
            "--build-dir",
            "out_macos_arm64",
            "build.omg",
        ],
    );
    assert!(
        pub_out.status.success(),
        "public twin build failed:\n{}",
        project::combined_output(&pub_out)
    );
    let pub_bytes = fs::read(pub_dir.path().join("out_macos_arm64/dit_test")).unwrap();
    assert!(!contains_word(&pub_bytes, 0xd53b_42a9));
    assert!(!contains_word(&pub_bytes, 0xd503_415f));
    assert!(!contains_word(&pub_bytes, 0xd503_30ff));
    assert!(!contains_word(&pub_bytes, 0xd51b_42a9));

    // 3. Negative controls: Unguarded Runtime, Disabled Dit, Disabled Sb, or partial
    //    Dit/Sb guarantees must fail closed on AArch64 secret functions.
    for (label, policies) in [
        ("unguarded-runtime", &[][..]),
        ("dit-disabled", &[("Dit", "Disabled")][..]),
        ("sb-disabled", &[("Sb", "Disabled")][..]),
        ("dit-only", &[("Dit", "Guaranteed")][..]),
        ("sb-only", &[("Sb", "Guaranteed")][..]),
    ] {
        let neg_build = make_build(policies, false);
        let neg_dir = project::stage(
            &format!("aarch64-dit-neg-{label}"),
            &[("main.omg", secret_source), ("build.omg", &neg_build)],
        );
        let neg_out = run_omega_with_lib(
            neg_dir.path(),
            &[
                "build",
                "--offline",
                "--target",
                "macos_arm64",
                "--build-dir",
                "out",
                "build.omg",
            ],
        );
        assert!(
            !neg_out.status.success(),
            "expected AArch64 secret build `{label}` to fail closed, but it succeeded:\n{}",
            project::combined_output(&neg_out)
        );
    }

    // 4. Positive runtime-guarded control under default Runtime policy:
    //    A secret machine guarded by `requires cpu_supports(Dit)` + `requires cpu_supports(Sb)`
    //    and called only on the supported branch compiles cleanly and emits automatic DIT+SB.
    let runtime_guarded_source = r#"use {omega}/language/core/secret.omg as secret;
use {omega}/language/core/hardware/aarch64.omg as arm;

machine guarded_secret_mix(
    left: u32,
    right: u32
) -> u32
    reaches |secret|::Declassification
    requires |arm|::cpu_supports(|arm|::Feature::Dit)
    requires |arm|::cpu_supports(|arm|::Feature::Sb)
{
    let sec_a: |secret|::Secret<u32> = left as |secret|::Secret<u32>;
    let sec_b: |secret|::Secret<u32> = right as |secret|::Secret<u32>;
    |secret|::declassify((sec_a ^ sec_b) +% (42u32 as |secret|::Secret<u32>))
}

public machine main()
    reaches |secret|::Declassification
    crashes? Trap
{
    let has_dit: bool8 = |arm|::cpu_supports(|arm|::Feature::Dit);
    let has_sb: bool8 = |arm|::cpu_supports(|arm|::Feature::Sb);
    let res: u32 = match has_dit && has_sb {
        true -> guarded_secret_mix(0x1234_5678u32, 0x9abc_def0u32),
        false -> (0x1234_5678u32 ^ 0x9abc_def0u32) +% 42u32
    };
    match res == ((0x1234_5678u32 ^ 0x9abc_def0u32) +% 42u32) {
        true -> {},
        false -> fail()
    };

    machine fail()
        crashes Trap
    {
        crash Trap;
    }
}
"#;
    let runtime_build = make_build(&[], false);
    let rt_dir = project::stage(
        "aarch64-dit-runtime-guarded",
        &[
            ("main.omg", runtime_guarded_source),
            ("build.omg", &runtime_build),
        ],
    );
    let rt_out = run_omega_with_lib(
        rt_dir.path(),
        &[
            "build",
            "--offline",
            "--every-validator",
            "--target",
            "macos_arm64",
            "--build-dir",
            "out_rt",
            "build.omg",
        ],
    );
    assert!(
        rt_out.status.success(),
        "runtime-guarded AArch64 secret build failed:\n{}",
        project::combined_output(&rt_out)
    );
    let rt_bytes = fs::read(rt_dir.path().join("out_rt/dit_test")).unwrap();
    assert!(
        contains_word(&rt_bytes, 0xd53b_42a9)
            && contains_word(&rt_bytes, 0xd503_415f)
            && contains_word(&rt_bytes, 0xd503_30ff)
            && contains_word(&rt_bytes, 0xd51b_42a9),
        "runtime-guarded AArch64 secret build must emit automatic DIT+SB frame"
    );
    assert!(
        !contains_word(&rt_bytes, 0xd503_405f),
        "runtime-guarded AArch64 secret build must never emit `msr DIT, #0`"
    );
}

#[test]
fn aarch64_automatic_dit_wraps_opaque_foreign_call_and_secret_tail_call() {
    let contains_word =
        |bytes: &[u8], word: u32| -> bool { bytes.windows(4).any(|w| w == word.to_le_bytes()) };

    // 1. Positive: secret AArch64 machine calling an opaque AAPCS64/Darwin foreign
    //    import (`bl #0`) plus a secret tail-call helper builds cleanly under
    //    `--every-validator` (including final AArch64 DIT CFG verification),
    //    wrapping the foreign call with restore-before-bl and fresh re-enter-after-bl.
    let foreign_and_tail_source = r#"use {omega}/language/core/secret.omg as secret;
use {system}/calling/calling.omg as abi;
use {system}/calling/platforms/darwin/arm64/calling.omg as c_abi;

boundary trait ForeignClock: |abi|::Calling<|c_abi|::MacosArm64CCalling> {
    machine sample_public_nonce(seed: u32) -> u32
        reaches none;
}

machine secret_tail_step(
    left: |secret|::Secret<u32>,
    right: |secret|::Secret<u32>,
    rounds: u32
) -> |secret|::Secret<u32>
    reaches none
    terminates by rounds
{
    transition rounds == 0u32 {
        true -> finish(left ^ right),
        false -> secret_tail_step(left +% right, right ^ (7u32 as |secret|::Secret<u32>), rounds - 1u32)
    }

    machine finish(value: |secret|::Secret<u32>) -> |secret|::Secret<u32>
        reaches none
    {
        value
    }
}

machine secret_with_foreign_and_tail(
    pub_seed: u32,
    raw_key: u32
) -> u32
    reaches ForeignClock, |secret|::Declassification
{
    let key: |secret|::Secret<u32> = raw_key as |secret|::Secret<u32>;
    let nonce: u32 = ForeignClock::sample_public_nonce(pub_seed);
    let mixed: |secret|::Secret<u32> = secret_tail_step(key, nonce as |secret|::Secret<u32>, 3u32);
    |secret|::declassify(mixed)
}

public machine main()
    reaches ForeignClock, |secret|::Declassification
{
    _ = secret_with_foreign_and_tail(17u32, 0x1234_5678u32);
}
"#;
    let foreign_build = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/hardware/aarch64.omg as arm;
use {omega}/language/core/process/external_binding.omg as native;
use main.omg as app;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "dit_foreign_tail" };
    let _system: DependencyRegistration = Build::dependency(
        plan,
        |dependency|::from_source(Source::Bundled { name: "system" }),
    );
    plan.cpu_features.macos_arm64[0] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Dit,
        policy: CpuFeaturePolicy::Guaranteed,
    };
    plan.cpu_features.macos_arm64[1] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Sb,
        policy: CpuFeaturePolicy::Guaranteed,
    };
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::ForeignClock::sample_public_nonce>(
        plan,
        macos_arm64,
        |native|::ForeignBinding::DllImport {
            import: |native|::DllImport::MachODylibSymbol {
                install_name: "/usr/lib/libSystem.B.dylib",
                symbol: "_getpid",
            },
        },
    );
}
"#;
    let dir = project::stage(
        "aarch64-dit-foreign-and-tail",
        &[
            ("main.omg", foreign_and_tail_source),
            ("build.omg", foreign_build),
        ],
    );
    let build_out = run_omega_with_lib(
        dir.path(),
        &[
            "build",
            "--offline",
            "--every-validator",
            "--target",
            "macos_arm64",
            "--build-dir",
            "out_macos_arm64",
            "build.omg",
        ],
    );
    assert!(
        build_out.status.success(),
        "AArch64 secret machine with opaque foreign call + secret tail call failed:\n{}",
        project::combined_output(&build_out)
    );
    let bytes = fs::read(dir.path().join("out_macos_arm64/dit_foreign_tail")).unwrap();
    // Must contain `msr DIT, x9` (0xd51b_42a9) immediately followed by a `bl`
    // instruction (`word & 0xfc00_0000 == 0x9400_0000`) immediately followed by
    // `mrs x9, DIT` (0xd53b_42a9) for the wrapped foreign call.
    let saw_wrapped_bl = bytes.windows(12).any(|window| {
        let w0 = u32::from_le_bytes(window[0..4].try_into().unwrap());
        let w1 = u32::from_le_bytes(window[4..8].try_into().unwrap());
        let w2 = u32::from_le_bytes(window[8..12].try_into().unwrap());
        w0 == 0xd51b_42a9 && (w1 & 0xfc00_0000) == 0x9400_0000 && w2 == 0xd53b_42a9
    });
    assert!(
        saw_wrapped_bl,
        "expected wrapped `msr DIT, x9; bl ...; mrs x9, DIT` sequence around foreign call in AArch64 binary"
    );
    assert!(
        contains_word(&bytes, 0xd503_415f) && contains_word(&bytes, 0xd503_30ff),
        "expected `msr DIT, #1` and `sb` in emitted AArch64 binary"
    );
    assert!(
        !contains_word(&bytes, 0xd503_405f),
        "emitted AArch64 binary must never contain `msr DIT, #0`"
    );

    // 2. Saved-Psi negative control: a `.psi` published with `Dit = Disabled`
    //    must still fail closed when compiled without source for `macos_arm64`.
    let disabled_source = r#"use {omega}/language/core/secret.omg as secret;

public machine main()
    reaches |secret|::Declassification
{
    let a: |secret|::Secret<u32> = 11u32 as |secret|::Secret<u32>;
    let b: |secret|::Secret<u32> = 22u32 as |secret|::Secret<u32>;
    _ = |secret|::declassify(a ^ b);
}
"#;
    let disabled_build = r#"use {omega}/language/core/hardware/aarch64.omg as arm;
use main.omg as app;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "dit_disabled_psi" };
    plan.cpu_features.macos_arm64[0] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Dit,
        policy: CpuFeaturePolicy::Disabled,
    };
    plan.cpu_features.macos_arm64[1] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Sb,
        policy: CpuFeaturePolicy::Guaranteed,
    };
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
}
"#;
    let psi_dir = project::stage(
        "aarch64-dit-disabled-saved-psi",
        &[("main.omg", disabled_source), ("build.omg", disabled_build)],
    );
    let psi_out = run_omega_with_lib(
        psi_dir.path(),
        &[
            "--emit-psi",
            "saved_disabled.psi",
            "--target",
            "macos_arm64",
            "build.omg",
        ],
    );
    let psi_text = project::combined_output(&psi_out);
    assert!(
        psi_out.status.success(),
        "emitting target-neutral saved Psi with Dit=Disabled failed:\n{psi_text}"
    );
    let manifest = psi_text
        .lines()
        .find_map(|line| line.strip_prefix("Psi manifest "))
        .map(str::trim)
        .expect("emit-psi should print Psi manifest digest")
        .to_owned();
    fs::remove_file(psi_dir.path().join("main.omg")).unwrap();
    fs::remove_file(psi_dir.path().join("build.omg")).unwrap();
    let native_disabled = project::omega(
        psi_dir.path(),
        &[
            "--trusted-artifact",
            &manifest,
            "--target",
            "macos_arm64",
            "--build-dir",
            "out_disabled",
            "saved_disabled.psi",
        ],
    );
    assert!(
        !native_disabled.status.success(),
        "compiling saved Psi with persisted `Dit=Disabled` for `macos_arm64` must fail closed:\n{}",
        project::combined_output(&native_disabled)
    );
}
