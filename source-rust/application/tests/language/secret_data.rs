// End-to-end acceptance suite for first-class secret data classification and
// data-oblivious execution (`wiki/spec/language/secret_data.md`,
// `wiki/spec/language/effects.md#declassification`,
// `wiki/spec/build/optimizations.md#secret-dependent-operations`,
// `wiki/spec/terminal-psi/product.md#secret-data`).
//
// Verifies:
// 1. Polymorphic `<const S: Secrecy>` across package and module boundaries at
//    both `Secrecy::Public` and `Secrecy::Secret`, with native/Psi differential
//    agreement via `omega build --compare-tests`.
// 2. Saved `.psi` Format 341 round-trip: emit via `omega --emit-psi`, inspect,
//    run via contained `omega run`, and publish + execute a native binary from
//    the saved `.psi` with identical output.
// 3. Branchless lowering and mandatory DIT/DOIT admission under BOTH default
//    optimizations and `Optimizations::disable_all` across `linux_x86_64` and
//    `linux_arm64` (zero secret-dependent conditional branches, `cmov`/`csel`
//    present).
// 4. Target fail-closed admission on targets lacking an admitted DIT/DOIT
//    timing model (`wasm32_wasi`).
// 5. Negative-twin end-to-end CLI refusals (branching on `Secret<bool>` /
//    `Secret<u64>`, secret array index, secret division/remainder, secret
//    shift count, stripping secrecy with `as`, mutable public-to-secret slice
//    cast, `declassify` inside `reaches none`) and `omega packages audit`
//    reporting `Declassification` reach.

#[path = "../support/build_manifest.rs"]
mod build_manifest;
#[path = "../support/optimization_harness.rs"]
mod optimization_harness;
#[path = "../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use target::TargetProfile;

#[test]
fn polymorphic_secrecy_across_module_and_package_boundaries_agrees_native_and_psi() {
    let host_target = project::host_target_name();

    let secret_package_build = r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "secret_ops" };
}
"#;

    let secret_package_mix = r#"use {omega}/language/core/secret.omg as secret;

public machine mix<const S: |secret|::Secrecy>(
    left: |secret|::Classified<u64, S>,
    right: |secret|::Classified<u64, S>,
    flag: |secret|::Classified<bool8, S>
) -> |secret|::Classified<u64, S>
    reaches none
{
    let combined: |secret|::Classified<u64, S> = (left ^ right) +% 0x9e37_79b9_7f4a_7c15u64;
    let swapped: |secret|::Classified<u64, S> = (left +% right) ^ 0x517c_c1b7_2722_0a95u64;
    let flag_bool: |secret|::Classified<bool, S> = flag as |secret|::Classified<bool, S>;
    |secret|::select(flag_bool, combined, swapped)
}
"#;

    let local_helper = r#"use {omega}/language/core/secret.omg as secret;

public machine select_max<const S: |secret|::Secrecy>(
    left: |secret|::Classified<u64, S>,
    right: |secret|::Classified<u64, S>
) -> |secret|::Classified<u64, S>
    reaches none
{
    let choose_left: |secret|::Classified<bool, S> = left >= right;
    |secret|::select(choose_left, left, right)
}
"#;

    let app_main = r#"use {omega}/language/core/secret.omg as secret;
use {secret_ops}/mix.omg as pkg_mix;
use local_mix.omg as local_mix;

public trait SecretTests {
    machine run() reaches |secret|::Declassification crashes? Trap;
}

machine check_equal(actual: u64, expected: u64) crashes? Trap {
    transition actual == expected {
        true -> passed(),
        false -> failed()
    }
    machine passed() {}
    machine failed() crashes Trap { crash Trap; }
}

machine polymorphic_mix_public_and_secret_agree()
    satisfies SecretTests::run
    reaches |secret|::Declassification
    crashes? Trap
{
    let left_public: u64 = 0x1234_5678_9abc_def0u64;
    let right_public: u64 = 0x0fed_cba9_8765_4321u64;
    let true_flag_public: bool8 = true as bool8;
    let false_flag_public: bool8 = false as bool8;

    let public_true: u64 = |pkg_mix|::mix::<|secret|::Secrecy::Public>(
        left_public,
        right_public,
        true_flag_public
    );
    let public_false: u64 = |pkg_mix|::mix::<|secret|::Secrecy::Public>(
        left_public,
        right_public,
        false_flag_public
    );

    let left_secret: |secret|::Secret<u64> = left_public as |secret|::Secret<u64>;
    let right_secret: |secret|::Secret<u64> = right_public as |secret|::Secret<u64>;
    let true_flag_secret: |secret|::Secret<bool8> = true_flag_public as |secret|::Secret<bool8>;
    let false_flag_secret: |secret|::Secret<bool8> = false_flag_public as |secret|::Secret<bool8>;

    let secret_true: |secret|::Secret<u64> = |pkg_mix|::mix::<|secret|::Secrecy::Secret>(
        left_secret,
        right_secret,
        true_flag_secret
    );
    let secret_false: |secret|::Secret<u64> = |pkg_mix|::mix::<|secret|::Secrecy::Secret>(
        left_secret,
        right_secret,
        false_flag_secret
    );

    let released_true: u64 = |secret|::declassify(secret_true);
    let released_false: u64 = |secret|::declassify(secret_false);

    check_equal(released_true, public_true);
    check_equal(released_false, public_false);

    let expected_true: u64 = (left_public ^ right_public) +% 0x9e37_79b9_7f4a_7c15u64;
    let expected_false: u64 = (left_public +% right_public) ^ 0x517c_c1b7_2722_0a95u64;
    check_equal(public_true, expected_true);
    check_equal(public_false, expected_false);
}

machine polymorphic_module_select_max_public_and_secret_agree()
    satisfies SecretTests::run
    reaches |secret|::Declassification
    crashes? Trap
{
    let public_max: u64 = |local_mix|::select_max::<|secret|::Secrecy::Public>(19u64, 42u64);
    let secret_max: |secret|::Secret<u64> = |local_mix|::select_max::<|secret|::Secrecy::Secret>(
        19u64 as |secret|::Secret<u64>,
        42u64 as |secret|::Secret<u64>
    );
    let secret_max_swapped: |secret|::Secret<u64> = |local_mix|::select_max::<|secret|::Secrecy::Secret>(
        99u64 as |secret|::Secret<u64>,
        7u64 as |secret|::Secret<u64>
    );
    check_equal(public_max, 42u64);
    check_equal(|secret|::declassify(secret_max), 42u64);
    check_equal(|secret|::declassify(secret_max_swapped), 99u64);
}

public machine main() {}
"#;

    let arm_import = if matches!(host_target, "linux_arm64" | "macos_arm64") {
        "use {omega}/language/core/hardware/aarch64.omg as arm;\n"
    } else {
        ""
    };
    let arm_features = if matches!(host_target, "linux_arm64" | "macos_arm64") {
        format!(
            "    builder.cpu_features.{host_target}[0] = CpuFeatureSetting::<|arm|::Feature>::Set {{ feature: |arm|::Feature::Dit, policy: CpuFeaturePolicy::Guaranteed }};\n\
             builder.cpu_features.{host_target}[1] = CpuFeatureSetting::<|arm|::Feature>::Set {{ feature: |arm|::Feature::Sb, policy: CpuFeaturePolicy::Guaranteed }};\n"
        )
    } else {
        String::new()
    };
    let app_build = format!(
        r#"use {{omega}}/build/dependency.omg;
{arm_import}use main.omg as app;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "secret_poly_e2e" }};
    mutable dep: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "../secret_ops" }});
    |dependency|::with_alias(@mutable dep, "secret_ops");
    _ = Build::dependency(builder, dep);
{arm_features}    Build::bind(builder, {host_target}::ProgramEntry, |app|::main);
    _ = builder.tests.group::<|app|::SecretTests::run>();
}}
"#
    );

    let scratch = project::stage(
        "secret-poly-compare",
        &[
            ("secret_ops/build.omg", secret_package_build),
            ("secret_ops/mix.omg", secret_package_mix),
            ("app/local_mix.omg", local_helper),
            ("app/main.omg", app_main),
            ("app/build.omg", &app_build),
        ],
    );
    let app_dir = scratch.path().join("app");

    // Approve the path dependency offline before running `--compare-tests`.
    let update = project::omega(
        &app_dir,
        &[
            "packages",
            "update",
            "--project",
            ".",
            "--offline",
            "--target",
            host_target,
            "--dangerously-accept-all",
        ],
    );
    project::assert_output_succeeds(&update, "packages update for secret_ops dependency");

    let compare = project::omega(
        &app_dir,
        &[
            "build",
            "--compare-tests",
            "--target",
            host_target,
            "build.omg",
        ],
    );
    let report = project::assert_output_succeeds(&compare, "omega build --compare-tests");
    for test_name in [
        "polymorphic_mix_public_and_secret_agree",
        "polymorphic_module_select_max_public_and_secret_agree",
    ] {
        let row = report
            .lines()
            .find(|line| line.contains(&format!("test `{test_name}`")))
            .unwrap_or_else(|| panic!("missing test row for `{test_name}`:\n{report}"));
        assert!(
            row.contains("passed on Psi interpreter, native")
                && row.contains("native/Psi comparison agrees"),
            "expected native/Psi differential agreement for `{test_name}`, got:\n{row}"
        );
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn saved_psi_format_341_round_trip_matches_contained_interpreter_and_native() {
    let main_source = r#"use {omega}/language/core/secret.omg as secret;

machine compute_secret_byte(
    left: |secret|::Secret<u64>,
    right: |secret|::Secret<u64>
) -> |secret|::Secret<u8>
    reaches none
{
    let is_less: |secret|::Secret<bool> = left < right;
    let picked: |secret|::Secret<u64> = |secret|::select(is_less, right -% left, left -% right);
    let masked: |secret|::Secret<u64> = (picked & 0x1fu64) +% 65u64;
    masked as |secret|::Secret<u8>
}

public machine main()
    reaches |secret|::Declassification
    crashes? Trap
{
    let first: |secret|::Secret<u8> = compute_secret_byte(
        10u64 as |secret|::Secret<u64>,
        24u64 as |secret|::Secret<u64>
    );
    let second: |secret|::Secret<u8> = compute_secret_byte(
        30u64 as |secret|::Secret<u64>,
        20u64 as |secret|::Secret<u64>
    );
    let byte_one: u8 = |secret|::declassify(first);
    let byte_two: u8 = |secret|::declassify(second);
    // Expected bytes: (24 - 10) + 65 = 79 ('O'), (30 - 20) + 65 = 75 ('K').
    transition (byte_one == 79u8) && (byte_two == 75u8) {
        true -> passed(),
        false -> failed()
    }
    machine passed() {}
    machine failed() crashes Trap { crash Trap; }
}
"#;

    let build_source = build_manifest::hosted_application_manifest(
        "saved_secret_roundtrip",
        "|app|::main",
        &["linux_x86_64"],
        &[],
        &[],
        &[],
        "",
    );

    let workspace = project::stage(
        "secret-saved-psi-roundtrip",
        &[
            ("source/main.omg", main_source),
            ("source/build.omg", &build_source),
        ],
    );
    let source_dir = workspace.path().join("source");
    let emitted = project::omega(
        &source_dir,
        &[
            "--emit-psi",
            "app.psi",
            "--target",
            "linux_x86_64",
            "build.omg",
        ],
    );
    let emit_stdout = String::from_utf8(emitted.stdout.clone()).unwrap();
    project::assert_output_succeeds(&emitted, "omega --emit-psi app.psi");
    let manifest = emit_stdout
        .lines()
        .find_map(|line| line.strip_prefix("Psi manifest "))
        .unwrap_or_else(|| panic!("missing Psi manifest line:\n{emit_stdout}"))
        .to_owned();

    let consumer_dir = workspace.path().join("consumer");
    fs::create_dir(&consumer_dir).unwrap();
    fs::rename(source_dir.join("app.psi"), consumer_dir.join("app.psi")).unwrap();
    fs::remove_dir_all(&source_dir).unwrap();
    assert!(!source_dir.exists());

    // 1. Inspect saved Format 341 artifact source-free.
    let inspect_report =
        project::assert_omega_succeeds(&consumer_dir, &["psi", "inspect", "--artifact", "app.psi"]);
    assert!(
        inspect_report.contains("psi program_fingerprint="),
        "{inspect_report}"
    );

    // 2. Execute saved `.psi` in the contained interpreter (untrusted artifact).
    let psi_run = project::omega(
        &consumer_dir,
        &["run", "--target", "linux_x86_64", "app.psi"],
    );
    project::assert_output_succeeds(&psi_run, "contained omega run app.psi");
    assert!(psi_run.stdout.is_empty(), "unexpected Psi stdout");
    assert!(psi_run.stderr.is_empty(), "unexpected Psi stderr");

    // 3. Build native executable from the saved `.psi` and execute it.
    let native_build = project::omega(
        &consumer_dir,
        &[
            "--trusted-artifact",
            &manifest,
            "--build-dir",
            "out",
            "--target",
            "linux_x86_64",
            "app.psi",
        ],
    );
    project::assert_output_succeeds(&native_build, "build native executable from saved .psi");
    let build_stdout = String::from_utf8(native_build.stdout).unwrap();
    let executable_path = build_stdout
        .lines()
        .find_map(|line| line.strip_prefix("executable "))
        .map(PathBuf::from)
        .unwrap_or_else(|| panic!("missing executable line in build stdout:\n{build_stdout}"));
    let native_run = Command::new(&executable_path)
        .stdin(Stdio::null())
        .output()
        .expect("execute native binary built from saved .psi");
    project::assert_output_succeeds(&native_run, "execute native binary built from saved .psi");
    assert_eq!(
        native_run.status.code(),
        psi_run.status.code(),
        "native exit code must match contained Psi interpreter exit code"
    );
    assert_eq!(
        native_run.stdout, psi_run.stdout,
        "native executable built from saved .psi must match contained Psi interpreter stdout"
    );
    assert!(native_run.stderr.is_empty());
}

fn extract_elf_user_code_bytes(executable_path: &Path) -> (usize, usize, Vec<u8>) {
    let image = fs::read(executable_path).expect("read published ELF executable");
    assert!(
        image.len() > 0x1000 && &image[0..4] == b"\x7fELF",
        "expected ELF64 image at {}",
        executable_path.display()
    );
    let entry_vaddr = u64::from_le_bytes(image[24..32].try_into().expect("ELF64 e_entry"));
    let base_vaddr = 0x0040_0000u64;
    assert!(
        entry_vaddr > base_vaddr + 0x1000,
        "unexpected ELF entry address 0x{entry_vaddr:x}"
    );
    let start_offset = 0x1000usize;
    let stop_offset = (entry_vaddr - base_vaddr) as usize;
    assert!(
        stop_offset <= image.len(),
        "entry offset 0x{stop_offset:x} exceeds image length 0x{:x}",
        image.len()
    );
    (
        start_offset,
        stop_offset,
        image[start_offset..stop_offset].to_vec(),
    )
}

fn disassemble_x86_64_user_code(
    executable_path: &Path,
    start_offset: usize,
    stop_offset: usize,
) -> Option<String> {
    let output = Command::new("objdump")
        .args([
            "-D",
            "-b",
            "binary",
            "-m",
            "i386:x86-64",
            "-M",
            "intel",
            &format!("--start-address=0x{start_offset:x}"),
            &format!("--stop-address=0x{stop_offset:x}"),
        ])
        .arg(executable_path)
        .stdin(Stdio::null())
        .output()
        .ok()?;
    output
        .status
        .success()
        .then(|| String::from_utf8_lossy(&output.stdout).into_owned())
}

fn collect_x86_64_mnemonics(disassembly: &str) -> Vec<String> {
    let mut mnemonics = Vec::new();
    for line in disassembly.lines() {
        let mut parts = line.split('\t');
        let _address = parts.next();
        let _hex = parts.next();
        let Some(instruction_text) = parts.next() else {
            continue;
        };
        let Some(mnemonic) = instruction_text.split_whitespace().next() else {
            continue;
        };
        mnemonics.push(mnemonic.to_owned());
    }
    mnemonics
}

fn is_x86_64_conditional_branch(mnemonic: &str) -> bool {
    matches!(
        mnemonic,
        "je" | "jne"
            | "jz"
            | "jnz"
            | "ja"
            | "jae"
            | "jb"
            | "jbe"
            | "jg"
            | "jge"
            | "jl"
            | "jle"
            | "js"
            | "jns"
            | "jo"
            | "jno"
            | "jp"
            | "jnp"
            | "jcxz"
            | "jecxz"
            | "jrcxz"
    )
}

#[derive(Default, Debug)]
struct Arm64BranchSummary {
    b_cond: usize,
    cbz_cbnz: usize,
    tbz_tbnz: usize,
    csel_count: usize,
}

fn inspect_arm64_instruction_words(user_bytes: &[u8]) -> Arm64BranchSummary {
    assert_eq!(
        user_bytes.len() % 4,
        0,
        "AArch64 code size must be 4-byte aligned"
    );
    let mut summary = Arm64BranchSummary::default();
    for &chunk in user_bytes.as_chunks::<4>().0 {
        let word = u32::from_le_bytes(chunk);
        // B.cond: 0101 0100 imm19 0 cond
        if (word & 0xFF00_0010) == 0x5400_0000 {
            summary.b_cond += 1;
        }
        // CBZ / CBNZ: sf 011 010 op imm19 Rt
        if (word & 0x7E00_0000) == 0x3400_0000 {
            summary.cbz_cbnz += 1;
        }
        // TBZ / TBNZ: b5 011 011 op b40 imm14 Rt
        if (word & 0x7E00_0000) == 0x3600_0000 {
            summary.tbz_tbnz += 1;
        }
        // CSEL: sf 0 0 11010100 Rm cond 0 0 Rn Rd
        if (word & 0x7FE0_0C00) == 0x1A80_0000 {
            summary.csel_count += 1;
        }
    }
    summary
}

#[test]
fn branchless_secret_lowering_under_default_and_disable_all_x86_64_and_arm64() {
    // Pure straight-line secret computation (no public branches or loops) so
    // any conditional branch in the emitted user code would be a secret leak.
    let main_source = r#"use {omega}/language/core/secret.omg as secret;

machine secret_select_step(
    left: |secret|::Secret<u64>,
    right: |secret|::Secret<u64>
) -> |secret|::Secret<u64>
    reaches none
{
    let is_greater: |secret|::Secret<bool> = left > right;
    let diff: |secret|::Secret<u64> = left -% right;
    let sum: |secret|::Secret<u64> = left +% right;
    let picked: |secret|::Secret<u64> = |secret|::select(is_greater, diff, sum);
    picked ^ (left >> 3u64)
}

public machine main() reaches |secret|::Declassification {
    let first: |secret|::Secret<u64> = secret_select_step(
        0x1122_3344_5566_7788u64 as |secret|::Secret<u64>,
        0x0102_0304_0506_0708u64 as |secret|::Secret<u64>
    );
    let second: |secret|::Secret<u64> = secret_select_step(
        first,
        0x8877_6655_4433_2211u64 as |secret|::Secret<u64>
    );
    let _released: u64 = |secret|::declassify(second);
}
"#;

    let scratch = TemporaryDirectory::create("secret-branchless-opt-matrix", false)
        .expect("create scratch directory");
    let root = scratch.path();
    fs::write(root.join("main.omg"), main_source).unwrap();

    for target_profile in [TargetProfile::LinuxX64, TargetProfile::LinuxArm64] {
        let target_name = target_profile.target_name();
        for (profile_label, opt_statement) in [
            ("default", ""),
            (
                "disable_all",
                "    Optimizations::disable_all(@mutable builder.optimizations);\n",
            ),
        ] {
            let cpu_feature_stmts = if target_profile == TargetProfile::LinuxArm64 {
                "    builder.cpu_features.linux_arm64[0] = CpuFeatureSetting::<|arm|::Feature>::Set { feature: |arm|::Feature::Dit, policy: CpuFeaturePolicy::Guaranteed };\n\
                     builder.cpu_features.linux_arm64[1] = CpuFeatureSetting::<|arm|::Feature>::Set { feature: |arm|::Feature::Sb, policy: CpuFeaturePolicy::Guaranteed };\n"
            } else {
                ""
            };
            let arm_import = if target_profile == TargetProfile::LinuxArm64 {
                "use {omega}/language/core/hardware/aarch64.omg as arm;\n"
            } else {
                ""
            };
            let build_source = format!(
                "{arm_import}use main.omg as app;\n\n\
                 machine build(builder: @mutable BuildPlan) {{\n\
                     builder.product = BuildProduct::Application {{ name: \"secret_branchless\" }};\n\
                 {opt_statement}\
                 {cpu_feature_stmts}\
                     Build::bind(builder, {target_name}::ProgramEntry, |app|::main);\n\
                 }}\n"
            );
            let build_file = root.join(format!("build_{target_name}_{profile_label}.omg"));
            fs::write(&build_file, build_source).unwrap();
            let output_dir = root.join(format!("out_{target_name}_{profile_label}"));
            let executable_path: PathBuf = optimization_harness::build_with_every_validator(
                &build_file,
                target_profile,
                &output_dir,
                &format!("secret branchless ({profile_label})"),
            );
            let (start_offset, stop_offset, user_bytes) =
                extract_elf_user_code_bytes(&executable_path);

            match target_profile {
                TargetProfile::LinuxX64 => {
                    if let Some(disassembly) =
                        disassemble_x86_64_user_code(&executable_path, start_offset, stop_offset)
                    {
                        let mnemonics = collect_x86_64_mnemonics(&disassembly);
                        let conditional_branches: Vec<&String> = mnemonics
                            .iter()
                            .filter(|mnemonic| is_x86_64_conditional_branch(mnemonic))
                            .collect();
                        assert!(
                            conditional_branches.is_empty(),
                            "x86-64 ({profile_label}) emitted secret conditional branches {conditional_branches:?}:\n{disassembly}"
                        );
                        let has_cmov = mnemonics
                            .iter()
                            .any(|mnemonic| mnemonic.starts_with("cmov"));
                        assert!(
                            has_cmov,
                            "x86-64 ({profile_label}) expected branchless `cmov*` instruction:\n{disassembly}"
                        );
                    }
                    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
                    project::assert_executable_silent_success(
                        &executable_path,
                        &format!("execute x86-64 secret branchless ({profile_label})"),
                    );
                }
                TargetProfile::LinuxArm64 => {
                    let summary = inspect_arm64_instruction_words(&user_bytes);
                    assert_eq!(
                        summary.b_cond + summary.cbz_cbnz + summary.tbz_tbnz,
                        0,
                        "ARM64 ({profile_label}) emitted secret conditional branches: {summary:?}"
                    );
                    assert!(
                        summary.csel_count >= 1,
                        "ARM64 ({profile_label}) expected branchless `csel` instruction: {summary:?}"
                    );
                }
                other => unreachable!("unexpected target {other:?}"),
            }
        }
    }
}

#[test]
fn unsupported_target_wasm32_wasi_fails_closed_for_live_secret_data() {
    let main_source = r#"use {omega}/language/core/secret.omg as secret;

public machine main() reaches |secret|::Declassification {
    let left: |secret|::Secret<u64> = 17u64 as |secret|::Secret<u64>;
    let right: |secret|::Secret<u64> = 29u64 as |secret|::Secret<u64>;
    let chosen: |secret|::Secret<u64> = |secret|::select(left < right, left, right);
    let _released: u64 = |secret|::declassify(chosen);
}
"#;
    let build_source = build_manifest::hosted_application_manifest(
        "secret_wasm_refused",
        "|app|::main",
        &["wasm32_wasi"],
        &[],
        &[],
        &[],
        "",
    );
    let scratch = project::stage(
        "secret-wasm-fail-closed",
        &[("main.omg", main_source), ("build.omg", &build_source)],
    );
    let output = project::omega(
        scratch.path(),
        &["build", "--target", "wasm32_wasi", "build.omg"],
    );
    let report = project::combined_output(&output);
    assert!(
        !output.status.success(),
        "expected wasm32_wasi target without DIT/DOIT model to fail closed:\n{report}"
    );
    let lowered = report.to_ascii_lowercase();
    assert!(
        lowered.contains("secret")
            || lowered.contains("oblivious")
            || lowered.contains("timing")
            || lowered.contains("dit")
            || lowered.contains("doit"),
        "expected secret/timing diagnostic for wasm32_wasi refusal, got:\n{report}"
    );
}

#[test]
fn negative_twin_cli_refusals_and_declassification_package_audit() {
    let negative_cases: &[(&str, &str)] = &[
        (
            "branch_on_secret_bool_transition",
            r#"use {omega}/language/core/secret.omg as secret;
public machine bad(flag: |secret|::Secret<bool>) -> u64 {
    transition flag {
        true -> yes(),
        false -> no()
    }
    machine yes() -> u64 { 1u64 }
    machine no() -> u64 { 0u64 }
}
"#,
        ),
        (
            "branch_on_secret_bool_match",
            r#"use {omega}/language/core/secret.omg as secret;
public machine bad(flag: |secret|::Secret<bool>) -> u64 {
    match flag {
        true -> 1u64,
        false -> 0u64
    }
}
"#,
        ),
        (
            "branch_on_secret_u64_match",
            r#"use {omega}/language/core/secret.omg as secret;
public machine bad(value: |secret|::Secret<u64>) -> u64 {
    match value {
        0u64 -> 1u64,
        _ -> 2u64
    }
}
"#,
        ),
        (
            "index_array_with_secret_u64",
            r#"use {omega}/language/core/secret.omg as secret;
public machine bad(table: [u64; 4], idx: |secret|::Secret<u64>) -> u64 {
    table[idx]
}
"#,
        ),
        (
            "divide_by_secret_u64",
            r#"use {omega}/language/core/secret.omg as secret;
public machine bad(num: u64, den: |secret|::Secret<u64>) -> |secret|::Secret<u64> {
    num / den
}
"#,
        ),
        (
            "remainder_by_secret_u64",
            r#"use {omega}/language/core/secret.omg as secret;
public machine bad(num: u64, den: |secret|::Secret<u64>) -> |secret|::Secret<u64> {
    num % den
}
"#,
        ),
        (
            "shift_left_by_secret_u64",
            r#"use {omega}/language/core/secret.omg as secret;
public machine bad(value: |secret|::Secret<u64>, shift: |secret|::Secret<u64>) -> |secret|::Secret<u64> {
    value << shift
}
"#,
        ),
        (
            "shift_right_by_secret_u64",
            r#"use {omega}/language/core/secret.omg as secret;
public machine bad(value: |secret|::Secret<u64>, shift: |secret|::Secret<u64>) -> |secret|::Secret<u64> {
    value >> shift
}
"#,
        ),
        (
            "strip_secrecy_with_as",
            r#"use {omega}/language/core/secret.omg as secret;
public machine bad(value: |secret|::Secret<u64>) -> u64 {
    value as u64
}
"#,
        ),
        (
            "mutable_public_to_secret_slice_cast",
            r#"use {omega}/language/core/secret.omg as secret;
public machine bad(bytes: @mutable [u8]) {
    let _secret_view: @mutable [|secret|::Secret<u8>] = bytes as @mutable [|secret|::Secret<u8>];
}
"#,
        ),
        (
            "declassify_inside_reaches_none",
            r#"use {omega}/language/core/secret.omg as secret;
public machine bad(value: |secret|::Secret<u64>) -> u64 reaches none {
    |secret|::declassify(value)
}
"#,
        ),
    ];

    for (case_name, source) in negative_cases {
        let scratch = project::stage(&format!("secret-neg-{case_name}"), &[("main.omg", source)]);
        let output = project::omega(
            scratch.path(),
            &["--check", "--target", "linux_x86_64", "main.omg"],
        );
        assert!(
            !output.status.success(),
            "negative twin `{case_name}` must be refused by `omega --check`, but succeeded:\n{}",
            project::combined_output(&output)
        );
    }

    // Verify `omega packages audit` reports `Declassification` reach for releasing
    // public machines while keeping secret-only processing machines free of it.
    let audit_pkg = project::stage(
        "secret-package-audit-declassification",
        &[
            (
                "build.omg",
                r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "secret_audit_pkg" };
}
"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/secret.omg as secret;

public machine process_secret(
    left: |secret|::Secret<u64>,
    right: |secret|::Secret<u64>
) -> |secret|::Secret<u64>
    reaches none
{
    |secret|::select(left == right, left, right)
}

public machine release_secret(
    left: |secret|::Secret<u64>,
    right: |secret|::Secret<u64>
) -> u64
    reaches |secret|::Declassification
{
    |secret|::declassify(|secret|::select(left == right, left, right))
}
"#,
            ),
        ],
    );
    let audit = project::omega_command(audit_pkg.path())
        .env("OMEGA_LIBRARY_ROOT", project::library_root_directory())
        .args(["packages", "audit", "--offline", "--target", "linux_x86_64"])
        .output()
        .expect("run omega packages audit");
    let audit_report = String::from_utf8(audit.stdout).unwrap();
    assert_eq!(
        audit.status.code(),
        Some(0),
        "expected clean package audit:\n{audit_report}\n{}",
        String::from_utf8_lossy(&audit.stderr)
    );
    for (machine_name, expected_reach) in [
        ("process_secret", &[][..]),
        ("release_secret", &["Declassification"][..]),
    ] {
        let heading =
            format!(r#"  callable "secret_audit_pkg"::"main.omg::{machine_name}" role Public"#);
        let row = audit_report
            .split_once(&heading)
            .unwrap_or_else(|| panic!("missing audit row for `{machine_name}`:\n{audit_report}"))
            .1
            .split("\n  callable ")
            .next()
            .unwrap();
        let checked = row
            .lines()
            .find_map(|line| line.trim().strip_prefix("checked-reach "))
            .unwrap_or_else(|| panic!("missing checked-reach for `{machine_name}`:\n{row}"));
        let actual: Vec<&str> = checked
            .split(", ")
            .filter(|service| *service != "[]")
            .map(|service| {
                service
                    .split_once("]::")
                    .unwrap_or_else(|| panic!("unexpected service format `{service}`"))
                    .1
                    .trim_matches('"')
            })
            .collect();
        assert_eq!(actual, expected_reach, "{heading}\n{row}");
    }
}

#[test]
fn generic_secrecy_mathematical_definitions_verify_for_public_and_secret() {
    let main_source = r#"use {omega}/language/core/secret.omg as secret;

public data Pair<const S: |secret|::Secrecy> [copy]
    requires self.a < 1000u64 && self.b < 1000u64
{
    a: |secret|::Classified<u64, S>;
    b: |secret|::Classified<u64, S>;
}

let in_half<const S: |secret|::Secrecy>(x: Pair<S>): bool =
    embed(x.a) < 500 && embed(x.b) < 500;

let valid_pair<const S: |secret|::Secrecy>(x: Pair<S>): bool =
    in_half::<S>(x);

public machine add_pair<const S: |secret|::Secrecy>(
    x: Pair<S>,
    y: Pair<S>
) -> Pair<S>
    requires valid_pair::<S>(x) && valid_pair::<S>(y)
    ensures embed(result.a) == embed(x.a) + embed(y.a)
    reaches none
{
    Pair::<S> { a: x.a + y.a, b: x.b + y.b }
}

public machine main()
    reaches |secret|::Declassification
    crashes? Trap
{
    let p1: Pair<|secret|::Secrecy::Public> = Pair::<|secret|::Secrecy::Public> { a: 10u64, b: 20u64 };
    let p2: Pair<|secret|::Secrecy::Public> = add_pair::<|secret|::Secrecy::Public>(p1, p1);
    let s1: Pair<|secret|::Secrecy::Secret> = Pair::<|secret|::Secrecy::Secret> {
        a: 15u64 as |secret|::Secret<u64>,
        b: 25u64 as |secret|::Secret<u64>
    };
    let s2: Pair<|secret|::Secrecy::Secret> = add_pair::<|secret|::Secrecy::Secret>(s1, s1);
    let s2a: u64 = |secret|::declassify(s2.a);
    transition p2.a == 20u64 && s2a == 30u64 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
    let build_source = build_manifest::hosted_application_manifest(
        "secrecy_math_const_poly",
        "|app|::main",
        &["linux_x86_64"],
        &[],
        &[],
        &[],
        "",
    );
    let workspace = project::stage(
        "secrecy-math-const-poly",
        &[("main.omg", main_source), ("build.omg", &build_source)],
    );
    project::assert_omega_succeeds(
        workspace.path(),
        &[
            "--check",
            "--verify",
            "--target",
            "linux_x86_64",
            "build.omg",
        ],
    );
    project::assert_omega_succeeds(
        workspace.path(),
        &["run", "--target", "linux_x86_64", "build.omg"],
    );
}

#[test]
fn secret_packed_crypto_clmul_builds_with_every_validator_on_x86_and_arm64() {
    let main_source = r#"use {omega}/language/core/secret.omg as secret;
use {omega}/language/core/hardware/x86_64.omg as x86;
use {omega}/language/core/hardware/aarch64.omg as arm;

asm machine clmul_step_secret(
    destination: @write [|secret|::Secret<u8>; 16],
    left: @[|secret|::Secret<u8>; 16],
    right: @[|secret|::Secret<u8>; 16]
)
    crashes? Trap(|x86|::cpu_supports(|x86|::Feature::Sse2) && !|x86|::cpu_supports(|x86|::Feature::Pclmulqdq))
        || (|arm|::cpu_supports(|arm|::Feature::Neon) && !|arm|::cpu_supports(|arm|::Feature::Pmull))
    reaches none
{
    vclmul_step $destination, left, right;
    ret;
}

public machine main()
    crashes? Trap
    reaches |secret|::Declassification
{
    let a_pub: [u8; 16] = [3u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 5u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    let b_pub: [u8; 16] = [7u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 11u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    let a: [|secret|::Secret<u8>; 16] = a_pub as [|secret|::Secret<u8>; 16];
    let b: [|secret|::Secret<u8>; 16] = b_pub as [|secret|::Secret<u8>; 16];
    let out: [|secret|::Secret<u8>; 16];
    clmul_step_secret(@write out, @a, @b);
    let b0: u8 = |secret|::declassify(out[0u64]);
    transition b0 == 46u8 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
    let build_source = r#"use {omega}/language/core/hardware/x86_64.omg as x86;
use {omega}/language/core/hardware/aarch64.omg as arm;
use main.omg as app;

machine build(
    plan: @mutable BuildPlan
) {
    plan.product = BuildProduct::Application { name: "secret_clmul" };
    plan.cpu_features.linux_x86_64[0] = CpuFeatureSetting::<|x86|::Feature>::Set {
        feature: |x86|::Feature::Pclmulqdq,
        policy: CpuFeaturePolicy::Guaranteed
    };
    plan.cpu_features.linux_arm64[0] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Pmull,
        policy: CpuFeaturePolicy::Guaranteed
    };
    plan.cpu_features.linux_arm64[1] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Dit,
        policy: CpuFeaturePolicy::Guaranteed
    };
    plan.cpu_features.linux_arm64[2] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Sb,
        policy: CpuFeaturePolicy::Guaranteed
    };
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
}
"#;
    let workspace = project::stage(
        "secret-packed-crypto-clmul",
        &[("main.omg", main_source), ("build.omg", build_source)],
    );
    project::assert_omega_succeeds(
        workspace.path(),
        &[
            "build",
            "--target",
            "linux_x86_64",
            "--every-validator",
            "--build-dir",
            "out_x64",
            "build.omg",
        ],
    );
    project::assert_omega_succeeds(
        workspace.path(),
        &[
            "build",
            "--target",
            "linux_arm64",
            "--every-validator",
            "--build-dir",
            "out_a64",
            "build.omg",
        ],
    );
}

#[test]
fn inlined_secret_helper_preserves_aarch64_dit_and_sb_frame() {
    let main_source = r#"use {omega}/language/core/secret.omg;

machine xor_secret_pair(
    a: @[|secret|::Secret<u8>; 4],
    b: @[|secret|::Secret<u8>; 4]
) -> [|secret|::Secret<u8>; 4]
    reaches none
{
    [
        a[0u64] ^ b[0u64],
        a[1u64] ^ b[1u64],
        a[2u64] ^ b[2u64],
        a[3u64] ^ b[3u64]
    ]
}

machine wrapper_secret(
    a: @[|secret|::Secret<u8>; 4],
    b: @[|secret|::Secret<u8>; 4],
    out: @mutable [|secret|::Secret<u8>; 4]
)
    reaches none
{
    $out = xor_secret_pair(a, b);
}

public machine main()
    crashes? Trap
    reaches |secret|::Declassification
{
    let a: [|secret|::Secret<u8>; 4] = [0x11u8, 0x22u8, 0x33u8, 0x44u8] as [|secret|::Secret<u8>; 4];
    let b: [|secret|::Secret<u8>; 4] = [0x01u8, 0x02u8, 0x03u8, 0x04u8] as [|secret|::Secret<u8>; 4];
    mutable out: [|secret|::Secret<u8>; 4];
    wrapper_secret(@a, @b, @mutable out);
    let b0: u8 = |secret|::declassify(out[0u64]);
    transition b0 == 0x10u8 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
    let build_source = r#"use {omega}/language/core/hardware/aarch64.omg as arm;
use main.omg as app;

machine build(
    plan: @mutable BuildPlan
) {
    plan.product = BuildProduct::Application { name: "inlined_secret_dit" };
    plan.cpu_features.linux_arm64[0] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Dit,
        policy: CpuFeaturePolicy::Guaranteed
    };
    plan.cpu_features.linux_arm64[1] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Sb,
        policy: CpuFeaturePolicy::Guaranteed
    };
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
}
"#;
    let workspace = project::stage(
        "inlined-secret-dit-frame",
        &[("main.omg", main_source), ("build.omg", build_source)],
    );
    project::assert_omega_succeeds(
        workspace.path(),
        &[
            "build",
            "--target",
            "linux_arm64",
            "--every-validator",
            "--build-dir",
            "out_a64",
            "build.omg",
        ],
    );
    let tsv = std::fs::read_to_string(workspace.path().join("out_a64/omega-symbols.tsv"))
        .expect("read omega-symbols.tsv");
    let elf = std::fs::read(workspace.path().join("out_a64/inlined_secret_dit"))
        .expect("read linux_arm64 ELF");
    // Locate wrapper_secret (which inlines xor_secret_pair) or xor_secret_pair itself
    // and verify the emitted AArch64 instructions include `msr DIT, #1` (0xd503415f)
    // and `sb` (0xd50330ff).
    let target_line = tsv
        .lines()
        .find(|line| line.contains("wrapper_secret"))
        .or_else(|| tsv.lines().find(|line| line.contains("xor_secret_pair")))
        .or_else(|| tsv.lines().find(|line| line.starts_with("main\t")))
        .expect("expected wrapper_secret, xor_secret_pair, or main symbol");
    let cols: Vec<&str> = target_line.split('\t').collect();
    let text_offset: usize = cols[2].parse().expect("text_offset");
    let byte_count: usize = cols[3].parse().expect("byte_count");
    let code_start = 0x1000usize + text_offset;
    let slice = &elf[code_start..code_start + byte_count];
    let mut saw_enable_dit = false;
    let mut saw_sb = false;
    for chunk in slice.chunks_exact(4) {
        let word = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        if word == 0xd503_415f {
            saw_enable_dit = true;
        }
        if word == 0xd503_30ff {
            saw_sb = true;
        }
    }
    assert!(
        saw_enable_dit && saw_sb,
        "inlined secret function must keep AArch64 DIT+SB frame (dit={saw_enable_dit}, sb={saw_sb}, line={target_line})"
    );
}
