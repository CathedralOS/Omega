// We verify multi-target saved Psi publication: isolated per-target output failures,
// source-free consumption across all hosted targets, macOS foreign-import agreement,
// and saved case predicates.
#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::{Path, PathBuf};

fn extract_psi_manifest(report: &str) -> String {
    report
        .lines()
        .find_map(|line| line.strip_prefix("Psi manifest "))
        .unwrap_or_else(|| panic!("missing Psi manifest line in:\n{report}"))
        .to_owned()
}

fn emit_psi_for_targets(
    producer_directory: &Path,
    artifact_path: &Path,
    targets: &[&str],
) -> String {
    let artifact_text = artifact_path.to_str().unwrap();
    let mut arguments = vec!["--emit-psi", artifact_text];
    for target_name in targets {
        arguments.extend(["--target", *target_name]);
    }
    arguments.push("build.omg");
    let output = project::omega(producer_directory, &arguments);
    assert!(
        output.status.success(),
        "{}",
        project::combined_output(&output)
    );
    extract_psi_manifest(&String::from_utf8(output.stdout).unwrap())
}

fn assert_published_executables(root_directory: &Path, report: &str, expected: &[(&str, &[u8])]) {
    let executables: Vec<PathBuf> = report
        .lines()
        .filter_map(|line| line.strip_prefix("executable "))
        .map(PathBuf::from)
        .collect();
    assert_eq!(executables.len(), expected.len(), "{report}");
    for (executable_path, (relative_path, expected_magic)) in executables.iter().zip(expected) {
        assert!(
            fs::read(executable_path)
                .unwrap()
                .starts_with(expected_magic),
            "{relative_path}"
        );
        assert_eq!(
            executable_path.canonicalize().unwrap(),
            root_directory.join(relative_path).canonicalize().unwrap()
        );
    }
}

// The callback writes a record through a slice. Its public frame is opaque
// even though the generic wrapper owns the buffer locally.
#[test]
fn saved_callback_keeps_the_selected_write_ceiling() {
    let source = include_str!("../../fixtures/callables/run/opaque_callback_local/main.omg");
    let scratch_directory = project::stage("saved-callback-frame", &[("main.omg", source)]);
    let root_directory = scratch_directory.path();
    project::assert_omega_succeeds(root_directory, &["--emit-psi", "program.psi", "main.omg"]);
    fs::remove_file(root_directory.join("main.omg")).unwrap();
    let reopened = project::omega(root_directory, &["run", "program.psi"]);
    assert!(
        reopened.status.success() && reopened.stdout.is_empty(),
        "{reopened:?}"
    );
}

#[test]
fn a_failed_target_preserves_earlier_and_later_publications() {
    let scratch_directory = TemporaryDirectory::create("saved-target-publication", false).unwrap();
    let root_directory = scratch_directory.path();
    let fixture_directory =
        project::workspace_fixture_directory("calls/run/scalar_contract_route_exit");
    for file_name in ["main.omg", "build.omg"] {
        fs::copy(
            fixture_directory.join(file_name),
            root_directory.join(file_name),
        )
        .unwrap();
    }

    let targets = ["linux_arm64", "linux_x86_64", "windows_x86_64"];
    let manifest = emit_psi_for_targets(
        root_directory,
        &root_directory.join("product.psi"),
        &targets,
    );

    fs::create_dir(root_directory.join("out")).unwrap();
    fs::write(root_directory.join("out/linux_x86_64"), b"occupied").unwrap();
    let mut batch_arguments = vec![
        "--trusted-artifact",
        manifest.as_str(),
        "--build-dir",
        "out",
    ];
    for target_name in targets {
        batch_arguments.extend(["--target", target_name]);
    }
    batch_arguments.push("product.psi");
    let batch = project::omega(root_directory, &batch_arguments);
    assert_eq!(batch.status.code(), Some(1), "{batch:?}");
    let errors = String::from_utf8(batch.stderr).unwrap();
    assert!(errors.contains("target linux_x86_64 failed"), "{errors}");
    assert_eq!(
        fs::read(root_directory.join("out/linux_x86_64")).unwrap(),
        b"occupied"
    );

    let report = String::from_utf8(batch.stdout).unwrap();
    assert_published_executables(
        root_directory,
        &report,
        &[
            ("out/linux_arm64/omega-program", b"\x7fELF"),
            ("out/windows_x86_64/omega-program.exe", b"MZ"),
        ],
    );
}

#[test]
fn saved_psi_consumes_after_producer_exits_across_all_hosted_targets() {
    let workspace = TemporaryDirectory::create("saved-psi-after-producer-exit", false).unwrap();
    let producer_directory = workspace.path().join("producer");
    let consumer_directory = workspace.path().join("consumer");
    fs::create_dir_all(&consumer_directory).unwrap();
    project::write(
        &producer_directory,
        &[
            (
                "main.omg",
                &build_manifest::trap_check_program(
                    "",
                    "",
                    "    let value: i64 = 19 + 23;",
                    "value == 42",
                ),
            ),
            (
                "build.omg",
                &build_manifest::hosted_application_manifest(
                    "saved_after_exit",
                    "|app|::main",
                    build_manifest::ALL_HOSTED_TARGETS,
                    &[],
                    &[],
                    &[],
                    "",
                ),
            ),
        ],
    );

    let manifest = emit_psi_for_targets(
        &producer_directory,
        &consumer_directory.join("product.psi"),
        build_manifest::ALL_HOSTED_TARGETS,
    );

    fs::remove_dir_all(&producer_directory).unwrap();
    assert!(!producer_directory.exists());

    let inspect_report = project::assert_omega_succeeds(
        &consumer_directory,
        &["psi", "inspect", "--artifact", "product.psi"],
    );
    assert!(
        inspect_report.contains("psi program_fingerprint="),
        "{inspect_report}"
    );

    for run_arguments in [
        &["run", "product.psi"][..],
        &["run", "--trusted-artifact", &manifest, "product.psi"][..],
    ] {
        let ran = project::omega(&consumer_directory, run_arguments);
        assert!(
            ran.status.success() && ran.stderr.is_empty(),
            "{run_arguments:?}: {}",
            project::combined_output(&ran)
        );
    }

    let mut compile_arguments = vec!["--trusted-artifact", &manifest, "--build-dir", "out"];
    for target_name in build_manifest::ALL_HOSTED_TARGETS {
        compile_arguments.extend(["--target", *target_name]);
    }
    compile_arguments.push("product.psi");
    let built = project::omega(&consumer_directory, &compile_arguments);
    assert!(
        built.status.success(),
        "{}",
        project::combined_output(&built)
    );
    let report = String::from_utf8(built.stdout).unwrap();
    assert_published_executables(
        &consumer_directory,
        &report,
        &[
            ("out/linux_arm64/omega-program", b"\x7fELF"),
            ("out/linux_x86_64/omega-program", b"\x7fELF"),
            ("out/macos_arm64/omega-program", b"\xcf\xfa\xed\xfe"),
            ("out/macos_x86_64/omega-program", b"\xcf\xfa\xed\xfe"),
            ("out/windows_x86_64/omega-program.exe", b"MZ"),
            ("out/windows_arm64/omega-program.exe", b"MZ"),
        ],
    );

    if let Some(host_profile) = target::TargetProfile::host_if_supported() {
        let binary_name = if cfg!(windows) {
            "omega-program.exe"
        } else {
            "omega-program"
        };
        let host_binary = consumer_directory
            .join("out")
            .join(host_profile.target_name())
            .join(binary_name);
        project::assert_executable_exit(&host_binary, 0, "saved Psi host native execution");
    }

    for usage_arguments in [
        &["build", "--trusted-artifact", &manifest, "product.psi"][..],
        &[
            "--trusted-artifact",
            &manifest,
            "--allow",
            "Network",
            "product.psi",
        ][..],
        &["run", "--build-input", "main.omg", "product.psi"][..],
    ] {
        let rejected = project::omega(&consumer_directory, usage_arguments);
        assert_eq!(
            rejected.status.code(),
            Some(64),
            "{usage_arguments:?}: {}",
            project::combined_output(&rejected)
        );
    }

    let wrong_manifest = "0".repeat(64);
    for refusal_arguments in [
        &["--trusted-artifact", &wrong_manifest, "product.psi"][..],
        &[
            "--trusted-artifact",
            &manifest,
            "--max-psi-input-bytes",
            "8",
            "product.psi",
        ][..],
    ] {
        let refused = project::omega(&consumer_directory, refusal_arguments);
        assert_eq!(
            refused.status.code(),
            Some(1),
            "{refusal_arguments:?}: {}",
            project::combined_output(&refused)
        );
    }
}

#[cfg(all(
    target_os = "macos",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
#[test]
fn macos_host_consumes_saved_psi_with_foreign_imports_and_agrees_natively() {
    let target_name = project::host_target_name();
    let expected_cpu_type: [u8; 4] = if cfg!(target_arch = "x86_64") {
        0x0100_0007u32.to_le_bytes()
    } else {
        0x0100_000cu32.to_le_bytes()
    };

    let workspace = TemporaryDirectory::create("macos-saved-psi-foreign", false).unwrap();
    let producer_directory = workspace.path().join("producer");
    let consumer_directory = workspace.path().join("consumer");
    fs::create_dir_all(&consumer_directory).unwrap();
    project::write(
        &producer_directory,
        &[
            (
                "main.omg",
                r#"use {omega}/language/core/authority/process_authority.omg;

public data Transform [copy] { a: f64; b: f64; c: f64; d: f64; tx: f64; ty: f64; }

public boundary trait AffineTransforms {
    machine make(a: f64, b: f64, c: f64, d: f64, tx: f64, ty: f64) -> Transform reaches none;
}

public boundary trait Streams {
    machine write(fd: i32, bytes: @[u8; 3], count: u64) -> i64
    requires count <= 3u64
    reaches |process_authority|::StandardOutput;
}

machine main() reaches AffineTransforms + |process_authority|::StandardOutput crashes? Trap {
    let t: Transform = AffineTransforms::make(1.25, -2.5, 3.75, -4.0, 5.5, -6.25);
    transition t.a == 1.25
        && t.b == -2.5
        && t.c == 3.75
        && t.d == -4.0
        && t.tx == 5.5
        && t.ty == -6.25
    {
        true -> emit(),
        false -> failed(),
    }
    machine emit() reaches |process_authority|::StandardOutput crashes? Trap {
        mutable message: [u8; 3];
        message[0] = 79u8;
        message[1] = 75u8;
        message[2] = 10u8;
        let written: i64 = Streams::write(1i32, @message, 3u64);
        transition written == 3i64 {
            true -> ok(),
            false -> failed(),
        }
    }
    machine ok() {}
    machine failed() crashes Trap { crash Trap; }
}
"#,
            ),
            (
                "build.omg",
                &format!(
                    r#"use main.omg as app;
use {{omega}}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "macos_saved_psi_foreign" }};
    Build::bind(builder, {target_name}::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::AffineTransforms::make>(builder, {target_name},
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::MachODylibSymbol {{
            install_name: "/System/Library/Frameworks/CoreGraphics.framework/Versions/A/CoreGraphics",
            symbol: "_CGAffineTransformMake"
        }} }});
    Build::bind_native::<|app|::Streams::write>(builder, {target_name},
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::MachODylibSymbol {{
            install_name: "/usr/lib/libSystem.B.dylib",
            symbol: "_write"
        }} }});
}}
"#
                ),
            ),
        ],
    );

    let manifest = emit_psi_for_targets(
        &producer_directory,
        &consumer_directory.join("product.psi"),
        &[target_name],
    );
    project::assert_omega_succeeds(
        &producer_directory,
        &[
            "packages",
            "update",
            "--project",
            ".",
            "--offline",
            "--target",
            target_name,
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "--dangerously-accept-all",
        ],
    );
    let lock_path = workspace.path().join("approved.lock");
    fs::rename(producer_directory.join("omega.lock"), &lock_path).unwrap();
    let approval_digest = wire::crypto::blake3::hash(&fs::read(&lock_path).unwrap())
        .to_hex()
        .to_string();

    fs::remove_dir_all(&producer_directory).unwrap();
    assert!(!producer_directory.exists());

    let absent_sdk = consumer_directory.join("absent-sdk");
    let consumer_omega = |arguments: &[&str]| {
        project::omega_with_env(
            &consumer_directory,
            arguments,
            &[
                ("OMEGA_LIBRARY_ROOT", absent_sdk.to_str().unwrap()),
                ("OMEGA_HOST_PACKAGE_LOCK", lock_path.to_str().unwrap()),
                ("OMEGA_HOST_PACKAGE_LOCK_BLAKE3", &approval_digest),
            ],
        )
    };

    let untrusted = consumer_omega(&[
        "--target",
        target_name,
        "--build-dir",
        "untrusted_out",
        "product.psi",
    ]);
    project::assert_output_refused(
        &untrusted,
        &["requires --trusted-artifact"],
        "untrusted native",
    );
    assert!(!consumer_directory.join("untrusted_out").exists());

    for run_arguments in [
        &["run", "--target", target_name, "product.psi"][..],
        &[
            "run",
            "--trusted-artifact",
            &manifest,
            "--target",
            target_name,
            "product.psi",
        ][..],
    ] {
        let psi = consumer_omega(run_arguments);
        assert!(
            psi.status.success() && psi.stdout == b"OK\n" && psi.stderr.is_empty(),
            "{run_arguments:?}: {psi:?}"
        );
    }

    let built = consumer_omega(&[
        "--trusted-artifact",
        &manifest,
        "--target",
        target_name,
        "--build-dir",
        "out",
        "product.psi",
    ]);
    assert!(
        built.status.success(),
        "{}",
        project::combined_output(&built)
    );
    let report = String::from_utf8(built.stdout).unwrap();
    let executable_path = report
        .lines()
        .find_map(|line| line.strip_prefix("executable "))
        .map(PathBuf::from)
        .unwrap_or_else(|| panic!("missing executable line in report:\n{report}"));
    let executable_bytes = fs::read(&executable_path).unwrap();
    assert!(executable_bytes.starts_with(b"\xcf\xfa\xed\xfe"));
    assert_eq!(&executable_bytes[4..8], &expected_cpu_type);

    let native = project::assert_executable_exit(&executable_path, 0, "macOS saved Psi native");
    assert_eq!(native.stdout, b"OK\n");
    assert!(native.stderr.is_empty());
}

#[test]
fn saved_case_predicate_survives_separate_consumption() {
    let fixture_directory =
        project::repository_root().join("samples/spec/verification/saved_case_predicate");
    let consumer_directory = TemporaryDirectory::create("saved-case-consumer", false).unwrap();
    let publish = |case_name: &str, artifact_name: &str| {
        let producer_directory = TemporaryDirectory::create("saved-case-producer", false).unwrap();
        for file_name in ["build.omg", "main.omg"] {
            fs::copy(
                fixture_directory.join(case_name).join(file_name),
                producer_directory.path().join(file_name),
            )
            .unwrap();
        }
        let artifact_path = consumer_directory.path().join(artifact_name);
        let result = project::omega(
            producer_directory.path(),
            &[
                "--emit-psi",
                artifact_path.to_str().unwrap(),
                "--target",
                "linux_x86_64",
                "build.omg",
            ],
        );
        let producer_path = producer_directory.path().to_owned();
        drop(producer_directory);
        assert!(!producer_path.exists());
        result
    };

    let positive = publish("local", "product.psi");
    assert!(positive.status.success(), "{positive:?}");
    let manifest = extract_psi_manifest(&String::from_utf8(positive.stdout).unwrap());
    let absent_library = consumer_directory.path().join("absent-library");
    for trust_arguments in [&[][..], &["--trusted-artifact", manifest.as_str()][..]] {
        let mut run_arguments = vec!["run"];
        run_arguments.extend_from_slice(trust_arguments);
        run_arguments.extend(["--target", "linux_x86_64", "product.psi"]);
        let ran = project::omega_with_env(
            consumer_directory.path(),
            &run_arguments,
            &[("OMEGA_LIBRARY_ROOT", absent_library.to_str().unwrap())],
        );
        assert!(
            ran.status.success() && ran.stdout.is_empty() && ran.stderr.is_empty(),
            "{ran:?}"
        );
    }

    let negative = publish("invalid_local", "invalid.psi");
    let errors = project::assert_output_refused(
        &negative,
        &["cannot prove selected case for payload access"],
        "invalid saved case predicate",
    );
    let twin_source = fs::read_to_string(fixture_directory.join("invalid_local/main.omg")).unwrap();
    let (line_number, column_number) = twin_source
        .lines()
        .enumerate()
        .find_map(|(line_index, line_text)| {
            line_text
                .find("choice.amount")
                .map(|start| (line_index + 1, start + "choice.".len() + 1))
        })
        .unwrap();
    assert!(
        errors
            .lines()
            .any(|message| message.ends_with(&format!("main.omg:{line_number}:{column_number}"))),
        "{errors}"
    );
    assert!(!consumer_directory.path().join("invalid.psi").exists());
}
