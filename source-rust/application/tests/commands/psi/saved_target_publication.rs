// We verify multi-target saved Psi publication: isolated per-target output failures,
// source-free consumption across all hosted targets, macOS foreign-import agreement,
// and saved case predicates.
#[path = "../../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;

// The callback writes a record through a slice. Its public frame is opaque
// even though the generic wrapper owns the buffer locally.
#[test]
fn saved_callback_keeps_the_selected_write_ceiling() {
    let source = include_str!("../../fixtures/callables/run/opaque_callback_local/main.omg");
    let scratch = project::stage("saved-callback-frame", &[("main.omg", source)]);
    let root = scratch.path();
    let issued = project::omega(root, &["--emit-psi", "program.psi", "main.omg"]);
    assert!(issued.status.success(), "{issued:?}");
    fs::remove_file(root.join("main.omg")).unwrap();
    let reopened = project::omega(root, &["run", "program.psi"]);
    assert!(reopened.status.success(), "{reopened:?}");
    assert!(reopened.stdout.is_empty(), "{reopened:?}");
}

#[test]
fn a_failed_target_preserves_earlier_and_later_publications() {
    let project = TemporaryDirectory::create("saved-target-publication", false).unwrap();
    let root = project.path();
    let run = |command_arguments: &[&str]| {
        let mut command_arguments = command_arguments.to_vec();
        for target in ["linux_arm64", "linux_x86_64", "windows_x86_64"] {
            command_arguments.extend(["--target", target]);
        }
        project::omega(root, &command_arguments)
    };
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/calls/run/scalar_contract_route_exit");
    for file in ["main.omg", "build.omg"] {
        fs::copy(fixture.join(file), root.join(file)).unwrap();
    }

    let issued = run(&["--emit-psi", "product.psi", "build.omg"]);
    assert!(issued.status.success(), "{issued:?}");
    let report = String::from_utf8(issued.stdout).unwrap();
    let manifest = report
        .lines()
        .find_map(|line| line.strip_prefix("Psi manifest "))
        .unwrap();

    fs::create_dir(root.join("out")).unwrap();
    fs::write(root.join("out/linux_x86_64"), b"occupied").unwrap();
    let batch = run(&[
        "--trusted-artifact",
        manifest,
        "--build-dir",
        "out",
        "product.psi",
    ]);
    assert_eq!(batch.status.code(), Some(1), "{batch:?}");
    let errors = String::from_utf8(batch.stderr).unwrap();
    assert!(errors.contains("target linux_x86_64 failed"), "{errors}");
    assert_eq!(
        fs::read(root.join("out/linux_x86_64")).unwrap(),
        b"occupied"
    );

    let report = String::from_utf8(batch.stdout).unwrap();
    let executables: Vec<_> = report
        .lines()
        .filter_map(|line| line.strip_prefix("executable "))
        .map(std::path::PathBuf::from)
        .collect();
    assert_eq!(executables.len(), 2, "{report}");
    for (executable, (file, signature)) in executables.iter().zip([
        ("out/linux_arm64/omega-program", b"\x7fELF".as_slice()),
        ("out/windows_x86_64/omega-program.exe", b"MZ".as_slice()),
    ]) {
        assert!(
            fs::read(executable).unwrap().starts_with(signature),
            "{file}"
        );
        assert_eq!(
            executable.canonicalize().unwrap(),
            root.join(file).canonicalize().unwrap()
        );
    }
}

#[test]
fn saved_psi_consumes_after_producer_exits_across_all_hosted_targets() {
    let workspace = TemporaryDirectory::create("saved-psi-after-producer-exit", false).unwrap();
    let producer = workspace.path().join("producer");
    let consumer = workspace.path().join("consumer");
    fs::create_dir_all(&producer).unwrap();
    fs::create_dir_all(&consumer).unwrap();

    fs::write(
        producer.join("main.omg"),
        "machine main() crashes? Trap {\n    let value: i64 = 19 + 23;\n    transition value == 42 {\n        true -> ok(),\n        false -> bad(),\n    }\n    machine ok() {}\n    machine bad() crashes Trap { crash Trap; }\n}\n",
    )
    .unwrap();
    fs::write(
        producer.join("build.omg"),
        "use main.omg as app;\n\
         machine build(builder: @mutable BuildPlan) {\n\
             builder.product = BuildProduct::Application { name: \"saved_after_exit\" };\n\
             Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);\n\
             Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);\n\
             Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);\n\
             Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);\n\
             Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);\n\
             Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);\n\
         }\n",
    )
    .unwrap();

    let all_targets = [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
        "windows_x86_64",
        "windows_arm64",
    ];
    let saved_path = consumer.join("product.psi");
    let mut emit_arguments = vec!["--emit-psi", saved_path.to_str().unwrap()];
    for target in all_targets {
        emit_arguments.extend(["--target", target]);
    }
    emit_arguments.push("build.omg");
    let issued = project::omega(&producer, &emit_arguments);
    assert!(
        issued.status.success(),
        "{}",
        String::from_utf8_lossy(&issued.stderr)
    );
    let manifest = String::from_utf8(issued.stdout)
        .unwrap()
        .lines()
        .find_map(|line| line.strip_prefix("Psi manifest "))
        .expect("emit-psi reports manifest identity")
        .to_owned();

    // Remove the entire producer tree after the producer process has exited.
    fs::remove_dir_all(&producer).unwrap();
    assert!(!producer.exists());

    // Inspect the saved artifact without any source tree.
    let inspected = project::omega(&consumer, &["psi", "inspect", "--artifact", "product.psi"]);
    assert!(
        inspected.status.success(),
        "{}",
        String::from_utf8_lossy(&inspected.stderr)
    );
    let inspect_output = String::from_utf8(inspected.stdout).unwrap();
    assert!(
        inspect_output.contains("psi program_fingerprint="),
        "{inspect_output}"
    );

    // Interpret both contained (untrusted) and trusted saved Psi.
    for command_arguments in [
        vec!["run", "product.psi"],
        vec!["run", "--trusted-artifact", &manifest, "product.psi"],
    ] {
        let ran = project::omega(&consumer, &command_arguments);
        let stderr = String::from_utf8_lossy(&ran.stderr);
        assert!(ran.status.success(), "{command_arguments:?}: {stderr}");
        assert!(stderr.is_empty(), "{command_arguments:?}: {stderr}");
    }

    // Compile the saved Psi to every hosted target in one consumer invocation.
    let mut compile_arguments = vec!["--trusted-artifact", &manifest, "--build-dir", "out"];
    for target in all_targets {
        compile_arguments.extend(["--target", target]);
    }
    compile_arguments.push("product.psi");
    let built = project::omega(&consumer, &compile_arguments);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let report = String::from_utf8(built.stdout).unwrap();
    let executables: Vec<_> = report
        .lines()
        .filter_map(|line| line.strip_prefix("executable "))
        .map(std::path::PathBuf::from)
        .collect();
    assert_eq!(executables.len(), all_targets.len(), "{report}");
    let expected = [
        ("out/linux_arm64/omega-program", b"\x7fELF".as_slice()),
        ("out/linux_x86_64/omega-program", b"\x7fELF".as_slice()),
        (
            "out/macos_arm64/omega-program",
            b"\xcf\xfa\xed\xfe".as_slice(),
        ),
        (
            "out/macos_x86_64/omega-program",
            b"\xcf\xfa\xed\xfe".as_slice(),
        ),
        ("out/windows_x86_64/omega-program.exe", b"MZ".as_slice()),
        ("out/windows_arm64/omega-program.exe", b"MZ".as_slice()),
    ];
    for (executable, (relative, magic)) in executables.iter().zip(expected) {
        let bytes = fs::read(executable).unwrap();
        assert!(bytes.starts_with(magic), "{relative}");
        assert_eq!(
            executable.canonicalize().unwrap(),
            consumer.join(relative).canonicalize().unwrap()
        );
    }

    // Execute the host's native binary and confirm agreement with Psi.
    if let Some(host) = target::TargetProfile::host_if_supported() {
        let binary_name = if cfg!(windows) {
            "omega-program.exe"
        } else {
            "omega-program"
        };
        let host_binary = consumer
            .join("out")
            .join(host.target_name())
            .join(binary_name);
        let native = std::process::Command::new(&host_binary)
            .current_dir(&consumer)
            .stdin(std::process::Stdio::null())
            .output()
            .unwrap();
        assert!(
            native.status.success(),
            "native exit {:?}, stderr={}",
            native.status.code(),
            String::from_utf8_lossy(&native.stderr)
        );
    }

    // Negative controls: CLI usage errors (64) and consumer admission refusals (1).
    for usage_arguments in [
        vec!["build", "--trusted-artifact", &manifest, "product.psi"],
        vec![
            "--trusted-artifact",
            &manifest,
            "--allow",
            "Network",
            "product.psi",
        ],
        vec!["run", "--build-input", "main.omg", "product.psi"],
    ] {
        let rejected = project::omega(&consumer, &usage_arguments);
        assert_eq!(
            rejected.status.code(),
            Some(64),
            "{usage_arguments:?}: {}",
            String::from_utf8_lossy(&rejected.stderr)
        );
    }

    let wrong_manifest = "0".repeat(64);
    for refusal_arguments in [
        vec!["--trusted-artifact", &wrong_manifest, "product.psi"],
        vec![
            "--trusted-artifact",
            &manifest,
            "--max-psi-input-bytes",
            "8",
            "product.psi",
        ],
    ] {
        let refused = project::omega(&consumer, &refusal_arguments);
        assert_eq!(
            refused.status.code(),
            Some(1),
            "{refusal_arguments:?}: {}",
            String::from_utf8_lossy(&refused.stderr)
        );
    }
}

#[cfg(all(
    target_os = "macos",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
#[test]
fn macos_host_consumes_saved_psi_with_foreign_imports_and_agrees_natively() {
    let target_name = if cfg!(target_arch = "x86_64") {
        "macos_x86_64"
    } else {
        "macos_arm64"
    };
    let expected_cpu_type: [u8; 4] = if cfg!(target_arch = "x86_64") {
        0x0100_0007u32.to_le_bytes()
    } else {
        0x0100_000cu32.to_le_bytes()
    };

    let workspace = TemporaryDirectory::create("macos-saved-psi-foreign", false).unwrap();
    let producer = workspace.path().join("producer");
    let consumer = workspace.path().join("consumer");
    fs::create_dir_all(&producer).unwrap();
    fs::create_dir_all(&consumer).unwrap();

    fs::write(
        producer.join("main.omg"),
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
    )
    .unwrap();
    fs::write(
        producer.join("build.omg"),
        format!(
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
    )
    .unwrap();

    let saved_path = consumer.join("product.psi");
    let issued = project::omega(
        &producer,
        &[
            "--emit-psi",
            saved_path.to_str().unwrap(),
            "--target",
            target_name,
            "build.omg",
        ],
    );
    assert!(
        issued.status.success(),
        "{}",
        String::from_utf8_lossy(&issued.stderr)
    );
    let manifest = String::from_utf8(issued.stdout)
        .unwrap()
        .lines()
        .find_map(|line| line.strip_prefix("Psi manifest "))
        .expect("emit-psi reports manifest identity")
        .to_owned();

    // Record the host's reviewed native bindings in a lock file before removing the producer tree.
    let review = project::omega(
        &producer,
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
    assert!(
        review.status.success(),
        "packages update failed: {}",
        String::from_utf8_lossy(&review.stderr)
    );
    let lock = workspace.path().join("approved.lock");
    fs::rename(producer.join("omega.lock"), &lock).unwrap();
    let approval = {
        wire::crypto::blake3::hash(&fs::read(&lock).unwrap())
            .to_hex()
            .to_string()
    };

    // Remove producer source tree after the producer exits.
    fs::remove_dir_all(&producer).unwrap();
    assert!(!producer.exists());

    let consumer_omega = |arguments: &[&str]| {
        std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
            .env("OMEGA_LIBRARY_ROOT", consumer.join("absent-sdk"))
            .env("OMEGA_HOST_PACKAGE_LOCK", &lock)
            .env("OMEGA_HOST_PACKAGE_LOCK_BLAKE3", &approval)
            .args(arguments)
            .current_dir(&consumer)
            .stdin(std::process::Stdio::null())
            .output()
            .unwrap()
    };

    // Untrusted native compilation from saved Psi must be refused.
    let untrusted = consumer_omega(&[
        "--target",
        target_name,
        "--build-dir",
        "untrusted_out",
        "product.psi",
    ]);
    assert!(!untrusted.status.success(), "{untrusted:?}");
    assert!(
        String::from_utf8_lossy(&untrusted.stderr).contains("requires --trusted-artifact"),
        "{}",
        String::from_utf8_lossy(&untrusted.stderr)
    );
    assert!(!consumer.join("untrusted_out").exists());

    // Contained (untrusted) and trusted Psi runs both execute the reviewed CoreGraphics
    // and libSystem imports with identical stdout and exit status.
    for command_arguments in [
        vec!["run", "--target", target_name, "product.psi"],
        vec![
            "run",
            "--trusted-artifact",
            &manifest,
            "--target",
            target_name,
            "product.psi",
        ],
    ] {
        let psi = consumer_omega(&command_arguments);
        let psi_stderr = String::from_utf8_lossy(&psi.stderr);
        assert!(
            psi.status.success(),
            "{command_arguments:?} failed: {psi_stderr}"
        );
        assert_eq!(
            psi.stdout, b"OK\n",
            "{command_arguments:?} unexpected Psi stdout"
        );
        assert!(
            psi_stderr.is_empty(),
            "{command_arguments:?} unexpected Psi stderr: {psi_stderr}"
        );
    }

    // Trusted native compilation from saved Psi emits a Mach-O binary for this host.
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
        "native build from saved Psi failed: {}",
        String::from_utf8_lossy(&built.stderr)
    );
    let report = String::from_utf8(built.stdout).unwrap();
    let executable = report
        .lines()
        .find_map(|line| line.strip_prefix("executable "))
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| panic!("missing executable line in report:\n{report}"));
    let bytes = fs::read(&executable).unwrap();
    assert!(
        bytes.starts_with(b"\xcf\xfa\xed\xfe"),
        "expected Mach-O 64-bit magic"
    );
    assert_eq!(
        &bytes[4..8],
        &expected_cpu_type,
        "expected Mach-O CPU type for {target_name}"
    );

    // Execute the emitted native binary and verify exact native/Psi agreement.
    let native = std::process::Command::new(&executable)
        .current_dir(&consumer)
        .stdin(std::process::Stdio::null())
        .output()
        .unwrap();
    assert!(
        native.status.success(),
        "native exit {:?}, stderr={}",
        native.status.code(),
        String::from_utf8_lossy(&native.stderr)
    );
    assert_eq!(native.stdout, b"OK\n", "native/Psi stdout diverged");
    assert!(
        native.stderr.is_empty(),
        "unexpected native stderr: {}",
        String::from_utf8_lossy(&native.stderr)
    );
}

#[test]
fn saved_case_predicate_survives_separate_consumption() {
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../samples/spec/verification/saved_case_predicate");
    let consumer = TemporaryDirectory::create("saved-case-consumer", false).unwrap();
    let publish = |case: &str, name: &str| {
        let producer = TemporaryDirectory::create("saved-case-producer", false).unwrap();
        for file in ["build.omg", "main.omg"] {
            fs::copy(fixture.join(case).join(file), producer.path().join(file)).unwrap();
        }
        let artifact = consumer.path().join(name);
        let result = project::omega(
            producer.path(),
            &[
                "--emit-psi",
                artifact.to_str().unwrap(),
                "--target",
                "linux_x86_64",
                "build.omg",
            ],
        );
        let source = producer.path().to_owned();
        drop(producer);
        assert!(!source.exists());
        result
    };

    let positive = publish("local", "product.psi");
    assert!(positive.status.success(), "{positive:?}");
    let report = String::from_utf8(positive.stdout).unwrap();
    let manifest = report
        .lines()
        .find_map(|line| line.strip_prefix("Psi manifest "))
        .unwrap();
    for trust in [&[][..], &["--trusted-artifact", manifest][..]] {
        let run = std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(consumer.path())
            .env("OMEGA_LIBRARY_ROOT", consumer.path().join("absent-library"))
            .arg("run")
            .args(trust)
            .args(["--target", "linux_x86_64", "product.psi"])
            .stdin(std::process::Stdio::null())
            .output()
            .unwrap();
        assert!(
            run.status.success() && run.stdout.is_empty() && run.stderr.is_empty(),
            "{run:?}"
        );
    }

    let negative = publish("invalid_local", "invalid.psi");
    let errors = String::from_utf8_lossy(&negative.stderr);
    assert!(!negative.status.success(), "{negative:?}");
    assert!(
        errors.contains("cannot prove selected case for payload access"),
        "{errors}"
    );
    // The reported span must point at the payload read in the maintained twin.
    let twin = fs::read_to_string(fixture.join("invalid_local/main.omg")).unwrap();
    let (line, column) = twin
        .lines()
        .enumerate()
        .find_map(|(line, text)| {
            text.find("choice.amount")
                .map(|start| (line + 1, start + "choice.".len() + 1))
        })
        .unwrap();
    assert!(
        errors
            .lines()
            .any(|message| message.ends_with(&format!("main.omg:{line}:{column}"))),
        "{errors}"
    );
    assert!(!consumer.path().join("invalid.psi").exists());
}
