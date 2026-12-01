//! An unavailable output directory affects only its own target of a saved Psi build.
#[path = "support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;

#[test]
fn a_failed_target_preserves_earlier_and_later_publications() {
    let project = TemporaryDirectory::create("saved-target-publication", false).unwrap();
    let root = project.path();
    let run = |args: &[&str]| {
        let mut args = args.to_vec();
        for target in ["linux_arm64", "linux_x86_64", "windows_x86_64"] {
            args.extend(["--target", target]);
        }
        project::omega(root, &args)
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
    let mut emit_args = vec!["--emit-psi", saved_path.to_str().unwrap()];
    for target in all_targets {
        emit_args.extend(["--target", target]);
    }
    emit_args.push("build.omg");
    let issued = project::omega(&producer, &emit_args);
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
    let inspect_out = String::from_utf8(inspected.stdout).unwrap();
    assert!(
        inspect_out.contains("psi program_fingerprint="),
        "{inspect_out}"
    );

    // Interpret both contained (untrusted) and trusted saved Psi.
    for args in [
        vec!["run", "product.psi"],
        vec!["run", "--trusted-artifact", &manifest, "product.psi"],
    ] {
        let ran = project::omega(&consumer, &args);
        let stderr = String::from_utf8_lossy(&ran.stderr);
        assert!(ran.status.success(), "{args:?}: {stderr}");
        assert!(
            stderr.lines().any(|line| line == "Psi exit 0"),
            "{args:?}: {stderr}"
        );
    }

    // Compile the saved Psi to every hosted target in one consumer invocation.
    let mut compile_args = vec!["--trusted-artifact", &manifest, "--build-dir", "out"];
    for target in all_targets {
        compile_args.extend(["--target", target]);
    }
    compile_args.push("product.psi");
    let built = project::omega(&consumer, &compile_args);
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
    for usage_args in [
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
        let rejected = project::omega(&consumer, &usage_args);
        assert_eq!(
            rejected.status.code(),
            Some(64),
            "{usage_args:?}: {}",
            String::from_utf8_lossy(&rejected.stderr)
        );
    }

    let wrong_manifest = "0".repeat(64);
    for refusal_args in [
        vec!["--trusted-artifact", &wrong_manifest, "product.psi"],
        vec![
            "--trusted-artifact",
            &manifest,
            "--max-psi-input-bytes",
            "8",
            "product.psi",
        ],
    ] {
        let refused = project::omega(&consumer, &refusal_args);
        assert_eq!(
            refused.status.code(),
            Some(1),
            "{refusal_args:?}: {}",
            String::from_utf8_lossy(&refused.stderr)
        );
    }
}
