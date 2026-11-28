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
