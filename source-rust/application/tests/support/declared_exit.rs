// Test-support helper verifying that a fixture's Psi run and native executable
// both terminate with `expected_native_exit.txt` and identical stdout/stderr.

#[path = "project.rs"]
pub(super) mod project;

/// Execute the fixture against its declared process status and compare the raw streams.
pub fn assert_declared_exit(project: &std::path::Path, entry: &str) {
    let expected_exit_code: i32 = std::fs::read_to_string(project.join("expected_native_exit.txt"))
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    let psi_output = project::omega(project, &["run", entry]);
    assert_eq!(
        psi_output.status.code(),
        Some(expected_exit_code),
        "{psi_output:?}"
    );
    let native_output = project::build_and_run(project, &[entry]);
    assert_eq!(
        native_output.status.code(),
        Some(expected_exit_code),
        "{native_output:?}"
    );
    assert_eq!(psi_output.stdout, native_output.stdout);
    assert_eq!(psi_output.stderr, native_output.stderr);
}
