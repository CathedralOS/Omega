// Test-support helper verifying that a fixture's Psi run and native executable
// both terminate with `expected_native_exit.txt` and identical stdout/stderr.

#[path = "project.rs"]
pub(super) mod project;

/// Execute the fixture against its declared process status and compare the raw streams.
pub fn assert_declared_exit(project: &std::path::Path, entry: &str) {
    let expected: i32 = std::fs::read_to_string(project.join("expected_native_exit.txt"))
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    let output = project::omega(project, &["run", entry]);
    assert_eq!(output.status.code(), Some(expected), "{output:?}");
    let built = project::build_and_run(project, &[entry]);
    assert_eq!(built.status.code(), Some(expected), "{built:?}");
    assert_eq!(output.stdout, built.stdout);
    assert_eq!(output.stderr, built.stderr);
}
