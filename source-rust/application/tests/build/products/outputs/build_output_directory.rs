// End-to-end CLI check that `--build-dir` accepts a single destination and refuses duplicate flags before creating either directory.

use super::project;

use std::env::consts::EXE_SUFFIX;

#[test]
fn build_dir_publishes_the_declared_name_with_target_suffix() {
    let scratch = project::stage(
        "named-product",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "named_output" };
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}"#,
            ),
            ("main.omg", "machine main() {}\n"),
        ],
    );
    for (target, suffix) in [("windows_x86_64", ".exe"), ("linux_x86_64", "")] {
        let build = project::omega(
            scratch.path(),
            &[
                "build",
                "--target",
                target,
                "--build-dir",
                target,
                "--report-file",
                "report.txt",
                "build.omg",
            ],
        );
        assert!(build.status.success(), "{build:?}");
        let output = scratch.path().join(target);
        let expected = output.join(format!("named_output{suffix}"));
        let report = std::fs::read_to_string(scratch.path().join("report.txt")).unwrap();
        let published = report
            .lines()
            .find_map(|line| line.strip_prefix("published native output to "))
            .expect("published executable");
        assert_eq!(
            std::fs::canonicalize(published).unwrap(),
            expected.canonicalize().unwrap()
        );
        assert!(!output.join(format!("omega-program{suffix}")).exists());
    }
}

#[test]
fn build_dir_accepts_one_destination_and_refuses_two() {
    let scratch = project::stage(
        "build-output-directory",
        &[("main.omg", "machine main() {}\n")],
    );
    let build =
        |options: &[&str]| project::omega(scratch.path(), &[options, &["main.omg"]].concat());

    let ambiguous = build(&["build", "--build-dir", "first", "--build-dir", "second"]);
    assert_eq!(ambiguous.status.code(), Some(64), "{ambiguous:?}");
    assert!(
        String::from_utf8_lossy(&ambiguous.stderr).starts_with("duplicate --build-dir\n"),
        "{ambiguous:?}"
    );
    for path in ["first", "second"] {
        assert!(!scratch.path().join(path).exists(), "{path}");
    }

    let single = build(&["build", "--build-dir", "first"]);
    assert!(single.status.success(), "{single:?}");
    assert!(
        scratch
            .path()
            .join("first")
            .join(format!("omega-program{EXE_SUFFIX}"))
            .is_file()
    );
}
