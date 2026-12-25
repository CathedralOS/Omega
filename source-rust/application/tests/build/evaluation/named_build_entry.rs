// Integration tests for selecting a Build entry by file path, preserving entry signature diagnostics, rejecting synthetic hosted arrival parameters, and ensuring copied prelude text cannot forge a `BuildPlan` receiver.
use super::project;

use platform_custody::temporary_directory::TemporaryDirectory;

const BUILD: &str = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "named_entry" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#;
const MAIN: &str = "machine main() {}\n";

#[test]
fn default_build_selects_only_the_named_files_main() {
    let scratch = TemporaryDirectory::create("named-default", false).unwrap();
    let root = scratch.path();
    std::fs::write(root.join("build.omg"), "machine build() {}").unwrap();
    std::fs::write(root.join("chosen.omg"), MAIN).unwrap();
    let built = project::omega(root, &["build", "chosen.omg"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let run = project::omega(root, &["run", "chosen.omg"]);
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );

    std::fs::write(root.join("chosen.omg"), "machine other() {}").unwrap();
    std::fs::write(root.join("main.omg"), MAIN).unwrap();
    let missing = project::omega(root, &["build", "chosen.omg"]);
    assert!(!missing.status.success());
    let reason = String::from_utf8_lossy(&missing.stderr);
    assert!(
        reason.contains("entry") || reason.contains("main"),
        "{reason}"
    );
}

#[test]
fn a_renamed_build_can_select_a_product_from_the_same_file() {
    let scratch = TemporaryDirectory::create("named-authored", false).unwrap();
    let root = scratch.path();
    std::fs::write(root.join("build.omg"), "machine build() {}").unwrap();
    // The Build and its entry share `release.omg`, so the Build imports its own file.
    let release = format!("{BUILD}{MAIN}").replace("use main.omg", "use release.omg");
    std::fs::write(root.join("release.omg"), &release).unwrap();
    let run = project::omega(root, &["run", "--target", "linux_x86_64", "release.omg"]);
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );

    std::fs::write(root.join("release.omg"), release.replace("main", "launch")).unwrap();
    let alternate = project::omega(root, &["run", "--target", "linux_x86_64", "release.omg"]);
    assert!(
        alternate.status.success(),
        "{}",
        String::from_utf8_lossy(&alternate.stderr)
    );

    std::fs::write(
        root.join("release.omg"),
        format!("machine build() {{}}\n{MAIN}"),
    )
    .unwrap();
    let invalid = project::omega(root, &["build", "release.omg"]);
    assert!(!invalid.status.success());
    let reason = String::from_utf8_lossy(&invalid.stderr);
    assert!(
        reason.contains("one original BuildPlan parameter"),
        "{reason}"
    );

    std::fs::write(
        root.join("release.omg"),
        r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "first" };
    builder.product = BuildProduct::Application { name: "second" };
}
machine main(arg: UnavailableSchema) {}"#,
    )
    .unwrap();
    let incomplete = project::omega(root, &["build", "release.omg"]);
    assert!(!incomplete.status.success());
    let reason = String::from_utf8_lossy(&incomplete.stderr);
    assert!(
        reason.contains("UnavailableSchema")
            || reason.contains("while reading the signature of `main`"),
        "{reason}"
    );
}

#[test]
fn undeclared_entry_types_keep_their_source_diagnostic() {
    let scratch = TemporaryDirectory::create("entry-undeclared-type", false).unwrap();
    let root = scratch.path();
    for (source, site, direct) in [
        ("machine main(x: Missing) {}", "main.omg:1:17", true),
        (
            "public data Item = Missing;\nmachine main(x: Item) {}",
            "main.omg:1:20",
            false,
        ),
        (
            "public data Item = [Missing; 4];\npublic data Items = Item;\nmachine main(x: Items) {}",
            "main.omg:1:21",
            false,
        ),
        (
            "public data Item = [Missing; 4];\nmachine main(x: [Item; 2]) {}",
            "main.omg:1:21",
            false,
        ),
        ("machine main() -> Missing { 0 }", "main.omg:1:19", true),
    ] {
        std::fs::write(root.join("main.omg"), source).unwrap();
        for command in ["--check", "build"] {
            let output = project::omega(root, &[command, "--target", "linux_x86_64", "main.omg"]);
            let reason = String::from_utf8_lossy(&output.stderr);
            assert_eq!(output.status.code(), Some(1), "{command}: {reason}");
            assert_eq!(
                reason.contains("while reading the signature of `main`"),
                direct,
                "{command}: {reason}"
            );
            assert!(
                reason.contains("`Missing`") && reason.contains(site),
                "{command}: {reason}"
            );
        }
    }
}

#[test]
fn hosted_entry_takes_no_synthetic_storage_argument() {
    let scratch = TemporaryDirectory::create("hosted-entry-storage", false).unwrap();
    let root = scratch.path();
    std::fs::write(root.join("build.omg"), BUILD).unwrap();
    std::fs::write(root.join("main.omg"), MAIN).unwrap();
    let run = || project::omega(root, &["run", "--target", "linux_x86_64", "build.omg"]);
    let empty = run();
    assert!(empty.status.success(), "{empty:?}");

    for path in ["build.omg", "absent.psi"] {
        let extra = project::omega(root, &["run", "--entry-ram", "0=29000000", path]);
        assert!(!extra.status.success());
        let reason = String::from_utf8_lossy(&extra.stderr);
        assert!(
            reason.contains("unrecognized option `--entry-ram`"),
            "{reason}"
        );
    }

    std::fs::write(
        root.join("main.omg"),
        "data Registers { value: u32; }\nmachine main(view: @mutable Registers) {}\n",
    )
    .unwrap();
    let undeclared = run();
    assert!(!undeclared.status.success());
    let reason = String::from_utf8_lossy(&undeclared.stderr);
    assert!(
        reason.contains("hosted `ProgramEntry` exposes no arrival parameters")
            && reason.contains("`main` declares 1 visible parameters"),
        "{reason}"
    );
}

#[test]
fn copying_the_issued_prelude_does_not_issue_a_build_receiver() {
    let scratch = TemporaryDirectory::create("issued-build-receiver", false).unwrap();
    let root = scratch.path();
    let entry = "\nmachine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: \"issued\" }; }\n";
    std::fs::write(root.join("build.omg"), entry).unwrap();
    let issued = project::omega(root, &["--check", "build.omg"]);
    assert!(
        issued.status.success(),
        "{}",
        String::from_utf8_lossy(&issued.stderr)
    );

    let mut project_source = package_compilation::build_declarations::build_prelude()
        .declarations
        .to_string();
    project_source.push_str(entry);
    std::fs::write(root.join("build.omg"), project_source).unwrap();
    let refused = project::omega(root, &["--check", "build.omg"]);
    assert_eq!(refused.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&refused.stderr).contains("exact toolchain BuildPlan type"),
        "{}",
        String::from_utf8_lossy(&refused.stderr)
    );
}
