// Integration tests for selecting a Build entry by file path, preserving entry signature
// diagnostics, rejecting synthetic hosted arrival parameters, and ensuring copied prelude
// text cannot forge a `BuildPlan` receiver.

use super::{build_manifest, project};

const MAIN: &str = "machine main() {}\n";

fn named_entry_build() -> String {
    build_manifest::hosted_application_manifest(
        "named_entry",
        "|app|::main",
        &["linux_x86_64"],
        &[],
        &[],
        &[],
        "",
    )
}

#[test]
fn default_build_selects_only_the_named_files_main() {
    let scratch_directory = project::stage(
        "named-default",
        &[("build.omg", "machine build() {}"), ("chosen.omg", MAIN)],
    );
    let root = scratch_directory.path();
    project::assert_omega_succeeds(root, &["build", "chosen.omg"]);
    project::assert_omega_succeeds(root, &["run", "chosen.omg"]);

    project::write(
        root,
        &[("chosen.omg", "machine other() {}"), ("main.omg", MAIN)],
    );
    let reason = project::assert_omega_refused(root, &["build", "chosen.omg"], &[]);
    assert!(
        reason.contains("entry") || reason.contains("main"),
        "{reason}"
    );
}

#[test]
fn a_renamed_build_can_select_a_product_from_the_same_file() {
    // The Build and its entry share `release.omg`, so the Build imports its own file.
    let release =
        format!("{}{MAIN}", named_entry_build()).replace("use main.omg", "use release.omg");
    let scratch_directory = project::stage(
        "named-authored",
        &[
            ("build.omg", "machine build() {}"),
            ("release.omg", &release),
        ],
    );
    let root = scratch_directory.path();
    project::assert_omega_succeeds(root, &["run", "--target", "linux_x86_64", "release.omg"]);

    project::write(root, &[("release.omg", &release.replace("main", "launch"))]);
    project::assert_omega_succeeds(root, &["run", "--target", "linux_x86_64", "release.omg"]);

    project::write(
        root,
        &[("release.omg", &format!("machine build() {{}}\n{MAIN}"))],
    );
    project::assert_omega_refused(
        root,
        &["build", "release.omg"],
        &["one original BuildPlan parameter"],
    );

    project::write(
        root,
        &[(
            "release.omg",
            "machine build(builder: @mutable BuildPlan) {\n\
    builder.product = BuildProduct::Application { name: \"first\" };\n\
    builder.product = BuildProduct::Application { name: \"second\" };\n\
}\n\
machine main(arg: UnavailableSchema) {}",
        )],
    );
    let reason = project::assert_omega_refused(root, &["build", "release.omg"], &[]);
    assert!(
        reason.contains("UnavailableSchema")
            || reason.contains("while reading the signature of `main`"),
        "{reason}"
    );
}

#[test]
fn undeclared_entry_types_keep_their_source_diagnostic() {
    let scratch_directory = project::stage("entry-undeclared-type", &[]);
    let root = scratch_directory.path();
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
        project::write(root, &[("main.omg", source)]);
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
    let scratch_directory = project::stage(
        "hosted-entry-storage",
        &[("build.omg", &named_entry_build()), ("main.omg", MAIN)],
    );
    let root = scratch_directory.path();
    let run_arguments = ["run", "--target", "linux_x86_64", "build.omg"];
    project::assert_omega_succeeds(root, &run_arguments);

    for path in ["build.omg", "absent.psi"] {
        project::assert_omega_refused(
            root,
            &["run", "--entry-ram", "0=29000000", path],
            &["unrecognized option `--entry-ram`"],
        );
    }

    project::write(
        root,
        &[(
            "main.omg",
            "data Registers { value: u32; }\nmachine main(view: @mutable Registers) {}\n",
        )],
    );
    project::assert_omega_refused(
        root,
        &run_arguments,
        &[
            "hosted `ProgramEntry` exposes no arrival parameters",
            "`main` declares 1 visible parameters",
        ],
    );
}

#[test]
fn copying_the_issued_prelude_does_not_issue_a_build_receiver() {
    let entry = "\nmachine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: \"issued\" }; }\n";
    let (scratch_directory, _) = project::stage_and_assert_omega_succeeds(
        "issued-build-receiver",
        &[("build.omg", entry)],
        &["--check", "build.omg"],
    );
    let mut forged_source = package_compilation::build_declarations::build_prelude()
        .declarations
        .to_string();
    forged_source.push_str(entry);
    project::write(scratch_directory.path(), &[("build.omg", &forged_source)]);
    let refused = project::omega(scratch_directory.path(), &["--check", "build.omg"]);
    assert_eq!(refused.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&refused.stderr).contains("exact toolchain BuildPlan type"),
        "{}",
        String::from_utf8_lossy(&refused.stderr)
    );
}
