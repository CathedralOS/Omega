// Exercise existential dispatch across a dependency edge and distinguish
// staged Build inputs from retained package acceptance.
#[path = "support/project.rs"]
mod project;

use std::{fs, path::Path, process::Output};
use target::TargetProfile;

fn host() -> &'static str {
    TargetProfile::host_if_supported().unwrap().target_name()
}

fn accepted(output: Output) {
    assert!(output.status.success(), "{output:?}");
}

fn rejected(output: Output, expected: &str) {
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(report.contains(expected), "{report}");
    for failure in [
        "panicked",
        "internal compiler error",
        "ICE:",
        "stack backtrace",
    ] {
        assert!(!report.contains(failure), "{report}");
    }
}

const LIBRARY: &str = r#"public data Read<State> = machine(state: @mutable State) -> u8 reaches none;
public data Reader<'source, some State> {
    state: @'source mutable State;
    read: Read<State>;
}
public machine read_pair(left: @mutable Reader<some State>, right: @mutable Reader) -> bool8 {
    let read: Read<State> = left.read;
    let first: u8 = invoke read(left.state);
    let second: u8 = invoke right.read(right.state);
    first == 17u8 && second == 42u8
}
"#;

const APPLICATION: &str = r#"use {readers}/main.omg as readers;
data File { byte: u8; unused: u8; }
domain File::Ready requires self.byte > 0u8;
data Socket { unused: u8; byte: u8; }
machine read_file(state: @mutable File) -> u8 reaches none { state.byte }
machine read_socket(state: @mutable Socket) -> u8 reaches none { state.byte }
machine main() crashes? Trap {
    mutable file: File = File { byte: 17u8, unused: 91u8 };
    let ready: bool8 = file in Ready;
    mutable socket: Socket = Socket { unused: 93u8, byte: 42u8 };
    mutable left: |readers|::Reader = |readers|::Reader { state: @mutable file, read: read_file };
    mutable right: |readers|::Reader = |readers|::Reader { state: @mutable socket, read: read_socket };
    match ready && |readers|::read_pair(@mutable left, @mutable right) {
        true -> done(), false -> wrong()
    };
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;

#[test]
fn erased_readers_cross_a_package_edge_with_only_their_paired_operations() {
    let build = format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "reader_app" }};
    let readers: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "../readers" }});
    _ = Build::dependency(plan, readers);
    Build::bind(plan, {}::ProgramEntry, |app|::main);
}}"#,
        host()
    );
    let directory = project::stage(
        "reader-boundary",
        &[
            ("readers/build.omg", PACKAGE),
            ("readers/main.omg", LIBRARY),
            ("app/build.omg", &build),
            ("app/main.omg", APPLICATION),
        ],
    );
    let application_directory = directory.path().join("app");
    let interpreted = project::omega(&application_directory, &["run", "build.omg"]);
    let interpreted_stdout = interpreted.stdout.clone();
    let interpreted_stderr = interpreted.stderr.clone();
    accepted(interpreted);
    assert!(interpreted_stdout.is_empty() && interpreted_stderr.is_empty());
    let native =
        project::build_and_run(&application_directory, &["--every-validator", "build.omg"]);
    assert!(native.status.success(), "{native:?}");
    assert_eq!(native.stdout, interpreted_stdout);
    assert_eq!(native.stderr, interpreted_stderr);
    for (replacement, diagnostic) in [
        ("invoke read(right.state)", "typing argument types"),
        ("left.state.byte", "UnknownField"),
        ("leak(left.state)", "typing argument types"),
        ("private_read(left.state)", "File"),
    ] {
        let changed = LIBRARY.replace("invoke read(left.state)", replacement);
        let changed = if replacement.starts_with("private_read") {
            format!(
                "{changed}\nmachine private_read(value: @mutable File in Ready) -> u8 {{ value.byte }}\n"
            )
        } else {
            format!("{changed}\nmachine leak(value: @mutable u8) -> u8 {{ $value }}\n")
        };
        project::write(directory.path(), &[("readers/main.omg", &changed)]);
        rejected(
            project::omega(&application_directory, &["--check", "build.omg"]),
            diagnostic,
        );
    }
}

const PACKAGE: &str = r#"machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "readers" };
}"#;

fn check(root: &Path, target: &str) -> Output {
    project::omega(
        root,
        &["--check", "--offline", "--target", target, "build.omg"],
    )
}

#[test]
fn retained_inputs_require_matching_compiler_source_target_and_acceptance() {
    let source = "public machine read() -> u8 { 17u8 }";
    let directory = project::stage(
        "accepted-reader",
        &[("build.omg", PACKAGE), ("main.omg", source)],
    );
    let root = directory.path();
    let path = root.join("omega.lock");
    accepted(project::omega(
        root,
        &["packages", "update", "--offline", "--target", host()],
    ));
    let original = fs::read_to_string(&path).unwrap();
    accepted(check(root, host()));
    let other = if host() == "linux_x86_64" {
        "windows_x86_64"
    } else {
        "linux_x86_64"
    };
    rejected(check(root, other), "target");
    project::write(root, &[("main.omg", &source.replace("17", "18"))]);
    rejected(check(root, host()), "omega packages update");
    assert_eq!(fs::read_to_string(&path).unwrap(), original);
    project::write(root, &[("main.omg", source)]);
    let change_digest = |prefix: &str| {
        let offset = original.find(prefix).unwrap() + prefix.len();
        let digest = &original[offset..][..64];
        assert!(digest.bytes().all(|byte| byte.is_ascii_hexdigit()));
        let mut invalid = original.clone();
        invalid.replace_range(
            offset..offset + 1,
            if digest.starts_with('0') { "1" } else { "0" },
        );
        invalid
    };
    for (invalid, reason) in [
        (change_digest("\ncompiler "), "compiler identity changed"),
        (change_digest("\npackage "), "occurrence coverage"),
        (
            change_digest("\nomega-policy-decisions 2\nsource "),
            "different source graph",
        ),
        (
            original.replacen("\nrows 0\nend_acceptance", "\nrows 1\nend_acceptance", 1),
            "lock",
        ),
        (
            original.replacen("\nacceptance ", "\ninvalid_row ", 1),
            "lock",
        ),
        (
            original.replacen("\ncompilation ", "\nmissing_row ", 1),
            "lock",
        ),
        (
            original.split_once("\ncompilation ").unwrap().0.to_owned(),
            "lock",
        ),
    ] {
        assert_ne!(invalid, original);
        fs::write(&path, &invalid).unwrap();
        rejected(check(root, host()), reason);
        assert_eq!(fs::read_to_string(&path).unwrap(), invalid);
    }
    fs::write(path, original).unwrap();
    accepted(check(root, host()));
}

#[test]
fn staged_successor_needs_its_frozen_input_and_exact_bundled_package() {
    let prepare = r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    let request: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(plan, request);
    plan.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };
}"#;
    let configure = r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    let incoming: PackageBinding = |dependency|::input(plan, "system");
    _ = |dependency|::add(plan, incoming);
    plan.product = BuildProduct::Package { name: "consumer" };
}"#;
    let directory = project::stage(
        "forward-system",
        &[
            ("build.omg", prepare),
            ("configure.omg", configure),
            ("main.omg", "public machine value() -> u8 { 1u8 }"),
            ("impostor/build.omg", PACKAGE),
        ],
    );
    let root = directory.path();
    let run = || {
        project::omega(
            root,
            &[
                "--check",
                "--build-input",
                "build.omg",
                "--build-input",
                "configure.omg",
                "--build-input",
                "main.omg",
                "build.omg",
            ],
        )
    };
    accepted(run());
    project::write(
        root,
        &[("build.omg", &prepare.replace("system", "impostor"))],
    );
    rejected(run(), "impostor");
    project::write(
        root,
        &[
            ("build.omg", prepare),
            ("configure.omg", &configure.replace("system", "absent")),
        ],
    );
    rejected(run(), "absent");
    fs::write(root.join("configure.omg"), [0xff]).unwrap();
    rejected(run(), "configure.omg");
    fs::remove_file(root.join("configure.omg")).unwrap();
    rejected(run(), "configure.omg");
}
