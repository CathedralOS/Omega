// End-to-end checks that installed and relocated toolchain library files keep their captured paths, declared bundle names, reach ceilings, and Build-log ordering.

use super::{project, support};

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Output, Stdio};

fn copy_directory(source: &Path, destination: &Path) {
    fs::create_dir_all(destination).unwrap();
    for entry in fs::read_dir(source).unwrap() {
        let entry = entry.unwrap();
        let target = destination.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_directory(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).unwrap();
        }
    }
}

fn copy_sample_sources(source: &Path, destination: &Path) {
    fs::create_dir_all(destination).unwrap();
    for entry in fs::read_dir(source).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name();
        if name == "omega.lock" || name == "build" {
            continue;
        }
        let target = destination.join(name);
        if entry.file_type().unwrap().is_dir() {
            copy_sample_sources(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).unwrap();
        }
    }
}

#[test]
fn check_prints_each_activations_log_once_in_order() {
    let source = support::repository_root().join("samples/spec/build/build_log_observability");
    let scratch = TemporaryDirectory::create("build-log-observability", false).unwrap();
    copy_sample_sources(&source, scratch.path());
    let output = project::omega(
        scratch.path(),
        &[
            "--check",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "--build-input",
            "dependency",
            "build.omg",
        ],
    );
    let (success, stderr) = project::status(&output);
    assert!(success, "{stderr}");
    let observed: Vec<_> = stderr
        .lines()
        .filter(|line| line.ends_with("activation observed"))
        .collect();
    assert_eq!(
        observed,
        [
            "requester: activation observed",
            "dependency: activation observed"
        ]
    );
}

#[test]
fn build_files_retain_their_paths_aliases_and_checked_scope() {
    let temporary_directory = TemporaryDirectory::create("installed-build-files", false).unwrap();
    let project = temporary_directory.path().join("app");
    let library = temporary_directory.path().join("library");
    copy_directory(&support::repository_root().join("source/library"), &library);
    fs::create_dir(&project).unwrap();
    project::write(
        &library.join("build"),
        &[
            ("inner.omg", "public machine inner_value() -> u32 { 7 }"),
            ("other.omg", "public machine inner_value() -> u32 { 11 }"),
            ("left/score.omg", "public machine score() -> u32 { 3 }"),
            (
                "right/score.omg",
                r#"use inner.omg as inside;
use other.omg as other;
public machine score() -> u32 { |inside|::inner_value() +% |other|::inner_value() }"#,
            ),
        ],
    );
    let build = r#"use {omega}/build/left/score.omg as left;
use {omega}/build/right/score.omg as right;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "checks" };
    match |left|::score() == 3u32 && |right|::score() == 18u32 {
        true -> BuildLog::write_line(@mutable builder.log, "read both"),
        _ -> different_score(builder)
    };
}
machine different_score(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "different" };
    BuildLog::write_line(@mutable builder.log, "different score");
}"#;
    let main_source = "public machine answer() -> u32 { 42 }";
    let check = |build: &str, main_source: &str| {
        fs::write(project.join("build.omg"), build).unwrap();
        fs::write(project.join("main.omg"), main_source).unwrap();
        let result = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(&project)
            .env("OMEGA_LIBRARY_ROOT", &library)
            .args(["--check", "build.omg"])
            .output()
            .unwrap();
        (
            result.status.success(),
            String::from_utf8_lossy(&result.stderr).into_owned(),
        )
    };
    let (command_succeeded, reason) = check(build, main_source);
    assert!(command_succeeded, "{reason}");
    assert_eq!(
        reason.lines().filter(|line| *line == "read both").count(),
        1,
        "{reason}"
    );
    let (command_succeeded, reason) = check(&build.replace("== 18u32", "== 17u32"), main_source);
    assert!(command_succeeded, "{reason}");
    assert!(
        reason.lines().any(|line| line == "different score"),
        "{reason}"
    );
    assert!(!reason.lines().any(|line| line == "read both"), "{reason}");
    let (command_succeeded, reason) = check(
        &build.replace("|right|::score()", "inner_value()"),
        main_source,
    );
    assert!(
        !command_succeeded && reason.contains("no visible declaration in its source scope"),
        "{reason}"
    );
    let (command_succeeded, reason) = check(
        &build.replace("left/score.omg", "missing/score.omg"),
        main_source,
    );
    assert!(
        !command_succeeded && reason.contains("missing/score.omg"),
        "{reason}"
    );
    let (command_succeeded, reason) = check(
        build,
        "use {omega}/build/inner.omg; public machine value() -> u32 { |inner|::inner_value() }",
    );
    assert!(
        !command_succeeded && reason.contains("Build scope"),
        "{reason}"
    );
}

#[test]
fn bundled_registration_selects_the_declared_name_and_preserves_the_edge_ceiling() {
    let temporary_directory =
        TemporaryDirectory::create("installed-bundled-package", false).unwrap();
    let project = temporary_directory.path().join("client");
    let library = temporary_directory.path().join("relocated-installation");
    copy_directory(&support::repository_root().join("source/library"), &library);
    fs::create_dir(&project).unwrap();
    let package = library.join("physical_dir_17");
    fs::create_dir(&package).unwrap();
    fs::write(library.join("packages.tsv"), "answers\tphysical_dir_17\n").unwrap();
    let declaration = |name: &str| {
        format!(
            "machine build(plan: @mutable BuildPlan) {{ plan.product = BuildProduct::Package {{ name: \"{name}\" }}; }}"
        )
    };
    fs::write(package.join("build.omg"), declaration("answers")).unwrap();
    fs::write(package.join("answer.omg"),
        "public boundary trait AuditEffect {}\npublic machine charged() reaches AuditEffect {}\npublic machine free() {}").unwrap();
    fs::write(project.join("build.omg"), r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    mutable dep: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "answers" });
    |dependency|::with_alias(@mutable dep, "tool");
    _ = |dependency|::add(plan, dep);
    plan.product = BuildProduct::InterpretedBuild { entry: "select.omg" };
}"#).unwrap();
    let write_entry = |export: &str| {
        fs::write(project.join("select.omg"), format!(
        "use {{tool}}/answer.omg;\nmachine build(plan: @mutable BuildPlan) {{ |answer|::{export}(); plan.product = BuildProduct::Package {{ name: \"client\" }}; }}"
    )).unwrap()
    };
    let check = || {
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["--check", "--offline", "build.omg"])
            .current_dir(&project)
            .env("OMEGA_LIBRARY_ROOT", &library)
            .output()
            .unwrap();
        (
            output.status.success(),
            format!(
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            ),
        )
    };
    write_entry("free");
    let (command_succeeded, output) = check();
    assert!(command_succeeded, "{output}");
    write_entry("charged");
    let (command_succeeded, output) = check();
    assert!(
        !command_succeeded && output.contains("AuditEffect"),
        "{output}"
    );

    write_entry("free");
    fs::write(package.join("build.omg"), declaration("counterfeit")).unwrap();
    let (command_succeeded, output) = check();
    assert!(
        !command_succeeded && output.contains("counterfeit") && output.contains("answers"),
        "{output}"
    );

    let decoy = project.join("answers");
    fs::create_dir(&decoy).unwrap();
    fs::write(decoy.join("build.omg"), declaration("answers")).unwrap();
    fs::copy(package.join("answer.omg"), decoy.join("answer.omg")).unwrap();
    fs::write(library.join("packages.tsv"), "").unwrap();
    let (command_succeeded, output) = check();
    assert!(
        !command_succeeded && output.contains("does not supply bundled package named answers"),
        "{output}"
    );

    // Selection matches the declared package name, never the physical directory name.
    fs::write(library.join("packages.tsv"), "answers\tphysical_dir_17\n").unwrap();
    fs::write(package.join("build.omg"), declaration("answers")).unwrap();
    fs::write(
        project.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    mutable dep: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "physical_dir_17" });
    |dependency|::with_alias(@mutable dep, "tool");
    _ = |dependency|::add(plan, dep);
    plan.product = BuildProduct::InterpretedBuild { entry: "select.omg" };
}"#,
    )
    .unwrap();
    let (command_succeeded, output) = check();
    assert!(
        !command_succeeded
            && output.contains("does not supply bundled package named physical_dir_17"),
        "{output}"
    );
}

fn run_with_stdin(command: &mut Command, stdin_bytes: &[u8]) -> Output {
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let stdin = child.stdin.take();
    std::thread::scope(|scope| {
        let writer = stdin.map(|mut stdin| {
            scope.spawn(move || {
                let result = stdin.write_all(stdin_bytes);
                drop(stdin);
                result
            })
        });
        let output = child.wait_with_output().unwrap();
        if let Some(writer) = writer {
            writer.join().unwrap().unwrap();
        }
        output
    })
}

#[test]
fn relocated_installation_builds_standalone_popcount_and_bundled_libraries_offline() {
    let temporary_directory =
        TemporaryDirectory::create("relocated-bundled-install", false).unwrap();
    let installation = temporary_directory.path().join("installation");
    let binary_directory = installation.join("bin");
    let library = installation.join("lib").join("omega").join("library");
    fs::create_dir_all(&binary_directory).unwrap();
    let compiled_omega = Path::new(env!("CARGO_BIN_EXE_omega"));
    let relocated_omega = binary_directory.join(compiled_omega.file_name().unwrap());
    fs::copy(compiled_omega, &relocated_omega).unwrap();
    copy_directory(&support::repository_root().join("source/library"), &library);

    // Add a distribution-local bundled package that does not exist in the repository checkout.
    // Succeeding without OMEGA_LIBRARY_ROOT proves the relocated binary reads its own bundle.
    let probe_package = library.join("physical-relocated-probe");
    fs::create_dir(&probe_package).unwrap();
    fs::write(
        probe_package.join("build.omg"),
        r#"machine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "relocated_probe" }; }"#,
    )
    .unwrap();
    fs::write(
        probe_package.join("value.omg"),
        "public machine answer() -> u32 { 24 }",
    )
    .unwrap();
    let mut catalog = fs::read_to_string(library.join("packages.tsv")).unwrap();
    if !catalog.ends_with('\n') {
        catalog.push('\n');
    }
    catalog.push_str("relocated_probe\tphysical-relocated-probe\n");
    fs::write(library.join("packages.tsv"), catalog).unwrap();

    let omega_in = |directory: &Path| {
        let mut command = Command::new(&relocated_omega);
        command
            .current_dir(directory)
            .env_remove("OMEGA_LIBRARY_ROOT");
        command
    };

    // 1. Select the relocated probe and open the bundled allocation strategy offline.
    let bundled_client = temporary_directory.path().join("bundled-client");
    fs::create_dir(&bundled_client).unwrap();
    project::write(
        &bundled_client,
        &[
            (
                "build.omg",
                r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "bundled_client" };
    _ = |dependency|::add(plan, |dependency|::from_source(Source::Bundled { name: "relocated_probe" }));
    _ = |dependency|::add(plan, |dependency|::from_source(Source::Bundled { name: "allocation" }));
}"#,
            ),
            (
                "main.omg",
                r#"use {relocated_probe}/value.omg as probe;
use {allocation}/bump/bump.omg;
use {allocation}/main.omg as backing;
use {omega}/language/core/memory/region.omg as memory_region;

public machine probe_answer() -> u32 { |probe|::answer() }
public machine open_bump(whole: |backing|::VacantStorage) -> |bump|::Bump
requires |memory_region|::no_wrap(whole.base, whole.length) {
    |bump|::open(whole)
}"#,
            ),
        ],
    );
    let check_bundled = omega_in(&bundled_client)
        .args(["--check", "--offline", "build.omg"])
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        check_bundled.status.success(),
        "relocated bundle check failed: {}",
        String::from_utf8_lossy(&check_bundled.stderr)
    );

    // 2. Standalone copy of `popcount` outside the checkout builds natively and runs under Psi offline.
    let popcount_source = support::repository_root().join("samples/programs/arithmetic/popcount");
    let popcount = temporary_directory.path().join("popcount");
    fs::create_dir(&popcount).unwrap();
    for file in ["build.omg", "main.omg"] {
        fs::copy(popcount_source.join(file), popcount.join(file)).unwrap();
    }
    let build_directory = temporary_directory.path().join("popcount-out");
    let report_path = temporary_directory.path().join("popcount-report.txt");
    let build_output = omega_in(&popcount)
        .args([
            "build",
            "--offline",
            "--build-dir",
            build_directory.to_str().unwrap(),
            "--report-file",
            report_path.to_str().unwrap(),
            "build.omg",
        ])
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        build_output.status.success(),
        "standalone popcount native build failed: {}",
        String::from_utf8_lossy(&build_output.stderr)
    );
    let report = fs::read_to_string(&report_path).unwrap();
    let executable = report
        .lines()
        .find_map(|line| line.strip_prefix("published native output to "))
        .unwrap_or_else(|| panic!("missing executable in build report: {report}"));
    let native_run = run_with_stdin(Command::new(executable).current_dir(&popcount), b"\n");
    assert_eq!(
        native_run.status.code(),
        Some(24),
        "native popcount exit mismatch: stdout={} stderr={}",
        String::from_utf8_lossy(&native_run.stdout),
        String::from_utf8_lossy(&native_run.stderr)
    );

    let psi_run = run_with_stdin(omega_in(&popcount).args(["run", "build.omg"]), b"\n");
    assert_eq!(
        psi_run.status.code(),
        Some(24),
        "Psi popcount exit mismatch: stdout={} stderr={}",
        String::from_utf8_lossy(&psi_run.stdout),
        String::from_utf8_lossy(&psi_run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&native_run.stdout),
        String::from_utf8_lossy(&psi_run.stdout),
        "native/Psi stdout mismatch"
    );

    // 3. Normal dependency reach ceiling on bundled `system`: dropping StandardOutput refuses popcount.
    let popcount_build = fs::read_to_string(popcount.join("build.omg")).unwrap();
    let narrowed_build = popcount_build
        .replace(
            "[BoundaryServiceReference; 3]",
            "[BoundaryServiceReference; 2]",
        )
        .replace(
            "        Build::service::<|process_authority|::StandardOutput>(builder),\n",
            "",
        )
        .replace(
            "        Build::service::<|process_authority|::StandardOutput>(builder),\r\n",
            "",
        );
    assert_ne!(narrowed_build, popcount_build);
    fs::write(popcount.join("build.omg"), narrowed_build).unwrap();
    let narrowed_check = omega_in(&popcount)
        .args(["--check", "--offline", "build.omg"])
        .stdin(Stdio::null())
        .output()
        .unwrap();
    let narrowed_stderr = String::from_utf8_lossy(&narrowed_check.stderr);
    assert!(
        !narrowed_check.status.success() && narrowed_stderr.contains("StandardOutput"),
        "expected StandardOutput reach refusal, got status {:?}: {narrowed_stderr}",
        narrowed_check.status
    );
}

#[test]
fn zeroed_source_selects_a_path_with_an_empty_location() {
    let project = TemporaryDirectory::create("zeroed-source-path", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"machine build(plan: @mutable BuildPlan) crashes? Trap {
    mutable selection: Source;
    transition selection {
        Source::Path { location } -> chosen(plan, location),
        _ -> unexpected()
    }
    machine chosen(plan: @mutable BuildPlan, location: @[u8]) crashes? Trap {
        transition location.length == 0 {
            true -> declare(plan),
            false -> unexpected()
        }
    }
    machine declare(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::Package { name: "zero_path" };
    }
    machine unexpected() crashes? Trap { crash Trap; }
}"#,
    )
    .unwrap();
    fs::write(
        project.path().join("main.omg"),
        "public machine witness() {}",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(project.path())
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .args(["--check", "--offline", "build.omg"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
