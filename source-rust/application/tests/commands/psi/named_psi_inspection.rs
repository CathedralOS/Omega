// We test `omega psi inspect`, saved Psi artifact reopening, observation-profile
// verification, declaration custody, and source-free multi-target compilation.
use platform_custody::temporary_directory::TemporaryDirectory;
use std::{
    path::Path,
    process::{Command, Output, Stdio},
};
use terminal_codec::CanonicalTerminalArtifact;
use terminal_psi::TargetMachineCallable;

fn omega(project: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command.current_dir(project).stdin(Stdio::null());
    command
}

fn inspect(project: &Path, root: &str, name: &str, artifact: &Path) -> Output {
    omega(project)
        .args(["psi", "inspect", "--machine", name, "--output"])
        .arg(artifact)
        .arg(root)
        .output()
        .expect("run source inspection")
}

// The selector label changes from the source name to "artifact" on reopening.
// The checked entry, operations and fingerprint must all survive.
fn assert_reopened_inspection(name: &str, source: Output, reopened: Output) {
    let source = String::from_utf8(source.stdout).unwrap();
    let reopened = String::from_utf8(reopened.stdout).unwrap();
    for line in source.lines().filter(|line| {
        line.starts_with("psi selected_machine=")
            || line.starts_with("signature ")
            || line.starts_with("block_signature ")
            || line.starts_with("type ")
    }) {
        for internal in ["Some(", "IntegerType {", "ValueDeclaration {"] {
            assert!(!line.contains(internal), "{line}");
        }
    }
    assert!(
        source
            .lines()
            .any(|line| line.starts_with("psi program_fingerprint="))
    );
    assert_eq!(
        source
            .strip_prefix(&format!("psi selected_machine={name} "))
            .expect("source inspection names the selected machine"),
        reopened
            .strip_prefix("psi selected_machine=artifact ")
            .expect("reopened inspection identifies an artifact"),
        "{name}"
    );
}

#[test]
fn truncated_artifact_reports_the_input_problem() {
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "inspect-truncated",
        false,
    )
    .unwrap();
    std::fs::write(directory.path().join("short.psi"), b"PSI").unwrap();
    let output = omega(directory.path())
        .args(["psi", "inspect", "--artifact", "short.psi"])
        .output()
        .unwrap();
    assert!(!output.status.success());
    let message = String::from_utf8(output.stderr).unwrap();
    assert!(
        message.contains("unexpected end of Psi artifact"),
        "{message}"
    );
}

#[test]
fn saved_artifact_observation_profile_is_bound_to_the_inspected_program() {
    let project = TemporaryDirectory::create("psi-observer", false).unwrap();
    let saved = TemporaryDirectory::create("psi-observer-files", false).unwrap();
    std::fs::write(
        project.path().join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "observer" }; }"#,
    )
    .unwrap();
    std::fs::write(
        project.path().join("main.omg"),
        r#"machine first(fail: bool8) crashes? Trap crashes? Abort {
    transition fail { true -> stop(), false -> abort() }
    machine stop() crashes Trap { crash Trap; }
    machine abort() crashes Abort { crash Abort; }
}
machine second(x: u32) -> u32 { x +% 1u32 }
"#,
    )
    .unwrap();
    for name in ["first", "second"] {
        let artifact = saved.path().join(format!("{name}.psi"));
        let output = inspect(project.path(), "main.omg", name, &artifact);
        assert!(output.status.success(), "{output:?}");
    }
    drop(project);
    let inspect_profile = |artifact: &str, action: &str| {
        omega(saved.path())
            .args([
                "psi",
                "inspect",
                "--artifact",
                artifact,
                action,
                "observer.bin",
            ])
            .output()
            .unwrap()
    };
    let emitted = inspect_profile("first.psi", "--emit-observation-profile");
    assert!(emitted.status.success(), "{emitted:?}");
    let verified = inspect_profile("first.psi", "--verify-observation-profile");
    assert!(verified.status.success(), "{verified:?}");
    let wrong_program = inspect_profile("second.psi", "--verify-observation-profile");
    assert_eq!(wrong_program.status.code(), Some(1), "{wrong_program:?}");
    assert!(String::from_utf8_lossy(&wrong_program.stderr).contains("observation profile"));

    let profile = saved.path().join("observer.bin");
    let mut changed = std::fs::read(&profile).unwrap();
    // Two crash rows name the edges in the decoded program. The fixture has
    // no boundary calls, trapping primitives, ordinary events or terminal effects.
    let artifact = std::fs::read(saved.path().join("first.psi")).unwrap();
    let decoded = CanonicalTerminalArtifact::from_bytes(&artifact).unwrap();
    let mut edges = Vec::new();
    for machine in &decoded.semantic_module().machines {
        for block in &machine.blocks {
            if let terminal_psi::Terminator::Crash { edge, cause, .. } = block.terminator {
                let cause_tag = match cause {
                    semantic_vocabulary::CrashCause::Trap => 1,
                    semantic_vocabulary::CrashCause::Abort => 2,
                };
                edges.push((machine.id.get(), block.id.get(), edge.get(), cause_tag));
            }
        }
    }
    edges.sort_unstable();
    assert_eq!(edges.len(), 2);
    assert_ne!(edges[0].3, edges[1].3);
    let mut expected = 2u32.to_le_bytes().to_vec();
    let mut causes = Vec::new();
    for (machine, block, edge, cause) in edges {
        expected.push(2); // crash-edge row
        for id in [machine, block, edge] {
            expected.extend_from_slice(&id.to_le_bytes());
        }
        causes.push(expected.len());
        expected.push(cause);
    }
    expected.extend_from_slice(&[0; 4 * 4]); // four remaining group counts
    assert!(changed.ends_with(&expected));

    let start = changed.len() - expected.len();
    changed.swap(start + causes[0], start + causes[1]);
    std::fs::write(&profile, &changed).unwrap();
    let redirected = inspect_profile("first.psi", "--verify-observation-profile");
    assert_eq!(redirected.status.code(), Some(1), "{redirected:?}");

    changed.swap(start + causes[0], start + causes[1]);
    changed.push(0);
    std::fs::write(profile, changed).unwrap();
    let trailing = inspect_profile("first.psi", "--verify-observation-profile");
    assert_eq!(trailing.status.code(), Some(1), "{trailing:?}");
}

#[test]
fn decoded_observation_profile_rejects_mutated_exit_crash_and_commitment_associations() {
    use terminal_codec::{
        OBSERVATION_PROFILE_DOMAIN, decode_observation_profile, encode_observation_profile,
    };

    let project = TemporaryDirectory::create("psi-observer-exit", false).unwrap();
    let saved = TemporaryDirectory::create("psi-observer-exit-files", false).unwrap();
    std::fs::write(
        project.path().join("build.omg"),
        r#"use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "observer_exit" };
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();
    std::fs::write(
        project.path().join("main.omg"),
        r#"use {omega}/language/core/process/process_exit.omg as process;

public machine main() reaches |process|::ProcessExit crashes? Trap {
    let status: i32 = checked_step(6);
    |process|::ProcessExit::exit_process(status);
}

machine checked_step(value: i32) -> i32 crashes? Trap {
    transition value == 0 {
        true -> fail(),
        false -> ok(value)
    }
    machine fail() -> i32 crashes Trap { crash Trap; }
    machine ok(v: i32) -> i32 { v +% 1i32 }
}
"#,
    )
    .unwrap();

    let artifact_path = saved.path().join("program.psi");
    let emitted_psi = omega(project.path())
        .arg("--emit-psi")
        .arg(&artifact_path)
        .args(["--target", "linux_x86_64", "build.omg"])
        .output()
        .unwrap();
    assert!(emitted_psi.status.success(), "{emitted_psi:?}");
    drop(project);

    let profile_path = saved.path().join("observer.bin");
    let run_profile = |action: &str| {
        omega(saved.path())
            .args([
                "psi",
                "inspect",
                "--artifact",
                "program.psi",
                action,
                "observer.bin",
            ])
            .output()
            .unwrap()
    };
    let emitted = run_profile("--emit-observation-profile");
    assert!(emitted.status.success(), "{emitted:?}");
    let genuine = std::fs::read(&profile_path).unwrap();

    // Independent decoding exposes the exact root, crash edge, and ProcessExit rows.
    let decoded = decode_observation_profile(&genuine).unwrap();
    assert!(!decoded.crash_sites.is_empty());
    assert_eq!(decoded.terminal_external_sites.len(), 1);
    assert!(
        decoded.terminal_external_sites[0]
            .identity
            .contains("ProcessExit"),
        "{:?}",
        decoded.terminal_external_sites[0]
    );
    let verified = run_profile("--verify-observation-profile");
    assert!(verified.status.success(), "{verified:?}");

    // 1. Mutated crash cause (Trap -> Abort) rejects.
    let mut mutated_crash = decoded.clone();
    mutated_crash.crash_sites[0].cause = semantic_vocabulary::CrashCause::Abort;
    std::fs::write(
        &profile_path,
        encode_observation_profile(&mutated_crash).unwrap(),
    )
    .unwrap();
    let rejected = run_profile("--verify-observation-profile");
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");

    // 2. Renamed terminal-external requirement identity rejects.
    let mut renamed_exit = decoded.clone();
    renamed_exit.terminal_external_sites[0].identity = "forged::ProcessExit::exit_process".into();
    std::fs::write(
        &profile_path,
        encode_observation_profile(&renamed_exit).unwrap(),
    )
    .unwrap();
    let rejected = run_profile("--verify-observation-profile");
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");

    // 3. Dropped terminal-external site rejects.
    let mut dropped_exit = decoded.clone();
    dropped_exit.terminal_external_sites.clear();
    std::fs::write(
        &profile_path,
        encode_observation_profile(&dropped_exit).unwrap(),
    )
    .unwrap();
    let rejected = run_profile("--verify-observation-profile");
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");

    // 4. Changed module commitment rejects.
    let mut foreign_commit = decoded.clone();
    foreign_commit.identity.program_fingerprint =
        terminal_codec::SemanticFingerprint::from_bytes([0xee; 32]);
    std::fs::write(
        &profile_path,
        encode_observation_profile(&foreign_commit).unwrap(),
    )
    .unwrap();
    let rejected = run_profile("--verify-observation-profile");
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");

    // 5. Revision-1 domain tag rejects.
    let mut revision_one_profile_bytes = genuine;
    revision_one_profile_bytes[OBSERVATION_PROFILE_DOMAIN.len() - 1] = b'1';
    std::fs::write(&profile_path, revision_one_profile_bytes).unwrap();
    let rejected = run_profile("--verify-observation-profile");
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
}

#[test]
fn a_saved_process_exit_can_use_a_status_computed_before_a_borrow_ends() {
    let project = TemporaryDirectory::create("saved-process-exit-status", false).unwrap();
    std::fs::write(
        project.path().join("build.omg"),
        r#"use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "saved_status" };
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();
    std::fs::write(
        project.path().join("main.omg"),
        r#"use {omega}/language/core/process/process_exit.omg as process;

public machine main() reaches |process|::ProcessExit crashes? Trap {
    let status: i32 = next(6);
    require_nonempty("after selection");
    |process|::ProcessExit::exit_process(status);
}

machine next(value: i32) -> i32 { value +% 1i32 }
machine require_nonempty(bytes: @[u8]) crashes? Trap {
    transition bytes.length == 0 {
        true -> fail(),
        _ -> done()
    }
    machine fail() crashes Trap { crash Trap; }
    machine done() {}
}
"#,
    )
    .unwrap();

    let destination = TemporaryDirectory::create("saved-process-output", false).unwrap();
    let file = destination.path().join("status.psi");
    let emit = |quota: Option<usize>| {
        let mut command = omega(project.path());
        command.arg("--emit-psi").arg(&file);
        if let Some(bytes) = quota {
            command.arg("--max-psi-output-bytes").arg(bytes.to_string());
        }
        command
            .args(["--target", "linux_x86_64", "build.omg"])
            .output()
            .unwrap()
    };
    let emitted = emit(None);
    assert!(emitted.status.success(), "{emitted:?}");
    let bytes = std::fs::read(&file).unwrap();
    let artifact = CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    assert_eq!(artifact.to_bytes(), bytes);

    std::fs::write(&file, b"previous artifact").unwrap();
    let refused = emit(Some(bytes.len() - 1));
    assert!(!refused.status.success());
    assert!(
        String::from_utf8_lossy(&refused.stderr).contains("byte output quota"),
        "{refused:?}"
    );
    assert_eq!(std::fs::read(&file).unwrap(), b"previous artifact");
    let exact = emit(Some(bytes.len()));
    assert!(exact.status.success(), "{exact:?}");
    assert_eq!(std::fs::read(&file).unwrap(), bytes);
}

#[test]
fn saved_generic_boundaries_belong_only_to_selected_callers() {
    let project = TemporaryDirectory::create("psi-selected-boundary", false).unwrap();
    let root = project.path();
    std::fs::write(
        root.join("helper.omg"),
        r#"
public boundary trait Pipe<T> { machine send(x: T) -> T reaches none; }
public machine relay(x: u64) -> u64 reaches none { Pipe::<u64>::send(x) }
public machine pure(x: u64) -> u64 { x }
"#,
    )
    .unwrap();
    for (callee, expected) in [("pure", 0), ("relay", 1)] {
        std::fs::write(
            root.join("main.omg"),
            format!("use helper.omg; machine compute(x: u64) -> u64 {{ |helper|::{callee}(x) }}"),
        )
        .unwrap();
        let path = root.join(format!("{callee}.psi"));
        let output = inspect(root, "main.omg", "compute", &path);
        assert!(output.status.success(), "{callee}: {output:?}");
        let bytes = std::fs::read(path).unwrap();
        let artifact = CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
        assert_eq!(
            artifact
                .semantic_module()
                .interfaces
                .boundary_machines
                .len(),
            expected,
            "{callee}"
        );
    }
}

#[test]
fn saved_generic_trait_defaults_keep_the_declared_method_arity() {
    let project = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/calls/run/trait_default_helpers");
    let scratch = TemporaryDirectory::create("saved-trait-defaults", false).unwrap();
    let file = scratch.path().join("program.psi");
    let emitted = omega(&project)
        .arg("--emit-psi")
        .arg(&file)
        .args([
            "--target",
            "linux_x86_64",
            "--build-input",
            "main.omg",
            "--build-input",
            "build.omg",
            "build.omg",
        ])
        .output()
        .unwrap();
    assert!(emitted.status.success(), "{emitted:?}");

    let saved = CanonicalTerminalArtifact::from_bytes(&std::fs::read(file).unwrap()).unwrap();
    let mut module = saved.semantic_module().clone();
    let method = module
        .proofs
        .closed_conformance_applications
        .iter_mut()
        .flat_map(|application| &mut application.static_applications)
        .find(|method| {
            method.method_arguments.is_empty()
                && matches!(method.callable, TargetMachineCallable::Machine(_))
        })
        .expect("fixture selects a method with no local arguments");
    method
        .method_arguments
        .push(terminal_psi::ClosedReachArgument::Type(
            method.source_callable_identity,
        ));
    assert_eq!(
        terminal_semantics::closed_conformances::validate_closed_conformances(&module),
        Err("static conformance method tuple differs from its independent telescope")
    );
}

// Machine numbers and interned offsets belong to a single artifact. Locate
// each source declaration independently, including in the reference artifact.
fn source_machine<'a>(
    module: &'a terminal_psi::TerminalModule,
    path: &str,
) -> &'a terminal_psi::TerminalMachine {
    let suffix = format!("path({path}))");
    let mut machines = module.machines.iter().filter(|machine| {
        machine.declaration.as_ref().is_some_and(|declaration| {
            module
                .identities
                .text(declaration.machine.identity())
                .is_some_and(|name| name.ends_with(&suffix))
        })
    });
    let machine = machines
        .next()
        .unwrap_or_else(|| panic!("missing source declaration for {path}"));
    assert!(
        machines.next().is_none(),
        "duplicate declaration for {path}"
    );
    machine
}

#[test]
fn scalar_publication_interns_only_the_selected_declaration_in_wire_order() {
    let project = TemporaryDirectory::create("psi-scalar-order", false).unwrap();
    let root = project.path();
    std::fs::write(
        root.join("main.omg"),
        "machine compute(x: u64) -> u64 { x }",
    )
    .unwrap();
    let path = root.join("compute.psi");
    let output = inspect(root, "main.omg", "compute", &path);
    assert!(output.status.success(), "{output:?}");
    let saved = CanonicalTerminalArtifact::from_bytes(&std::fs::read(path).unwrap()).unwrap();
    let machine = source_machine(saved.semantic_module(), "main.omg::compute");
    let row = machine.declaration.as_ref().unwrap();
    // A single scalar body has no prior declarations to share. Its first
    // uses determine the bytes and fingerprint of the portable artifact.
    assert_eq!(row.parameter_types.as_slice(), &[row.result_type]);
    let fields = [
        row.semantic_declaration,
        row.machine.identity(),
        row.state.identity(),
        row.parameter_types[0],
        row.callable,
    ];
    assert!(
        fields.windows(2).all(|pair| pair[0] < pair[1]),
        "{fields:?}"
    );
}

#[test]
fn selected_machine_precedes_peers_in_their_original_order() {
    let project = TemporaryDirectory::create("psi-selected-order", false).unwrap();
    let root = project.path();
    std::fs::write(
        root.join("main.omg"),
        "machine left(x: u64) -> u64 { x }\n\
         machine right(x: u64) -> u64 { x +% 1u64 }\n\
         machine compute(x: u64) -> u64 { left(right(x)) }",
    )
    .unwrap();
    let path = root.join("compute.psi");
    let output = inspect(root, "main.omg", "compute", &path);
    assert!(output.status.success(), "{output:?}");
    let saved = CanonicalTerminalArtifact::from_bytes(&std::fs::read(path).unwrap()).unwrap();
    let module = saved.semantic_module();
    let selected = source_machine(module, "main.omg::compute").id;
    assert_eq!(module.entry, Some(TargetMachineCallable::Machine(selected)));
    assert_eq!(selected.get(), 1);
    assert_eq!(source_machine(module, "main.omg::left").id.get(), 2);
    assert_eq!(source_machine(module, "main.omg::right").id.get(), 3);
    let positions = source_machine(module, "main.omg::compute")
        .call_formations
        .iter()
        .map(|call| call.acknowledgement.suspension_position)
        .collect::<Vec<_>>();
    assert_eq!(positions, [false, true], "only the outer call is terminal");
}

#[test]
fn published_source_declarations_allow_a_virtual_build_owner() {
    let project = TemporaryDirectory::create("psi-virtual-build", false).unwrap();
    let root = project.path();
    std::fs::write(root.join("main.omg"), "public data Token { id: u64; }").unwrap();
    let checked = omega(root).args(["--check", "main.omg"]).output().unwrap();
    assert!(checked.status.success(), "{checked:?}");
}

#[test]
fn published_source_declarations_distinguish_same_named_imports() {
    let project = TemporaryDirectory::create("psi-source-owners", false).unwrap();
    let saved = TemporaryDirectory::create("psi-owned-artifact", false).unwrap();
    let root = project.path();
    std::fs::write(root.join("main.omg"),
        "use left.omg; use right.omg; machine compute(x: u64) -> u64 { |left|::step(|right|::step(x)) }"
    ).unwrap();
    for name in ["left.omg", "right.omg"] {
        std::fs::write(root.join(name), "public machine step(x: u64) -> u64 { x }").unwrap();
    }
    let path = saved.path().join("selected.psi");
    let output = inspect(root, "main.omg", "compute", &path);
    assert!(output.status.success(), "{output:?}");
    let saved = CanonicalTerminalArtifact::from_bytes(&std::fs::read(path).unwrap()).unwrap();
    let module = saved.semantic_module();
    let scope = &module.scalars.scalar_applications.proof_scope;
    assert_eq!(scope.callable_headers.len(), 3);
    for (_, header) in scope.callable_headers.iter() {
        assert!(header.supplies_checked_body);
        assert!(header.package.is_some());
    }
    saved
        .publication_metadata()
        .unwrap()
        .require_calling_custody()
        .unwrap();
    assert_ne!(
        source_machine(module, "left.omg::step").id,
        source_machine(module, "right.omg::step").id,
    );
}

fn hosted_compiler() -> Option<std::path::PathBuf> {
    std::env::var_os("OMEGA_HOSTED_CLI")
        .map(std::fs::canonicalize)
        .transpose()
        .expect("resolve OMEGA_HOSTED_CLI")
}

fn publish_fixture(
    compiler: &Path,
    target: &str,
    case: &str,
    input: &str,
) -> CanonicalTerminalArtifact {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap();
    let entry = root
        .join("source-rust/application/tests/fixtures/psi/run")
        .join(case)
        .join(input);
    let scratch = TemporaryDirectory::create("hosted-psi-declarations", false).unwrap();
    let artifact = scratch.path().join("output.psi");
    let output = Command::new(compiler)
        .current_dir(&root)
        .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
        .args(["--target", target, "--emit-psi"])
        .arg(&artifact)
        .arg(&entry)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{compiler:?} on {case} for {target}: {output:?}"
    );
    let bytes = std::fs::read(&artifact).unwrap();
    let decoded = CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let module = decoded.semantic_module();
    let selected = source_machine(module, "main.omg::main");
    assert_eq!(
        module.entry,
        Some(TargetMachineCallable::Machine(selected.id)),
        "{compiler:?} on {case} for {target}"
    );
    decoded
}

fn same_source_declaration(
    first_artifact: &CanonicalTerminalArtifact,
    second_artifact: &CanonicalTerminalArtifact,
    path: &str,
) -> bool {
    let left = first_artifact.semantic_module();
    let right = second_artifact.semantic_module();
    source_machine(left, path)
        .declaration
        .as_ref()
        .unwrap()
        .same_identity_as(
            &left.identities,
            source_machine(right, path).declaration.as_ref().unwrap(),
            &right.identities,
        )
}

// Set OMEGA_HOSTED_CLI to the separately built source/application CLI to
// check both compilers across all six supported hosted targets.
#[test]
fn published_source_declarations_survive_target_selection() {
    let hosted = hosted_compiler();
    let rust = Path::new(env!("CARGO_BIN_EXE_omega"));
    for (case, callee) in [
        ("signed_shift", "main.omg::f"),
        ("forward_reach", "main.omg::f"),
        ("nested_source", "foo/math.omg::step"),
    ] {
        let reference = publish_fixture(rust, "linux_x86_64", case, "main.omg");
        let mut subjects = vec![(rust, "linux_arm64")];
        if let Some(cli) = hosted.as_deref() {
            subjects.extend([(cli, "linux_x86_64"), (cli, "linux_arm64")]);
            for target in [
                "macos_arm64",
                "macos_x86_64",
                "windows_x86_64",
                "windows_arm64",
            ] {
                subjects.extend([(rust, target), (cli, target)]);
            }
        }
        for (compiler, target) in subjects {
            let actual = publish_fixture(compiler, target, case, "main.omg");
            for path in ["main.omg::main", callee] {
                assert!(
                    same_source_declaration(&reference, &actual, path),
                    "changed declaration for {path} in {case} from {compiler:?} for {target}"
                );
            }
        }
    }
}

#[test]
fn published_source_declarations_keep_their_declaring_package() {
    let publish =
        |compiler: &Path, case: &str| publish_fixture(compiler, "linux_x86_64", case, "build.omg");
    let rust = Path::new(env!("CARGO_BIN_EXE_omega"));
    let child = publish(rust, "package_child");
    let sibling = publish(rust, "package_sibling");
    // Both applications have the same declared name and main body. Their
    // directories differ and they import the very same dependency directory.
    assert!(!same_source_declaration(&child, &sibling, "main.omg::main"));
    assert!(same_source_declaration(&child, &sibling, "math.omg::f"));
    if let Some(cli) = hosted_compiler() {
        for (case, expected) in [("package_child", &child), ("package_sibling", &sibling)] {
            let actual = publish(&cli, case);
            for path in ["main.omg::main", "math.omg::f"] {
                assert!(
                    same_source_declaration(expected, &actual, path),
                    "changed owner or signature for {path} in {case}"
                );
            }
        }
    }
}

#[test]
fn named_inspection_publishes_the_requested_reference_machine() {
    let project = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/ownership/run/incoming_record_reference_return");
    let scratch = TemporaryDirectory::create("named-psi-inspection", false).unwrap();
    let artifact = scratch.path().join("retained.psi");
    let output = inspect(&project, "main.omg", "retained", &artifact);
    assert!(output.status.success(), "{:?}", output);
    let bytes = std::fs::read(&artifact).expect("inspection publishes an artifact");
    let decoded = CanonicalTerminalArtifact::from_bytes(&bytes).expect("canonical Psi artifact");
    let module = decoded.semantic_module();
    let Some(TargetMachineCallable::Machine(entry)) = module.entry else {
        panic!("the artifact must have the requested entry");
    };
    let declared = module
        .machines
        .iter()
        .find(|machine| machine.id == entry)
        .and_then(|machine| machine.declaration.as_ref())
        .expect("entry has a source declaration");
    let identity = module.identities.text(declared.machine.identity()).unwrap();
    assert!(
        identity.ends_with("path(main.omg::retained))"),
        "{identity}"
    );

    let loaded = omega(&project)
        .args(["psi", "inspect", "--artifact"])
        .arg(&artifact)
        .output()
        .expect("run artifact inspection");
    assert!(loaded.status.success(), "{:?}", loaded);
    assert_reopened_inspection("retained", output, loaded);
}

#[test]
fn named_inspection_reopens_owned_record_sequences_stored_in_locals() {
    let scratch = TemporaryDirectory::create("named-sequence-inspection", false).unwrap();
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/ownership/run");
    for name in ["owned_record_sequence", "runtime_record_sequence"] {
        let project = fixtures.join(name);
        let artifact = scratch.path().join(format!("{name}.psi"));
        let source = inspect(&project, "main.omg", "main", &artifact);
        assert!(source.status.success(), "{name}: {source:?}");
        let loaded = omega(&project)
            .args(["psi", "inspect", "--artifact"])
            .arg(&artifact)
            .output()
            .expect("reopen the saved sequence artifact");
        assert!(loaded.status.success(), "{name}: {loaded:?}");
        assert_reopened_inspection("main", source, loaded);
    }
}

#[test]
fn saved_console_provider_keeps_the_direct_mutable_byte_window() {
    let project = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/providers/run/default_console_provider_reached");
    let scratch = TemporaryDirectory::create("console-provider-inspection", false).unwrap();
    let artifact = scratch.path().join("console.psi");
    let published = inspect(&project, "build.omg", "entry_start", &artifact);
    assert!(published.status.success(), "{published:?}");

    let reopened = omega(&project)
        .args(["psi", "inspect", "--artifact"])
        .arg(&artifact)
        .output()
        .expect("reopen the saved Console artifact");
    assert!(reopened.status.success(), "{reopened:?}");
    let inspection = String::from_utf8(reopened.stdout).unwrap();
    assert!(
        inspection
            .lines()
            .any(|row| { row.starts_with("boundary ") && row.contains("Console::read_line") }),
        "the original mutable requirement is retained"
    );
}

#[test]
fn named_inspection_refuses_missing_or_ambiguous_names_before_writing() {
    let scratch = TemporaryDirectory::create("unnamed-psi-inspection", false).unwrap();
    let project = scratch.path();
    let local = "machine retained() -> i32 { 42 }";
    std::fs::write(project.join("main.omg"), local).unwrap();
    std::fs::write(
        project.join("other.omg"),
        "machine retained() -> i32 { 17 }",
    )
    .unwrap();
    std::fs::write(
        project.join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "inspection_ambiguity" }; }"#,
    )
    .unwrap();
    // A second file on disk joins this lookup only when the package imports
    // it and uses the import; an unused file import contributes nothing.
    let unique = inspect(project, "main.omg", "retained", &project.join("local.psi"));
    assert!(unique.status.success(), "{unique:?}");
    assert!(
        String::from_utf8(unique.stdout)
            .unwrap()
            .contains("IntegerConstant { value: Signed(42) }")
    );
    std::fs::write(project.join("main.omg"), format!("use other.omg;\n{local}")).unwrap();
    let unused = inspect(project, "main.omg", "retained", &project.join("unused.psi"));
    assert!(unused.status.success(), "{unused:?}");
    std::fs::write(
        project.join("main.omg"),
        format!("use other.omg;\n{local}\nmachine imported() -> i32 {{ |other|::retained() }}"),
    )
    .unwrap();
    let checked = omega(project)
        .args(["--check", "main.omg"])
        .output()
        .unwrap();
    assert!(checked.status.success(), "{:?}", checked);

    for (name, expected) in [
        ("missing", "no declaration has that source name"),
        ("retained", "the source name is ambiguous"),
    ] {
        let artifact = project.join("inspection.psi");
        let output = inspect(project, "main.omg", name, &artifact);
        let complexity = omega(project)
            .args(["source", "complexity", "--machine", name, "main.omg"])
            .output()
            .unwrap();
        assert_eq!(complexity.status, output.status);
        assert!(complexity.stdout.is_empty());
        assert_eq!(complexity.stderr, output.stderr);
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(1), "{stderr}");
        assert!(
            stderr.contains(&format!("cannot inspect machine `{name}`: {expected}")),
            "{stderr}"
        );
        assert!(!artifact.exists());
    }
}

fn assert_hosted_image(target: &str, path: &Path) {
    let image = std::fs::read(path).expect("read compiled image");
    match target {
        "linux_x86_64" | "linux_arm64" => {
            assert!(
                image.starts_with(b"\x7fELF\x02\x01"),
                "{target}: expected 64-bit little-endian ELF"
            );
            let machine: u16 = if target == "linux_x86_64" { 62 } else { 183 };
            assert_eq!(
                image.get(18..20),
                Some(machine.to_le_bytes().as_slice()),
                "{target}: ELF machine"
            );
        }
        "macos_arm64" => {
            assert!(
                image.starts_with(b"\xcf\xfa\xed\xfe\x0c\x00\x00\x01"),
                "{target}: expected 64-bit arm64 Mach-O"
            );
        }
        "macos_x86_64" => {
            assert!(
                image.starts_with(b"\xcf\xfa\xed\xfe\x07\x00\x00\x01"),
                "{target}: expected 64-bit x86_64 Mach-O"
            );
        }
        "windows_x86_64" => {
            assert!(image.starts_with(b"MZ"), "{target}: expected DOS signature");
            let offset = image.get(0x3c..0x40).expect("PE header offset");
            let offset = u32::from_le_bytes(offset.try_into().unwrap()) as usize;
            assert!(
                image
                    .get(offset..)
                    .is_some_and(|header| header.starts_with(b"PE\0\0\x64\x86")),
                "{target}: expected AMD64 PE"
            );
        }
        _ => panic!("unknown hosted target {target}"),
    }
}

#[test]
fn reopened_program_can_be_interpreted_and_compiled_after_the_source_is_gone() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let fixture = root.join("tests/fixtures/calls/run/scalar_contract_route_exit");
    let targets = [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
        "windows_x86_64",
    ];
    let consumer = TemporaryDirectory::create("saved-psi-consumer", false).unwrap();
    let program = consumer.path().join("relocated.psi");
    let (manifest, issued) = {
        let producer = TemporaryDirectory::create("saved-psi-producer", false).unwrap();
        for file in ["main.omg", "build.omg"] {
            std::fs::copy(fixture.join(file), producer.path().join(file)).unwrap();
        }
        let result = omega(producer.path())
            .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
            .args(["--emit-psi", "saved/main.psi"])
            .args(targets.iter().flat_map(|name| ["--target", *name]))
            .arg("main.omg")
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
        assert_eq!(
            std::fs::read_dir(producer.path().join("saved"))
                .unwrap()
                .count(),
            1
        );
        std::fs::copy(producer.path().join("saved/main.psi"), &program).unwrap();
        let stdout = String::from_utf8(result.stdout).unwrap();
        let manifests: Vec<_> = stdout
            .lines()
            .filter_map(|line| line.strip_prefix("Psi manifest "))
            .collect();
        assert_eq!(manifests.len(), targets.len(), "{stdout}");
        assert!(manifests.iter().all(|id| *id == manifests[0]), "{stdout}");
        let file = std::fs::read(producer.path().join("saved/main.psi")).unwrap();
        let published = CanonicalTerminalArtifact::from_bytes(&file).unwrap();
        assert_eq!(published.manifest().identity().to_string(), manifests[0]);
        (manifests[0].to_owned(), published)
    };
    assert_eq!(std::fs::read_dir(consumer.path()).unwrap().count(), 1);
    let bytes = std::fs::read(&program).unwrap();
    let reopened = CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let metadata = reopened
        .publication_metadata()
        .expect("reopened entry publication");
    assert_eq!(
        metadata.machine_provenance(),
        issued.publication_metadata().unwrap().machine_provenance()
    );
    let module = reopened.semantic_module();
    let contract = module.program_entry_contract("linux_x86_64").unwrap();
    let schema = contract.schema_declaration;
    assert_eq!(
        module.identities.text(schema),
        Some("toolchain-contract::targets::linux_x86_64::LinuxX86_64Application")
    );
    assert_eq!(
        metadata.entry_schema_custody(schema).unwrap(),
        semantic_vocabulary::compiler_evaluation::DeclarationCustody::ToolchainContract
    );
    let entry_declaration = module
        .machine(contract.entry)
        .unwrap()
        .declaration
        .as_ref()
        .unwrap()
        .semantic_declaration;
    assert_ne!(entry_declaration, schema);
    assert_eq!(
        metadata
            .entry_schema_custody(entry_declaration)
            .unwrap_err(),
        "selected declaration has no authenticated source custody"
    );

    // Equal saved bytes can be reopened in two independent invocations. One's
    // calling-custody metadata cannot issue observations for the other's view.
    assert_eq!(issued.manifest().identity(), reopened.manifest().identity());
    assert_eq!(
        reopened
            .calling_declaration_owner(issued.view().into(), schema)
            .unwrap_err(),
        "source declaration custody belongs to another program or invocation"
    );
    let command = |arguments: &[&str], limit: usize| {
        omega(consumer.path())
            .env("OMEGA_LIBRARY_ROOT", consumer.path().join("absent-library"))
            .args(arguments)
            .arg(&program)
            .arg("--max-psi-input-bytes")
            .arg(limit.to_string())
            .output()
            .unwrap()
    };
    let length = bytes.len();
    let short = length - 1;
    for arguments in [
        vec!["psi", "inspect", "--artifact"],
        vec!["run", "--trusted-artifact", &manifest],
        vec!["--trusted-artifact", &manifest],
    ] {
        let refused = command(&arguments, short);
        assert!(!refused.status.success());
        assert!(
            String::from_utf8_lossy(&refused.stderr)
                .contains(&format!("host input limit of {short} bytes")),
            "{refused:?}"
        );
    }
    let inspected = command(&["psi", "inspect", "--artifact"], length);
    assert!(inspected.status.success(), "{inspected:?}");
    // Without producer trust the host still interprets the program, contained,
    // but it compiles native code only for an artifact it trusts.
    let contained = command(&["run"], length);
    assert!(contained.status.success(), "{contained:?}");
    assert!(contained.stderr.is_empty(), "{contained:?}");
    let withheld = command(&[], length);
    assert!(!withheld.status.success());
    assert!(String::from_utf8_lossy(&withheld.stderr).contains("requires --trusted-artifact"));
    let mut wrong = manifest.clone();
    wrong.replace_range(..1, if manifest.starts_with('0') { "1" } else { "0" });
    let refused = command(&["run", "--trusted-artifact", &wrong], length);
    assert!(!refused.status.success());
    assert!(
        String::from_utf8_lossy(&refused.stderr).contains("differs from the artifact authorized")
    );
    for target in targets {
        let compiled = command(
            &[
                "--trusted-artifact",
                &manifest,
                "--target",
                target,
                "--build-dir",
                target,
            ],
            length,
        );
        assert!(compiled.status.success(), "{target}: {compiled:?}");
        let executable = if target == "windows_x86_64" {
            "omega-program.exe"
        } else {
            "omega-program"
        };
        let executable = consumer.path().join(target).join(executable);
        assert_hosted_image(target, &executable);
        if target == target::TargetProfile::host().target_name() {
            let guest = Command::new(executable)
                .stdin(Stdio::null())
                .output()
                .unwrap();
            assert!(guest.status.success(), "{guest:?}");
            assert!(guest.stdout.is_empty(), "{guest:?}");
        }
    }
    let observed = command(&["run", "--trusted-artifact", &manifest], length);
    assert!(observed.status.success(), "{observed:?}");
    assert!(observed.stdout.is_empty(), "{observed:?}");
    assert!(observed.stderr.is_empty(), "{observed:?}");
}

#[test]
fn reopened_uefi_image_retains_its_checked_physical_entry_and_subsystem() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let library = root.join("source/library");
    let consumer = TemporaryDirectory::create("saved-uefi-consumer", false).unwrap();
    let program = consumer.path().join("firmware.psi");
    let (manifest, image) = {
        let producer = TemporaryDirectory::create("saved-uefi-producer", false).unwrap();
        let system = library.join("system").to_string_lossy().replace('\\', "/");
        let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "firmware" };
    builder.subsystem = Subsystem::EfiApplication;
    let system: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "SYSTEM_SOURCE" }));
    Build::select_provider::<|firmware|::UefiPhysicalEntry, |app|::RejectArrival>(builder, uefi_x86_64);
    Build::bind(builder, uefi_x86_64::ProgramEntry, |app|::semantic_entry);
}
"#;
        std::fs::write(
            producer.path().join("build.omg"),
            build.replace("SYSTEM_SOURCE", &system),
        )
        .unwrap();
        std::fs::write(producer.path().join("main.omg"), r#"use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {system}/firmware/platforms/uefi/x86_64/handoff.omg as boot;
use {system}/firmware/platforms/uefi/x86_64/integrity.omg as integrity;
RejectArrival satisfies |firmware|::UefiPhysicalEntry {
    machine enter(image_handle: |firmware|::EfiImageHandle, system_table: @|firmware|::EfiSystemTable) -> |firmware|::EfiStatus
    reaches |boot|::UefiBootServices invokes |firmware|::UefiStorageEntry {
        let outcome: |firmware|::EfiStatus = match |integrity|::validate_system_table(system_table, 0x00020000u32)
            && system_table.boot_services != 0u64
            && system_table.console_out != 0u64 {
            true -> |firmware|::EfiStatus { code: 0x8000000000000006 },
            false -> |firmware|::EfiStatus { code: 0x8000000000000002 },
        };
        outcome
    }
}
machine semantic_entry(image: |firmware|::UefiRootRegion, storage: |firmware|::UefiRootRegion)
crashes? Abort { crash Abort; }
"#).unwrap();
        let issue = |prefix: &[&str], flag: &str, destination: &Path| {
            let command_output = omega(producer.path())
                .env("OMEGA_LIBRARY_ROOT", &library)
                .args(prefix)
                .args(["--target", "uefi_x86_64", flag])
                .arg(destination)
                .arg("build.omg")
                .output()
                .unwrap();
            assert!(command_output.status.success(), "{command_output:?}");
            command_output
        };
        let direct = consumer.path().join("direct");
        issue(&["build"], "--build-dir", &direct);
        let command_output = issue(&[], "--emit-psi", &program);
        let stdout = String::from_utf8(command_output.stdout).unwrap();
        let manifest = stdout
            .lines()
            .find_map(|line| line.strip_prefix("Psi manifest "))
            .unwrap();
        (
            manifest.to_owned(),
            std::fs::read(direct.join("firmware.exe")).unwrap(),
        )
    };
    let replay = omega(consumer.path())
        .env("OMEGA_LIBRARY_ROOT", consumer.path().join("absent-library"))
        .args([
            "--trusted-artifact",
            &manifest,
            "--target",
            "uefi_x86_64",
            "--build-dir",
            "reopened",
        ])
        .arg(&program)
        .output()
        .unwrap();
    assert!(replay.status.success(), "{replay:?}");
    let reopened = std::fs::read(consumer.path().join("reopened/omega-program.exe")).unwrap();
    let pe_header_offset = u32::from_le_bytes(reopened[0x3c..0x40].try_into().unwrap()) as usize;
    assert_eq!(
        &reopened[pe_header_offset..pe_header_offset + 6],
        b"PE\0\0\x64\x86"
    );
    let subsystem = pe_header_offset + 24 + 68;
    assert_eq!(
        u16::from_le_bytes(reopened[subsystem..subsystem + 2].try_into().unwrap()),
        10
    );
    assert_eq!(reopened, image);
}

#[cfg(all(target_os = "windows", target_arch = "x86_64"))]
#[test]
fn reopened_program_uses_the_host_pinned_package_lock() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let fixture = root.join("tests/fixtures/providers/run/native_boundary_supply");
    let consumer = TemporaryDirectory::create("psi-lock-consumer", false).unwrap();
    let host = TemporaryDirectory::create("psi-lock-host", false).unwrap();
    let lock = host.path().join("omega.lock");
    let program = consumer.path().join("pid.psi");
    let manifest = {
        let producer = TemporaryDirectory::create("psi-lock-producer", false).unwrap();
        for file in ["build.omg", "main.omg"] {
            std::fs::copy(fixture.join(file), producer.path().join(file)).unwrap();
        }
        let invoke = |arguments: &[&str]| {
            omega(producer.path())
                .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
                .args(arguments)
                .output()
                .unwrap()
        };
        let issued = invoke(&[
            "--emit-psi",
            program.to_str().unwrap(),
            "--target",
            "windows_x86_64",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ]);
        assert!(issued.status.success(), "{issued:?}");
        let output = String::from_utf8(issued.stdout).unwrap();
        let manifest = output
            .lines()
            .find_map(|line| line.strip_prefix("Psi manifest "))
            .unwrap()
            .to_owned();
        // Only this disposable application supplies the test host's _getpid binding.
        let review = invoke(&[
            "packages",
            "update",
            "--project",
            ".",
            "--target",
            "windows_x86_64",
            "--offline",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "--dangerously-accept-all",
        ]);
        assert!(review.status.success(), "{review:?}");
        std::fs::copy(producer.path().join("omega.lock"), &lock).unwrap();
        manifest
    };
    assert_eq!(std::fs::read_dir(consumer.path()).unwrap().count(), 1);
    let bytes = std::fs::read(&lock).unwrap();
    assert!(
        std::str::from_utf8(&bytes)
            .unwrap()
            .contains("\nnative_bindings_v1 ")
    );
    let digest = wire::crypto::blake3::hash(&bytes).to_hex().to_string();
    let receive = |arguments: &[&str], pin: Option<&str>| {
        let mut command = omega(consumer.path());
        command
            .env_remove("OMEGA_HOST_PACKAGE_LOCK")
            .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
            .env("OMEGA_LIBRARY_ROOT", consumer.path().join("absent-library"));
        if let Some(pin) = pin {
            command
                .env("OMEGA_HOST_PACKAGE_LOCK", &lock)
                .env("OMEGA_HOST_PACKAGE_LOCK_BLAKE3", pin);
        }
        command
            .args(arguments)
            .args(["--trusted-artifact", &manifest])
            .arg(&program)
            .output()
            .unwrap()
    };
    let refused = receive(&["--build-dir", "uninstalled"], None);
    assert!(!refused.status.success(), "{refused:?}");
    assert!(
        String::from_utf8_lossy(&refused.stderr).contains("HostProcessId"),
        "{refused:?}"
    );
    assert!(
        !consumer
            .path()
            .join("uninstalled/omega-program.exe")
            .exists()
    );
    let wrong = receive(&["--build-dir", "substituted"], Some(&"0".repeat(64)));
    assert!(!wrong.status.success(), "{wrong:?}");
    assert!(
        String::from_utf8_lossy(&wrong.stderr).contains("approved BLAKE3 digest"),
        "{wrong:?}"
    );
    assert!(
        !consumer
            .path()
            .join("substituted/omega-program.exe")
            .exists()
    );
    let compiled = receive(&["--build-dir", "installed"], Some(&digest));
    assert!(compiled.status.success(), "{compiled:?}");
    let status = Command::new(consumer.path().join("installed/omega-program.exe"))
        .stdin(Stdio::null())
        .status()
        .unwrap();
    assert_eq!(status.code(), Some(0));
    let observed = receive(&["run"], Some(&digest));
    assert!(observed.status.success(), "{observed:?}");
    assert!(observed.stderr.is_empty(), "{observed:?}");
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn authored_getpid_build_runs_and_reopens_its_published_psi() {
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/providers/run/native_boundary_supply");
    let scratch = TemporaryDirectory::create("authored-getpid", false).unwrap();
    for file in ["build.omg", "main.omg"] {
        std::fs::copy(fixture.join(file), scratch.path().join(file)).unwrap();
    }
    let build = |flags: &[&str]| {
        let output = omega(scratch.path())
            .env("OMEGA_LIBRARY_ROOT", &library)
            .args(flags)
            .args([
                "--target",
                "linux_x86_64",
                "--build-input",
                "build.omg",
                "--build-input",
                "main.omg",
                "build.omg",
            ])
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        String::from_utf8(output.stdout).unwrap()
    };
    let stdout = build(&["build", "--build-dir", "native"]);
    let executable = stdout
        .lines()
        .find_map(|line| line.strip_prefix("published native output to "))
        .unwrap_or_else(|| panic!("build did not report a native executable: {stdout}"));
    // The fixture traps unless the selected syscall returns a positive process ID.
    let guest = Command::new(scratch.path().join(executable))
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert_eq!(guest.status.code(), Some(0), "{guest:?}");

    build(&["--emit-psi", "getpid.psi"]);
    let reopened = omega(scratch.path())
        .args(["psi", "inspect", "--artifact", "getpid.psi"])
        .output()
        .unwrap();
    assert!(reopened.status.success(), "{reopened:?}");
    let stdout = String::from_utf8(reopened.stdout).unwrap();
    assert!(
        stdout
            .lines()
            .any(|line| line.starts_with("boundary ") && line.contains("HostProcessId::get")),
        "{stdout}"
    );
}

#[test]
fn source_psi_inspect_uses_isolated_workspace_and_rejects_saved_psi() {
    let scratch = TemporaryDirectory::create("psi-inspect-isolation", false).unwrap();
    let source = scratch.path().join("main.omg");
    std::fs::write(&source, "machine main() {}\n").unwrap();

    let inspected = omega(scratch.path())
        .args([
            "psi",
            "inspect",
            "--machine",
            "main",
            "--output",
            "main.psi",
            "main.omg",
        ])
        .output()
        .unwrap();
    assert!(inspected.status.success(), "{inspected:?}");
    let stdout = String::from_utf8(inspected.stdout).unwrap();
    assert!(stdout.contains("psi program_fingerprint="), "{stdout}");
    assert!(
        !scratch.path().join("build").exists(),
        "omega psi inspect should not create or touch the project's persistent build/ directory"
    );

    let rejected = omega(scratch.path())
        .args(["psi", "inspect", "--machine", "main", "main.psi"])
        .output()
        .unwrap();
    assert_eq!(rejected.status.code(), Some(64), "{rejected:?}");
    let stderr = String::from_utf8(rejected.stderr).unwrap();
    assert!(stderr.contains("omega psi inspect --artifact"), "{stderr}");
}

#[test]
fn modular_proofs_recheck_edits_and_reject_damaged_or_incompatible_products() {
    use std::fs;
    let project = TemporaryDirectory::create("modular-proofs", false).unwrap();
    let root = project.path();
    let scratch = root.join("temp");
    fs::create_dir(&scratch).unwrap();
    let input = root.join("main.omg");
    let output = root.join("out.psi");
    let original = include_str!("../../fixtures/psi/run/modular_proofs/main.omg");
    let run = |args: &[&str]| {
        let result = omega(root)
            .env("TEMP", &scratch)
            .env("TMP", &scratch)
            .env("TMPDIR", &scratch)
            // Isolate prior-artifact (`out.psi`) reuse from any shipped stdlib bundle on disk.
            .env("OMEGA_STDLIB_PSI_DIR", "off")
            .args(args)
            .arg("--timings")
            .arg("main.omg")
            .output()
            .unwrap();
        let report = String::from_utf8_lossy(&result.stderr);
        assert!(result.status.success(), "{report}");
        report
            .lines()
            .rev()
            .find(|line| line.contains("[tier6a]") && line.contains("pass=1"))
            .unwrap_or_else(|| panic!("no proof statistics in {report}"))
            .to_owned()
    };
    let publish = || run(&["--emit-psi", "out.psi"]);
    let full = |report: &str| {
        assert!(
            report.contains("reused=0 ") && report.contains("decision=FULL_RECHECK"),
            "{report}"
        )
    };
    fs::write(&input, original).unwrap();
    full(&publish());
    let bytes = fs::read(&output).unwrap();
    let artifact = CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    assert_eq!(artifact.to_bytes(), bytes);
    let ledger = artifact.proof_ledger().unwrap();
    let count = ledger.index.machines.len();
    assert!(
        count >= 4
            && (0..ledger.machine_count())
                .any(|slot| ledger.machine_seal_count(slot).unwrap_or(0) > 0)
    );
    let edit = original.replace("value + 1u64", "value + 2u64");
    fs::write(&input, &edit).unwrap();
    let report = publish();
    assert!(
        report.contains(&format!("reused={} rechecked=1 total={count} ", count - 1)),
        "{report}"
    );
    assert!(!report.contains("certificates=0 "), "{report}");
    let edited = fs::read(&output).unwrap();
    full(&run(&["--emit-psi", "cold.psi"]));
    assert_eq!(edited, fs::read(root.join("cold.psi")).unwrap());

    fs::write(&input, edit.replace("20u64", "19u64")).unwrap();
    let report = publish();
    assert!(
        report.contains(&format!("reused={} rechecked=2 total={count} ", count - 2)),
        "{report}"
    );

    let prior = fs::read(&output).unwrap();
    let section = prior
        .windows(8)
        .rposition(|window| window == b"PSIALN\0\0")
        .unwrap();
    let semantic_offset = prior
        .windows(8)
        .position(|window| window == b"PSITERM\0")
        .unwrap();
    for position in [
        0,
        semantic_offset + 12,
        section + 16,
        section + 48,
        prior.len() - 1,
    ] {
        let mut changed = prior.clone();
        changed[position] ^= 1;
        if position == semantic_offset + 12 || position == section + 16 || position == section + 48
        {
            let (payload, commitment) = changed.split_at_mut(prior.len() - 32);
            commitment.copy_from_slice(wire::crypto::blake3::hash(payload).as_bytes());
        }
        fs::write(&output, changed).unwrap();
        full(&publish());
        assert_eq!(prior, fs::read(&output).unwrap());
    }
    for length in [section, prior.len() - 1] {
        fs::write(&output, &prior[..length]).unwrap();
        full(&publish());
    }
    for args in [
        &["--check"][..],
        &["--check", "--verify"],
        &["--check", "--floor-only"],
    ] {
        full(&run(args));
        assert_eq!(fs::read_dir(&scratch).unwrap().count(), 0);
        assert_eq!(fs::read_dir(root).unwrap().count(), 4);
    }
    // A changed proof obligation cannot be discharged by the prior certificate.
    fs::write(&input, edit.replace("20u64", "3u64")).unwrap();
    for options in [&[][..], &["--omit-proof-certificates"][..]] {
        let refused = omega(root)
            .args(["--emit-psi", "out.psi"])
            .args(options)
            .arg("main.omg")
            .output()
            .unwrap();
        assert!(!refused.status.success(), "{refused:?}");
    }
}

#[test]
fn modular_proofs_pass_two_reuses_certificates_and_rejects_tampered_publication_evidence() {
    use std::fs;
    let project = TemporaryDirectory::create("modular-proofs-pass2", false).unwrap();
    let root = project.path();
    let input = root.join("main.omg");
    let output = root.join("out.psi");
    let original = include_str!("../../fixtures/psi/run/modular_proofs/main.omg");
    fs::write(&input, original).unwrap();

    let emit = || {
        let result = omega(root)
            // Isolate prior-artifact (`out.psi`) reuse from any shipped stdlib bundle on disk.
            .env("OMEGA_STDLIB_PSI_DIR", "off")
            .args(["--emit-psi", "out.psi", "--timings", "main.omg"])
            .output()
            .unwrap();
        let report = String::from_utf8_lossy(&result.stderr).into_owned();
        assert!(result.status.success(), "{report}");
        let pass_one = report
            .lines()
            .rev()
            .find(|line| line.contains("[tier6a]") && line.contains("pass=1"))
            .unwrap_or_else(|| panic!("no pass=1 statistics in {report}"))
            .to_owned();
        let pass_two = report
            .lines()
            .rev()
            .find(|line| line.contains("[tier6a]") && line.contains("pass=2"))
            .unwrap_or_else(|| panic!("no pass=2 statistics in {report}"))
            .to_owned();
        (pass_one, pass_two)
    };

    // Cold build establishes the baseline artifact; Pass 2 already reuses Pass 1
    // certificates in memory with zero rechecked machines.
    let (cold_pass_one, cold_pass_two) = emit();
    assert!(
        cold_pass_one.contains("reused=0 ") && cold_pass_one.contains("decision=FULL_RECHECK"),
        "{cold_pass_one}"
    );
    let baseline_bytes = fs::read(&output).unwrap();
    let machine_count = CanonicalTerminalArtifact::from_bytes(&baseline_bytes)
        .unwrap()
        .proof_ledger()
        .unwrap()
        .index
        .machines
        .len();
    assert!(
        cold_pass_two.contains(&format!(
            "reused={machine_count} rechecked=0 total={machine_count} decision=REUSE pass=2"
        )),
        "{cold_pass_two}"
    );
    assert!(
        !cold_pass_two.contains("certificates=0 "),
        "{cold_pass_two}"
    );

    // Warm 0-edit build reuses 100% of machines in both Pass 1 and Pass 2 and
    // reproduces the cold artifact byte-for-byte.
    let (warm_pass_one, warm_pass_two) = emit();
    assert!(
        warm_pass_one.contains(&format!(
            "reused={machine_count} rechecked=0 total={machine_count} decision=REUSE pass=1"
        )),
        "{warm_pass_one}"
    );
    assert!(
        warm_pass_two.contains(&format!(
            "reused={machine_count} rechecked=0 total={machine_count} decision=REUSE pass=2"
        )),
        "{warm_pass_two}"
    );
    assert!(
        !warm_pass_two.contains("certificates=0 "),
        "{warm_pass_two}"
    );
    assert_eq!(fs::read(&output).unwrap(), baseline_bytes);

    // Tampering with Section 4 `PSIOEVD\0` bytes — even after recomputing the
    // outer Section 6 BLAKE3 commitment — must fail closed and republish the
    // exact verified artifact without trusting damaged publication evidence.
    let section_six = baseline_bytes
        .windows(8)
        .rposition(|window| window == b"PSIALN\0\0")
        .unwrap();
    let publication_evidence_offset = baseline_bytes[..section_six]
        .windows(8)
        .rposition(|window| window == b"PSIOEVD\0")
        .expect("Section 4 publication evidence magic");
    let mut tampered = baseline_bytes.clone();
    tampered[publication_evidence_offset + 12] ^= 1;
    let (payload, commitment) = tampered.split_at_mut(baseline_bytes.len() - 32);
    commitment.copy_from_slice(wire::crypto::blake3::hash(payload).as_bytes());
    fs::write(&output, tampered).unwrap();
    let (_tampered_p1, _tampered_p2) = emit();
    assert_eq!(fs::read(&output).unwrap(), baseline_bytes);
}

#[test]
fn modular_proofs_omission_keeps_the_program_but_forces_fresh_proof() {
    use std::fs;

    let project = TemporaryDirectory::create("psi-omit-certificates", false).unwrap();
    let root = project.path();
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/calls/run/scalar_contract_route_exit");
    for file in ["main.omg", "build.omg"] {
        fs::copy(fixture.join(file), root.join(file)).unwrap();
    }
    let path = root.join("out.psi");
    let emit = |options: &[&str]| {
        omega(root)
            .env("OMEGA_STDLIB_PSI_DIR", "off")
            .args([
                "--emit-psi",
                "out.psi",
                "--target",
                "linux_x86_64",
                "--timings",
            ])
            .args(options)
            .arg("main.omg")
            .output()
            .unwrap()
    };

    let default = emit(&[]);
    assert!(default.status.success(), "{default:?}");
    let full = fs::read(&path).unwrap();
    let sections = terminal_codec::EncodedPsiSections::parse(&full, Default::default()).unwrap();
    assert!(sections.ledger().starts_with(b"PSIALN\0\0"));
    let prefix = &full[..full.len() - sections.ledger().len()];
    let manifest = sections.decode().unwrap().manifest().identity().to_string();

    let limited = |limit: usize| {
        emit(&[
            "--omit-proof-certificates",
            "--max-psi-output-bytes",
            &limit.to_string(),
        ])
    };
    let short = limited(prefix.len() - 1);
    assert!(!short.status.success(), "{short:?}");
    assert!(String::from_utf8_lossy(&short.stderr).contains("byte output quota"));
    assert_eq!(fs::read(&path).unwrap(), full);

    let exact = limited(prefix.len());
    assert!(exact.status.success(), "{exact:?}");
    assert!(!String::from_utf8_lossy(&exact.stderr).contains("Product/encode proof ledger"));
    let minimal = fs::read(&path).unwrap();
    assert_eq!(minimal, prefix);
    assert!(CanonicalTerminalArtifact::decode_proof_ledger(&minimal).is_none());
    let reopened = CanonicalTerminalArtifact::from_bytes(&minimal).unwrap();
    assert!(reopened.proof_ledger().is_none());
    assert_eq!(reopened.to_bytes(), minimal);
    let run = omega(root)
        .args([
            "run",
            "--trusted-artifact",
            &manifest,
            "--target",
            "linux_x86_64",
            "out.psi",
        ])
        .output()
        .unwrap();
    assert!(run.status.success(), "{run:?}");

    // Host trust permits interpretation but cannot supply the missing native proof.
    let native = omega(root)
        .args([
            "--trusted-artifact",
            &manifest,
            "--target",
            "linux_x86_64",
            "--build-dir",
            "native",
            "out.psi",
        ])
        .output()
        .unwrap();
    assert!(!native.status.success(), "{native:?}");
    assert!(
        String::from_utf8_lossy(&native.stderr).contains("requires Section 6 proof certificates"),
        "{native:?}"
    );
    assert!(!root.join("native/omega-program").exists());

    let rebuilt = emit(&[]);
    assert!(rebuilt.status.success(), "{rebuilt:?}");
    let report = String::from_utf8_lossy(&rebuilt.stderr);
    let first_pass = report
        .lines()
        .rev()
        .find(|line| line.contains("[tier6a]") && line.contains("pass=1"))
        .unwrap_or_else(|| panic!("missing proof statistics in {report}"));
    assert!(
        first_pass.contains("reused=0 ") && first_pass.contains("decision=FULL_RECHECK"),
        "{report}"
    );
    assert_eq!(fs::read(&path).unwrap(), full);
}

#[test]
fn modular_proofs_omission_requires_one_flag_and_an_output() {
    let project = TemporaryDirectory::create("psi-omit-options", false).unwrap();
    let flag = "--omit-proof-certificates";
    for (options, message) in [
        (
            &["--check", flag][..],
            "--omit-proof-certificates requires --emit-psi",
        ),
        (
            &["--emit-psi", "out.psi", flag, flag][..],
            "duplicate --omit-proof-certificates",
        ),
    ] {
        let refused = omega(project.path())
            .args(options)
            .arg("main.omg")
            .output()
            .unwrap();
        assert_eq!(refused.status.code(), Some(64), "{refused:?}");
        assert!(
            String::from_utf8_lossy(&refused.stderr).contains(message),
            "{refused:?}"
        );
    }
}

#[test]
fn emitted_artifact_preserves_routed_inline_subfield_across_opaque_call_with_borrowed_sibling() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap();
    let project = TemporaryDirectory::create("psi-routed-subfield-sibling-borrow", false).unwrap();
    let artifact = project.path().join("entry.psi");
    std::fs::write(
        project.path().join("build.omg"),
        r#"use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "entry" };
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|process_authority|::StandardOutput>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();
    std::fs::write(
        project.path().join("main.omg"),
        r#"use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;
use {system}/console/console.omg;

data Pair {
    low: u64;
    high: u64;
}

domain Pair::Ordered requires self.low <= self.high access |layout|::IssuedBy<|reflect|::callable(make_ordered)>;

data Entry [linear] {
    label: @[u8];
    bounds: Pair in Ordered;
}

machine make_ordered(low: u64, high: u64) -> Pair in Ordered
    requires low <= high
{
    Pair { low: low, high: high } as + Ordered
}

machine make_entry(label: @[u8]) -> Entry {
    Entry { label: label, bounds: make_ordered(1u64, 4u64) }
}

machine print_entry(entry: @Entry)
    reaches |process_authority|::StandardOutput
{
    |console|::Console::write_line(entry.label);
}

machine consume_entry(entry: Entry) -> u64 {
    let Entry { label as _, bounds } = move entry;
    let diff: u64 = bounds.high - bounds.low;
    let _plain: Pair = move bounds as - Ordered;
    diff
}

public machine main()
    reaches |process_authority|::StandardOutput
{
    let first: Entry = make_entry("first");
    let second: Entry = make_entry("second");
    print_entry(@first);
    print_entry(@second);
    _ = consume_entry(move first);
    _ = consume_entry(move second);
}
"#,
    )
    .unwrap();
    let emit = omega(project.path())
        .env("OMEGA_LIBRARY_ROOT", repo_root.join("source/library"))
        .args(["--target", "linux_x86_64", "--emit-psi"])
        .arg(&artifact)
        .arg("build.omg")
        .output()
        .unwrap();
    assert!(emit.status.success(), "{emit:?}");
    let inspect = omega(project.path())
        .env("OMEGA_LIBRARY_ROOT", repo_root.join("source/library"))
        .args(["psi", "inspect", "--artifact"])
        .arg(&artifact)
        .output()
        .unwrap();
    assert!(inspect.status.success(), "{inspect:?}");
}
