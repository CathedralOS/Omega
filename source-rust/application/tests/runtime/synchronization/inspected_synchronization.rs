// Synchronization admission tests covering `psi inspect` external-wait
// deferral, raw-entry progress checks, publication refusal on unsupported ops,
// adapter review gates, and checked-assembly target boundaries.

use super::program;

const SOURCE: &str = r#"
public data Flag { word: AtomicU32; }

machine await_release(flag: @Flag) terminates? {
    let word: u32 = flag.word.load(Receive);
    transition word == 1 {
        true -> await_release(flag),
        _ -> ready()
    }
    machine ready() {}
}

public machine supplied(flag: @Flag) terminates? { await_release(flag); }
machine main() terminates? {
    mutable flag: Flag;
    supplied(@flag);
}
"#;

#[test]
fn an_independent_supplier_leaves_the_incoming_cell_to_its_consumer() {
    let (inspect, report) = program::invoke(SOURCE, &["psi", "inspect", "--machine", "supplied"]);
    assert!(inspect.status.success(), "{report}");
    program::assert_silent_return(SOURCE);

    let held = SOURCE.replace(
        "supplied(@flag);",
        "flag.word.store(1, Publish); supplied(@flag);",
    );
    let (check, report) = program::invoke(&held, &["--check"]);
    assert!(!check.status.success());
    assert!(report.contains("synchronization deadlock"), "{report}");
}

#[test]
fn inspecting_an_external_wait_keeps_checking_the_continuation() {
    let source = SOURCE.replace(
        "await_release(flag); }",
        "await_release(flag); mutable held: Flag; held.word.store(1, Publish); await_release(@held); }",
    );
    let (inspect, report) = program::invoke(&source, &["psi", "inspect", "--machine", "supplied"]);
    assert!(!inspect.status.success());
    assert!(report.contains("synchronization deadlock"), "{report}");
}

#[test]
fn an_open_supplier_must_still_discharge_its_private_alternative() {
    let source = SOURCE
        .replace(
            "public machine supplied(flag: @Flag) terminates? { await_release(flag); }",
            "data Choice<'s> { flag: @'s Flag; }
         public machine supplied(flag: @Flag, first: bool) terminates? {
             mutable local: Flag;
             local.word.store(0, Publish);
             let chosen: Choice = match first {
                 true -> Choice { flag: flag }, false -> Choice { flag: @local }
             };
             await_release(chosen.flag);
         }",
        )
        .replace("supplied(@flag);", "supplied(@flag, false);");
    let inspect = |source| program::invoke(source, &["psi", "inspect", "--machine", "supplied"]);
    let (released, report) = inspect(&source);
    assert!(released.status.success(), "{report}");
    let held = source.replace("local.word.store(0", "local.word.store(1");
    let (blocked, report) = inspect(&held);
    assert!(!blocked.status.success(), "{report}");
    assert!(report.contains("synchronization"), "{report}");
}

#[test]
fn an_exclusive_input_can_defer_only_bytes_its_supplier_has_preserved() {
    let untouched = SOURCE
        .replace("word: AtomicU32;", "word: AtomicU32; sibling: AtomicU32;")
        .replace(
            "supplied(flag: @Flag) terminates? { await_release(flag); }",
            "supplied(flag: @mutable Flag, input: u32) terminates? {
                flag.sibling.store(input +% 1u32, Publish); await_release(flag);
            }",
        )
        .replace("supplied(@flag);", "supplied(@mutable flag, 1);");
    let inspect = |source| program::invoke(source, &["psi", "inspect", "--machine", "supplied"]);
    let (accepted, report) = inspect(&untouched);
    assert!(accepted.status.success(), "{report}");
    let replaced = untouched.replace("flag.sibling.store", "flag.word.store");
    let (rejected, report) = inspect(&replaced);
    assert!(!rejected.status.success(), "{report}");
    assert!(
        report.contains("cannot prove synchronization progress"),
        "{report}"
    );
}

#[test]
fn inspecting_a_compound_wait_defers_only_the_supplied_part() {
    let source = r#"
        public data Flag { word: AtomicU32; }
        machine await_pair(a: @Flag, b: @Flag) terminates? {
            let left: u32 = a.word.load(Receive);
            let right: u32 = b.word.load(Receive);
            transition left == 1 || right == 1 { true -> await_pair(a, b), false -> done() }
            machine done() {}
        }
        public machine supplied(external: @Flag, input: u32) terminates? {
            mutable local: Flag;
            local.word.store(0, Publish);
            await_pair(external, @local);
        }
        machine main() {}
    "#;
    for (value, expected) in [
        ("0", None),
        ("1", Some("synchronization deadlock")),
        ("input", Some("cannot prove synchronization progress")),
    ] {
        let src = source.replace("store(0", &format!("store({value}"));
        let (inspect, report) = program::invoke(&src, &["psi", "inspect", "--machine", "supplied"]);
        assert_eq!(inspect.status.success(), expected.is_none(), "{report}");
        if let Some(expected) = expected {
            assert!(report.contains(expected), "{report}");
        }
    }
}

#[test]
fn authorizing_an_inspected_artifact_still_checks_its_raw_execution_entry() {
    use std::sync::Arc;
    use terminal_interpreter::{
        TerminalArtifactInterpretError, TerminalExecution, TerminalStructuralInputs,
        TerminalStructuralValue,
    };

    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "omega-raw-wait-entry",
        false,
    )
    .unwrap();
    let output = scratch.path().join("supplier.psi");
    let (inspect, report) = program::invoke(
        SOURCE,
        &[
            "psi",
            "inspect",
            "--machine",
            "supplied",
            "--output",
            output.to_str().unwrap(),
        ],
    );
    assert!(inspect.status.success(), "{report}");
    let artifact =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&std::fs::read(output).unwrap())
            .unwrap();
    let Some(terminal_psi::TargetMachineCallable::Machine(entry)) =
        artifact.semantic_module().entry
    else {
        panic!("expected supplied as the artifact entry")
    };
    let signal = artifact
        .semantic_module()
        .machine(entry)
        .unwrap()
        .structural_parameters[0]
        .structural_type;
    let authorized = psi_authorization::authorize_terminal_artifact(
        Arc::new(artifact),
        Some(&psi_authorization::HostProducerTrust::accept(
            "test compiler",
        )),
    )
    .unwrap();
    let signal = TerminalStructuralValue::minted(1, signal, Vec::new());
    let inputs = TerminalStructuralInputs {
        arguments: std::slice::from_ref(&signal),
        zero_initialized_arguments: &[0],
        ..Default::default()
    };
    let program = terminal_interpreter::TerminalProgram::admit(&authorized);
    let mut instance = program
        .instantiate(terminal_interpreter::TerminalInstantiation {
            structural_inputs: inputs,
            ..Default::default()
        })
        .unwrap();
    match instance.invoke(&mut terminal_work::WorkMeter::with_budget(100)) {
        Err(terminal_interpreter::TerminalInstanceError::Synchronization(failure)) => {
            assert_eq!(
                failure.cause,
                terminal_semantics::synchronization::ProgressFailure::UnprovedExternal
            );
        }
        other => panic!(
            "standalone supplied storage reached execution without a progress discharge: {other:?}"
        ),
    }
    match TerminalExecution::start_artifact(&authorized, &[], inputs) {
        Err(TerminalArtifactInterpretError::Synchronization(failure)) => {
            assert_eq!(
                failure.cause,
                terminal_semantics::synchronization::ProgressFailure::UnprovedExternal
            );
        }
        Err(error) => panic!("raw entry lost its synchronization diagnosis: {error}"),
        Ok(_) => panic!("borrowed wait reached raw execution without a discharge"),
    }
}

#[test]
fn unsupported_synchronization_cannot_publish_or_replace_a_psi_image() {
    let source = r#"
        use {omega}/language/core/concurrency/atomic.omg;
        use {omega}/language/core/concurrency/fence_ordering.omg;
        public machine main() {
            |atomic|::fence(|fence_ordering|::FenceOrdering::Receive);
        }
    "#;
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "omega-publication-refusal",
        false,
    )
    .unwrap();
    let output = scratch.path().join("program.psi");
    let path = output.to_str().unwrap();
    for arguments in [
        &["--emit-psi", path][..],
        &["psi", "inspect", "--machine", "main", "--output", path][..],
    ] {
        let before = std::fs::read(&output).ok();
        let (result, report) = program::invoke(source, arguments);
        assert!(!result.status.success(), "{report}");
        // @Volatile: wire tag 76 is the Psi fence opcode; update if `encoding.md` renumbers it.
        assert!(
            report.contains("Psi synchronization admission refused machine")
                && report.contains("tag 76"),
            "{report}"
        );
        assert_eq!(std::fs::read(&output).ok(), before);
        if before.is_none() {
            let (result, report) = program::invoke("public machine main() {}", arguments);
            assert!(result.status.success(), "{report}");
            assert!(output.is_file());
        }
    }
}

#[test]
fn reviewed_synchronous_adapters_admit_while_unreviewed_host_adapters_refuse_at_252() {
    let positive_build = r#"
        use main.omg as app;
        use {omega}/build/dependency.omg;
        use {omega}/language/core/authority/process_authority.omg as proc_auth;
        machine build(builder: @mutable BuildPlan) {
            builder.product = BuildProduct::Application { name: "sync_ok" };
            let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
            let allowed: [BoundaryServiceReference; 1] = [
                Build::service::<|proc_auth|::StandardOutput>(builder)
            ];
            _ = |dependency|::add(builder, system, @allowed[..]);
            Build::bind(builder, wasm32_wasi::ProgramEntry, |app|::entry);
        }
    "#;
    let positive_main = r#"
        use {omega}/language/core/authority/process_authority.omg as proc_auth;
        use {system}/console/console.omg as con;
        public machine entry() reaches |proc_auth|::StandardOutput {
            |con|::Console::write("sync-ok");
        }
    "#;
    let positive_dir = program::project::stage(
        "omega-sync-adapter-pos",
        &[("build.omg", positive_build), ("main.omg", positive_main)],
    );
    let positive = program::project::omega(
        positive_dir.path(),
        &["run", "--target", "wasm32_wasi", "build.omg"],
    );
    assert!(
        positive.status.success(),
        "reviewed WASI synchronous adapter failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&positive.stdout),
        String::from_utf8_lossy(&positive.stderr),
    );
    assert_eq!(String::from_utf8_lossy(&positive.stdout), "sync-ok");

    // Live clock reads require the executing host, even before serial admission.
    let host = target::TargetProfile::host().target_name();
    let negative_build = r#"
        use main.omg as app;
        use {omega}/build/dependency.omg;
        use {system}/time/time_host.omg as sys_clock;
        machine build(builder: @mutable BuildPlan) {
            builder.product = BuildProduct::Application { name: "clock_read_refused" };
            let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
            let allowed: [BoundaryServiceReference; 1] = [
                Build::service::<|sys_clock|::TimeHost>(builder)
            ];
            _ = |dependency|::add(builder, system, @allowed[..]);
            Build::bind(builder, HOST::ProgramEntry, |app|::entry);
        }
    "#.replace("HOST", host);
    let negative_main = r#"
        use {system}/time/time_host.omg as clock;
        public machine entry() reaches |clock|::TimeHost {
            _ = |clock|::TimeHost::monotonic_ticks();
        }
    "#;
    let negative_dir = program::project::stage(
        "omega-sync-adapter-neg",
        &[("build.omg", &negative_build), ("main.omg", negative_main)],
    );
    let negative =
        program::project::omega(negative_dir.path(), &["run", "--target", host, "build.omg"]);
    let stderr = String::from_utf8_lossy(&negative.stderr);
    assert!(
        !negative.status.success(),
        "unreviewed clock read adapter must be refused:\nstdout:\n{}\nstderr:\n{stderr}",
        String::from_utf8_lossy(&negative.stdout),
    );
    // @Volatile: wire tag 38 / fact 252 identifies the unreviewed host-adapter refusal.
    assert!(
        stderr.contains("tag 38") && stderr.contains("fact 252"),
        "expected tag 38, fact 252 refusal for unreviewed clock adapter, got:\n{stderr}"
    );
}

#[test]
fn checked_assembly_builds_for_native_target_and_refuses_wasm_at_stage_01() {
    let asm_main = r#"
        public asm machine entry() { mfence; ret; }
    "#;
    let native_build = r#"
        use main.omg as app;
        machine build(builder: @mutable BuildPlan) {
            builder.product = BuildProduct::Application { name: "native_asm_ok" };
            Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry);
        }
    "#;
    let native_dir = program::project::stage(
        "omega-native-asm-pos",
        &[("build.omg", native_build), ("main.omg", asm_main)],
    );
    let native = program::project::omega(
        native_dir.path(),
        &["build", "--target", "linux_x86_64", "build.omg"],
    );
    assert!(
        native.status.success(),
        "native target supporting checked asm must publish cleanly:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&native.stdout),
        String::from_utf8_lossy(&native.stderr),
    );
    let psi_run = program::project::omega(
        native_dir.path(),
        &["run", "--target", "linux_x86_64", "build.omg"],
    );
    let psi_stderr = String::from_utf8_lossy(&psi_run.stderr);
    assert!(
        !psi_run.status.success() && psi_stderr.contains("tag 141"),
        "Psi execution must still refuse checked assembly at tag 141, got:\n{psi_stderr}"
    );

    let wasm_build = r#"
        use main.omg as app;
        machine build(builder: @mutable BuildPlan) {
            builder.product = BuildProduct::Application { name: "wasm_asm_refused" };
            Build::bind(builder, wasm32_wasi::ProgramEntry, |app|::entry);
        }
    "#;
    let wasm_dir = program::project::stage(
        "omega-wasm-asm-neg",
        &[("build.omg", wasm_build), ("main.omg", asm_main)],
    );
    let wasm = program::project::omega(
        wasm_dir.path(),
        &["build", "--target", "wasm32_wasi", "build.omg"],
    );
    let wasm_stderr = String::from_utf8_lossy(&wasm.stderr);
    assert!(
        !wasm.status.success(),
        "wasm32_wasi must refuse x86_64 checked assembly:\n{wasm_stderr}"
    );
    assert!(
        wasm_stderr.contains("contains checked assembly") && wasm_stderr.contains("wasm32_wasi"),
        "expected Stage 01 checked-assembly refusal naming wasm32_wasi, got:\n{wasm_stderr}"
    );
}

#[test]
fn activation_local_claims_return_to_the_caller_on_both_engines() {
    program::assert_silent_return(include_str!(
        "../../fixtures/analyze/allocation/loop/main.omg"
    ));
}

#[test]
fn multi_target_local_synchronous_providers_execute_on_both_engines() {
    let build = r#"
        use main.omg as app;
        machine build(builder: @mutable BuildPlan) {
            builder.product = BuildProduct::Application { name: "multi_target_sync_local" };
            Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry);
            Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry);
            Build::bind(builder, macos_arm64::ProgramEntry, |app|::entry);
            Build::bind(builder, macos_x86_64::ProgramEntry, |app|::entry);
            Build::bind(builder, windows_x86_64::ProgramEntry, |app|::entry);
            Build::bind(builder, windows_arm64::ProgramEntry, |app|::entry);
            Build::select_provider::<|app|::LeafCheck, |app|::X86Leaf>(builder, linux_x86_64);
            Build::select_provider::<|app|::LeafCheck, |app|::X86Leaf>(builder, macos_x86_64);
            Build::select_provider::<|app|::LeafCheck, |app|::X86Leaf>(builder, windows_x86_64);
            Build::select_provider::<|app|::LeafCheck, |app|::ArmLeaf>(builder, linux_arm64);
            Build::select_provider::<|app|::LeafCheck, |app|::ArmLeaf>(builder, macos_arm64);
            Build::select_provider::<|app|::LeafCheck, |app|::ArmLeaf>(builder, windows_arm64);
            Build::select_provider::<|app|::OuterSync, |app|::X86Outer>(builder, linux_x86_64);
            Build::select_provider::<|app|::OuterSync, |app|::X86Outer>(builder, macos_x86_64);
            Build::select_provider::<|app|::OuterSync, |app|::X86Outer>(builder, windows_x86_64);
            Build::select_provider::<|app|::OuterSync, |app|::ArmOuter>(builder, linux_arm64);
            Build::select_provider::<|app|::OuterSync, |app|::ArmOuter>(builder, macos_arm64);
            Build::select_provider::<|app|::OuterSync, |app|::ArmOuter>(builder, windows_arm64);
        }
    "#;
    let main = r#"
        boundary trait LeafCheck {
            machine tag() -> u64 reaches none;
        }
        X86Leaf satisfies LeafCheck {
            machine tag() -> u64 { 17u64 }
        }
        ArmLeaf satisfies LeafCheck {
            machine tag() -> u64 { 29u64 }
        }
        boundary trait OuterSync {
            machine run() -> u64 reaches LeafCheck invokes LeafCheck;
        }
        X86Outer satisfies OuterSync {
            machine run() -> u64 reaches LeafCheck invokes LeafCheck {
                LeafCheck::tag()
            }
        }
        ArmOuter satisfies OuterSync {
            machine run() -> u64 reaches LeafCheck invokes LeafCheck {
                LeafCheck::tag()
            }
        }
        public machine entry() crashes? Trap {
            let value: u64 = OuterSync::run();
            transition value == 17u64 || value == 29u64 {
                true -> ok(),
                false -> bad()
            }
            machine ok() {}
            machine bad() crashes Trap { crash Trap; }
        }
    "#;
    let host = target::TargetProfile::host().target_name();
    let dir = program::project::stage(
        "omega-multi-target-sync-local",
        &[("build.omg", build), ("main.omg", main)],
    );
    let native = program::project::omega(dir.path(), &["build", "--target", host, "build.omg"]);
    assert!(
        native.status.success(),
        "multi-target local synchronous providers must build natively:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&native.stdout),
        String::from_utf8_lossy(&native.stderr),
    );
    let psi = program::project::omega(dir.path(), &["run", "--target", host, "build.omg"]);
    assert!(
        psi.status.success(),
        "multi-target local synchronous providers must run in Psi:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&psi.stdout),
        String::from_utf8_lossy(&psi.stderr),
    );
}
