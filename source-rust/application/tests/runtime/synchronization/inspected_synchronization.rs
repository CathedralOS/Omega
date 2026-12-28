// Synchronization admission tests covering `psi inspect` external-wait
// deferral, raw-entry progress checks, publication refusal on unranked retries,
// adapter review gates, and checked-assembly target boundaries.

use super::{assert_unranked_retry, build_manifest, program};
use program::project;
use std::fmt::Write;

fn inspect_supplied(source: &str) -> (std::process::Output, String) {
    program::invoke(source, &["psi", "inspect", "--machine", "supplied"])
}

fn reject_unranked_supplier(source: &str) {
    let terminating = source.replace(" terminates?", "");
    assert_ne!(terminating, source);
    let (inspect_output, report) = inspect_supplied(&terminating);
    assert!(
        !inspect_output.status.success() && report.contains("termination proof"),
        "{report}"
    );
}

fn assert_publication_refused_without_replacing_image(source: &str, expected_fragments: &[&str]) {
    let scratch_directory = project::stage("omega-publication-refusal", &[]);
    let output_path = scratch_directory.path().join("program.psi");
    let output_text = output_path.to_str().unwrap();
    for arguments in [
        &["--emit-psi", output_text][..],
        &[
            "psi",
            "inspect",
            "--machine",
            "main",
            "--output",
            output_text,
        ][..],
    ] {
        let prior_bytes = std::fs::read(&output_path).ok();
        let (invocation_output, report) = program::invoke(source, arguments);
        assert!(!invocation_output.status.success(), "{report}");
        for expected_fragment in expected_fragments {
            assert!(
                report.contains(expected_fragment),
                "missing `{expected_fragment}` in:\n{report}"
            );
        }
        assert_eq!(std::fs::read(&output_path).ok(), prior_bytes);
        if prior_bytes.is_none() {
            let (valid_output, valid_report) =
                program::invoke("public machine main() {}", arguments);
            assert!(valid_output.status.success(), "{valid_report}");
            assert!(output_path.is_file());
        }
    }
}

fn single_service_manifest(
    product_name: &str,
    service_use: &str,
    service_type: &str,
    target_name: &str,
) -> String {
    format!(
        "use main.omg as app;\nuse {{omega}}/build/dependency.omg;\n{service_use}\n\
         machine build(builder: @mutable BuildPlan) {{\n    \
             builder.product = BuildProduct::Application {{ name: \"{product_name}\" }};\n    \
             let system: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: \"system\" }});\n    \
             let allowed: [BoundaryServiceReference; 1] = [Build::service::<{service_type}>(builder)];\n    \
             _ = |dependency|::add(builder, system, @allowed[..]);\n    \
             Build::bind(builder, {target_name}::ProgramEntry, |app|::entry);\n\
         }}\n"
    )
}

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
    let (inspect_output, report) = inspect_supplied(SOURCE);
    assert!(inspect_output.status.success(), "{report}");
    program::assert_silent_return(SOURCE);

    let held = SOURCE.replace(
        "supplied(@flag);",
        "flag.word.store(1, Publish); supplied(@flag);",
    );
    assert_unranked_retry(&held);
}

#[test]
fn inspecting_an_external_wait_keeps_checking_the_continuation() {
    let source = SOURCE.replace(
        "await_release(flag); }",
        "await_release(flag); mutable held: Flag; held.word.store(1, Publish); await_release(@held); }",
    );
    reject_unranked_supplier(&source);
}

#[test]
fn an_open_supplier_must_still_discharge_its_private_alternative() {
    let source = SOURCE
        .replace(
            "public machine supplied(flag: @Flag) terminates? { await_release(flag); }",
            "data Choice<'s> { flag: @'s Flag; }
         public machine supplied(flag: @Flag, first: bool8) terminates? {
             mutable local: Flag;
             local.word.store(0, Publish);
             let chosen: Choice = match first {
                 true -> Choice { flag: flag }, false -> Choice { flag: @local }
             };
             await_release(chosen.flag);
         }",
        )
        .replace("supplied(@flag);", "supplied(@flag, false);");
    let (released, report) = inspect_supplied(&source);
    assert!(released.status.success(), "{report}");
    reject_unranked_supplier(&source.replace("local.word.store(0", "local.word.store(1"));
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
    let (accepted, report) = inspect_supplied(&untouched);
    assert!(accepted.status.success(), "{report}");
    reject_unranked_supplier(&untouched.replace("flag.sibling.store", "flag.word.store"));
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
    for stored_value in ["0", "1", "input"] {
        reject_unranked_supplier(&source.replace("store(0", &format!("store({stored_value}")));
    }
}

#[test]
fn a_token_free_poll_can_run_on_zero_initialized_supplied_storage() {
    use std::sync::Arc;
    use terminal_interpreter::{
        TerminalExecution, TerminalExecutionStatus, TerminalStructuralInputs,
        TerminalStructuralValue,
    };

    let scratch_directory = project::stage("omega-raw-wait-entry", &[]);
    let output_path = scratch_directory.path().join("supplier.psi");
    let (inspect_output, report) = program::invoke(
        SOURCE,
        &[
            "psi",
            "inspect",
            "--machine",
            "supplied",
            "--output",
            output_path.to_str().unwrap(),
        ],
    );
    assert!(inspect_output.status.success(), "{report}");
    let artifact =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&std::fs::read(output_path).unwrap())
            .unwrap();
    let Some(terminal_psi::TargetMachineCallable::Machine(entry)) =
        artifact.semantic_module().entry
    else {
        panic!("expected supplied as the artifact entry")
    };
    let signal_type = artifact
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
    let signal = TerminalStructuralValue::minted(1, signal_type, Vec::new());
    let inputs = TerminalStructuralInputs {
        arguments: std::slice::from_ref(&signal),
        zero_initialized_arguments: &[0],
        ..Default::default()
    };
    let terminal_program = terminal_interpreter::TerminalProgram::admit(&authorized);
    let mut instance = terminal_program
        .instantiate(terminal_interpreter::TerminalInstantiation {
            structural_inputs: inputs,
            ..Default::default()
        })
        .unwrap();
    let invocation_result = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(100))
        .unwrap();
    assert!(
        matches!(invocation_result, TerminalExecutionStatus::Complete(_)),
        "{invocation_result:?}"
    );

    struct NoEffects;
    impl terminal_interpreter::TerminalEffectHandler for NoEffects {
        fn handle_effect(
            &mut self,
            _: &terminal_interpreter::TerminalEffect,
            _: terminal_interpreter::TerminalEffectMemory<'_>,
        ) -> Result<
            terminal_interpreter::TerminalEffectResult,
            terminal_interpreter::TerminalEffectRejection,
        > {
            panic!("a private atomic load must not request a host effect")
        }
    }
    let mut execution = TerminalExecution::start_artifact(&authorized, &[], inputs).unwrap();
    let resume_result = execution
        .resume(
            &mut terminal_work::WorkMeter::with_budget(100),
            &mut NoEffects,
        )
        .unwrap();
    assert!(
        matches!(resume_result, TerminalExecutionStatus::Complete(_)),
        "{resume_result:?}"
    );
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
    // @Volatile: wire tag 76 is the Psi fence opcode; update if `encoding.md` renumbers it.
    assert_publication_refused_without_replacing_image(
        source,
        &["Psi synchronization admission refused machine", "tag 76"],
    );
}

#[test]
fn unranked_poll_cannot_publish_or_replace_a_psi_image() {
    let source = SOURCE
        .replace(" terminates?", "")
        .replace("machine main()", "public machine main()");
    assert_publication_refused_without_replacing_image(&source, &["termination proof"]);
}

#[test]
fn reviewed_adapters_run_with_their_declared_authority() {
    let positive_build = single_service_manifest(
        "sync_ok",
        "use {omega}/language/core/authority/process_authority.omg as proc_auth;",
        "|proc_auth|::StandardOutput",
        "wasm32_wasi",
    );
    let positive_main = r#"
        use {omega}/language/core/authority/process_authority.omg as proc_auth;
        use {system}/console/console.omg as con;
        public machine entry() reaches |proc_auth|::StandardOutput {
            |con|::Console::write("sync-ok");
        }
    "#;
    let (_, positive_output, _) = project::stage_and_run(
        "omega-sync-adapter-pos",
        &[("build.omg", &positive_build), ("main.omg", positive_main)],
        &["run", "--target", "wasm32_wasi", "build.omg"],
    );
    project::assert_output_succeeds(&positive_output, "reviewed WASI synchronous adapter");
    assert_eq!(String::from_utf8_lossy(&positive_output.stdout), "sync-ok");

    // Live clock reads require the executing host, even before serial admission.
    let host_target = target::TargetProfile::host().target_name();
    let clock_build = single_service_manifest(
        "clock_read",
        "use {system}/time/time_host.omg as sys_clock;",
        "|sys_clock|::TimeHost",
        host_target,
    );
    let clock_main = r#"
        use {system}/time/time_host.omg as clock;
        public machine entry() reaches |clock|::TimeHost crashes? Trap {
            let first: u64 = |clock|::TimeHost::monotonic_ticks();
            let next: u64 = |clock|::TimeHost::monotonic_ticks();
            transition first <= next { true -> {}, false -> { crash Trap; } }
        }
    "#;
    project::stage_and_assert_omega_succeeds(
        "omega-sync-adapter-clock",
        &[("build.omg", &clock_build), ("main.omg", clock_main)],
        &["run", "--target", host_target, "build.omg"],
    );
    let denied_build = clock_build.replace("@allowed[..]", "@allowed[0..0]");
    let (accepted, diagnostic) = project::check(
        "omega-sync-adapter-denied",
        &[("build.omg", &denied_build), ("main.omg", clock_main)],
        &["run", "--target", host_target, "build.omg"],
    );
    assert!(
        !accepted
            && diagnostic.contains("TimeHost")
            && !diagnostic.contains("internal compiler error"),
        "{diagnostic}"
    );
}

#[test]
fn checked_assembly_builds_for_native_target_and_refuses_wasm_at_stage_01() {
    let assembly_main = "public asm machine entry() { mfence; ret; }\n";
    let native_build = build_manifest::hosted_application_manifest(
        "native_asm_ok",
        "|app|::entry",
        &["linux_x86_64"],
        &[],
        &[],
        &[],
        "",
    );
    let (native_directory, _) = project::stage_and_assert_omega_succeeds(
        "omega-native-asm-pos",
        &[("build.omg", &native_build), ("main.omg", assembly_main)],
        &["build", "--target", "linux_x86_64", "build.omg"],
    );
    let psi_run = project::omega(
        native_directory.path(),
        &["run", "--target", "linux_x86_64", "build.omg"],
    );
    assert!(
        psi_run.status.success() && psi_run.stdout.is_empty(),
        "Psi must execute a target-matched serial fence silently:\n{}",
        String::from_utf8_lossy(&psi_run.stderr)
    );

    let wasm_build = build_manifest::hosted_application_manifest(
        "wasm_asm_refused",
        "|app|::entry",
        &["wasm32_wasi"],
        &[],
        &[],
        &[],
        "",
    );
    project::stage_and_assert_omega_refused(
        "omega-wasm-asm-neg",
        &[("build.omg", &wasm_build), ("main.omg", assembly_main)],
        &["build", "--target", "wasm32_wasi", "build.omg"],
        &["contains checked assembly", "wasm32_wasi"],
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
    let mut provider_selections = String::new();
    for (service_name, x86_provider, arm_provider) in [
        ("LeafCheck", "X86Leaf", "ArmLeaf"),
        ("OuterSync", "X86Outer", "ArmOuter"),
    ] {
        for x86_target in build_manifest::X86_64_HOSTED_TARGETS {
            writeln!(
                provider_selections,
                "    Build::select_provider::<|app|::{service_name}, |app|::{x86_provider}>(builder, {x86_target});"
            )
            .unwrap();
        }
        for arm_target in ["linux_arm64", "macos_arm64", "windows_arm64"] {
            writeln!(
                provider_selections,
                "    Build::select_provider::<|app|::{service_name}, |app|::{arm_provider}>(builder, {arm_target});"
            )
            .unwrap();
        }
    }
    let build_source = build_manifest::hosted_application_manifest(
        "multi_target_sync_local",
        "|app|::entry",
        build_manifest::ALL_HOSTED_TARGETS,
        &[],
        &[],
        &[],
        &provider_selections,
    );
    let main_source = r#"
        boundary trait LeafCheck { machine tag() -> u64 reaches none; }
        X86Leaf satisfies LeafCheck { machine tag() -> u64 { 17u64 } }
        ArmLeaf satisfies LeafCheck { machine tag() -> u64 { 29u64 } }
        boundary trait OuterSync { machine run() -> u64 reaches LeafCheck invokes LeafCheck; }
        X86Outer satisfies OuterSync {
            machine run() -> u64 reaches LeafCheck invokes LeafCheck { LeafCheck::tag() }
        }
        ArmOuter satisfies OuterSync {
            machine run() -> u64 reaches LeafCheck invokes LeafCheck { LeafCheck::tag() }
        }
        public machine entry() crashes? Trap {
            let value: u64 = OuterSync::run();
            transition value == 17u64 || value == 29u64 { true -> ok(), false -> bad() }
            machine ok() {}
            machine bad() crashes Trap { crash Trap; }
        }
    "#;
    let host_target = target::TargetProfile::host().target_name();
    let project_directory = project::stage(
        "omega-multi-target-sync-local",
        &[("build.omg", &build_source), ("main.omg", main_source)],
    );
    project::assert_omega_succeeds(
        project_directory.path(),
        &["build", "--target", host_target, "build.omg"],
    );
    project::assert_omega_succeeds(
        project_directory.path(),
        &["run", "--target", host_target, "build.omg"],
    );
}
