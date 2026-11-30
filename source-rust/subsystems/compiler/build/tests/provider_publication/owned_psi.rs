//! Swap two independently built suppliers of the same bundled requirement.
use super::*;
use psi_authorization::AuthorizedTerminalArtifact;
use terminal_interpreter::{TerminalExecutionResult, TerminalExecutionStatus, TerminalScalarValue};
use terminal_runtime::embedding::OwnedPsiProvider;

fn supplier(label: &str, value: i32, export: bool) -> (AuthorizedTerminalArtifact, Vec<u8>) {
    let tmp =
        platform_custody::temporary_directory::TemporaryDirectory::create(label, false).unwrap();
    let path = tmp.path().join("build.omg");
    let choose = if export {
        "Build::export_provider::<|streams|::SandboxInput, |app|::Input>(b);"
    } else {
        "Build::select_provider::<|streams|::SandboxInput, |app|::Input>(b, linux_x86_64);"
    };
    std::fs::write(
        &path,
        format!(
            r#"use main.omg as app;
use {{omega}}/language/core/sandbox/streams.omg as streams;
machine build(b: @mutable BuildPlan) {{
    b.product = BuildProduct::Package {{ name: "{label}" }};
    {choose}
}}"#
        ),
    )
    .unwrap();
    std::fs::write(
        tmp.path().join("main.omg"),
        format!(
            r#"use {{omega}}/language/core/sandbox/streams.omg as streams;
public Input satisfies |streams|::SandboxInput {{
    machine read_byte() -> i32 reaches none crashes none {{ {value}i32 }}
}}"#
        ),
    )
    .unwrap();
    let target = TargetProfile::LinuxX64;
    let (stage, inputs) = run_project_build(&path, &[target]);
    let product = stage
        .settle_dependency(inputs.clone())
        .unwrap()
        .open_product(inputs)
        .unwrap();
    let stage = product.product_stage(&[target]).unwrap();
    let produced = source_compiler::compile_for_target(stage.source(), target.target_name(), None)
        .unwrap()
        .into_parts()
        .0;
    let desc = stage
        .review_policy(target)
        .unwrap()
        .component_description
        .expect("the published supplier package description");
    assert_eq!(desc.expected_subject(), produced.view().identity());
    let received = CanonicalTerminalArtifact::from_bytes(&produced.to_bytes()).unwrap();
    let trust = HostProducerTrust::accept("checked fixture supplier");
    (
        authorize_terminal_artifact(Arc::new(received), Some(&trust)).unwrap(),
        desc.description().to_vec(),
    )
}

#[test]
fn failed_replacement_preserves_the_current_installed_export() {
    let (editor, private_description) = supplier("editor", 7, false);
    let (quiet, quiet_description) = supplier("quiet", 29, true);
    let (loud, loud_description) = supplier("loud", 31, true);
    let module = editor.artifact().semantic_module();
    let [fixed] = module.interfaces.provider_selections.as_slice() else {
        panic!("one static selection")
    };
    let schema = module
        .service_schema(fixed.schema_declaration, fixed.schema_application)
        .unwrap();
    let [method] = schema.surface.methods.as_slice() else {
        panic!("one operation")
    };
    let slot = module
        .interfaces
        .provider_candidates
        .iter()
        .find(|c| {
            c.provider_identity == fixed.provider_identity
                && module.identities.text(c.source_requirement_identity)
                    == Some(schema.surface.identity_text(method.requirement_identity))
        })
        .unwrap()
        .boundary;
    let load = |image, desc: &[u8]| {
        OwnedPsiProvider::load(
            &editor,
            fixed.schema_declaration,
            fixed.schema_application,
            image,
            desc,
            terminal_interpreter::TerminalRuntimeSupplyRequest {
                native_code_layouts: None,
                x86_flags: None,
                memory_ordering: None,
                entry: None,
                installation: None,
                host_imports: &[],
                external_completions: &[],
                target_machines: None,
                target_layouts: None,
            },
        )
    };
    let read = |preview: &OwnedPsiProvider| {
        let member = preview.member(&editor, slot).unwrap();
        let mut call = member.start(Default::default()).unwrap();
        let result = call
            .invoke(&mut terminal_work::WorkMeter::with_budget(1000))
            .unwrap();
        let TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
            TerminalScalarValue::Integer {
                value: semantic_vocabulary::IntegerValue::Signed(value),
                ..
            },
        )) = result
        else {
            panic!("expected a byte from the selected image, got {result:?}")
        };
        value
    };
    let mut preview = load(quiet, &quiet_description).unwrap();
    assert_eq!(read(&preview), 29);
    let mismatch = load(loud.clone(), &quiet_description)
        .err()
        .expect("wrong image");
    assert!(
        mismatch.contains("is not the admitted subject"),
        "{mismatch}"
    );
    let not_exported = load(editor.clone(), &private_description)
        .err()
        .expect("private record");
    assert!(
        not_exported.contains("does not export the requested closed provider record"),
        "{not_exported}"
    );
    assert!(
        preview.member(&loud, slot).is_none(),
        "a slot belongs to its receiver"
    );
    assert_eq!(read(&preview), 29);
    preview = load(loud, &loud_description).unwrap();
    assert_eq!(read(&preview), 31);
}

fn trapping_supplier(
    label: &str,
    export_traps: bool,
    dormant_traps: bool,
) -> (AuthorizedTerminalArtifact, Vec<u8>) {
    let tmp =
        platform_custody::temporary_directory::TemporaryDirectory::create(label, false).unwrap();
    let path = tmp.path().join("build.omg");
    std::fs::write(
        &path,
        format!(
            r#"use main.omg as app;
use {{omega}}/language/core/static_interrupt.omg as interrupt;
machine build(b: @mutable BuildPlan) {{
    b.product = BuildProduct::Package {{ name: "{label}" }};
    Build::export_provider::<|interrupt|::X86StaticInterruptArrival, |app|::Impl>(b);
}}"#
        ),
    )
    .unwrap();
    let body = if export_traps { "crash Trap;" } else { "" };
    let dormant = if dormant_traps {
        "machine dormant_helper() crashes Trap { crash Trap; }"
    } else {
        ""
    };
    std::fs::write(
        tmp.path().join("main.omg"),
        format!(
            r#"use {{omega}}/language/core/static_interrupt.omg as interrupt;
{dormant}
public Impl satisfies |interrupt|::X86StaticInterruptArrival {{
    machine enter() reaches none crashes Trap {{ {body} }}
}}"#
        ),
    )
    .unwrap();
    let target = TargetProfile::LinuxX64;
    let (stage, inputs) = run_project_build(&path, &[target]);
    let product = stage
        .settle_dependency(inputs.clone())
        .unwrap()
        .open_product(inputs)
        .unwrap();
    let stage = product.product_stage(&[target]).unwrap();
    let produced = source_compiler::compile_for_target(stage.source(), target.target_name(), None)
        .unwrap()
        .into_parts()
        .0;
    let desc = stage
        .review_policy(target)
        .unwrap()
        .component_description
        .expect("published supplier package description");
    assert_eq!(desc.expected_subject(), produced.view().identity());
    let received = CanonicalTerminalArtifact::from_bytes(&produced.to_bytes()).unwrap();
    let trust = HostProducerTrust::accept("checked fixture supplier");
    (
        authorize_terminal_artifact(Arc::new(received), Some(&trust)).unwrap(),
        desc.description().to_vec(),
    )
}

#[test]
fn replacement_under_exclusion_envelope_rejects_new_trap_and_stale_custody_while_accepting_clean_dormant()
 {
    use native_behavior_exclusions::CanonicalBehaviorExclusionSet;
    use semantic_vocabulary::CrashCause;

    let (clean_v1, desc_v1) = trapping_supplier("preview_v1", false, false);
    let (clean_dormant_v2, desc_v2) = trapping_supplier("preview_v2", false, true);
    let (trapping_v3, desc_v3) = trapping_supplier("preview_v3", true, false);

    // Use clean_v1's published interface as the receiving contract.
    let module = clean_v1.artifact().semantic_module();
    let [export] = module.interfaces.provider_exports.as_slice() else {
        panic!("one exported provider record");
    };
    let [member] = export.members.as_slice() else {
        panic!("one exported operation");
    };
    let slot = member.boundary;
    let empty_env = || terminal_interpreter::TerminalRuntimeSupplyRequest {
        native_code_layouts: None,
        x86_flags: None,
        memory_ordering: None,
        entry: None,
        installation: None,
        host_imports: &[],
        external_completions: &[],
        target_machines: None,
        target_layouts: None,
    };
    let invoke = |installed: &OwnedPsiProvider| {
        let member = installed.member(&clean_v1, slot).unwrap();
        let mut call = member.start(Default::default()).unwrap();
        let result = call
            .invoke(&mut terminal_work::WorkMeter::with_budget(1000))
            .unwrap();
        assert!(matches!(
            result,
            TerminalExecutionStatus::Complete(TerminalExecutionResult::Unit)
        ));
    };

    let trap_envelope =
        CanonicalBehaviorExclusionSet::from_parts(vec![CrashCause::Trap], vec![], vec![]);

    // 1. Accepted installation under Trap exclusion envelope loads and runs cleanly.
    let mut installed = OwnedPsiProvider::load_with_exclusions(
        &clean_v1,
        export.schema_declaration,
        export.schema_application,
        clean_v1.clone(),
        &desc_v1,
        empty_env(),
        &trap_envelope,
    )
    .unwrap();
    invoke(&installed);

    // 2. Replacement that introduces a Trap in its exported operation is refused;
    //    the accepted installation remains intact and callable.
    let err = installed
        .replace_from(
            &clean_v1,
            export.schema_declaration,
            export.schema_application,
            trapping_v3,
            &desc_v3,
            empty_env(),
        )
        .err()
        .expect("trapping replacement must be rejected under Trap envelope");
    assert!(
        err.contains("behavior exclusion violated: crash cause Trap is reachable"),
        "{err}"
    );
    invoke(&installed);

    // 3. Stale replacement custody (new image paired with old description) is refused;
    //    the accepted installation remains intact.
    let stale = installed
        .replace_from(
            &clean_v1,
            export.schema_declaration,
            export.schema_application,
            clean_dormant_v2.clone(),
            &desc_v1,
            empty_env(),
        )
        .err()
        .expect("stale description paired with new image must be rejected");
    assert!(stale.contains("is not the admitted subject"), "{stale}");
    invoke(&installed);

    // 4. Clean replacement whose module contains a dormant trapping helper passes
    //    and replaces the accepted installation.
    installed = installed
        .replace_from(
            &clean_v1,
            export.schema_declaration,
            export.schema_application,
            clean_dormant_v2,
            &desc_v2,
            empty_env(),
        )
        .unwrap();
    invoke(&installed);
}

#[test]
fn saved_publication_exclusions_are_independently_verified_from_reopened_psi_bytes() {
    use build_model::behavior_exclusions::{
        PublishedBehaviorExclusion, PublishedBehaviorExclusionKind,
    };
    use native_behavior_exclusions::{
        BehaviorExclusionVerificationInputs, CanonicalBehaviorExclusionSet,
        verify_saved_publication_exclusions,
    };
    use semantic_vocabulary::CrashCause;

    let build_saved = |label: &str, body: &str| {
        let tmp = platform_custody::temporary_directory::TemporaryDirectory::create(label, false)
            .unwrap();
        let build_path = tmp.path().join("build.omg");
        std::fs::write(
            &build_path,
            format!(
                r#"use main.omg as app;
machine build(b: @mutable BuildPlan) {{
    b.product = BuildProduct::Application {{ name: "{label}" }};
    Build::bind(b, linux_x86_64::ProgramEntry, |app|::main);
    Build::exclude_crash(b, CrashCause::Trap);
}}"#
            ),
        )
        .unwrap();
        std::fs::write(
            tmp.path().join("main.omg"),
            format!("machine main() crashes Trap {{ {body} }}"),
        )
        .unwrap();
        let profile = TargetProfile::LinuxX64;
        let (stage, inputs) = run_project_build(&build_path, &[profile]);
        let product = stage
            .settle_dependency(inputs.clone())
            .unwrap()
            .open_product(inputs)
            .unwrap();
        let stage = product.product_stage(&[profile]).unwrap();
        let publication =
            source_compiler::compile_for_target(stage.source(), profile.target_name(), None)
                .unwrap();
        let (published, _, exclusions) = publication.into_parts();
        let bytes = published.to_bytes();
        let reopened = Arc::new(CanonicalTerminalArtifact::from_bytes(&bytes).unwrap());
        let trust = HostProducerTrust::accept("reopened saved publication fixture");
        let authorized = authorize_terminal_artifact(Arc::clone(&reopened), Some(&trust)).unwrap();
        (reopened, authorized, exclusions)
    };

    let profile = TargetProfile::LinuxX64;
    let (clean_artifact, clean_auth, clean_exclusions) = build_saved("saved_clean", "");
    let (trapping_artifact, trapping_auth, _) = build_saved("saved_trapping", "crash Trap;");

    let compile_saved = |auth: AuthorizedTerminalArtifact,
                         exclusions: &[PublishedBehaviorExclusion]| {
        let identity = auth.identity();
        let settings = Default::default();
        compiler::compile(
            CompileRequest::Native {
                program: Program::Psi {
                    program: auth,
                    target: NativeTarget {
                        profile,
                        installation: TargetProviderInstallation::new(
                            identity,
                            profile,
                            Default::default(),
                        ),
                        application: profile.standalone_application_metadata(),
                        optimizations: &settings,
                        x86_scalar_fma_provider: None,
                        requested_boundaries: Vec::new(),
                        behavior_exclusions: exclusions,
                    },
                },
                entry_memory: &[],
            },
            Default::default(),
        )
    };

    // 1. Clean saved publication compiles and retains a verified behavior-exclusion receipt.
    let Artifact::Native(product) = compile_saved(clean_auth, &clean_exclusions)
        .unwrap()
        .artifact
    else {
        panic!("expected native product");
    };
    let native_artifact = product.retained_native_artifact().unwrap();
    native_artifact.validate().unwrap();
    let receipt = native_artifact
        .behavior_exclusion_receipt()
        .expect("emitted native artifact must retain its verified behavior exclusion receipt");
    let required_trap =
        CanonicalBehaviorExclusionSet::from_parts(vec![CrashCause::Trap], vec![], vec![]);
    assert!(receipt.exclusions().covers(&required_trap));

    // 2. Independent consumer re-verifies the saved publication against its retained receipt.
    let providers = build_providers::selections::SelectedProviderPlanFacts::default();
    let verified = verify_saved_publication_exclusions(
        &BehaviorExclusionVerificationInputs {
            artifact: &clean_artifact,
            entry: receipt.entry(),
            selected_machines: Some(receipt.selected_machines()),
            providers: &providers,
            closure_review: native_artifact.terminal_authority_closure_review(),
            profile,
            verified_components: &[],
            realization_identity: Some(*native_artifact.identity().as_bytes()),
        },
        receipt,
        &required_trap,
    )
    .unwrap();
    assert_eq!(&verified, receipt);

    // 3. Stale substitution: presenting the clean publication's receipt for a different
    //    (trapping) saved publication is rejected independently.
    let stale_err = verify_saved_publication_exclusions(
        &BehaviorExclusionVerificationInputs {
            artifact: &trapping_artifact,
            entry: receipt.entry(),
            selected_machines: Some(receipt.selected_machines()),
            providers: &providers,
            closure_review: native_artifact.terminal_authority_closure_review(),
            profile,
            verified_components: &[],
            realization_identity: Some(*native_artifact.identity().as_bytes()),
        },
        receipt,
        &required_trap,
    )
    .unwrap_err();
    assert!(
        stale_err[0]
            .message
            .contains("saved publication artifact identity differs"),
        "{stale_err:?}"
    );

    // 4. Saved violating publication compiled under a Trap exclusion is refused directly.
    let trap_request = [PublishedBehaviorExclusion {
        kind: PublishedBehaviorExclusionKind::CrashCause(CrashCause::Trap),
        source_span: Default::default(),
    }];
    let refusal = compile_saved(trapping_auth, &trap_request)
        .err()
        .expect("violating saved publication must be rejected under Trap exclusion")
        .into_diagnostics();
    assert!(
        refusal.iter().any(|d| d
            .message
            .contains("behavior exclusion violated: crash cause Trap is reachable")),
        "{refusal:?}"
    );
}
