use super::project;
use component_description::{
    COMPONENT_DESCRIPTION_SCHEMA, encode_component_description_checked,
    inventory::derive_component_inventory,
    records::{ComponentDescription, DescriptionFrontier, ExportSurface},
};
use platform_custody::temporary_directory::TemporaryDirectory;
use psi_authorization::{HostProducerTrust, authorize_terminal_artifact};
use semantic_vocabulary::{BoundaryMachineId, IntegerValue};
use std::{fs, path::Path, sync::Arc};
use terminal_codec::CanonicalTerminalArtifact;
use terminal_interpreter::{
    TerminalExecutionResult, TerminalExecutionStatus, TerminalInstantiation,
    TerminalRuntimeSupplyRequest, TerminalScalarValue,
};
use terminal_runtime::embedding::OwnedPsiProvider;
use terminal_work::WorkMeter;

fn stage_supplier_fixture(
    directory_prefix: &str,
    fixture_directory: &Path,
) -> (TemporaryDirectory, String, String) {
    let build = fs::read_to_string(fixture_directory.join("build.omg")).unwrap();
    let main_source = fs::read_to_string(fixture_directory.join("main.omg")).unwrap();
    let interface_build =
        fs::read_to_string(fixture_directory.join("interface/build.omg")).unwrap();
    let interface_source =
        fs::read_to_string(fixture_directory.join("interface/main.omg")).unwrap();
    let scratch_directory = project::stage(
        directory_prefix,
        &[
            ("build.omg", &build),
            ("main.omg", &main_source),
            ("interface/build.omg", &interface_build),
            ("interface/main.omg", &interface_source),
        ],
    );
    (scratch_directory, build, main_source)
}

fn supplier_artifact(project_root: &Path) -> CanonicalTerminalArtifact {
    project::assert_omega_succeeds(
        project_root,
        &[
            "--emit-psi",
            "supplier.psi",
            "--target",
            "windows_x86_64",
            "build.omg",
        ],
    );
    CanonicalTerminalArtifact::from_bytes(&fs::read(project_root.join("supplier.psi")).unwrap())
        .unwrap()
}

fn supplier_description(artifact: &CanonicalTerminalArtifact) -> Vec<u8> {
    let inventory = derive_component_inventory(artifact.semantic_module()).unwrap();
    encode_component_description_checked(&ComponentDescription {
        schema: COMPONENT_DESCRIPTION_SCHEMA,
        frontier: DescriptionFrontier::TerminalArtifactClosure,
        artifact_bytes: artifact.to_bytes(),
        imports: Vec::new(),
        exports: inventory
            .export_contracts
            .iter()
            .map(|contract| ExportSurface {
                identity: contract.identity.clone(),
            })
            .collect(),
        entries: inventory.entries,
        outgoing: Vec::new(),
        service_bounds: inventory.service_bounds,
        custody: inventory.custody,
        providers: Vec::new(),
        provider_closure_digest: [5; 32],
        obligations: Vec::new(),
        assumptions: Vec::new(),
        realization_identity: None,
    })
    .unwrap()
}

fn no_runtime_supplies() -> TerminalRuntimeSupplyRequest<'static> {
    TerminalRuntimeSupplyRequest {
        native_code_layouts: None,
        x86_flags: None,
        memory_ordering: None,
        entry: None,
        installation: None,
        host_imports: &[],
        external_completions: &[],
        target_machines: None,
        target_layouts: None,
    }
}

fn invoke_value(
    provider: &OwnedPsiProvider,
    receiver: &psi_authorization::AuthorizedTerminalArtifact,
    requirement: BoundaryMachineId,
) -> IntegerValue {
    let member = provider.get(receiver).unwrap().member(requirement).unwrap();
    let mut instance = member.start(TerminalInstantiation::default()).unwrap();
    match instance.invoke(&mut WorkMeter::with_budget(1000)).unwrap() {
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
            TerminalScalarValue::Integer { value, .. },
        )) => value,
        other => panic!("exported provider did not return an integer: {other:?}"),
    }
}

fn first_action_identity(
    artifact: &CanonicalTerminalArtifact,
) -> component_description::inspection::ActionIdentity {
    let inspector =
        component_description::inspect_component(&artifact.to_bytes(), Default::default()).unwrap();
    inspector
        .export_at(0)
        .unwrap()
        .actions()
        .unwrap()
        .action_at(0)
        .unwrap()
        .identity
}

#[test]
fn supplier_export_survives_without_a_static_provider_selection() {
    let fixture = project::repository_root().join("samples/spec/build/provider_export");
    let (scratch_directory, _, _) = stage_supplier_fixture("provider-export-publication", &fixture);
    let artifact = supplier_artifact(scratch_directory.path());
    let module = artifact.semantic_module();
    assert!(module.interfaces.provider_selections.is_empty());
    let [export] = module.interfaces.provider_exports.as_slice() else {
        panic!("expected one independently published provider export");
    };
    // The schema is imported from output_api. Writer is local to the supplier.
    let schema = module.identities.text(export.schema_declaration).unwrap();
    let digest = schema
        .strip_prefix("nominal(package-owner(32:")
        .and_then(|text| text.strip_suffix("),path(Output))"))
        .unwrap_or_else(|| panic!("expected package-owned Output, got {schema}"));
    assert_eq!(digest.len(), 64);
    assert!(digest.bytes().all(|byte| byte.is_ascii_hexdigit()));
    assert_eq!(
        module.identities.text(export.provider_identity),
        Some("Writer")
    );
    let [member] = export.members.as_slice() else {
        panic!("expected one checked exported method");
    };
    let [candidate] = module.interfaces.provider_candidates.as_slice() else {
        panic!("expected one checked provider candidate");
    };
    assert_eq!(member.boundary, candidate.boundary);
    assert_eq!(member.machine, candidate.candidate);
}

#[test]
fn independent_supplier_replacement_preserves_the_old_provider_on_refusal() {
    let fixture = project::repository_root().join("samples/spec/build/provider_export");
    let (scratch_directory, _, first_source) =
        stage_supplier_fixture("owned-provider-replacement", &fixture);
    let second_source = first_source.replace("1u8", "2u8");
    assert_ne!(first_source, second_source);
    let first_artifact = supplier_artifact(scratch_directory.path());
    project::write(scratch_directory.path(), &[("main.omg", &second_source)]);
    let second_artifact = supplier_artifact(scratch_directory.path());
    let original = first_action_identity(&first_artifact);
    let replacement = first_action_identity(&second_artifact);
    assert_eq!(
        original.declared_type_signature,
        replacement.declared_type_signature
    );
    assert_ne!(original.artifact, replacement.artifact);
    assert_ne!(original, replacement);
    let first_description = supplier_description(&first_artifact);
    let second_description = supplier_description(&second_artifact);
    let trust = HostProducerTrust::accept("owned provider source test");
    let first = authorize_terminal_artifact(Arc::new(first_artifact), Some(&trust)).unwrap();
    let second = authorize_terminal_artifact(Arc::new(second_artifact), Some(&trust)).unwrap();
    let export = &first
        .artifact()
        .semantic_module()
        .interfaces
        .provider_exports[0];
    let (declaration, application, requirement) = (
        export.schema_declaration,
        export.schema_application,
        export.members[0].boundary,
    );
    let first_schema = first
        .artifact()
        .semantic_module()
        .service_schema(declaration, application)
        .unwrap();
    let second_export = &second
        .artifact()
        .semantic_module()
        .interfaces
        .provider_exports[0];
    let second_schema = second
        .artifact()
        .semantic_module()
        .service_schema(
            second_export.schema_declaration,
            second_export.schema_application,
        )
        .unwrap();
    assert_eq!(
        first_schema.surface, second_schema.surface,
        "first: {:#?}\nsecond: {:#?}",
        first_schema.surface, second_schema.surface
    );

    let installed = OwnedPsiProvider::load(
        &first,
        declaration,
        application,
        first.clone(),
        &first_description,
        no_runtime_supplies(),
    )
    .unwrap();
    assert_eq!(
        invoke_value(&installed, &first, requirement),
        IntegerValue::Unsigned(1)
    );

    assert!(
        installed
            .replace_from(
                &first,
                declaration,
                application,
                second.clone(),
                &[],
                no_runtime_supplies(),
            )
            .is_err()
    );
    assert_eq!(
        invoke_value(&installed, &first, requirement),
        IntegerValue::Unsigned(1)
    );

    let replacement = installed
        .replace_from(
            &first,
            declaration,
            application,
            second,
            &second_description,
            no_runtime_supplies(),
        )
        .unwrap();
    assert_eq!(
        invoke_value(&replacement, &first, requirement),
        IntegerValue::Unsigned(2)
    );
    installed.retire().unwrap();
    replacement.retire().unwrap();
}

#[test]
fn saved_supplier_inspection_is_bounded_and_only_lists_explicit_actions() {
    use component_description::{
        inspect_component,
        inspection::{SchemaAvailability, SchemaUnavailable},
    };
    use terminal_codec::PsiLoadLimits;
    use terminal_psi::StructuralAccess;

    let fixture = project::fixture_directory("runtime/run/provider_inspection");
    let (scratch_directory, build, _) =
        stage_supplier_fixture("bounded-provider-inspection", &fixture);
    let artifact = supplier_artifact(scratch_directory.path());
    let bytes = artifact.to_bytes();
    let limits = PsiLoadLimits {
        max_input_bytes: Some(bytes.len() as u64),
        ..Default::default()
    };
    assert!(
        inspect_component(
            &bytes,
            PsiLoadLimits {
                max_input_bytes: Some(bytes.len() as u64 - 1),
                ..limits
            }
        )
        .is_err()
    );
    assert!(
        inspect_component(
            &bytes,
            PsiLoadLimits {
                work_units: 0,
                ..limits
            }
        )
        .is_err()
    );
    assert!(inspect_component(&bytes[..bytes.len() - 1], limits).is_err());

    let inspector = inspect_component(&bytes, limits).unwrap();
    assert_eq!(inspector.export_count(), 1);
    assert!(inspector.export_at(1).is_none());
    let export = inspector.export_at(0).unwrap();
    assert_eq!(export.provider(), "Writer");
    assert!(
        inspector
            .unique_export(export.declaration(), export.application())
            .is_some()
    );
    assert!(
        inspector
            .unique_export("Output", export.application())
            .is_none()
    );
    let actions = export.actions().unwrap();
    assert_eq!(actions.action_count(), 2);
    assert!(actions.action_at(2).is_none());
    let sample = actions.action_at(0).unwrap();
    assert_eq!(sample.name, "sample");
    assert_eq!(sample.identity.artifact, artifact.manifest().identity());
    assert_eq!(sample.parameter_count(), 3);
    assert!(sample.parameter_at(3).is_none());
    let enabled = sample.parameter_at(0).unwrap();
    let reading = sample.parameter_at(1).unwrap();
    let fallback = sample.parameter_at(2).unwrap();
    assert_eq!(enabled.access, StructuralAccess::Owned);
    assert_eq!(reading.access, StructuralAccess::SharedBorrow);
    assert_eq!(fallback.access, StructuralAccess::Owned);
    assert_ne!(enabled.type_identity, fallback.type_identity);
    let result = sample.result_of().unwrap();
    assert_eq!(result.type_identity, fallback.type_identity);
    assert_eq!(
        reading.schema,
        SchemaAvailability::Unavailable(SchemaUnavailable::NotRetained)
    );
    assert_eq!(result.schema, reading.schema);
    assert_eq!(result.memberships().count(), 0);
    let effects = sample.effects_of();
    assert!(effects.reaches.is_empty() && effects.crashes.is_empty());
    assert!(!effects.may_suspend && !effects.may_block);
    let clear = actions.action_at(1).unwrap();
    assert_eq!(clear.name, "clear");
    assert!(clear.result_of().is_none());
    assert_ne!(clear.identity, sample.identity);

    let selected = build.replace(
        "Build::export_provider::<|api|::Output, |supplier|::Writer>(builder)",
        "Build::select_provider::<|api|::Output, |supplier|::Writer>(builder, windows_x86_64)",
    );
    assert_ne!(build, selected);
    project::write(scratch_directory.path(), &[("build.omg", &selected)]);
    let private = supplier_artifact(scratch_directory.path());
    assert!(
        !private
            .semantic_module()
            .interfaces
            .provider_candidates
            .is_empty()
    );
    let hidden = inspect_component(&private.to_bytes(), Default::default()).unwrap();
    assert_eq!(hidden.export_count(), 0);
    assert!(hidden.export_at(0).is_none());
}

#[test]
fn live_provider_loader_admits_unknown_export_installs_wx_placement_replaces_and_rejects_tamper() {
    use terminal_runtime::embedding::{
        AdmittedNativeCodeImage, CodePlacementPhase, InstallationAudience, ProviderLoaderRegistry,
        compute_code_placement_digest,
    };

    fn native_return_u32_code(value: u16) -> Vec<u8> {
        #[cfg(target_arch = "aarch64")]
        {
            let movz: u32 = 0x5280_0000u32 | ((u32::from(value)) << 5);
            let ret: u32 = 0xD65F_03C0u32;
            let mut bytes = Vec::with_capacity(8);
            bytes.extend_from_slice(&movz.to_le_bytes());
            bytes.extend_from_slice(&ret.to_le_bytes());
            bytes
        }
        #[cfg(target_arch = "x86_64")]
        {
            let mut bytes = vec![0xB8];
            bytes.extend_from_slice(&u32::from(value).to_le_bytes());
            bytes.push(0xC3);
            bytes
        }
    }

    let fixture = project::repository_root().join("samples/spec/build/provider_export");
    let (scratch_directory, _, first_source) =
        stage_supplier_fixture("live-provider-loader-wx", &fixture);
    let second_source = first_source.replace("1u8", "2u8");
    let first_artifact = supplier_artifact(scratch_directory.path());
    let first_bytes = first_artifact.to_bytes();
    let first_description = supplier_description(&first_artifact);

    project::write(scratch_directory.path(), &[("main.omg", &second_source)]);
    let second_artifact = supplier_artifact(scratch_directory.path());
    let second_bytes = second_artifact.to_bytes();
    let second_description = supplier_description(&second_artifact);

    let trust = HostProducerTrust::accept("live unknown provider admission test");
    let receiver = authorize_terminal_artifact(Arc::new(first_artifact), Some(&trust)).unwrap();
    let export = &receiver
        .artifact()
        .semantic_module()
        .interfaces
        .provider_exports[0];
    let (declaration, application, requirement) = (
        export.schema_declaration,
        export.schema_application,
        export.members[0].boundary,
    );

    let registry = ProviderLoaderRegistry::new();
    let code_v1 = native_return_u32_code(42);
    let digest_v1 = compute_code_placement_digest(&code_v1);
    let code_v2 = native_return_u32_code(99);
    let digest_v2 = compute_code_placement_digest(&code_v2);

    // Negative 1: tampered native code BLAKE3 digest rejects before installation.
    let mut bad_digest = digest_v1;
    bad_digest[0] ^= 0xFF;
    assert!(
        registry
            .load_admitted_component(
                requirement,
                901,
                1,
                &receiver,
                declaration,
                application,
                &first_bytes,
                &first_description,
                Some(&trust),
                Some(AdmittedNativeCodeImage {
                    code_bytes: &code_v1,
                    expected_blake3_digest: bad_digest,
                    entry_offset: 0,
                    relocation_count: 0,
                    audience: InstallationAudience::DormantOrLocal,
                }),
                no_runtime_supplies(),
            )
            .is_err()
    );

    // Negative 2: mismatched description / image bytes reject cleanly.
    assert!(
        registry
            .load_admitted_component(
                requirement,
                901,
                1,
                &receiver,
                declaration,
                application,
                &first_bytes,
                &second_description,
                Some(&trust),
                None,
                no_runtime_supplies(),
            )
            .is_err()
    );

    // Positive 1: admit unknown v1 supplier + install real OS W^X CodePlacement.
    let mut live = registry
        .load_admitted_component(
            requirement,
            901,
            1,
            &receiver,
            declaration,
            application,
            &first_bytes,
            &first_description,
            Some(&trust),
            Some(AdmittedNativeCodeImage {
                code_bytes: &code_v1,
                expected_blake3_digest: digest_v1,
                entry_offset: 0,
                relocation_count: 0,
                audience: InstallationAudience::DormantOrLocal,
            }),
            no_runtime_supplies(),
        )
        .expect("live unknown provider admission + W^X placement must succeed");
    assert!(matches!(
        live.code_placement_phase(),
        Some(CodePlacementPhase::Installed { .. })
    ));

    // Verify Provider::get Psi invocation returns 1 AND native W^X entry returns 42.
    {
        let member = live.get(&receiver).unwrap().member(requirement).unwrap();
        let mut instance = member.start(TerminalInstantiation::default()).unwrap();
        match instance.invoke(&mut WorkMeter::with_budget(1000)).unwrap() {
            TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
                TerminalScalarValue::Integer { value, .. },
            )) => assert_eq!(value, IntegerValue::Unsigned(1)),
            other => panic!("unexpected v1 result: {other:?}"),
        }
    }
    let entry_v1 = live.native_entry_pointer().expect("v1 native W^X entry");
    let fn_v1: extern "C" fn() -> u32 = unsafe { std::mem::transmute(entry_v1) };
    assert_eq!(fn_v1(), 42);

    // Negative 3: active borrow loan blocks replacement and preserves v1 intact.
    assert_eq!(registry.begin_borrow(live.era_pin(), false), 0);
    assert!(
        registry
            .replace_admitted_component(
                &mut live,
                &receiver,
                &second_bytes,
                &second_description,
                Some(&trust),
                Some(AdmittedNativeCodeImage {
                    code_bytes: &code_v2,
                    expected_blake3_digest: digest_v2,
                    entry_offset: 0,
                    relocation_count: 0,
                    audience: InstallationAudience::ActiveExecutorReplacement,
                }),
                no_runtime_supplies(),
            )
            .is_err()
    );
    assert!(registry.end_borrow(live.era_pin(), false));

    // Negative 4: tampered replacement keeps v1 intact and callable.
    let mut tampered_bytes = second_bytes.clone();
    tampered_bytes[0] ^= 0x55;
    assert!(
        registry
            .replace_admitted_component(
                &mut live,
                &receiver,
                &tampered_bytes,
                &second_description,
                Some(&trust),
                None,
                no_runtime_supplies(),
            )
            .is_err()
    );
    assert_eq!(fn_v1(), 42);

    // Positive 2: sequential replacement to v2 + new W^X placement succeeds.
    let _old_retired = registry
        .replace_admitted_component(
            &mut live,
            &receiver,
            &second_bytes,
            &second_description,
            Some(&trust),
            Some(AdmittedNativeCodeImage {
                code_bytes: &code_v2,
                expected_blake3_digest: digest_v2,
                entry_offset: 0,
                relocation_count: 0,
                audience: InstallationAudience::ActiveExecutorReplacement,
            }),
            no_runtime_supplies(),
        )
        .expect("live sequential replacement must succeed");
    {
        let member = live.get(&receiver).unwrap().member(requirement).unwrap();
        let mut instance = member.start(TerminalInstantiation::default()).unwrap();
        match instance.invoke(&mut WorkMeter::with_budget(1000)).unwrap() {
            TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
                TerminalScalarValue::Integer { value, .. },
            )) => assert_eq!(value, IntegerValue::Unsigned(2)),
            other => panic!("unexpected v2 result: {other:?}"),
        }
    }
    let entry_v2 = live.native_entry_pointer().expect("v2 native W^X entry");
    let fn_v2: extern "C" fn() -> u32 = unsafe { std::mem::transmute(entry_v2) };
    assert_eq!(fn_v2(), 99);

    // Clean quiescent retirement.
    let _ = live.retire(true).expect("clean quiescent retirement");
}
