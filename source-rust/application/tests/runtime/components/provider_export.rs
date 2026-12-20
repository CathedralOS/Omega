use super::project;
use component_description::{
    COMPONENT_DESCRIPTION_SCHEMA, encode_component_description_checked,
    inventory::derive_component_inventory,
    records::{ComponentDescription, DescriptionFrontier, ExportSurface},
};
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

#[test]
fn supplier_export_survives_without_a_static_provider_selection() {
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../samples/spec/build/provider_export");
    let build = fs::read_to_string(fixture.join("build.omg")).unwrap();
    let source = fs::read_to_string(fixture.join("main.omg")).unwrap();
    let interface_build = fs::read_to_string(fixture.join("interface/build.omg")).unwrap();
    let interface_source = fs::read_to_string(fixture.join("interface/main.omg")).unwrap();
    let scratch = project::stage(
        "provider-export-publication",
        &[
            ("build.omg", &build),
            ("main.omg", &source),
            ("interface/build.omg", &interface_build),
            ("interface/main.omg", &interface_source),
        ],
    );
    let output = project::omega(
        scratch.path(),
        &[
            "--emit-psi",
            "supplier.psi",
            "--target",
            "windows_x86_64",
            "build.omg",
        ],
    );
    let (ok, diagnostic) = project::status(&output);
    assert!(ok, "{diagnostic}");

    let artifact = CanonicalTerminalArtifact::from_bytes(
        &fs::read(scratch.path().join("supplier.psi")).unwrap(),
    )
    .unwrap();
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

fn supplier_artifact(project_root: &Path) -> CanonicalTerminalArtifact {
    let output = project::omega(
        project_root,
        &[
            "--emit-psi",
            "supplier.psi",
            "--target",
            "windows_x86_64",
            "build.omg",
        ],
    );
    let (ok, diagnostic) = project::status(&output);
    assert!(ok, "{diagnostic}");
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

#[test]
fn independent_supplier_replacement_preserves_the_old_provider_on_refusal() {
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../samples/spec/build/provider_export");
    let first_source = fs::read_to_string(fixture.join("main.omg")).unwrap();
    let second_source = first_source.replace("1u8", "2u8");
    assert_ne!(first_source, second_source);
    let build = fs::read_to_string(fixture.join("build.omg")).unwrap();
    let interface_build = fs::read_to_string(fixture.join("interface/build.omg")).unwrap();
    let interface_source = fs::read_to_string(fixture.join("interface/main.omg")).unwrap();
    let scratch = project::stage(
        "owned-provider-replacement",
        &[
            ("build.omg", &build),
            ("main.omg", &first_source),
            ("interface/build.omg", &interface_build),
            ("interface/main.omg", &interface_source),
        ],
    );
    let first_artifact = supplier_artifact(scratch.path());
    project::write(scratch.path(), &[("main.omg", &second_source)]);
    let second_artifact = supplier_artifact(scratch.path());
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
    let declaration = export.schema_declaration;
    let application = export.schema_application;
    let requirement = export.members[0].boundary;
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
