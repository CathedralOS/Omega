// Integration tests for target-provider candidate rosters, specialization closures, realization-inventory cycles, and `invokes` entry ceilings.

use super::*;
use build_providers::plans::{
    ProviderBinding, ProviderIdentityTable, ProviderPlan, ProviderPlanRow, ServiceMethod,
    ServiceSchema,
};
use terminal_psi::{
    NominalDeclarationIdentity, ProviderCandidateConformance, TerminalIdentityIndex,
    TerminalIdentityTableBuilder, TerminalModule,
};

fn fixture() -> (ProviderPlan, TerminalModule) {
    let mut identities = ProviderIdentityTable::default();
    let requirement = identities.intern("Parent::read");
    let machine = identities.intern("Shared::read");
    let mut schema_identities = ProviderIdentityTable::default();
    let trait_name = schema_identities.intern("Child");
    let schema_requirement = schema_identities.intern("Parent::read");
    let parent_name = schema_identities.intern("Parent");
    let parent_application = schema_identities.intern("Parent<u64>");
    let argument = schema_identities.intern("u64");
    let selected = ProviderPlan {
        provider_declaration: Some("FirstMap".into()),
        row_numeric_realizations: vec![None],
        name: "Child selected".into(),
        provider_type: "First".into(),
        target: "macos_arm64".into(),
        identities,
        schema: ServiceSchema::from_declaration(std::sync::Arc::new(
            build_providers::plans::ServiceSurface {
                trait_name,
                receiver_applications: vec![
                    build_providers::plans::ServiceReceiverApplication {
                        application: trait_name,
                        trait_name,
                        trait_package_identity: None,
                        argument_identities: vec![],
                        lifetime_argument_identities: vec![],
                        requirement_identities: vec![schema_requirement],
                    },
                    build_providers::plans::ServiceReceiverApplication {
                        application: parent_application,
                        trait_name: parent_name,
                        trait_package_identity: None,
                        argument_identities: vec![argument],
                        lifetime_argument_identities: vec![],
                        requirement_identities: vec![schema_requirement],
                    },
                ],
                identities: schema_identities,
                methods: vec![ServiceMethod {
                    name: "read".into(),
                    requirement_owner: "Parent".into(),
                    requirement_identity: schema_requirement,
                    completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
                    ..ServiceMethod::default()
                }],
                ..build_providers::plans::ServiceSurface::default()
            },
        )),
        rows: vec![ProviderPlanRow {
            method: "read".into(),
            requirement_identity: requirement,
            declared_requirement_identity: requirement,
            calling_signature: None,
            requirement_lifetime_partition: Vec::new(),
            admitted_same_stack_bytes: 0,
            binding: ProviderBinding::CheckedAdapter {
                machine_identity: machine,
                machine_package_identity: None,
            },
        }],
        ..ProviderPlan::default()
    };
    let mut identities = TerminalIdentityTableBuilder::default();
    let mut module = TerminalModule::for_entry(semantic_vocabulary::MachineId::new(1).unwrap());
    for (ordinal, (owner, tuple)) in [
        ("FirstMap", "4"),
        ("FirstMap", "8"),
        ("SecondMap", "4"),
        ("SecondMap", "8"),
    ]
    .into_iter()
    .enumerate()
    {
        module
            .interfaces
            .provider_candidates
            .push(ProviderCandidateConformance {
                boundary: semantic_vocabulary::BoundaryMachineId::new((ordinal % 2 + 1) as u64)
                    .unwrap(),
                requirement_identity: identities.intern(&format!("Parent::read<{tuple}>")),
                source_requirement_identity: identities.intern("Parent::read"),
                declaration_application: identities.intern("Parent<u64>"),
                receiving_application: identities.intern("Parent<u64>"),
                receiving_region_arguments: Vec::new(),
                provider_identity: identities.intern("First"),
                provider_declaration: NominalDeclarationIdentity::new(identities.intern(owner)),
                candidate_identity: identities.intern(&format!("Shared::read<{tuple}>")),
                source_candidate_identity: identities.intern("Shared::read"),
                source_candidate_package_identity: None,
                candidate: semantic_vocabulary::MachineId::new((ordinal % 2 + 1) as u64).unwrap(),
                signature: terminal_psi::ProviderSignature::empty(),
                refinement: terminal_psi::ProviderRefinement::empty(),
            });
    }
    module.identities = identities.build();
    (selected, module)
}

fn invocation_fixture() -> (ProviderPlan, TerminalModule) {
    let (selected, mut module) = fixture();
    let candidates = module.interfaces.provider_candidates[..2].to_vec();
    module.interfaces.provider_instance_requirements.push(
        terminal_psi::ProviderInstanceRequirements {
            template: candidates[0].source_requirement_identity,
            package: None,
            selecting_declaration: Some(candidates[0].provider_declaration.clone()),
            source_candidate_identity: candidates[0].source_candidate_identity,
            required_instances: candidates
                .iter()
                .map(|candidate| terminal_psi::RequiredProviderInstance {
                    requirement_identity: candidate.requirement_identity,
                    candidate_identity: candidate.candidate_identity,
                    declaration_application: candidate.declaration_application,
                    receiving_application: candidate.receiving_application,
                    receiving_region_arguments: candidate.receiving_region_arguments.clone(),
                })
                .collect(),
        },
    );
    let scope = &mut module.scalars.scalar_applications.proof_scope;
    for (index, candidate) in candidates.iter().enumerate() {
        let declaration = terminal_psi::ProofDeclarationId(index as u32 + 1);
        scope
            .callables
            .insert(terminal_psi::ProofCallableAssociation::Callable {
                declaration,
                callable: terminal_psi::TargetMachineCallable::Machine(candidate.candidate),
            });
        scope
            .callable_headers
            .insert(terminal_psi::ProofCallableHeader {
                declaration,
                callable: Ok(candidate.candidate_identity),
                package: None,
                product_eligible: true,
                supplies_checked_body: true,
                type_parameter_count: 0,
                synchronous_invocations: Ok(Vec::new()),
                compiler_evaluation: Err("not an evaluation fixture".into()),
            });
    }
    scope
        .callable_headers
        .insert(terminal_psi::ProofCallableHeader {
            declaration: terminal_psi::ProofDeclarationId(3),
            callable: Ok(candidates[0].source_candidate_identity),
            package: None,
            product_eligible: true,
            supplies_checked_body: true,
            type_parameter_count: 1,
            synchronous_invocations: Err("open template invocation".into()),
            compiler_evaluation: Err("not an evaluation fixture".into()),
        });
    (selected, module)
}

#[test]
fn selected_provider_headers_require_the_retained_deployment() {
    let (mut selected, module) = invocation_fixture();
    let row = &selected.rows[0];
    assert!(selected_checked_adapter_header(&selected, row, &module).is_ok());
    assert!(selected_checked_invocation_rows(std::slice::from_ref(&selected), &module).is_ok());

    selected.target = Box::from("");
    let row = &selected.rows[0];
    assert_eq!(
        selected_checked_adapter_header(&selected, row, &module).unwrap_err(),
        "selected provider plan has no deployment target"
    );
    assert_eq!(
        selected_checked_invocation_rows(&[selected], &module)
            .err()
            .unwrap(),
        "selected provider plan has no deployment target"
    );
}

#[test]
fn selected_provider_roster_does_not_treat_a_missing_target_as_a_wildcard() {
    let (mut declaration, mut module) = invocation_fixture();
    module
        .interfaces
        .provider_candidates
        .sort_by_key(|candidate| {
            (
                candidate.boundary,
                module.identities.text(candidate.provider_identity),
                module
                    .identities
                    .text(candidate.provider_declaration.identity()),
                module.identities.text(candidate.candidate_identity),
                candidate.candidate,
            )
        });
    let optimization =
        terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    let artifact =
        terminal_codec::CanonicalTerminalArtifact::from_parts(module, optimization, None).unwrap();
    declaration.target = Box::from("");
    let selected =
        build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(vec![
            declaration.clone(),
        ])
        .unwrap();
    assert_eq!(
        admit_checked_roster(artifact.view(), "macos_arm64", &selected, &[], None).unwrap_err(),
        "selected provider plan has no deployment target"
    );
}

#[test]
fn invocation_rows_consume_all_closed_headers_instead_of_the_open_template() {
    let (selected, module) = invocation_fixture();
    let plans = [selected];
    let rows = selected_checked_invocation_rows(&plans, &module).unwrap();
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].candidates.len(), 2);
    let closed = &rows[0].candidates[1];
    assert_eq!(
        closed.header.declaration,
        terminal_psi::ProofDeclarationId(2)
    );
    assert!(std::ptr::eq(
        closed.conformance,
        &module.interfaces.provider_candidates[1]
    ));
    assert_eq!(
        closed.header.callable,
        Ok(closed.conformance.candidate_identity)
    );
}

#[test]
fn closed_invocation_headers_retain_selected_eligibility_and_instance_obligations() {
    let (selected, module) = invocation_fixture();
    for mismatch in [
        "origin",
        "package",
        "callable",
        "product",
        "body",
        "header",
        "association",
        "instance",
        "duplicate",
    ] {
        let mut selected = selected.clone();
        let mut changed = module.clone();
        let header = changed
            .scalars
            .scalar_applications
            .proof_scope
            .callable_headers
            .iter()
            .next()
            .unwrap()
            .0;
        match mismatch {
            "origin" => {
                selected.origin_package_identity =
                    semantic_vocabulary::PackageKeyIdentity::from_digest([9; 32])
            }
            "package" => {
                changed
                    .scalars
                    .scalar_applications
                    .proof_scope
                    .callable_headers
                    .get_mut(header)
                    .package = semantic_vocabulary::PackageKeyIdentity::from_digest([9; 32])
            }
            "callable" => {
                changed
                    .scalars
                    .scalar_applications
                    .proof_scope
                    .callable_headers
                    .get_mut(header)
                    .callable = Ok(TerminalIdentityIndex::ABSENT)
            }
            "product" => {
                changed
                    .scalars
                    .scalar_applications
                    .proof_scope
                    .callable_headers
                    .get_mut(header)
                    .product_eligible = false
            }
            "body" => {
                changed
                    .scalars
                    .scalar_applications
                    .proof_scope
                    .callable_headers
                    .get_mut(header)
                    .supplies_checked_body = false
            }
            "header" => {
                changed
                    .scalars
                    .scalar_applications
                    .proof_scope
                    .callable_headers = Default::default()
            }
            "association" => {
                changed.scalars.scalar_applications.proof_scope.callables = Default::default()
            }
            "instance" => {
                let mut identities = changed.identities.clone().into_builder();
                let other_application = identities.intern("Parent<bool>");
                for candidate in &mut changed.interfaces.provider_candidates {
                    candidate.receiving_application = other_application;
                }
                changed.identities = identities.build();
            }
            _ => {
                let duplicate = changed
                    .scalars
                    .scalar_applications
                    .proof_scope
                    .callable_headers
                    .get(header)
                    .clone();
                changed
                    .scalars
                    .scalar_applications
                    .proof_scope
                    .callable_headers
                    .insert(duplicate);
            }
        }
        assert!(
            selected_checked_invocation_rows(&[selected], &changed).is_err(),
            "{mismatch}"
        );
    }
}

#[test]
fn saved_checked_provider_specializations_reproject_without_renumbering() {
    let (declaration, module) = fixture();
    let selected =
        build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(vec![
            declaration,
        ])
        .unwrap();
    let original = close_checked_provider_specializations(selected, &module).unwrap();
    let recovered = original
        .clone()
        .without_checked_specializations()
        .recovery_candidate()
        .validate()
        .unwrap();
    let projected = close_checked_provider_specializations(recovered, &module).unwrap();
    assert_eq!(
        projected.identities().entries(),
        original.identities().entries()
    );
    assert_eq!(projected, original);
}

#[test]
fn canonical_instances_replace_source_rows_and_keep_uncalled_inherited_coordinates() {
    let (declaration, module) = fixture();
    let selected =
        build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(vec![
            declaration.clone(),
        ])
        .unwrap();
    let mut identities = module.identities.clone().into_builder();
    let stale = build_providers::selections::SelectedRequirementSpecialization {
        provider_plan_report_identity: declaration.report_fingerprint(),
        selected_requirement_identity: identities.intern("Parent::read"),
        selected_machine_identity: identities.intern("Shared::read"),
        requirement_identity: identities.intern("Parent::read<999>"),
        machine_identity: identities.intern("StaleSourceBody"),
    };
    let selected = selected
        .with_specialized_requirement_rows(vec![stale], &identities.build())
        .unwrap();
    let closed = close_checked_provider_specializations(selected, &module).unwrap();
    assert!(
        closed
            .specialized_requirement_row("Parent::read<999>")
            .is_none()
    );
    assert_eq!(closed.specialized_requirement_rows().len(), 2);
    for tuple in ["4", "8"] {
        let row = closed
            .specialized_requirement_row(&format!("Parent::read<{tuple}>"))
            .unwrap();
        assert_eq!(
            closed.identities().text(row.machine_identity),
            Some(format!("Shared::read<{tuple}>").as_str())
        );
    }
    let stripped = closed.clone().without_checked_specializations();
    assert!(stripped.specialized_requirement_rows().is_empty());
    assert_eq!(stripped.plans(), closed.plans());
    assert!(stripped.recovery_candidate().validate().is_ok());
}

#[test]
fn canonical_projection_preserves_partial_toolchain_plan_custody() {
    let (mut declaration, module) = fixture();
    let mut missing = declaration.schema.declaration.methods[0].clone();
    missing.name = "unavailable".into();
    let surface = std::sync::Arc::make_mut(&mut declaration.schema.declaration);
    missing.requirement_identity = surface.identities.intern("Parent::unavailable");
    for application in &mut surface.receiver_applications {
        application
            .requirement_identities
            .push(missing.requirement_identity);
    }
    surface.methods.push(missing);
    assert!(
        build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(vec![
            declaration.clone()
        ])
        .is_err()
    );
    let selected = build_providers::selections::SelectedProviderPlanFacts::default()
        .with_toolchain_settled_plan(declaration.clone())
        .unwrap();
    let closed = close_checked_provider_specializations(selected, &module).unwrap();
    assert!(closed.is_toolchain_settled(&declaration));
    assert_eq!(closed.specialized_requirement_rows().len(), 2);
}

#[test]
fn canonical_projection_rejects_duplicate_coordinates_on_every_target() {
    let (mut declaration, mut module) = fixture();
    let mut alternate = module.interfaces.provider_candidates[0].clone();
    alternate.candidate = semantic_vocabulary::MachineId::new(5).unwrap();
    module.interfaces.provider_candidates.push(alternate);
    for target in ["macos_arm64", "windows_x86_64", "linux_arm64"] {
        declaration.target = target.into();
        assert!(
            checked_candidate_roster(std::slice::from_ref(&declaration), &module)
                .unwrap_err()
                .contains("duplicate canonical realizations")
        );
    }
}

#[test]
fn selected_closure_retains_selecting_declaration_custody() {
    let (first, module) = fixture();
    let mut second = first.clone();
    second.provider_declaration = Some(Box::from("SecondMap"));
    // The implementing code and its ABI meaning are unchanged, but the
    // two declarations select different canonical candidate rosters.
    assert_eq!(first.identity_digest(), second.identity_digest());
    assert_ne!(
        checked_candidate_roster(std::slice::from_ref(&first), &module).unwrap(),
        checked_candidate_roster(std::slice::from_ref(&second), &module).unwrap(),
    );
    let first =
        build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(vec![first])
            .unwrap();
    let second =
        build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(vec![second])
            .unwrap();
    assert_ne!(
        first.identity_digest(),
        second.identity_digest(),
        "a selected closure must retain the declaration whose checked candidates it uses",
    );
}

#[test]
fn canonical_join_rejects_missing_owner_template_and_duplicate_coordinate() {
    let (declaration, module) = fixture();
    for mismatch in [
        "owner",
        "requirement",
        "body",
        "receiver",
        "package",
        "duplicate",
    ] {
        let mut changed = module.clone();
        match mismatch {
            "owner" => changed.interfaces.provider_candidates.retain(|row| {
                module.identities.text(row.provider_declaration.identity()) != Some("FirstMap")
            }),
            "requirement" => changed
                .interfaces
                .provider_candidates
                .iter_mut()
                .for_each(|row| row.source_requirement_identity = TerminalIdentityIndex::ABSENT),
            "body" => changed
                .interfaces
                .provider_candidates
                .iter_mut()
                .for_each(|row| row.source_candidate_identity = TerminalIdentityIndex::ABSENT),
            "receiver" => {
                let mut identities = changed.identities.clone().into_builder();
                let substituted = identities.intern("Parent<bool>");
                for row in &mut changed.interfaces.provider_candidates {
                    row.declaration_application = substituted;
                    row.receiving_application = substituted;
                }
                changed.identities = identities.build();
            }
            "package" => {
                for row in &mut changed.interfaces.provider_candidates {
                    row.source_candidate_package_identity =
                        semantic_vocabulary::PackageKeyIdentity::from_digest([9; 32]);
                }
            }
            _ => changed
                .interfaces
                .provider_candidates
                .push(changed.interfaces.provider_candidates[0].clone()),
        }
        let error = checked_candidate_roster(std::slice::from_ref(&declaration), &changed)
            .expect_err(mismatch);
        assert!(
            error.contains(if mismatch == "duplicate" {
                "duplicate canonical realizations"
            } else {
                "no emitted exact declaration candidate"
            }),
            "{mismatch}: {error}"
        );
    }
}

#[test]
fn component_and_native_projection_retain_the_same_complete_closed_roster() {
    let (mut selected, module) = fixture();
    let projected = selected_provider_candidate_rows(&selected, &module).unwrap();
    assert_eq!(projected.len(), 1);
    assert_eq!(projected[0].candidate_positions, vec![0, 1]);
    let installations = checked_candidate_roster(std::slice::from_ref(&selected), &module).unwrap();
    assert_eq!(installations.len(), projected[0].candidate_positions.len());
    for (installation, position) in installations.iter().zip(&projected[0].candidate_positions) {
        assert_eq!(
            installation.boundary,
            module.interfaces.provider_candidates[*position].boundary
        );
        assert_eq!(
            installation.candidate,
            module.interfaces.provider_candidates[*position].candidate
        );
        assert_eq!(installation.provider_declaration.as_ref(), "FirstMap");
    }
    selected.provider_declaration = None;
    assert!(selected_provider_candidate_rows(&selected, &module).is_err());
}

#[test]
fn inherited_requirement_uses_its_declaring_receiver_not_the_child_view() {
    let (mut selected, mut module) = fixture();
    let surface = std::sync::Arc::make_mut(&mut selected.schema.declaration);
    let child_application = surface.identities.intern("Child<u8>");
    let argument = surface.identities.intern("u8");
    surface.receiver_applications[0].application = child_application;
    surface.receiver_applications[0].argument_identities = vec![argument];
    surface.receiver_applications[1].application = surface.receiver_applications[1].trait_name;
    surface.receiver_applications[1].argument_identities.clear();
    for candidate in &mut module.interfaces.provider_candidates {
        candidate.declaration_application = TerminalIdentityIndex::ABSENT;
        candidate.receiving_application = TerminalIdentityIndex::ABSENT;
    }
    assert_eq!(
        checked_candidate_roster(std::slice::from_ref(&selected), &module)
            .unwrap()
            .len(),
        2
    );

    let mut identities = module.identities.clone().into_builder();
    let substituted_child = identities.intern("Child<u8>");
    module.identities = identities.build();
    for candidate in &mut module.interfaces.provider_candidates {
        candidate.declaration_application = substituted_child;
        candidate.receiving_application = substituted_child;
    }
    assert!(checked_candidate_roster(std::slice::from_ref(&selected), &module).is_err());
}

fn unit_boundary(
    id: u64,
    identity: TerminalIdentityIndex,
    owner: TerminalIdentityIndex,
    published_synchronous_entries: Vec<semantic_vocabulary::ServiceId>,
) -> terminal_psi::BoundaryMachineDeclaration {
    terminal_psi::BoundaryMachineDeclaration {
        id: semantic_vocabulary::BoundaryMachineId::new(id).unwrap(),
        declaration: None,
        numeric_intrinsic: None,
        role: terminal_psi::BoundaryDeclarationRole::Callable,
        kind: semantic_vocabulary::BoundaryRequirementKind::Machine,
        completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
        unconditional_termination: false,
        service_reach_is_installation_bound: false,
        identity,
        owner: NominalDeclarationIdentity::new(owner),
        attachment: None,
        parameter_order: Vec::new(),
        scalar_parameters: Vec::new(),
        scalar_secret_parameters: Vec::new(),
        crash_routes: Vec::new(),
        structural_parameters: Vec::new(),
        result: terminal_psi::BoundaryMachineResult::Unit,
        result_lifetimes: Some(Vec::new()),
        requires: Vec::new(),
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        normal_qualifications: Vec::new(),
        scalar_domain_requirements: Vec::new(),
        scalar_requires: Vec::new(),
        scalar_ensures: Vec::new(),
        reference_outputs: Vec::new(),
        program_local_root_introductions: Vec::new(),
        content_guarantees: Vec::new(),
        fixed_service_reach: Vec::new(),
        owning_service: None,
        published_service_ceiling: Vec::new(),
        published_synchronous_entries,
    }
}

fn unit_machine(
    id: u64,
    calls: &[u64],
    published_synchronous_entries: Vec<semantic_vocabulary::ServiceId>,
) -> terminal_psi::TerminalMachine {
    let entry = semantic_vocabulary::BlockId::new(1).unwrap();
    let operations = calls
        .iter()
        .enumerate()
        .map(|(index, boundary)| {
            terminal_psi::Operation::unsuspended(
                semantic_vocabulary::OperationId::new((index + 1) as u64).unwrap(),
                terminal_psi::OperationResult::Unit,
                terminal_psi::OperationKind::BoundaryCall {
                    boundary: semantic_vocabulary::BoundaryMachineId::new(*boundary).unwrap(),
                    arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    completion_receipts: Vec::new().into(),
                    requirement_obligations: Vec::new().into(),
                },
            )
        })
        .collect();
    let mut block = terminal_psi::Block::plain(
        entry,
        Vec::new(),
        terminal_psi::Terminator::ReturnUnit {
            edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    );
    block.operations = operations;
    terminal_psi::TerminalMachine {
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: semantic_vocabulary::MachineId::new(id).unwrap(),
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        call_formations: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry,
        blocks: vec![block].into(),
        contract: terminal_psi::MachineContract {
            published_synchronous_entries,
            ..terminal_psi::MachineContract::empty(semantic_vocabulary::ContractId::new(1).unwrap())
        },
    }
}

fn checked_plan(
    trait_name: &str,
    provider_type: &str,
    owner: &str,
    methods: &[(
        &str,
        &str,
        Vec<service_surface::ServiceSynchronousInvocation>,
    )],
) -> ProviderPlan {
    let mut identities = ProviderIdentityTable::default();
    let mut schema_identities = ProviderIdentityTable::default();
    let schema_trait = schema_identities.intern(trait_name);
    let mut requirement_identities = Vec::new();
    let mut surface_methods = Vec::new();
    let mut rows = Vec::new();
    for (method_name, machine_name, invokes) in methods {
        let req_text = format!("{trait_name}::{method_name}");
        let schema_req = schema_identities.intern(&req_text);
        requirement_identities.push(schema_req);
        surface_methods.push(ServiceMethod {
            name: (*method_name).into(),
            requirement_owner: trait_name.into(),
            requirement_identity: schema_req,
            completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
            synchronous_invocations: invokes.clone(),
            ..ServiceMethod::default()
        });
        let plan_req = identities.intern(&req_text);
        let plan_machine = identities.intern(machine_name);
        rows.push(ProviderPlanRow {
            method: (*method_name).into(),
            requirement_identity: plan_req,
            declared_requirement_identity: plan_req,
            calling_signature: None,
            requirement_lifetime_partition: Vec::new(),
            admitted_same_stack_bytes: 0,
            binding: ProviderBinding::CheckedAdapter {
                machine_identity: plan_machine,
                machine_package_identity: None,
            },
        });
    }
    ProviderPlan {
        provider_declaration: Some(owner.into()),
        row_numeric_realizations: vec![None; rows.len()],
        name: format!("{provider_type} for {trait_name}").into_boxed_str(),
        provider_type: provider_type.into(),
        target: "linux_x86_64".into(),
        identities,
        schema: ServiceSchema::from_declaration(std::sync::Arc::new(
            build_providers::plans::ServiceSurface {
                trait_name: schema_trait,
                receiver_applications: vec![build_providers::plans::ServiceReceiverApplication {
                    application: schema_trait,
                    trait_name: schema_trait,
                    trait_package_identity: None,
                    argument_identities: Vec::new(),
                    lifetime_argument_identities: Vec::new(),
                    requirement_identities,
                }],
                identities: schema_identities,
                methods: surface_methods,
                ..build_providers::plans::ServiceSurface::default()
            },
        )),
        rows,
        ..ProviderPlan::default()
    }
}

fn add_candidate(
    module: &mut TerminalModule,
    identities: &mut TerminalIdentityTableBuilder,
    boundary: u64,
    candidate: u64,
    requirement: &str,
    provider_type: &str,
    owner: &str,
    machine: &str,
) {
    let req = identities.intern(requirement);
    let mach = identities.intern(machine);
    module
        .interfaces
        .provider_candidates
        .push(ProviderCandidateConformance {
            boundary: semantic_vocabulary::BoundaryMachineId::new(boundary).unwrap(),
            requirement_identity: req,
            source_requirement_identity: req,
            declaration_application: TerminalIdentityIndex::ABSENT,
            receiving_application: TerminalIdentityIndex::ABSENT,
            receiving_region_arguments: Vec::new(),
            provider_identity: identities.intern(provider_type),
            provider_declaration: NominalDeclarationIdentity::new(identities.intern(owner)),
            candidate_identity: mach,
            source_candidate_identity: mach,
            source_candidate_package_identity: None,
            candidate: semantic_vocabulary::MachineId::new(candidate).unwrap(),
            signature: terminal_psi::ProviderSignature::empty(),
            refinement: terminal_psi::ProviderRefinement::empty(),
        });
}

/// Acceptance case 5 (`invokes_entry_ceiling.md`): replacing a provider
/// with one whose realization inventory closes a cycle rejects at
/// composition with no portable contract edited (neither ServiceA nor
/// ServiceB declares `invokes`).
#[test]
fn provider_replacement_closing_realization_inventory_cycle_is_rejected() {
    let plan_a = checked_plan(
        "ServiceA",
        "ProviderA",
        "MapA",
        &[("run", "ProviderA::run", vec![])],
    );
    let plan_leaf_b = checked_plan(
        "ServiceB",
        "LeafB",
        "MapLeafB",
        &[("step", "LeafB::step", vec![])],
    );
    let plan_cyclic_b = checked_plan(
        "ServiceB",
        "CyclicB",
        "MapCyclicB",
        &[("step", "CyclicB::step", vec![])],
    );

    let mut identities = TerminalIdentityTableBuilder::default();
    let mut module = TerminalModule::for_entry(semantic_vocabulary::MachineId::new(1).unwrap());
    let req_a = identities.intern("ServiceA::run");
    let owner_a = identities.intern("ServiceA");
    let req_b = identities.intern("ServiceB::step");
    let owner_b = identities.intern("ServiceB");
    module
        .interfaces
        .boundary_machines
        .push(unit_boundary(1, req_a, owner_a, vec![]));
    module
        .interfaces
        .boundary_machines
        .push(unit_boundary(2, req_b, owner_b, vec![]));
    // Machine 1 = ProviderA::run (calls ServiceB::step = boundary 2)
    // Machine 2 = LeafB::step (empty realization inventory)
    // Machine 3 = CyclicB::step (calls ServiceA::run = boundary 1)
    module.machines.push(unit_machine(1, &[2], vec![]));
    module.machines.push(unit_machine(2, &[], vec![]));
    module.machines.push(unit_machine(3, &[1], vec![]));
    add_candidate(
        &mut module,
        &mut identities,
        1,
        1,
        "ServiceA::run",
        "ProviderA",
        "MapA",
        "ProviderA::run",
    );
    add_candidate(
        &mut module,
        &mut identities,
        2,
        2,
        "ServiceB::step",
        "LeafB",
        "MapLeafB",
        "LeafB::step",
    );
    add_candidate(
        &mut module,
        &mut identities,
        2,
        3,
        "ServiceB::step",
        "CyclicB",
        "MapCyclicB",
        "CyclicB::step",
    );
    module.identities = identities.build();

    let acyclic =
        build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(vec![
            plan_a.clone(),
            plan_leaf_b,
        ])
        .unwrap();
    assert_eq!(
        validate_provider_composition(&module, &acyclic, &[]),
        Ok(())
    );

    // Replace LeafB with CyclicB without editing any portable contract.
    let cyclic = build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(vec![
        plan_a,
        plan_cyclic_b,
    ])
    .unwrap();
    let error = validate_provider_composition(&module, &cyclic, &[])
        .expect_err("closing a cycle via realization inventory must reject at composition");
    assert!(
        error.contains("selected providers realize a cyclic synchronous `invokes` graph"),
        "{error}"
    );
}

/// Acceptance case 5 across independently compiled provider components:
/// replacing an independent supplier with one whose inventory closes a
/// cycle rejects, and an inventory edge omitted from outgoing requirements
/// is refused.
#[test]
fn independent_provider_replacement_checks_inventory_cycles_and_outgoing_requirements() {
    let plan_a = checked_plan(
        "ServiceA",
        "ProviderA",
        "MapA",
        &[("run", "ProviderA::run", vec![])],
    );
    let plan_leaf_b = checked_plan(
        "ServiceB",
        "LeafB",
        "MapLeafB",
        &[("step", "LeafB::step", vec![])],
    );
    let plan_cyclic_b = checked_plan(
        "ServiceB",
        "CyclicB",
        "MapCyclicB",
        &[("step", "CyclicB::step", vec![])],
    );

    let receiver = TerminalModule::for_entry(semantic_vocabulary::MachineId::new(1).unwrap());

    let mut id_a = TerminalIdentityTableBuilder::default();
    let mut mod_a = TerminalModule::for_entry(semantic_vocabulary::MachineId::new(1).unwrap());
    let b_req = id_a.intern("ServiceB::step");
    let b_owner = id_a.intern("ServiceB");
    mod_a
        .interfaces
        .boundary_machines
        .push(unit_boundary(1, b_req, b_owner, vec![]));
    mod_a.machines.push(unit_machine(1, &[1], vec![]));
    mod_a.identities = id_a.build();

    let mut mod_leaf_b = TerminalModule::for_entry(semantic_vocabulary::MachineId::new(1).unwrap());
    mod_leaf_b.machines.push(unit_machine(1, &[], vec![]));

    let mut id_cyc = TerminalIdentityTableBuilder::default();
    let mut mod_cyclic_b =
        TerminalModule::for_entry(semantic_vocabulary::MachineId::new(1).unwrap());
    let a_req = id_cyc.intern("ServiceA::run");
    let a_owner = id_cyc.intern("ServiceA");
    mod_cyclic_b
        .interfaces
        .boundary_machines
        .push(unit_boundary(1, a_req, a_owner, vec![]));
    mod_cyclic_b.machines.push(unit_machine(1, &[1], vec![]));
    mod_cyclic_b.identities = id_cyc.build();

    let ind_a = IndependentProviderModule {
        plan_digest: plan_a.identity_digest(),
        module: &mod_a,
        candidates: vec![(
            "ServiceA::run".into(),
            semantic_vocabulary::MachineId::new(1).unwrap(),
        )],
        outgoing_requirements: vec!["ServiceB::step".into()],
    };
    let ind_leaf_b = IndependentProviderModule {
        plan_digest: plan_leaf_b.identity_digest(),
        module: &mod_leaf_b,
        candidates: vec![(
            "ServiceB::step".into(),
            semantic_vocabulary::MachineId::new(1).unwrap(),
        )],
        outgoing_requirements: vec![],
    };
    let acyclic =
        build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(vec![
            plan_a.clone(),
            plan_leaf_b,
        ])
        .unwrap();
    assert_eq!(
        validate_provider_composition(&receiver, &acyclic, &[ind_a, ind_leaf_b]),
        Ok(())
    );

    // Missing outgoing requirement on independent supplier must refuse.
    let ind_a_missing = IndependentProviderModule {
        plan_digest: plan_a.identity_digest(),
        module: &mod_a,
        candidates: vec![(
            "ServiceA::run".into(),
            semantic_vocabulary::MachineId::new(1).unwrap(),
        )],
        outgoing_requirements: vec![],
    };
    let ind_leaf_b_again = IndependentProviderModule {
        plan_digest: acyclic.plans()[1].identity_digest(),
        module: &mod_leaf_b,
        candidates: vec![(
            "ServiceB::step".into(),
            semantic_vocabulary::MachineId::new(1).unwrap(),
        )],
        outgoing_requirements: vec![],
    };
    let missing_error =
        validate_provider_composition(&receiver, &acyclic, &[ind_a_missing, ind_leaf_b_again])
            .expect_err("undeclared outgoing provider slot must refuse");
    assert!(
        missing_error.contains("absent from the component's outgoing requirements"),
        "{missing_error}"
    );

    // Swap LeafB for CyclicB: cycle rejects without changing portable contracts.
    let ind_a_for_cycle = IndependentProviderModule {
        plan_digest: plan_a.identity_digest(),
        module: &mod_a,
        candidates: vec![(
            "ServiceA::run".into(),
            semantic_vocabulary::MachineId::new(1).unwrap(),
        )],
        outgoing_requirements: vec!["ServiceB::step".into()],
    };
    let ind_cyclic_b = IndependentProviderModule {
        plan_digest: plan_cyclic_b.identity_digest(),
        module: &mod_cyclic_b,
        candidates: vec![(
            "ServiceB::step".into(),
            semantic_vocabulary::MachineId::new(1).unwrap(),
        )],
        outgoing_requirements: vec!["ServiceA::run".into()],
    };
    let cyclic = build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(vec![
        plan_a,
        plan_cyclic_b,
    ])
    .unwrap();
    let cycle_error =
        validate_provider_composition(&receiver, &cyclic, &[ind_a_for_cycle, ind_cyclic_b])
            .expect_err("independent replacement closing a cycle must reject");
    assert!(
        cycle_error.contains("selected providers realize a cyclic synchronous `invokes` graph"),
        "{cycle_error}"
    );
}

/// Composition check 2: reachable synchronous entries must fit the calling
/// requirement's `invokes` ceiling, sibling methods stay isolated, and a
/// direct native leaf whose entry points back to a selected provider closes
/// a cycle.
#[test]
fn composition_enforces_reachable_entry_ceilings_method_isolation_and_native_leaf_cycles() {
    let handler_entry = service_surface::ServiceSynchronousInvocation::Service("Handler".into());
    let plan_a_empty = checked_plan(
        "ServiceA",
        "ProviderA",
        "MapA",
        &[("run", "ProviderA::run", vec![])],
    );
    let plan_a_covers = checked_plan(
        "ServiceA",
        "ProviderA",
        "MapA",
        &[("run", "ProviderA::run", vec![handler_entry.clone()])],
    );
    let plan_bus = checked_plan(
        "Bus",
        "BusProvider",
        "MapBus",
        &[
            ("dispatch", "BusProvider::dispatch", vec![handler_entry]),
            ("register", "BusProvider::register", vec![]),
        ],
    );

    let handler_id = semantic_vocabulary::ServiceId::new(1).unwrap();
    let service_a_id = semantic_vocabulary::ServiceId::new(2).unwrap();
    let mut identities = TerminalIdentityTableBuilder::default();
    let mut module = TerminalModule::for_entry(semantic_vocabulary::MachineId::new(1).unwrap());
    let handler_ident = identities.intern("Handler");
    let service_a_ident = identities.intern("ServiceA");
    module
        .interfaces
        .services
        .push(terminal_psi::ServiceDeclaration {
            id: handler_id,
            identity: handler_ident,
            parents: Vec::new(),
        });
    module
        .interfaces
        .services
        .push(terminal_psi::ServiceDeclaration {
            id: service_a_id,
            identity: service_a_ident,
            parents: Vec::new(),
        });
    let req_a = identities.intern("ServiceA::run");
    let req_register = identities.intern("Bus::register");
    let req_disp = identities.intern("Bus::dispatch");
    let bus_owner = identities.intern("Bus");
    let native_req = identities.intern("NativeBridge::callback");
    let native_owner = identities.intern("NativeBridge");

    module
        .interfaces
        .boundary_machines
        .push(unit_boundary(1, req_a, service_a_ident, vec![]));
    module
        .interfaces
        .boundary_machines
        .push(unit_boundary(2, req_register, bus_owner, vec![]));
    module.interfaces.boundary_machines.push(unit_boundary(
        3,
        req_disp,
        bus_owner,
        vec![handler_id],
    ));
    module.interfaces.boundary_machines.push(unit_boundary(
        4,
        native_req,
        native_owner,
        vec![service_a_id],
    ));

    // Machine 1 = ProviderA::run calls Bus::register (boundary 2) — sibling isolation!
    // Machine 2 = BusProvider::register (no entries)
    // Machine 3 = BusProvider::dispatch (published_synchronous_entries = [Handler])
    module.machines.push(unit_machine(1, &[2], vec![]));
    module.machines.push(unit_machine(2, &[], vec![]));
    module.machines.push(unit_machine(3, &[], vec![handler_id]));
    add_candidate(
        &mut module,
        &mut identities,
        1,
        1,
        "ServiceA::run",
        "ProviderA",
        "MapA",
        "ProviderA::run",
    );
    add_candidate(
        &mut module,
        &mut identities,
        2,
        2,
        "Bus::register",
        "BusProvider",
        "MapBus",
        "BusProvider::register",
    );
    add_candidate(
        &mut module,
        &mut identities,
        3,
        3,
        "Bus::dispatch",
        "BusProvider",
        "MapBus",
        "BusProvider::dispatch",
    );
    module.identities = identities.build();

    let isolated =
        build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(vec![
            plan_a_empty.clone(),
            plan_bus.clone(),
        ])
        .unwrap();
    assert_eq!(
        validate_provider_composition(&module, &isolated, &[]),
        Ok(())
    );

    // Now ProviderA::run calls Bus::dispatch (boundary 3), reaching Handler.
    let mut reaches_handler = module.clone();
    reaches_handler.machines[0] = unit_machine(1, &[3], vec![]);
    let excess = validate_provider_composition(&reaches_handler, &isolated, &[])
        .expect_err("reaching Handler from a requirement omitting invokes must reject");
    assert!(
        excess.contains(
            "reaches synchronous entry `Handler`, which exceeds the requirement's `invokes` ceiling"
        ),
        "{excess}"
    );

    // Covering Handler on ServiceA::run accepts.
    let covered =
        build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(vec![
            plan_a_covers,
            plan_bus,
        ])
        .unwrap();
    assert_eq!(
        validate_provider_composition(&reaches_handler, &covered, &[]),
        Ok(())
    );

    // Calling a direct native leaf whose entry re-enters ServiceA closes a cycle.
    let mut native_cycle = module;
    native_cycle.machines[0] = unit_machine(1, &[4], vec![]);
    let single_a =
        build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(vec![
            plan_a_empty,
        ])
        .unwrap();
    let cycle_error = validate_provider_composition(&native_cycle, &single_a, &[])
        .expect_err("direct native leaf re-entering ServiceA must reject as cyclic");
    assert!(
        cycle_error.contains("selected providers realize a cyclic synchronous `invokes` graph"),
        "{cycle_error}"
    );

    // Shared `ModuleAnalyses` must agree on both acceptance and refusal, and
    // ignore analyses built for a different module.
    let covered_analyses = terminal_semantics::ModuleAnalyses::new(&reaches_handler).unwrap();
    assert_eq!(
        validate_provider_composition_with_analyses(
            &reaches_handler,
            &covered,
            &[],
            Some(&covered_analyses),
        ),
        Ok(())
    );
    assert_eq!(
        validate_provider_composition_with_analyses(
            &reaches_handler,
            &isolated,
            &[],
            Some(&covered_analyses),
        ),
        Err(excess.clone())
    );
    let cycle_analyses = terminal_semantics::ModuleAnalyses::new(&native_cycle).unwrap();
    assert_eq!(
        validate_provider_composition_with_analyses(
            &native_cycle,
            &single_a,
            &[],
            Some(&cycle_analyses),
        ),
        Err(cycle_error.clone())
    );
    assert_eq!(
        validate_provider_composition_with_analyses(
            &native_cycle,
            &single_a,
            &[],
            Some(&covered_analyses),
        ),
        Err(cycle_error)
    );
}
