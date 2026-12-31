// Unit tests for `view_extent` and `AccessView` wrapper-machine provenance and
// field-resolution checks in `function_field`.

use super::*;

#[test]
fn view_extent_table_provenance_admits_granted_suppliers_and_rejects_unrelated_extents() {
    use build_providers::plans::{
        BuildNativeBindingOrigin, EvaluatedBindingEvaluationDigest,
        EvaluatedBindingMaterializationDigest, EvaluatedBindingProducerClosureDigest,
        EvaluatedBindingReceipt, EvaluatedBindingUsage, EvaluatedFunctionField,
    };
    use semantic_vocabulary::{
        AuthoredRecordStorage, BlockId, BoundaryMachineId, BoundaryRequirementKind,
        DomainSemanticId, FieldInfoDescription, FunctionFieldBinding, IntegerType, MachineId,
        OperationId, ParameterDescription, PlaceId, ScalarType, StructuralDomainId,
        StructuralFieldId, StructuralTypeId,
    };
    use service_surface::ServiceSurface;
    use std::sync::Arc;
    use target::TargetProfile;
    use terminal_psi::{
        Block, BoundaryCompletion, BoundaryDeclarationRole, BoundaryMachineDeclaration,
        BoundaryMachineResult, BoundaryParameterKind, CheckedBoundaryCallable,
        CheckedBoundaryExecution, CheckedMachineDeclaration, MachineContract,
        NominalDeclarationIdentity, Operation, OperationKind, OperationResult, StructuralAccess,
        StructuralArgument, StructuralDomainAccessPlan, StructuralDomainDeclaration,
        StructuralEstablishmentRoute, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralOperationResult, StructuralParameterDeclaration,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalAccessLifecycleExecution, TerminalAccessLifecycleOperation,
        TerminalAccessLifecyclePlan, TerminalAccessOwner, TerminalAccessStorage,
        TerminalIdentityIndex, TerminalIdentityTableBuilder, TerminalMachine,
        TerminalMachineResult, TerminalModule, TerminalProgramEntryContract, TerminalServiceSchema,
        Terminator,
    };

    let profile = TargetProfile::from_canonical_target_name("linux_x86_64").unwrap();
    let mut identities = TerminalIdentityTableBuilder::default();
    let sys_table_name = identities.intern("pkg::EfiSystemTable");
    let sys_domain_name = identities.intern("pkg::EfiSystemTable::Firmware");
    let boot_table_name = identities.intern("pkg::EfiBootServicesTable");
    let boot_domain_name = identities.intern("pkg::EfiBootServicesTable::Live");
    let apply_field = identities.intern("pkg::EfiBootServicesTable::allocate");
    let extent_name = identities.intern("core::BackedRange");
    let extent_base_name = identities.intern("core::BackedRange::base");
    let extent_len_name = identities.intern("core::BackedRange::length");
    let region_type_name = identities.intern("core::Region");
    let region_field_name = identities.intern("core::BackedRange::region");
    let granted_name = identities.intern("core::Region::Backed");
    let forge_extent_domain_name = identities.intern("pkg::UnrelatedBackedRange");
    let boot_extent_domain_name = identities.intern("pkg::BootServicesExtent");
    let op_name = identities.intern("pkg::UefiBootServices::allocate");
    let view_req_name = identities.intern("core::access::view_from_profile");
    let policy_name = identities.intern("pkg::BootServicesPolicy");
    let policy_plan_name = identities.intern("pkg::BootServicesPolicy::plan");
    let project_machine_name = identities.intern("pkg::boot_services_extent");
    let forge_machine_name = identities.intern("pkg::forge_unrelated_extent");
    let entry_machine_name = identities.intern("pkg::efi_main");
    let entry_trait = identities.intern("pkg::UefiPhysicalEntry");
    let plain_record_name = identities.intern("pkg::PlainRecord");
    let ref_boot_name = identities.intern("@pkg::EfiBootServicesTable");
    let handoff_extent_req = identities.intern("core::extent::ProgramStorageEntry::enter");
    let unit_type = identities.intern("()");

    let sys_table_id = StructuralTypeId::new(1).unwrap();
    let boot_table_id = StructuralTypeId::new(2).unwrap();
    let extent_id = StructuralTypeId::new(3).unwrap();
    let plain_record_id = StructuralTypeId::new(4).unwrap();
    let ref_boot_id = StructuralTypeId::new(5).unwrap();
    let region_type_id = StructuralTypeId::new(6).unwrap();

    let boot_field_id = StructuralFieldId::new(1).unwrap();
    let extent_base_field = StructuralFieldId::new(2).unwrap();
    let extent_len_field = StructuralFieldId::new(3).unwrap();
    let region_field_id = StructuralFieldId::new(4).unwrap();

    let sys_domain_id = StructuralDomainId::new(1).unwrap();
    let boot_domain_id = StructuralDomainId::new(2).unwrap();
    let granted_domain_id = StructuralDomainId::new(3).unwrap();
    let boot_extent_domain_id = StructuralDomainId::new(4).unwrap();
    let forge_extent_domain_id = StructuralDomainId::new(5).unwrap();

    let op_boundary_id = BoundaryMachineId::new(1).unwrap();
    let view_boundary_id = BoundaryMachineId::new(2).unwrap();
    let handoff_extent_boundary_id = BoundaryMachineId::new(3).unwrap();

    let entry_machine_id = MachineId::new(1).unwrap();
    let project_machine_id = MachineId::new(2).unwrap();
    let forge_machine_id = MachineId::new(3).unwrap();

    let selector = FunctionFieldBinding {
        table: ParameterDescription {
            requirement_identity: b"pkg::UefiBootServices::allocate".to_vec(),
            requirement_application: b"pkg::UefiBootServices::allocate".to_vec(),
            parameter_identity: b"table".to_vec(),
            qualified_type: b"@EfiBootServicesTable".to_vec(),
            declaration_position: 0,
            source_revision: b"rev".to_vec(),
        },
        field: FieldInfoDescription {
            owner_identity: b"pkg::EfiBootServicesTable".to_vec(),
            owner_application: b"pkg::EfiBootServicesTable".to_vec(),
            member_identity: b"pkg::EfiBootServicesTable::allocate".to_vec(),
            case_identity: Vec::new(),
            name: b"allocate".to_vec(),
            qualified_type: b"address".to_vec(),
            declaration_position: 0,
            has_stable_number: false,
            is_erased: false,
            stable_number: 0,
            source_revision: b"rev".to_vec(),
        },
    };
    let mut receipt_ids = TerminalIdentityTableBuilder::default();
    let req_id = receipt_ids.intern("pkg::UefiBootServices::allocate");
    let receipt = EvaluatedBindingReceipt::from_evaluation(
        semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]),
        "Build::build",
        &mut receipt_ids,
        EvaluatedBindingProducerClosureDigest::from_bytes([2; 32]).unwrap(),
        1,
        EvaluatedBindingUsage::from_evaluator(1, 1, 1, 100, 0, 0, 1, 0, 1, 0).unwrap(),
        EvaluatedBindingEvaluationDigest::from_bytes([3; 32]).unwrap(),
        1,
        EvaluatedBindingMaterializationDigest::from_bytes([4; 32]).unwrap(),
        EvaluatedFunctionField::identity_for(profile, &selector),
    )
    .unwrap()
    .with_build_origin(
        BuildNativeBindingOrigin {
            requirement_identity: req_id,
            source_occurrence_digest: [5; 32],
            terminal_code: terminal_psi::TerminalPsiIdentity {
                vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([6; 32]),
            },
            work_schedule: 1,
            storage_schedule: 1,
            observation_digest: [7; 32],
        },
        receipt_ids.as_table(),
    )
    .unwrap();
    let evaluated =
        EvaluatedFunctionField::from_retained_evidence(profile, Box::new(selector), receipt)
            .unwrap();

    let make_param =
        |structural_type, qualifications: Vec<StructuralDomainId>| StructuralParameterDeclaration {
            place: PlaceId::new(1).unwrap(),
            position: 0,
            structural_type,
            access: StructuralAccess::SharedBorrow,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: qualifications.into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        };
    let make_checked_decl = |name: TerminalIdentityIndex| CheckedMachineDeclaration {
        crypto_round: None,
        machine: NominalDeclarationIdentity::new(name),
        state: NominalDeclarationIdentity::new(name),
        semantic_declaration: name,
        parameter_types: Vec::new(),
        callable: name,
        result_type: unit_type,
        contract: [1; 32],
        published_may_suspend: false,
        published_may_block: false,
        specialization: None,
    };
    let make_boundary =
        |id: BoundaryMachineId,
         name: TerminalIdentityIndex,
         structural_parameters: Vec<StructuralParameterDeclaration>| {
            BoundaryMachineDeclaration {
                id,
                declaration: Some(CheckedBoundaryCallable {
                    source: make_checked_decl(name),
                    service_declaration: [2; 32],
                    execution: CheckedBoundaryExecution::Provider,
                    method_arguments: Vec::new(),
                    operational_dependencies: None,
                }),
                numeric_intrinsic: None,
                role: BoundaryDeclarationRole::Callable,
                kind: BoundaryRequirementKind::Trait,
                completion: BoundaryCompletion::NormalReturn,
                unconditional_termination: true,
                identity: name,
                owner: NominalDeclarationIdentity::new(name),
                attachment: None,
                parameter_order: vec![
                    BoundaryParameterKind::Structural;
                    structural_parameters.len()
                ],
                scalar_parameters: Vec::new(),
                scalar_secret_parameters: Vec::new(),
                crash_routes: Vec::new(),
                structural_parameters,
                result: BoundaryMachineResult::Unit,
                result_lifetimes: None,
                requires: Vec::new(),
                normal_qualifications: Vec::new(),
                scalar_domain_requirements: Vec::new(),
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                scalar_requires: Vec::new(),
                scalar_ensures: Vec::new(),
                reference_outputs: Vec::new(),
                program_local_root_introductions: Vec::new(),
                content_guarantees: Vec::new(),
                fixed_service_reach: Vec::new(),
                service_reach_is_installation_bound: false,
                owning_service: None,
                published_service_ceiling: Vec::new(),
                published_synchronous_entries: Vec::new(),
            }
        };
    let make_machine =
        |id: MachineId,
         name: TerminalIdentityIndex,
         structural_parameters: Vec<StructuralParameterDeclaration>| {
            TerminalMachine {
                call_formations: Default::default(),
                assembly_target_requirement: Default::default(),
                assembly_verbatim: false,
                id,
                attachment: None,
                ranked_scc: None,
                structural_places: Default::default(),
                block_entry_claims: Default::default(),
                loan_completions: Default::default(),
                content_identity_reshuffles: Default::default(),
                content_partition_compositions: Default::default(),
                entry: BlockId::new(1).unwrap(),
                blocks: Default::default(),
                contract: MachineContract {
                    id: semantic_vocabulary::ContractId::new(id.get()).unwrap(),
                    declaration: Some(make_checked_decl(name)),
                    selected_application: Default::default(),
                    parameters: Vec::new(),
                    parameter_order: vec![
                        BoundaryParameterKind::Structural;
                        structural_parameters.len()
                    ],
                    structural_parameters,
                    result: TerminalMachineResult::Unit,
                    result_lifetimes: None,
                    entry_claims: Vec::new(),
                    declared_service_reach: None,
                    declared_synchronous_entries: None,
                    declared_crash_routes: None,
                    declared_suspension: None,
                    declared_blocking: None,
                    declared_must_suspend: false,
                    declared_must_block: false,
                    declared_must_crash: false,
                    published_may_suspend: false,
                    published_may_block: false,
                    closed_reach_application: Default::default(),
                    published_service_ceiling: Vec::new(),
                    published_synchronous_entries: Vec::new(),
                    published_writes: Default::default(),
                    termination: semantic_vocabulary::Termination::Terminates,
                    content_entry_claims: Vec::new(),
                    crash_routes: Vec::new(),
                    erased_scalar_formals: Vec::new(),
                    erased_proof_formals: Vec::new(),
                    membership_requires: Vec::new(),
                    membership_ensures: Vec::new(),
                    termination_premises: Vec::new(),
                    requires: Vec::new(),
                    source_checked_requires: Vec::new(),
                    ensures: Vec::new(),
                    outcome_specific_ensures: Vec::new(),
                },
            }
        };
    let closed_plan = |identity: &str| {
        let root_node = schema_reflection::SchemaNodeHandle::from_index(1);
        let schema = schema_reflection::SemanticSchemaGraph::from_nodes(
            vec![
                schema_reflection::SchemaNode::Invalid,
                schema_reflection::SchemaNode::Declaration(
                    schema_reflection::DeclarationDescription {
                        owner_identity: identity.into(),
                        identity_is_hermetic: true,
                        name: "Table".into(),
                        shape: schema_reflection::SchemaShape::Empty,
                        supply: "Ordinary".into(),
                        multiplicity: "Unrestricted".into(),
                        type_parameters: Vec::new(),
                        lifetime_parameters: Vec::new(),
                        parameter_references: Vec::new(),
                        application_identity: Some(identity.into()),
                        members: Vec::new(),
                        retired_identities: Vec::new(),
                    },
                ),
            ],
            root_node,
            schema_reflection::SchemaQueryAuthority::OwningScope {
                requester_identity: identity.into(),
            },
            Vec::new(),
        )
        .unwrap();
        StructuralDomainAccessPlan {
            schema,
            issuance: Some(Vec::new()),
            readers: Vec::new(),
            writers: Vec::new(),
            consumers: Vec::new(),
            auto_cleanup: None,
            observations: Vec::new(),
            reach: Default::default(),
        }
    };
    let make_surface = |trait_name: &str| {
        let mut surface = ServiceSurface::default();
        let trait_id = surface.identities.intern(trait_name);
        surface.trait_name = trait_id;
        surface
            .receiver_applications
            .push(service_surface::ServiceReceiverApplication {
                application: trait_id,
                trait_name: trait_id,
                trait_package_identity: None,
                argument_identities: Vec::new(),
                lifetime_argument_identities: Vec::new(),
                requirement_identities: Vec::new(),
            });
        Arc::new(surface)
    };
    let make_view_plan = |boundary, operation, execution| TerminalAccessLifecyclePlan {
        boundary,
        target: Some(terminal_psi::TargetLayoutInput {
            target: profile.target_name().into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        }),
        operation,
        execution,
        storage: TerminalAccessStorage {
            carrier: extent_id,
            owner: TerminalAccessOwner::Extent,
            base: extent_base_field,
            length: extent_len_field,
            granted: granted_domain_id,
        },
        schema: boot_table_id,
        image_fields: Vec::new(),
        policy_identity: policy_name,
        policy_plan_machine_identity: policy_plan_name,
        schema_identity: boot_table_name,
        placement: access_admission::test_support::uart_access_plan(),
    };

    let mut base = TerminalModule::declarations();
    base.identities = identities.build();
    base.types.structural_types = vec![
        StructuralTypeDeclaration {
            declaration_identity: sys_table_name,
            quotient_carrier: None,
            id: sys_table_id,
            identity: sys_table_name,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: boot_table_name,
            quotient_carrier: None,
            id: boot_table_id,
            identity: boot_table_name,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: apply_field,
                    inline_carrier: None,
                    id: boot_field_id,
                    identity: apply_field,
                    relevance: Default::default(),
                    field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                        IntegerType::address(64).unwrap(),
                    )),
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: extent_name,
            quotient_carrier: None,
            id: extent_id,
            identity: extent_name,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Linear,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![
                    StructuralFieldDeclaration {
                        declaration_identity: extent_base_name,
                        inline_carrier: None,
                        id: extent_base_field,
                        identity: extent_base_name,
                        relevance: Default::default(),
                        field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                            IntegerType::address(64).unwrap(),
                        )),
                        storage: None,
                    },
                    StructuralFieldDeclaration {
                        declaration_identity: extent_len_name,
                        inline_carrier: None,
                        id: extent_len_field,
                        identity: extent_len_name,
                        relevance: Default::default(),
                        field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                            IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                                .unwrap(),
                        )),
                        storage: None,
                    },
                    StructuralFieldDeclaration {
                        declaration_identity: region_field_name,
                        inline_carrier: None,
                        id: region_field_id,
                        identity: region_field_name,
                        relevance: terminal_psi::BindingRelevance::Erased,
                        field_type: StructuralFieldType::Structural(region_type_id),
                        storage: None,
                    },
                ],
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: plain_record_name,
            quotient_carrier: None,
            id: plain_record_id,
            identity: plain_record_name,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: ref_boot_name,
            quotient_carrier: None,
            id: ref_boot_id,
            identity: ref_boot_name,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Reference {
                referent: boot_table_id,
                access: StructuralAccess::SharedBorrow,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: region_type_name,
            quotient_carrier: None,
            id: region_type_id,
            identity: region_type_name,
            owns_linear_claim: true,
            multiplicity: StructuralMultiplicity::Linear,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
    ];
    base.types.structural_domains = vec![
        StructuralDomainDeclaration {
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: None,
            id: sys_domain_id,
            semantic_domain: DomainSemanticId::new(1).unwrap(),
            identity: sys_domain_name,
            carrier: sys_table_id,
            subject_identity: sys_table_name,
            content_projection: None,
            byte_predicate: None,
            establishment_routes: Some(Vec::new()),
            access_policy: Some(closed_plan("pkg::EfiSystemTable")),
        },
        StructuralDomainDeclaration {
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: None,
            id: boot_domain_id,
            semantic_domain: DomainSemanticId::new(2).unwrap(),
            identity: boot_domain_name,
            carrier: boot_table_id,
            subject_identity: boot_table_name,
            content_projection: None,
            byte_predicate: None,
            establishment_routes: Some(vec![StructuralEstablishmentRoute::BoundaryRequirement {
                declaration: NominalDeclarationIdentity::new(view_req_name),
                requirement_identity: view_req_name,
            }]),
            access_policy: None,
        },
        StructuralDomainDeclaration {
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: None,
            id: granted_domain_id,
            semantic_domain: DomainSemanticId::new(3).unwrap(),
            identity: granted_name,
            carrier: region_type_id,
            subject_identity: region_type_name,
            content_projection: None,
            byte_predicate: None,
            establishment_routes: None,
            access_policy: None,
        },
        StructuralDomainDeclaration {
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: None,
            id: boot_extent_domain_id,
            semantic_domain: DomainSemanticId::new(4).unwrap(),
            identity: boot_extent_domain_name,
            carrier: extent_id,
            subject_identity: extent_name,
            content_projection: None,
            byte_predicate: None,
            establishment_routes: Some(vec![StructuralEstablishmentRoute::ExactMachine {
                declaration: NominalDeclarationIdentity::new(project_machine_name),
                machine_identity: project_machine_name,
            }]),
            access_policy: None,
        },
        StructuralDomainDeclaration {
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: None,
            id: forge_extent_domain_id,
            semantic_domain: DomainSemanticId::new(5).unwrap(),
            identity: forge_extent_domain_name,
            carrier: extent_id,
            subject_identity: extent_name,
            content_projection: None,
            byte_predicate: None,
            establishment_routes: Some(vec![StructuralEstablishmentRoute::ExactMachine {
                declaration: NominalDeclarationIdentity::new(forge_machine_name),
                machine_identity: forge_machine_name,
            }]),
            access_policy: None,
        },
    ];

    let region_projection = terminal_psi::StructuralPathQualification {
        path: [terminal_psi::StructuralPathSegment::Field(
            region_field_name,
        )]
        .into(),
        domain: granted_domain_id,
    };
    let make_backed_param = |qualifications: Vec<StructuralDomainId>| {
        let mut param = make_param(extent_id, qualifications);
        param.projected_qualifications = vec![region_projection.clone()].into();
        param
    };

    let op_boundary = make_boundary(
        op_boundary_id,
        op_name,
        vec![make_param(boot_table_id, vec![boot_domain_id])],
    );
    let view_boundary = make_boundary(
        view_boundary_id,
        view_req_name,
        vec![make_backed_param(vec![boot_extent_domain_id])],
    );
    base.interfaces.boundary_machines = vec![op_boundary.clone(), view_boundary];
    base.interfaces.service_schemas.push(TerminalServiceSchema {
        declaration: entry_trait,
        application: entry_trait,
        surface: make_surface("pkg::UefiPhysicalEntry"),
    });
    base.interfaces
        .program_entry_contracts
        .push(TerminalProgramEntryContract {
            target: profile.target_name().into(),
            entry: entry_machine_id,
            schema_declaration: entry_trait,
            schema_application: entry_trait,
            physical_source_digest: [7; 32],
        });
    base.machines = vec![
        make_machine(
            entry_machine_id,
            entry_machine_name,
            vec![make_param(sys_table_id, vec![sys_domain_id])],
        ),
        make_machine(
            project_machine_id,
            project_machine_name,
            vec![make_param(sys_table_id, vec![sys_domain_id])],
        ),
        make_machine(
            forge_machine_id,
            forge_machine_name,
            vec![make_param(plain_record_id, Vec::new())],
        ),
    ];
    base.access.access_lifecycle_plans.push(make_view_plan(
        view_boundary_id,
        TerminalAccessLifecycleOperation::View,
        TerminalAccessLifecycleExecution::CompilerPrimitive {
            profile_type: None,
            profile_requirements: Vec::new(),
        },
    ));
    let empty_retained = RetainedNativeBindings::default();

    // Positive 1: view_extent over Extent in Granted & BootServicesExtent
    // issued from the entry-supplied EfiSystemTable::Firmware passes.
    function_field::check_table_issuers(&base, &op_boundary, &evaluated, &empty_retained, profile)
        .unwrap();

    // A proven supplier cannot authorize another application.
    let mut wrong_application = op_boundary.clone();
    wrong_application.identity = project_machine_name;
    let error = function_field::check_table_issuers(
        &base,
        &wrong_application,
        &evaluated,
        &empty_retained,
        profile,
    )
    .unwrap_err();
    assert!(
        error.contains("different requirement application"),
        "{error}"
    );

    // Negative 1: unrelated extent (replacing BootServicesExtent with a domain
    // whose route is forge_unrelated_extent over PlainRecord) rejects.
    let mut unrelated_extent = base.clone();
    unrelated_extent.interfaces.boundary_machines[1].structural_parameters[0].qualifications =
        vec![forge_extent_domain_id].into();
    assert!(
        function_field::check_table_issuers(
            &unrelated_extent,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );

    // Negative 2: extent issuer taking an unsealed PlainRecord rejects.
    let mut unsealed_parent = base.clone();
    unsealed_parent.machines[1].contract.structural_parameters =
        vec![make_param(plain_record_id, Vec::new())];
    assert!(
        function_field::check_table_issuers(
            &unsealed_parent,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );

    // Negative 3: arbitrary ordinary record formal without a sealed domain
    // rejects even when a valid view_extent lifecycle plan exists for it.
    let unqualified_op = make_boundary(
        op_boundary_id,
        op_name,
        vec![make_param(boot_table_id, Vec::new())],
    );
    assert!(
        function_field::check_table_issuers(
            &base,
            &unqualified_op,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );

    // Negative 4: cyclic provenance (BootServicesExtent issued from
    // BootServicesTable::Live, which is issued by view_from_profile) rejects.
    let mut cyclic = base.clone();
    cyclic.machines[1].contract.structural_parameters =
        vec![make_param(boot_table_id, vec![boot_domain_id])];
    assert!(
        function_field::check_table_issuers(
            &cyclic,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );

    // Negative 5: SelectedProvider lifecycle rejects.
    let mut selected_provider = base.clone();
    selected_provider.access.access_lifecycle_plans[0].execution =
        TerminalAccessLifecycleExecution::SelectedProvider;
    assert!(
        function_field::check_table_issuers(
            &selected_provider,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );

    // Positive 2: AccessView table carrier produced solely by view_extent
    // over a handoff-supplied BackedRange passes without a separate
    // table domain, and rejects if any machine locally establishes it.
    let mut access_view = base.clone();
    if let StructuralTypeShape::Record { storage, .. } =
        &mut access_view.types.structural_types[1].shape
    {
        *storage = StructuralRecordStorage::AccessView(AuthoredRecordStorage {
            byte_size: 8,
            byte_alignment: 8,
        });
    }
    access_view.interfaces.boundary_machines[1].structural_parameters[0].qualifications =
        vec![boot_extent_domain_id].into();
    access_view.types.structural_domains[3].establishment_routes =
        Some(vec![StructuralEstablishmentRoute::BoundaryRequirement {
            declaration: NominalDeclarationIdentity::new(handoff_extent_req),
            requirement_identity: handoff_extent_req,
        }]);
    access_view.interfaces.boundary_machines.push(make_boundary(
        handoff_extent_boundary_id,
        handoff_extent_req,
        vec![make_backed_param(vec![boot_extent_domain_id])],
    ));
    access_view.machines[0].contract.structural_parameters =
        vec![make_backed_param(vec![boot_extent_domain_id])];
    function_field::check_table_issuers(
        &access_view,
        &unqualified_op,
        &evaluated,
        &empty_retained,
        profile,
    )
    .unwrap();

    let mut local_access_view = access_view.clone();
    let mut block = Block::plain(
        BlockId::new(1).unwrap(),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    );
    block.operations.push(Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
            place: PlaceId::new(2).unwrap(),
            structural_type: ref_boot_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        })),
        OperationKind::EstablishAccessReference {
            source: StructuralArgument::whole(
                PlaceId::new(1).unwrap(),
                StructuralAccess::SharedBorrow,
            ),
            resident: None,
        },
    ));
    local_access_view.machines[2].blocks.push(block);
    assert!(
        function_field::check_table_issuers(
            &local_access_view,
            &unqualified_op,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );
}

#[test]
fn access_view_wrapper_machine_provenance_and_field_resolution_checks() {
    use build_providers::plans::{
        BuildNativeBindingOrigin, EvaluatedBindingEvaluationDigest,
        EvaluatedBindingMaterializationDigest, EvaluatedBindingProducerClosureDigest,
        EvaluatedBindingReceipt, EvaluatedBindingUsage, EvaluatedFunctionField,
    };
    use semantic_vocabulary::{
        AuthoredRecordStorage, BlockId, BoundaryCompletion, BoundaryMachineId,
        BoundaryRequirementKind, ContentPlaceVersion, DomainSemanticId, FieldInfoDescription,
        FunctionFieldBinding, IntegerType, MachineId, OperationId, ParameterDescription, PlaceId,
        ScalarType, StructuralDomainId, StructuralFieldId, StructuralTypeId,
    };
    use service_surface::ServiceSurface;
    use terminal_psi::{
        Block, BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        BoundaryParameterKind, CheckedBoundaryCallable, CheckedBoundaryExecution,
        CheckedMachineDeclaration, MachineContract, NominalDeclarationIdentity, Operation,
        OperationKind, OperationResult, RuntimeDomainMembership, StructuralAccess,
        StructuralArgument, StructuralDomainAccessPlan, StructuralDomainDeclaration,
        StructuralEstablishmentRoute, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralOperationResult, StructuralParameterDeclaration,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalAccessFieldPlan, TerminalAccessLifecycleExecution,
        TerminalAccessLifecycleOperation, TerminalAccessLifecyclePlan, TerminalAccessOwner,
        TerminalAccessStorage, TerminalAccessViewPlan, TerminalAccessor, TerminalAccessorKind,
        TerminalIdentityIndex, TerminalMachine, TerminalMachineResult, TerminalModule,
        TerminalProgramEntryContract, TerminalServiceSchema, Terminator,
    };

    let profile = target::TargetProfile::UefiX64;
    let mut identities = TerminalIdentityTableBuilder::default();
    let unit_type = identities.intern("Unit");
    let sys_table_name = identities.intern("pkg::EfiSystemTable");
    let sys_domain_name = identities.intern("pkg::EfiSystemTable::FirmwareArrival");
    let schema_name = identities.intern("pkg::EfiBootServicesFields");
    let view_name = identities.intern("pkg::EfiBootServicesView");
    let prov_domain_name = identities.intern("pkg::EfiBootServicesTableProvenance");
    let extent_name = identities.intern("core::Extent");
    let extent_base_name = identities.intern("base");
    let extent_len_name = identities.intern("length");
    let granted_name = identities.intern("core::Extent::Granted");
    let bs_extent_name = identities.intern("pkg::Extent::EfiBootServicesTableExtent");
    let entry_trait = identities.intern("pkg::UefiDirectPhysicalEntry");
    let entry_machine_name = identities.intern("pkg::efi_main");
    let wrapper_machine_name = identities.intern("pkg::view_boot_services_table");
    let extent_req_name = identities.intern("pkg::EfiSystemTableExtents::boot_services_extent");
    let view_req_name = identities.intern("core::access::view_from_profile");
    let op_name = identities.intern("pkg::UefiBootServices::allocate_pages");
    let field_status_name = identities.intern("status");
    let field_transmit_name = identities.intern("transmit");
    let policy_name = identities.intern("pkg::EfiBootServicesFirmwareTable");
    let policy_plan_name = identities.intern("pkg::EfiBootServicesTableAccess::plan");

    let sys_table_id = StructuralTypeId::new(1).unwrap();
    let schema_id = StructuralTypeId::new(2).unwrap();
    let view_id = StructuralTypeId::new(3).unwrap();
    let extent_id = StructuralTypeId::new(4).unwrap();
    let ref_view_id = StructuralTypeId::new(5).unwrap();
    let sys_domain_id = StructuralDomainId::new(1).unwrap();
    let prov_domain_id = StructuralDomainId::new(2).unwrap();
    let granted_domain_id = StructuralDomainId::new(3).unwrap();
    let bs_extent_domain_id = StructuralDomainId::new(4).unwrap();

    let status_field_id = StructuralFieldId::new(1).unwrap();
    let transmit_field_id = StructuralFieldId::new(2).unwrap();
    let extent_base_field = StructuralFieldId::new(3).unwrap();
    let extent_len_field = StructuralFieldId::new(4).unwrap();

    let op_boundary_id = BoundaryMachineId::new(1).unwrap();
    let view_boundary_id = BoundaryMachineId::new(2).unwrap();
    let extent_boundary_id = BoundaryMachineId::new(3).unwrap();
    let forge_extent_boundary_id = BoundaryMachineId::new(4).unwrap();
    let entry_machine_id = MachineId::new(1).unwrap();
    let wrapper_machine_id = MachineId::new(2).unwrap();

    let selector = FunctionFieldBinding {
        table: ParameterDescription {
            requirement_identity: b"pkg::UefiBootServices::allocate_pages".to_vec(),
            requirement_application: b"pkg::UefiBootServices::allocate_pages".to_vec(),
            parameter_identity: b"this".to_vec(),
            qualified_type: b"@EfiBootServicesFields".to_vec(),
            declaration_position: 0,
            source_revision: b"rev".to_vec(),
        },
        field: FieldInfoDescription {
            owner_identity: b"pkg::EfiBootServicesFields".to_vec(),
            owner_application: b"pkg::EfiBootServicesFields".to_vec(),
            member_identity: b"status".to_vec(),
            case_identity: Vec::new(),
            name: b"status".to_vec(),
            qualified_type: b"address".to_vec(),
            declaration_position: 0,
            has_stable_number: false,
            is_erased: false,
            stable_number: 0,
            source_revision: b"rev".to_vec(),
        },
    };
    let mut receipt_ids = TerminalIdentityTableBuilder::default();
    let req_id = receipt_ids.intern("pkg::UefiBootServices::allocate_pages");
    let receipt = EvaluatedBindingReceipt::from_evaluation(
        semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]),
        "Build::build",
        &mut receipt_ids,
        EvaluatedBindingProducerClosureDigest::from_bytes([2; 32]).unwrap(),
        1,
        EvaluatedBindingUsage::from_evaluator(1, 1, 1, 100, 0, 0, 1, 0, 1, 0).unwrap(),
        EvaluatedBindingEvaluationDigest::from_bytes([3; 32]).unwrap(),
        1,
        EvaluatedBindingMaterializationDigest::from_bytes([4; 32]).unwrap(),
        EvaluatedFunctionField::identity_for(profile, &selector),
    )
    .unwrap()
    .with_build_origin(
        BuildNativeBindingOrigin {
            requirement_identity: req_id,
            source_occurrence_digest: [5; 32],
            terminal_code: terminal_psi::TerminalPsiIdentity {
                vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([6; 32]),
            },
            work_schedule: 1,
            storage_schedule: 1,
            observation_digest: [7; 32],
        },
        receipt_ids.as_table(),
    )
    .unwrap();
    let evaluated =
        EvaluatedFunctionField::from_retained_evidence(profile, Box::new(selector), receipt)
            .unwrap();

    let make_param = |position: u32,
                      structural_type: StructuralTypeId,
                      access: StructuralAccess,
                      qualifications: Vec<StructuralDomainId>| {
        StructuralParameterDeclaration {
            place: PlaceId::new(u64::from(position) + 1).unwrap(),
            position,
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access,
            qualifications: qualifications.into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }
    };
    let make_checked_decl = |name: TerminalIdentityIndex| CheckedMachineDeclaration {
        crypto_round: None,
        machine: NominalDeclarationIdentity::new(name),
        state: NominalDeclarationIdentity::new(name),
        semantic_declaration: name,
        parameter_types: Vec::new(),
        callable: name,
        result_type: unit_type,
        contract: [1; 32],
        published_may_suspend: false,
        published_may_block: false,
        specialization: None,
    };
    let make_boundary = |id: BoundaryMachineId,
                         name: TerminalIdentityIndex,
                         structural_parameters: Vec<StructuralParameterDeclaration>,
                         result: BoundaryMachineResult,
                         membership_ensures: Vec<RuntimeDomainMembership>| {
        BoundaryMachineDeclaration {
            id,
            declaration: Some(CheckedBoundaryCallable {
                source: make_checked_decl(name),
                service_declaration: [2; 32],
                execution: CheckedBoundaryExecution::Provider,
                method_arguments: Vec::new(),
                operational_dependencies: None,
            }),
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Trait,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: true,
            identity: name,
            owner: NominalDeclarationIdentity::new(name),
            attachment: None,
            parameter_order: vec![BoundaryParameterKind::Structural; structural_parameters.len()],
            scalar_parameters: Vec::new(),
            scalar_secret_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters,
            result,
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures,
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        }
    };
    let make_machine = |id: MachineId,
                        name: TerminalIdentityIndex,
                        structural_parameters: Vec<StructuralParameterDeclaration>,
                        blocks: Vec<Block>| TerminalMachine {
        call_formations: Default::default(),
        assembly_target_requirement: Default::default(),
        assembly_verbatim: false,
        id,
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: BlockId::new(1).unwrap(),
        blocks: blocks.into(),
        contract: MachineContract {
            id: semantic_vocabulary::ContractId::new(id.get()).unwrap(),
            declaration: Some(make_checked_decl(name)),
            selected_application: Default::default(),
            parameters: Vec::new(),
            parameter_order: vec![BoundaryParameterKind::Structural; structural_parameters.len()],
            structural_parameters,
            result: TerminalMachineResult::Unit,
            result_lifetimes: None,
            entry_claims: Vec::new(),
            declared_service_reach: None,
            declared_synchronous_entries: None,
            declared_crash_routes: None,
            declared_suspension: None,
            declared_blocking: None,
            declared_must_suspend: false,
            declared_must_block: false,
            declared_must_crash: false,
            published_may_suspend: false,
            published_may_block: false,
            closed_reach_application: Default::default(),
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
            published_writes: Default::default(),
            termination: semantic_vocabulary::Termination::Terminates,
            content_entry_claims: Vec::new(),
            crash_routes: Vec::new(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            termination_premises: Vec::new(),
            requires: Vec::new(),
            source_checked_requires: Vec::new(),
            ensures: Vec::new(),
            outcome_specific_ensures: Vec::new(),
        },
    };
    let policy_with_issuance = |identity: &str, routes: Vec<StructuralEstablishmentRoute>| {
        let root_node = schema_reflection::SchemaNodeHandle::from_index(1);
        let schema = schema_reflection::SemanticSchemaGraph::from_nodes(
            vec![
                schema_reflection::SchemaNode::Invalid,
                schema_reflection::SchemaNode::Declaration(
                    schema_reflection::DeclarationDescription {
                        owner_identity: identity.into(),
                        identity_is_hermetic: true,
                        name: "Table".into(),
                        shape: schema_reflection::SchemaShape::Empty,
                        supply: "Ordinary".into(),
                        multiplicity: "Unrestricted".into(),
                        type_parameters: Vec::new(),
                        lifetime_parameters: Vec::new(),
                        parameter_references: Vec::new(),
                        application_identity: Some(identity.into()),
                        members: Vec::new(),
                        retired_identities: Vec::new(),
                    },
                ),
            ],
            root_node,
            schema_reflection::SchemaQueryAuthority::OwningScope {
                requester_identity: identity.into(),
            },
            Vec::new(),
        )
        .unwrap();
        let issuance = routes
            .into_iter()
            .map(|route| {
                (
                    (
                        true,
                        [
                            identity.as_bytes().to_vec(),
                            identity.as_bytes().to_vec(),
                            b"rev".to_vec(),
                        ],
                    ),
                    route,
                )
            })
            .collect();
        StructuralDomainAccessPlan {
            schema,
            issuance: Some(issuance),
            readers: Vec::new(),
            writers: Vec::new(),
            consumers: Vec::new(),
            auto_cleanup: None,
            observations: Vec::new(),
            reach: Default::default(),
        }
    };

    let mut wrapper_block = Block::plain(
        BlockId::new(1).unwrap(),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    );
    wrapper_block.operations.push(Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
            place: PlaceId::new(10).unwrap(),
            structural_type: ref_view_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        })),
        OperationKind::BoundaryCall {
            boundary: view_boundary_id,
            arguments: Vec::new().into(),
            structural_arguments: vec![StructuralArgument::whole(
                PlaceId::new(1).unwrap(),
                StructuralAccess::SharedBorrow,
            )]
            .into(),
            completion_receipts: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
        },
    ));

    let region_type_name = identities.intern("core::Region");
    let region_field_name = identities.intern("core::BackedRange::region");
    let region_type_id = StructuralTypeId::new(100).unwrap();
    let region_field_id = StructuralFieldId::new(100).unwrap();
    let mut module = TerminalModule::declarations();
    module.identities = identities.build();
    module.types.structural_types = vec![
        StructuralTypeDeclaration {
            declaration_identity: sys_table_name,
            quotient_carrier: None,
            id: sys_table_id,
            identity: sys_table_name,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: schema_name,
            quotient_carrier: None,
            id: schema_id,
            identity: schema_name,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![
                    StructuralFieldDeclaration {
                        declaration_identity: field_status_name,
                        inline_carrier: None,
                        id: status_field_id,
                        identity: field_status_name,
                        relevance: Default::default(),
                        field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                            IntegerType::address(64).unwrap(),
                        )),
                        storage: None,
                    },
                    StructuralFieldDeclaration {
                        declaration_identity: field_transmit_name,
                        inline_carrier: None,
                        id: transmit_field_id,
                        identity: field_transmit_name,
                        relevance: Default::default(),
                        field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                            IntegerType::address(64).unwrap(),
                        )),
                        storage: None,
                    },
                ],
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            id: view_id,
            identity: view_name,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::AccessView(AuthoredRecordStorage {
                    byte_size: 12,
                    byte_alignment: 4,
                }),
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: extent_name,
            quotient_carrier: None,
            id: extent_id,
            identity: extent_name,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Linear,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![
                    StructuralFieldDeclaration {
                        declaration_identity: extent_base_name,
                        inline_carrier: None,
                        id: extent_base_field,
                        identity: extent_base_name,
                        relevance: Default::default(),
                        field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                            IntegerType::address(64).unwrap(),
                        )),
                        storage: None,
                    },
                    StructuralFieldDeclaration {
                        declaration_identity: extent_len_name,
                        inline_carrier: None,
                        id: extent_len_field,
                        identity: extent_len_name,
                        relevance: Default::default(),
                        field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                            IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                                .unwrap(),
                        )),
                        storage: None,
                    },
                    StructuralFieldDeclaration {
                        declaration_identity: region_field_name,
                        inline_carrier: None,
                        id: region_field_id,
                        identity: region_field_name,
                        relevance: terminal_psi::BindingRelevance::Erased,
                        field_type: StructuralFieldType::Structural(region_type_id),
                        storage: None,
                    },
                ],
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            id: ref_view_id,
            identity: view_name,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Reference {
                referent: view_id,
                access: StructuralAccess::SharedBorrow,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: region_type_name,
            quotient_carrier: None,
            id: region_type_id,
            identity: region_type_name,
            owns_linear_claim: true,
            multiplicity: StructuralMultiplicity::Linear,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![
                    StructuralFieldDeclaration {
                        declaration_identity: extent_base_name,
                        inline_carrier: None,
                        id: StructuralFieldId::new(101).unwrap(),
                        identity: extent_base_name,
                        relevance: terminal_psi::BindingRelevance::Erased,
                        field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                            IntegerType::address(64).unwrap(),
                        )),
                        storage: None,
                    },
                    StructuralFieldDeclaration {
                        declaration_identity: extent_len_name,
                        inline_carrier: None,
                        id: StructuralFieldId::new(102).unwrap(),
                        identity: extent_len_name,
                        relevance: terminal_psi::BindingRelevance::Erased,
                        field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                            IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                                .unwrap(),
                        )),
                        storage: None,
                    },
                ],
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
    ];

    // Mirror Stage 05 `DomainIssuance::Planned`: `establishment_routes = Some([])`
    // with the real routes inside `access_policy.issuance`.
    module.types.structural_domains = vec![
        StructuralDomainDeclaration {
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: None,
            id: sys_domain_id,
            semantic_domain: DomainSemanticId::new(1).unwrap(),
            identity: sys_domain_name,
            carrier: sys_table_id,
            subject_identity: sys_table_name,
            content_projection: None,
            byte_predicate: None,
            establishment_routes: Some(Vec::new()),
            access_policy: Some(policy_with_issuance("pkg::EfiSystemTable", Vec::new())),
        },
        StructuralDomainDeclaration {
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: None,
            id: prov_domain_id,
            semantic_domain: DomainSemanticId::new(2).unwrap(),
            identity: prov_domain_name,
            carrier: view_id,
            subject_identity: schema_name,
            content_projection: None,
            byte_predicate: None,
            establishment_routes: Some(Vec::new()),
            access_policy: Some(policy_with_issuance(
                "pkg::EfiBootServicesFields",
                vec![StructuralEstablishmentRoute::ExactMachine {
                    declaration: NominalDeclarationIdentity::new(wrapper_machine_name),
                    machine_identity: wrapper_machine_name,
                }],
            )),
        },
        StructuralDomainDeclaration {
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: None,
            id: granted_domain_id,
            semantic_domain: DomainSemanticId::new(3).unwrap(),
            identity: granted_name,
            carrier: region_type_id,
            subject_identity: region_type_name,
            content_projection: None,
            byte_predicate: None,
            establishment_routes: None,
            access_policy: None,
        },
        StructuralDomainDeclaration {
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: None,
            id: bs_extent_domain_id,
            semantic_domain: DomainSemanticId::new(4).unwrap(),
            identity: bs_extent_name,
            carrier: extent_id,
            subject_identity: extent_name,
            content_projection: None,
            byte_predicate: None,
            establishment_routes: Some(Vec::new()),
            access_policy: Some(policy_with_issuance(
                "core::Extent",
                vec![StructuralEstablishmentRoute::BoundaryRequirement {
                    declaration: NominalDeclarationIdentity::new(extent_req_name),
                    requirement_identity: extent_req_name,
                }],
            )),
        },
    ];

    let region_projection = terminal_psi::StructuralPathQualification {
        path: [terminal_psi::StructuralPathSegment::Field(
            region_field_name,
        )]
        .into(),
        domain: granted_domain_id,
    };
    let make_backed_param = |position: u32, qualifications: Vec<StructuralDomainId>| {
        let mut param = make_param(
            position,
            extent_id,
            StructuralAccess::SharedBorrow,
            qualifications,
        );
        param.projected_qualifications = vec![region_projection.clone()].into();
        param
    };

    let op_boundary = make_boundary(
        op_boundary_id,
        op_name,
        vec![make_param(
            0,
            view_id,
            StructuralAccess::SharedBorrow,
            vec![prov_domain_id],
        )],
        BoundaryMachineResult::Unit,
        Vec::new(),
    );
    let view_boundary = make_boundary(
        view_boundary_id,
        view_req_name,
        vec![make_backed_param(0, Vec::new())],
        BoundaryMachineResult::Structural(terminal_psi::BoundaryStructuralResultDeclaration {
            structural_type: ref_view_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        }),
        Vec::new(),
    );
    // `EfiSystemTableExtents::boot_services_extent` publishes its sealed domain
    // via `membership_ensures` (as Stage 05 `declare/boundaries.rs` does).
    let extent_boundary = make_boundary(
        extent_boundary_id,
        extent_req_name,
        vec![make_param(
            0,
            sys_table_id,
            StructuralAccess::SharedBorrow,
            vec![sys_domain_id],
        )],
        BoundaryMachineResult::Structural(terminal_psi::BoundaryStructuralResultDeclaration {
            structural_type: extent_id,
            multiplicity: StructuralMultiplicity::Linear,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        }),
        vec![RuntimeDomainMembership::Structural {
            root: PlaceId::new(1).unwrap(),
            path: Vec::new(),
            version: ContentPlaceVersion::Current,
            domain: bs_extent_domain_id,
        }],
    );
    let forge_extent_boundary = make_boundary(
        forge_extent_boundary_id,
        extent_req_name,
        Vec::new(),
        BoundaryMachineResult::Structural(terminal_psi::BoundaryStructuralResultDeclaration {
            structural_type: extent_id,
            multiplicity: StructuralMultiplicity::Linear,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        }),
        Vec::new(),
    );
    module.interfaces.boundary_machines = vec![
        op_boundary.clone(),
        view_boundary,
        extent_boundary,
        forge_extent_boundary,
    ];
    let mut surface = ServiceSurface::default();
    let trait_id = surface.identities.intern("pkg::UefiDirectPhysicalEntry");
    surface.trait_name = trait_id;
    surface
        .receiver_applications
        .push(service_surface::ServiceReceiverApplication {
            application: trait_id,
            trait_name: trait_id,
            trait_package_identity: None,
            argument_identities: Vec::new(),
            lifetime_argument_identities: Vec::new(),
            requirement_identities: Vec::new(),
        });
    module
        .interfaces
        .service_schemas
        .push(TerminalServiceSchema {
            declaration: entry_trait,
            application: entry_trait,
            surface: Arc::new(surface),
        });
    module
        .interfaces
        .program_entry_contracts
        .push(TerminalProgramEntryContract {
            target: profile.target_name().into(),
            entry: entry_machine_id,
            schema_declaration: entry_trait,
            schema_application: entry_trait,
            physical_source_digest: [9; 32],
        });
    module.machines = vec![
        make_machine(
            entry_machine_id,
            entry_machine_name,
            vec![make_param(
                0,
                sys_table_id,
                StructuralAccess::SharedBorrow,
                vec![sys_domain_id],
            )],
            Vec::new(),
        ),
        make_machine(
            wrapper_machine_id,
            wrapper_machine_name,
            vec![make_backed_param(0, vec![bs_extent_domain_id])],
            vec![wrapper_block],
        ),
    ];
    let placement = access_admission::test_support::uart_access_plan();
    module
        .access
        .access_view_plans
        .push(TerminalAccessViewPlan {
            carrier: view_id,
            schema: schema_id,
            view_identity: view_name,
            policy_identity: policy_name,
            policy_plan_machine_identity: policy_plan_name,
            schema_identity: schema_name,
            placement: placement.clone(),
            fields: vec![
                TerminalAccessFieldPlan {
                    access_slot: 0,
                    schema_field: field_status_name,
                    view_field: field_status_name,
                    accessor: view_id,
                    operations: vec![TerminalAccessor {
                        kind: TerminalAccessorKind::Read,
                        boundary: view_boundary_id,
                    }],
                },
                TerminalAccessFieldPlan {
                    access_slot: 1,
                    schema_field: field_transmit_name,
                    view_field: field_transmit_name,
                    accessor: view_id,
                    operations: vec![TerminalAccessor {
                        kind: TerminalAccessorKind::Write,
                        boundary: view_boundary_id,
                    }],
                },
            ],
        });
    module
        .access
        .access_lifecycle_plans
        .push(TerminalAccessLifecyclePlan {
            boundary: view_boundary_id,
            target: None,
            operation: TerminalAccessLifecycleOperation::View,
            execution: TerminalAccessLifecycleExecution::CompilerPrimitive {
                profile_type: None,
                profile_requirements: Vec::new(),
            },
            storage: TerminalAccessStorage {
                carrier: extent_id,
                owner: TerminalAccessOwner::Extent,
                base: extent_base_field,
                length: extent_len_field,
                granted: granted_domain_id,
            },
            schema: schema_id,
            image_fields: Vec::new(),
            policy_identity: policy_name,
            policy_plan_machine_identity: policy_plan_name,
            schema_identity: schema_name,
            placement,
        });
    let empty_retained = RetainedNativeBindings::default();

    // Positive: `ExactMachine` wrapper `view_boot_services_table` traces
    // through `access_policy.issuance` -> `EfiBootServicesTableExtent`
    // (`membership_ensures`) -> `FirmwareArrival` -> `PhysicalEntry`.
    function_field::check_table_issuers(
        &module,
        &op_boundary,
        &evaluated,
        &empty_retained,
        profile,
    )
    .unwrap();

    // A target-laid table uses the lifecycle schema directly. Unlike a
    // dedicated AccessView it is constructible, so only the sealed wrapper
    // can establish provenance and it cannot manufacture a second table.
    let mut laid = module.clone();
    let table = laid
        .types
        .structural_types
        .iter_mut()
        .find(|record| record.id == view_id)
        .unwrap();
    table.shape = StructuralTypeShape::Record {
        fields: Vec::new(),
        storage: StructuralRecordStorage::TargetLayout(terminal_psi::LayoutApplicationId(0)),
    };
    laid.access.access_view_plans.clear();
    laid.access.access_lifecycle_plans[0].schema = view_id;
    let check_laid = |program: &TerminalModule| {
        function_field::check_table_issuers(
            program,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
    };
    check_laid(&laid).unwrap();
    let mut missing_policy = laid.clone();
    missing_policy.types.structural_domains[0].access_policy = None;
    assert!(check_laid(&missing_policy).is_err());
    let mut unsealed = laid.clone();
    unsealed.types.structural_domains[0].establishment_routes = None;
    assert!(check_laid(&unsealed).is_err());
    let mut unrelated = laid.clone();
    unrelated.machines[1].contract.structural_parameters[0].qualifications =
        vec![granted_domain_id].into();
    assert!(check_laid(&unrelated).is_err());
    let mut wrong_schema = laid.clone();
    wrong_schema.access.access_lifecycle_plans[0].schema = schema_id;
    assert!(check_laid(&wrong_schema).is_err());

    let mut forged = laid.clone();
    forged.machines[1].blocks[0]
        .operations
        .push(Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                place: PlaceId::new(11).unwrap(),
                structural_type: view_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            })),
            OperationKind::EstablishRecord { fields: Vec::new() },
        ));
    assert!(check_laid(&forged).is_err());

    // Negative 1: wrapper taking an unsealed `AccessView` parameter (view laundering) rejects.
    let mut laundering = module.clone();
    laundering.machines[1]
        .contract
        .structural_parameters
        .push(make_param(
            1,
            view_id,
            StructuralAccess::SharedBorrow,
            Vec::new(),
        ));
    assert!(
        function_field::check_table_issuers(
            &laundering,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );

    // Negative 2: wrapper taking an unrelated `Extent` (missing admitted domain) rejects.
    let mut unrelated_extent = module.clone();
    unrelated_extent.machines[1].contract.structural_parameters[0].qualifications =
        vec![granted_domain_id].into();
    assert!(
        function_field::check_table_issuers(
            &unrelated_extent,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );

    // Negative 3: wrapper calling a boundary that introduces a fresh `Extent` rejects.
    let mut fresh_extent = module.clone();
    fresh_extent.machines[1].blocks[0]
        .operations
        .push(Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                place: PlaceId::new(11).unwrap(),
                structural_type: extent_id,
                multiplicity: StructuralMultiplicity::Linear,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            })),
            OperationKind::BoundaryCall {
                boundary: forge_extent_boundary_id,
                arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                completion_receipts: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
            },
        ));
    assert!(
        function_field::check_table_issuers(
            &fresh_extent,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );

    // Negative 4: wrapper that never calls a validated `View` boundary rejects.
    let mut no_view_call = module.clone();
    no_view_call.machines[1].blocks[0].operations.clear();
    assert!(
        function_field::check_table_issuers(
            &no_view_call,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );

    // Negative 5: `resolve_function_field` on `AccessView` rejects width mismatch
    // (32-bit UART slot vs 64-bit pointer), missing `TerminalAccessViewPlan`,
    // and non-readable (write-only) fields.
    let width_err = resolve_function_field(&module, &op_boundary, &evaluated).unwrap_err();
    assert!(
        width_err.contains("no single native address representation"),
        "unexpected AccessView width error: {width_err}"
    );
    let mut missing_plan = module.clone();
    missing_plan.access.access_view_plans.clear();
    let plan_err = resolve_function_field(&missing_plan, &op_boundary, &evaluated).unwrap_err();
    assert!(
        plan_err.contains("lost its validated access plan"),
        "unexpected missing AccessView plan error: {plan_err}"
    );
    let mut write_only = module.clone();
    write_only.access.access_view_plans[0].fields[0].operations[0].kind =
        TerminalAccessorKind::Write;
    let ro_err = resolve_function_field(&write_only, &op_boundary, &evaluated).unwrap_err();
    assert!(
        ro_err.contains("not readable through the borrowed access view"),
        "unexpected non-readable AccessView field error: {ro_err}"
    );

    // Negative 6: missing projected Region::Backed on the erased region field rejects.
    let mut missing_region_backed = module.clone();
    missing_region_backed.machines[1]
        .contract
        .structural_parameters[0]
        .projected_qualifications
        .clear();
    assert!(
        function_field::check_table_issuers(
            &missing_region_backed,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );

    // Negative 7: projected Region::Backed without an admitted BackedRange domain rejects.
    let mut unsealed_backed_range = module.clone();
    unsealed_backed_range.machines[1]
        .contract
        .structural_parameters[0]
        .qualifications
        .clear();
    assert!(
        function_field::check_table_issuers(
            &unsealed_backed_range,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );

    // Negative 8: legacy direct `owns_linear_claim` Extent without a `Region` field rejects.
    let mut legacy_extent_module = module.clone();
    let legacy_carrier = legacy_extent_module
        .types
        .structural_types
        .iter_mut()
        .find(|record| record.id == extent_id)
        .unwrap();
    legacy_carrier.owns_linear_claim = true;
    if let StructuralTypeShape::Record { fields, .. } = &mut legacy_carrier.shape {
        fields.retain(|field| field.id != region_field_id);
    }
    legacy_extent_module
        .types
        .structural_domains
        .iter_mut()
        .find(|domain| domain.id == granted_domain_id)
        .unwrap()
        .carrier = extent_id;
    legacy_extent_module.machines[1]
        .contract
        .structural_parameters[0]
        .qualifications = vec![granted_domain_id, bs_extent_domain_id].into();
    legacy_extent_module.machines[1]
        .contract
        .structural_parameters[0]
        .projected_qualifications
        .clear();
    legacy_extent_module.interfaces.boundary_machines[1].structural_parameters[0].qualifications =
        vec![granted_domain_id].into();
    legacy_extent_module.interfaces.boundary_machines[1].structural_parameters[0]
        .projected_qualifications
        .clear();
    assert!(
        function_field::check_table_issuers(
            &legacy_extent_module,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );
}

#[test]
fn chained_function_field_table_provenance_admits_acyclic_chains_and_rejects_cycles_and_forgeries()
{
    use build_providers::plans::{
        BuildNativeBindingOrigin, EvaluatedBindingEvaluationDigest,
        EvaluatedBindingMaterializationDigest, EvaluatedBindingProducerClosureDigest,
        EvaluatedBindingReceipt, EvaluatedBindingUsage, EvaluatedForeignImport,
        EvaluatedFunctionField, EvaluatedNativeBinding, ServiceMethod, ServiceSchema,
    };
    use semantic_vocabulary::{
        BoundaryMachineId, BoundaryRequirementKind, DomainSemanticId, FieldInfoDescription,
        FunctionFieldBinding, IntegerType, ParameterDescription, PlaceId, ScalarType,
        StructuralDomainId, StructuralFieldId, StructuralTypeId,
    };
    use std::sync::Arc;
    use target::TargetProfile;
    use terminal_psi::{
        BoundaryCompletion, BoundaryDeclarationRole, BoundaryMachineDeclaration,
        BoundaryMachineResult, BoundaryParameterKind, BoundaryStructuralResultDeclaration,
        CheckedBoundaryCallable, CheckedBoundaryExecution, CheckedMachineDeclaration,
        NominalDeclarationIdentity, StructuralAccess, StructuralDomainDeclaration,
        StructuralEstablishmentRoute, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralParameterDeclaration, StructuralRecordStorage,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
        TerminalIdentityTableBuilder, TerminalModule,
    };

    let profile = TargetProfile::from_canonical_target_name("windows_x86_64").unwrap();
    let mut identities = TerminalIdentityTableBuilder::default();

    let entry_table_name = identities.intern("pkg::EntryTable");
    let entry_field_name = identities.intern("pkg::EntryTable::get_factory");
    let entry_domain_name = identities.intern("pkg::EntryTable::Live");

    let factory_table_name = identities.intern("pkg::FactoryTable");
    let factory_field_name = identities.intern("pkg::FactoryTable::create_plugin");
    let factory_domain_name = identities.intern("pkg::FactoryTable::Live");

    let plugin_table_name = identities.intern("pkg::PluginTable");
    let plugin_field_name = identities.intern("pkg::PluginTable::process");
    let plugin_domain_name = identities.intern("pkg::PluginTable::Live");

    let root_open_name = identities.intern("pkg::RootSource::open");
    let entry_get_factory_name = identities.intern("pkg::EntryOps::get_factory");
    let factory_create_plugin_name = identities.intern("pkg::FactoryOps::create_plugin");
    let plugin_process_name = identities.intern("pkg::PluginOps::process");

    let entry_type_text = "named(name(pkg::EntryTable))";
    let factory_type_text = "named(name(pkg::FactoryTable))";
    let plugin_type_text = "named(name(pkg::PluginTable))";
    let ref_entry_text = "ref(named(name(pkg::EntryTable)),region(owner(schema),ordinal(0)))";
    let ref_factory_text = "ref(named(name(pkg::FactoryTable)),region(owner(schema),ordinal(0)))";
    let ref_plugin_text = "ref(named(name(pkg::PluginTable)),region(owner(schema),ordinal(0)))";

    let entry_type_id_text = identities.intern(entry_type_text);
    let factory_type_id_text = identities.intern(factory_type_text);
    let plugin_type_id_text = identities.intern(plugin_type_text);
    let ref_entry_id_text = identities.intern(ref_entry_text);
    let ref_factory_id_text = identities.intern(ref_factory_text);
    let ref_plugin_id_text = identities.intern(ref_plugin_text);
    let unit_type_text = identities.intern("unit");

    let entry_table_id = StructuralTypeId::new(1).unwrap();
    let factory_table_id = StructuralTypeId::new(2).unwrap();
    let plugin_table_id = StructuralTypeId::new(3).unwrap();

    let entry_domain_id = StructuralDomainId::new(1).unwrap();
    let factory_domain_id = StructuralDomainId::new(2).unwrap();
    let plugin_domain_id = StructuralDomainId::new(3).unwrap();

    let root_open_boundary_id = BoundaryMachineId::new(1).unwrap();
    let entry_get_factory_boundary_id = BoundaryMachineId::new(2).unwrap();
    let factory_create_plugin_boundary_id = BoundaryMachineId::new(3).unwrap();
    let plugin_process_boundary_id = BoundaryMachineId::new(4).unwrap();

    let make_record = |id: StructuralTypeId,
                       type_name: TerminalIdentityIndex,
                       field_id: u64,
                       field_name: TerminalIdentityIndex| {
        StructuralTypeDeclaration {
            declaration_identity: type_name,
            quotient_carrier: None,
            id,
            identity: type_name,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: field_name,
                    inline_carrier: None,
                    id: StructuralFieldId::new(field_id).unwrap(),
                    identity: field_name,
                    relevance: terminal_psi::BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                        IntegerType::address(64).unwrap(),
                    )),
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        }
    };

    let make_domain = |id: StructuralDomainId,
                       domain_name: TerminalIdentityIndex,
                       carrier: StructuralTypeId,
                       subject: TerminalIdentityIndex,
                       issuer: TerminalIdentityIndex| {
        StructuralDomainDeclaration {
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: None,
            id,
            semantic_domain: DomainSemanticId::new(id.get()).unwrap(),
            identity: domain_name,
            carrier,
            subject_identity: subject,
            content_projection: None,
            byte_predicate: None,
            establishment_routes: Some(vec![StructuralEstablishmentRoute::BoundaryRequirement {
                declaration: NominalDeclarationIdentity::new(issuer),
                requirement_identity: issuer,
            }]),
            access_policy: None,
        }
    };

    let make_schema = |trait_name: &str,
                       method_name: &str,
                       req_text: &str,
                       param_types: &[&str],
                       result_text: Option<&str>| {
        let mut surface = build_providers::plans::ServiceSurface::default();
        let trait_id = surface.identities.intern(trait_name);
        let req_id = surface.identities.intern(req_text);
        let param_ids = param_types
            .iter()
            .map(|ty| surface.identities.intern(ty))
            .collect::<Vec<_>>();
        let result_id = result_text
            .map(|ty| surface.identities.intern(ty))
            .unwrap_or_default();
        surface.trait_name = trait_id;
        surface.methods.push(ServiceMethod {
            name: method_name.into(),
            requirement_owner: trait_name.into(),
            requirement_identity: req_id,
            parameter_count: param_types.len(),
            parameter_type_identities: param_ids,
            has_result: result_text.is_some(),
            result_type_identity: result_id,
            declared_type_signature: service_surface::declared_type_signature(
                param_types.iter().copied(),
                result_text.unwrap_or("unit"),
            )
            .unwrap(),
            terminates_guarantee: true,
            ..Default::default()
        });
        let schema = ServiceSchema::from_declaration(Arc::new(surface));
        Arc::new(schema)
    };

    let root_schema = make_schema(
        "pkg::RootSource",
        "open",
        "pkg::RootSource::open",
        &[],
        Some(entry_type_text),
    );
    let entry_schema = make_schema(
        "pkg::EntryOps",
        "get_factory",
        "pkg::EntryOps::get_factory",
        &[ref_entry_text],
        Some(factory_type_text),
    );
    let factory_schema = make_schema(
        "pkg::FactoryOps",
        "create_plugin",
        "pkg::FactoryOps::create_plugin",
        &[ref_factory_text],
        Some(plugin_type_text),
    );
    let plugin_schema = make_schema(
        "pkg::PluginOps",
        "process",
        "pkg::PluginOps::process",
        &[ref_plugin_text],
        None,
    );

    let make_boundary = |id: BoundaryMachineId,
                         name: TerminalIdentityIndex,
                         schema: &ServiceSchema,
                         table_param: Option<(
        StructuralTypeId,
        StructuralDomainId,
        TerminalIdentityIndex,
    )>,
                         result_info: Option<(
        StructuralTypeId,
        StructuralDomainId,
        TerminalIdentityIndex,
    )>| {
        let mut structural_parameters = Vec::new();
        let mut parameter_order = Vec::new();
        let mut parameter_types = Vec::new();
        if let Some((table_ty, table_dom, param_type_text)) = table_param {
            structural_parameters.push(StructuralParameterDeclaration {
                place: PlaceId::new(1).unwrap(),
                position: 0,
                structural_type: table_ty,
                access: StructuralAccess::SharedBorrow,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: vec![table_dom].into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            });
            parameter_order.push(BoundaryParameterKind::Structural);
            parameter_types.push(param_type_text);
        }
        let (result, result_type) = match result_info {
            Some((res_ty, res_dom, res_type_text)) => (
                BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
                    structural_type: res_ty,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: vec![res_dom],
                    projected_qualifications: Vec::new(),
                }),
                res_type_text,
            ),
            None => (BoundaryMachineResult::Unit, unit_type_text),
        };
        BoundaryMachineDeclaration {
            id,
            declaration: Some(CheckedBoundaryCallable {
                source: CheckedMachineDeclaration {
                    crypto_round: None,
                    machine: NominalDeclarationIdentity::new(name),
                    state: NominalDeclarationIdentity::new(name),
                    semantic_declaration: name,
                    parameter_types,
                    callable: name,
                    result_type,
                    contract: [1; 32],
                    published_may_suspend: false,
                    published_may_block: false,
                    specialization: None,
                },
                service_declaration: schema.declaration.declaration_commitment(),
                execution: CheckedBoundaryExecution::Provider,
                method_arguments: Vec::new(),
                operational_dependencies: None,
            }),
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Trait,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: true,
            identity: name,
            owner: NominalDeclarationIdentity::new(name),
            attachment: None,
            parameter_order,
            scalar_parameters: Vec::new(),
            scalar_secret_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters,
            result,
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        }
    };

    let make_receipt =
        |ids: &mut TerminalIdentityTableBuilder,
         requirement: &str,
         locator_digest: target::ForeignLocatorIdentityDigest| {
            let req_id = ids.intern(requirement);
            EvaluatedBindingReceipt::from_evaluation(
                semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]),
                "Build::build",
                ids,
                EvaluatedBindingProducerClosureDigest::from_bytes([2; 32]).unwrap(),
                1,
                EvaluatedBindingUsage::from_evaluator(1, 1, 1, 100, 0, 0, 1, 0, 1, 0).unwrap(),
                EvaluatedBindingEvaluationDigest::from_bytes([3; 32]).unwrap(),
                1,
                EvaluatedBindingMaterializationDigest::from_bytes([4; 32]).unwrap(),
                locator_digest,
            )
            .unwrap()
            .with_build_origin(
                BuildNativeBindingOrigin {
                    requirement_identity: req_id,
                    source_occurrence_digest: [5; 32],
                    terminal_code: terminal_psi::TerminalPsiIdentity {
                        vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                        program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([6; 32]),
                    },
                    work_schedule: 1,
                    storage_schedule: 1,
                    observation_digest: [7; 32],
                },
                ids.as_table(),
            )
            .unwrap()
        };

    let make_ff_binding = |ids: &mut TerminalIdentityTableBuilder,
                           req: &str,
                           owner: &str,
                           member: &str,
                           field_short: &str| {
        let selector = FunctionFieldBinding {
            table: ParameterDescription {
                requirement_identity: req.as_bytes().to_vec(),
                requirement_application: req.as_bytes().to_vec(),
                parameter_identity: b"table".to_vec(),
                qualified_type: format!("@{owner}").into_bytes(),
                declaration_position: 0,
                source_revision: b"rev".to_vec(),
            },
            field: FieldInfoDescription {
                owner_identity: owner.as_bytes().to_vec(),
                owner_application: owner.as_bytes().to_vec(),
                member_identity: member.as_bytes().to_vec(),
                case_identity: Vec::new(),
                name: field_short.as_bytes().to_vec(),
                qualified_type: b"address".to_vec(),
                declaration_position: 0,
                has_stable_number: false,
                is_erased: false,
                stable_number: 0,
                source_revision: b"rev".to_vec(),
            },
        };
        let digest = EvaluatedFunctionField::identity_for(profile, &selector);
        let receipt = make_receipt(ids, req, digest);
        EvaluatedFunctionField::from_retained_evidence(profile, Box::new(selector), receipt)
            .unwrap()
    };

    let mut binding_ids = TerminalIdentityTableBuilder::default();
    let root_locator = target::normalize_foreign_locator(
        target::ForeignLocatorCandidate::PeByName {
            library: b"plugin.dll".to_vec(),
            export: b"open_entry".to_vec(),
        },
        profile,
    )
    .unwrap();
    let root_import = EvaluatedForeignImport::from_retained_evidence(
        root_locator.clone(),
        make_receipt(
            &mut binding_ids,
            "pkg::RootSource::open",
            root_locator.identity_digest(),
        ),
    )
    .unwrap();
    let entry_ff = make_ff_binding(
        &mut binding_ids,
        "pkg::EntryOps::get_factory",
        "pkg::EntryTable",
        "pkg::EntryTable::get_factory",
        "get_factory",
    );
    let factory_ff = make_ff_binding(
        &mut binding_ids,
        "pkg::FactoryOps::create_plugin",
        "pkg::FactoryTable",
        "pkg::FactoryTable::create_plugin",
        "create_plugin",
    );
    let plugin_ff = make_ff_binding(
        &mut binding_ids,
        "pkg::PluginOps::process",
        "pkg::PluginTable",
        "pkg::PluginTable::process",
        "process",
    );
    let binding_ids = Arc::new(binding_ids.build());

    let root_boundary = make_boundary(
        root_open_boundary_id,
        root_open_name,
        &root_schema,
        None,
        Some((entry_table_id, entry_domain_id, entry_type_id_text)),
    );
    let entry_boundary = make_boundary(
        entry_get_factory_boundary_id,
        entry_get_factory_name,
        &entry_schema,
        Some((entry_table_id, entry_domain_id, ref_entry_id_text)),
        Some((factory_table_id, factory_domain_id, factory_type_id_text)),
    );
    let factory_boundary = make_boundary(
        factory_create_plugin_boundary_id,
        factory_create_plugin_name,
        &factory_schema,
        Some((factory_table_id, factory_domain_id, ref_factory_id_text)),
        Some((plugin_table_id, plugin_domain_id, plugin_type_id_text)),
    );
    let plugin_boundary = make_boundary(
        plugin_process_boundary_id,
        plugin_process_name,
        &plugin_schema,
        Some((plugin_table_id, plugin_domain_id, ref_plugin_id_text)),
        None,
    );

    let mut module = TerminalModule::declarations();
    module.identities = identities.build();
    module.types.structural_types = vec![
        make_record(entry_table_id, entry_table_name, 1, entry_field_name),
        make_record(factory_table_id, factory_table_name, 2, factory_field_name),
        make_record(plugin_table_id, plugin_table_name, 3, plugin_field_name),
    ];
    module.types.structural_domains = vec![
        make_domain(
            entry_domain_id,
            entry_domain_name,
            entry_table_id,
            entry_table_name,
            root_open_name,
        ),
        make_domain(
            factory_domain_id,
            factory_domain_name,
            factory_table_id,
            factory_table_name,
            entry_get_factory_name,
        ),
        make_domain(
            plugin_domain_id,
            plugin_domain_name,
            plugin_table_id,
            plugin_table_name,
            factory_create_plugin_name,
        ),
    ];
    module.interfaces.boundary_machines = vec![
        root_boundary,
        entry_boundary,
        factory_boundary,
        plugin_boundary.clone(),
    ];

    let full_retained = RetainedNativeBindings {
        identities: Arc::clone(&binding_ids),
        rows: Arc::from(vec![
            RetainedNativeBinding {
                boundary: root_open_boundary_id,
                binding: EvaluatedNativeBinding::Import(root_import),
                schema: Arc::clone(&root_schema),
            },
            RetainedNativeBinding {
                boundary: entry_get_factory_boundary_id,
                binding: EvaluatedNativeBinding::FunctionField(entry_ff.clone()),
                schema: Arc::clone(&entry_schema),
            },
            RetainedNativeBinding {
                boundary: factory_create_plugin_boundary_id,
                binding: EvaluatedNativeBinding::FunctionField(factory_ff.clone()),
                schema: Arc::clone(&factory_schema),
            },
            RetainedNativeBinding {
                boundary: plugin_process_boundary_id,
                binding: EvaluatedNativeBinding::FunctionField(plugin_ff.clone()),
                schema: Arc::clone(&plugin_schema),
            },
        ]),
        entry_table_suppliers: Arc::from([]),
    };

    // Positive: 3-hop chain DllImport -> EntryTable -> FactoryTable -> PluginTable passes.
    function_field::check_table_issuers(
        &module,
        &plugin_boundary,
        &plugin_ff,
        &full_retained,
        profile,
    )
    .expect("acyclic 3-hop FunctionFieldBinding provenance chain must succeed");

    // Negative 1: dropping the root DllImport row leaves the chain unrooted and must reject.
    let unrooted_retained = RetainedNativeBindings {
        identities: Arc::clone(&binding_ids),
        rows: Arc::from(full_retained.rows[1..].to_vec()),
        entry_table_suppliers: Arc::from([]),
    };
    assert!(
        function_field::check_table_issuers(
            &module,
            &plugin_boundary,
            &plugin_ff,
            &unrooted_retained,
            profile,
        )
        .is_err(),
        "unrooted FunctionFieldBinding chain must reject"
    );

    // Negative 2: 2-node provenance cycle (EntryTable::Live <-> PluginTable::Live) fails closed.
    let mut cyclic_module = module.clone();
    cyclic_module.types.structural_domains[0].establishment_routes =
        Some(vec![StructuralEstablishmentRoute::BoundaryRequirement {
            declaration: NominalDeclarationIdentity::new(factory_create_plugin_name),
            requirement_identity: factory_create_plugin_name,
        }]);
    // Have FactoryOps::create_plugin also qualify EntryTable::Live so the route matches.
    if let BoundaryMachineResult::Structural(output) =
        &mut cyclic_module.interfaces.boundary_machines[2].result
    {
        output.qualifications.push(entry_domain_id);
    }
    assert!(
        function_field::check_table_issuers(
            &cyclic_module,
            &plugin_boundary,
            &plugin_ff,
            &unrooted_retained,
            profile,
        )
        .is_err(),
        "cyclic FunctionFieldBinding provenance chain must reject without looping"
    );

    // Negative 3: unsealed intermediate table (no domain qualification on EntryOps::get_factory's
    // table formal) breaks the chain and rejects downstream PluginOps::process.
    let mut forged_intermediate = module.clone();
    forged_intermediate.interfaces.boundary_machines[1].structural_parameters[0]
        .qualifications
        .clear();
    assert!(
        function_field::check_table_issuers(
            &forged_intermediate,
            &plugin_boundary,
            &plugin_ff,
            &full_retained,
            profile,
        )
        .is_err(),
        "forged intermediate FunctionFieldBinding table must reject downstream chain"
    );
}
