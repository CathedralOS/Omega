// Unit tests for native binding receipt validation, declared-type signatures,
// calling-plan geometry, opaque representation custody, and entry table provenance.

mod provenance;

use super::*;
use build_providers::plans::*;

#[test]
fn native_declared_types_accept_i32_and_reject_a_different_type() {
    let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let i32_type = identities.intern("compiler-type(atom(i32))");
    let i64_type = identities.intern("compiler-type(atom(i64))");
    let mut surface_types = ProviderIdentityTable::default();
    let i32_surface = surface_types.intern("i32");
    let method = ServiceMethod {
        parameter_count: 1,
        parameter_type_identities: vec![i32_surface],
        has_result: true,
        result_type_identity: i32_surface,
        declared_type_signature: service_surface::declared_type_signature(
            ["compiler-type(atom(i32))"].into_iter(),
            "compiler-type(atom(i32))",
        )
        .unwrap(),
        ..Default::default()
    };
    let result = terminal_psi::BoundaryMachineResult::Scalar(
        semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 32)
                .unwrap(),
        )
        .into(),
    );
    validate_native_declared_types(
        &method,
        &[i32_type],
        i32_type,
        &result,
        identities.as_table(),
    )
    .unwrap();
    for (parameters, result_type) in [(vec![i64_type], i32_type), (vec![i32_type], i64_type)] {
        assert!(
            validate_native_declared_types(
                &method,
                &parameters,
                result_type,
                &result,
                identities.as_table()
            )
            .unwrap_err()
            .contains("declared types differ")
        );
    }
}

#[test]
fn native_declared_types_reject_changed_input_lifetime_relations() {
    let left = "ref-mut(compiler-type(atom(i64)),region(owner(schema),ordinal(0)))";
    let right = "ref-mut(compiler-type(atom(i64)),region(owner(schema),ordinal(1)))";
    let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let first = identities.intern(left);
    let second = identities.intern(right);
    let unit = identities.intern("unit");
    let mut surface_types = ProviderIdentityTable::default();
    let left_surface = surface_types.intern(left);
    let right_surface = surface_types.intern(right);
    let method = ServiceMethod {
        parameter_count: 2,
        parameter_type_identities: vec![left_surface, right_surface],
        declared_type_signature: service_surface::declared_type_signature(
            [left, right].into_iter(),
            "unit",
        )
        .unwrap(),
        ..Default::default()
    };
    let result = terminal_psi::BoundaryMachineResult::Unit;
    validate_native_declared_types(
        &method,
        &[first, second],
        unit,
        &result,
        identities.as_table(),
    )
    .unwrap();
    for changed in [[first, first], [second, first]] {
        let error =
            validate_native_declared_types(&method, &changed, unit, &result, identities.as_table())
                .unwrap_err();
        assert!(error.contains("declared types differ"), "{error}");
    }
}

#[test]
fn native_omitted_unit_result_retains_its_declared_type() {
    let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let unit = identities.intern("unit");
    let scalar = identities.intern("compiler-type(atom(i32))");
    let method = ServiceMethod {
        declared_type_signature: service_surface::declared_type_signature(
            std::iter::empty::<&str>(),
            "unit",
        )
        .unwrap(),
        ..Default::default()
    };
    validate_native_declared_types(
        &method,
        &[],
        unit,
        &terminal_psi::BoundaryMachineResult::Unit,
        identities.as_table(),
    )
    .unwrap();
    assert!(
        validate_native_declared_types(
            &method,
            &[],
            scalar,
            &terminal_psi::BoundaryMachineResult::Unit,
            identities.as_table()
        )
        .unwrap_err()
        .contains("declared types differ")
    );
    let structural = terminal_psi::BoundaryMachineResult::Structural(
        terminal_psi::BoundaryStructuralResultDeclaration {
            structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        },
    );
    assert!(
        validate_native_declared_types(&method, &[], unit, &structural, identities.as_table())
            .unwrap_err()
            .contains("omitted result must retain exact Unit")
    );
}

#[test]
fn a_foreign_scalar_reference_crosses_as_its_address_alone() {
    use calling_conventions::{BoundaryValueClass, BoundaryValueShape, ValueShape};
    let reference = |byte_size| BoundaryValueShape {
        class: BoundaryValueClass::Reference,
        byte_size,
        alignment: 8,
    };
    let i32_cell = terminal_psi::StructuralTypeShape::PrimitiveScalar(
        semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 32)
                .unwrap(),
        ),
    );
    let descriptor = || Ok(ValueShape::integer(16, 8));
    assert!(foreign_reference_matches(&reference(8), Some(&i32_cell), descriptor).unwrap());
    // The in-program descriptor itself is not what the foreign side passes.
    assert!(!foreign_reference_matches(&reference(16), Some(&i32_cell), descriptor).unwrap());
    // Any other referent keeps its canonical shape.
    let pointer = || Ok(ValueShape::integer(8, 8));
    assert!(foreign_reference_matches(&reference(8), None, pointer).unwrap());
    assert!(!foreign_reference_matches(&reference(8), None, descriptor).unwrap());
}

#[test]
fn native_calling_placements_must_match_the_declared_value_width() {
    use calling_conventions::{
        BoundaryCallingApplication, BoundarySignatureGeometry, BoundaryValueClass,
        BoundaryValueShape, CallSignature, CallingPolicy, ValueClass, ValueShape,
    };
    let plan_for = |bytes: u16| {
        calling_conventions::evaluate_ordinary_boundary_entry_plan(
            CallingPolicy::MicrosoftX64,
            &CallSignature {
                parameters: Vec::new(),
                result: Some(ValueShape {
                    class: ValueClass::Integer,
                    byte_size: u32::from(bytes),
                    alignment: bytes,
                }),
            },
        )
        .unwrap()
    };
    let mut application = BoundaryCallingApplication {
        abi: semantic_vocabulary::CallingAbiIdentity {
            requirement_identity: "package::Raw::number".into(),
            declaring_application: "package::Raw".into(),
            operands: Vec::new(),
        },
        calling_owner_application: None,
        requirement_identity: "package::Raw::number".into(),
        target: target::NativeTarget::windows_x64(),
        report_fingerprint: 1,
        commitment: [0; 32],
        plan: plan_for(4),
        dispatch_only_formal: None,
        signature: BoundarySignatureGeometry {
            shapes: vec![BoundaryValueShape {
                class: BoundaryValueClass::Integer,
                byte_size: 4,
                alignment: 4,
            }],
            fields: Vec::new(),
            parameters: Vec::new(),
            result: Some(0),
            native_parameters: Default::default(),
            native_parameter_rows: Default::default(),
            callback_layouts: Default::default(),
            callback_layout_rows: Default::default(),
            callback_bindings: Default::default(),
            callback_binding_rows: Default::default(),
        },
        opaque_applications: Vec::new(),
        callback_context: Default::default(),
        callback_context_closed: false,
    };
    application.commitment = application.recomputed_commitment().unwrap();
    validate_native_calling_plan(&application).unwrap();

    // This is a valid 64-bit plan, with an honestly recomputed commitment,
    // but the requirement still returns a 32-bit value.
    application.plan = plan_for(8);
    application.commitment = application.recomputed_commitment().unwrap();
    let error = validate_native_calling_plan(&application).unwrap_err();
    assert!(error.contains("boundary calling plan"), "{error}");
}

fn evaluated(with_origin: bool) -> (EvaluatedNativeBinding, TerminalIdentityTable) {
    let mut identities = TerminalIdentityTableBuilder::default();
    let requirement = identities.intern("Raw::number()->u64");
    let receipt = EvaluatedBindingReceipt::from_evaluation(
        semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]),
        "Build::build",
        &mut identities,
        EvaluatedBindingProducerClosureDigest::from_bytes([2; 32]).unwrap(),
        1,
        EvaluatedBindingUsage::from_evaluator(1, 1, 1, 100, 0, 0, 1, 0, 1, 0).unwrap(),
        EvaluatedBindingEvaluationDigest::from_bytes([3; 32]).unwrap(),
        1,
        EvaluatedBindingMaterializationDigest::from_bytes([4; 32]).unwrap(),
        evaluated_syscall_identity_digest(target::TargetProfile::LinuxX64, 39),
    )
    .unwrap();
    let receipt = if with_origin {
        receipt
            .with_build_origin(
                BuildNativeBindingOrigin {
                    requirement_identity: requirement,
                    source_occurrence_digest: [5; 32],
                    terminal_code: terminal_psi::TerminalPsiIdentity {
                        vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                        program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([6; 32]),
                    },
                    work_schedule: 1,
                    storage_schedule: 1,
                    observation_digest: [7; 32],
                },
                identities.as_table(),
            )
            .unwrap()
    } else {
        receipt
    };
    (
        EvaluatedNativeBinding::Syscall(
            EvaluatedForeignSyscall::from_retained_evidence(
                target::TargetProfile::LinuxX64,
                39,
                receipt,
            )
            .unwrap(),
        ),
        identities.build(),
    )
}

#[test]
fn retained_native_receipts_require_the_original_build_occurrence() {
    let (binding, identities) = evaluated(true);
    validate_receipt(&binding, &identities).unwrap();
    let (unowned, identities) = evaluated(false);
    assert!(
        validate_receipt(&unowned, &identities)
            .unwrap_err()
            .contains("completed Build occurrence")
    );
}

#[test]
fn native_roster_keeps_one_shared_identity_table_and_rejects_competing_rows() {
    let (binding, identities) = evaluated(true);
    let schema = ServiceSchema::default();
    let input = NativeBindingInput {
        boundary: BoundaryMachineId::new(1).unwrap(),
        binding: &binding,
        identities: &identities,
        schema: &schema,
    };
    let retained = RetainedNativeBindings::retain(&[input]).unwrap();
    validate_receipt(&retained.rows[0].binding, &retained.identities).unwrap();
    assert_eq!(
        retained.rows[0].binding.receipt().identity_digest(),
        binding.receipt().identity_digest()
    );
    assert!(
        RetainedNativeBindings::retain(&[input, input])
            .unwrap_err()
            .contains("repeat")
    );
}

#[test]
fn native_schema_cannot_change_declared_reach_or_claims() {
    let mut declaration = ServiceSurface::default();
    declaration.trait_name = declaration.identities.intern("Raw");
    declaration.methods.push(ServiceMethod {
        name: "number".into(),
        requirement_owner: "Raw".into(),
        requirement_identity: declaration.identities.intern("Raw::number()->u64"),
        ..Default::default()
    });
    let original = ServiceSchema::from_declaration(Arc::new(declaration));
    let checked = original.declaration.declaration_commitment();
    validate_schema_declaration(&original, checked).unwrap();
    for change in [0, 1, 2, 3] {
        let mut changed = original.clone();
        let method = &mut Arc::make_mut(&mut changed.declaration).methods[0];
        match change {
            0 => method.service_reach.push("ProcessExit".into()),
            1 => method.synchronous_invocations.push(
                service_surface::ServiceSynchronousInvocation::Service("Raw::callback".into()),
            ),
            2 => method.result_claims.push(ServiceResultClaim {
                domain: "Granted".into(),
                effective_carry: Default::default(),
            }),
            _ => method.declared_type_signature[0] ^= 1,
        }
        assert!(validate_schema_declaration(&changed, checked).is_err());
    }
}

#[test]
fn specialized_native_declared_types_check_template_roster_and_signature() {
    let mut surface = ServiceSurface::default();
    let u64_template = surface.identities.intern("u64");
    let array_template = surface.identities.intern("@[u8; $T0]");
    let mut method = ServiceMethod {
        parameter_count: 2,
        parameter_type_identities: vec![u64_template, array_template],
        has_result: true,
        result_type_identity: u64_template,
        declared_type_signature: service_surface::declared_type_signature(
            ["u64", "@[u8; $T0]"].into_iter(),
            "u64",
        )
        .unwrap(),
        ..Default::default()
    };
    let schema = ServiceSchema::from_declaration(Arc::new(surface));
    let mut identities = TerminalIdentityTableBuilder::default();
    let u64_applied = identities.intern("u64");
    let array_applied = identities.intern("@[u8; 16]");
    let result = terminal_psi::BoundaryMachineResult::Scalar(
        semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        )
        .into(),
    );
    validate_specialized_native_declared_types(
        &schema,
        &method,
        &[u64_applied, array_applied],
        u64_applied,
        &result,
        identities.as_table(),
    )
    .unwrap();
    // Zero signature must be rejected.
    method.declared_type_signature = [0; 32];
    assert!(
        validate_specialized_native_declared_types(
            &schema,
            &method,
            &[u64_applied, array_applied],
            u64_applied,
            &result,
            identities.as_table(),
        )
        .unwrap_err()
        .contains("authenticated service signature")
    );
    // Parameter count mismatch must be rejected.
    method.declared_type_signature = [1; 32];
    assert!(
        validate_specialized_native_declared_types(
            &schema,
            &method,
            &[u64_applied],
            u64_applied,
            &result,
            identities.as_table(),
        )
        .unwrap_err()
        .contains("parameter roster")
    );
}

#[test]
fn native_geometry_admits_selected_opaque_by_value_and_rejects_drift() {
    use application_identity::opaque_representations::{
        OpaqueRepresentationApplicationOrigin, OpaqueRepresentationCopyDisposition,
        OpaqueRepresentationLifecycleDisposition, SelectedOpaqueApplication,
    };
    use calling_conventions::{
        BoundaryCallingApplication, BoundaryOpaqueApplication, BoundarySignatureGeometry,
        CallSignature, CallingPolicy, ValueShape,
    };
    use semantic_vocabulary::{
        BoundaryCompletion, BoundaryMachineId, BoundaryRequirementKind, IntegerSign, IntegerType,
        PlaceId, ScalarType, StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        BoundaryParameterKind, BoundaryStructuralResultDeclaration, NominalDeclarationIdentity,
        StructuralAccess, StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralParameterDeclaration, StructuralRecordStorage, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityIndex, TerminalIdentityTableBuilder, TerminalModule,
        TerminalOpaqueRepresentation,
    };

    let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let word_id = StructuralTypeId::new(1).unwrap();
    let opaque_id = StructuralTypeId::new(2).unwrap();
    let box_id = StructuralTypeId::new(3).unwrap();
    let field_id = StructuralFieldId::new(1).unwrap();

    let mut identities = TerminalIdentityTableBuilder::default();
    let word_name = identities.intern("pkg::AddressWord");
    let opaque_name = identities.intern("pkg::InternetAddress");
    let box_name = identities.intern("pkg::AddressBox");
    let field_name = identities.intern("address");
    let box_field_name = identities.intern("value");
    let boundary_name = identities.intern("pkg::AddressParts::round_trip");

    let selected_app = SelectedOpaqueApplication {
        opaque_identity: "pkg::InternetAddress".into(),
        carrier_identity: "pkg::AddressWord".into(),
        conformance_identity: "pkg::AddressRepresentation".into(),
        application_report_fingerprint: 0x1234_5678,
        conformance_application_commitment: [0x11; 32],
        identity_encoding: vec![1, 2, 3],
        schema_version: 1,
        origin: OpaqueRepresentationApplicationOrigin::NamedConformance,
        lifecycle: OpaqueRepresentationLifecycleDisposition::Inert,
        copy_disposition: OpaqueRepresentationCopyDisposition::PlacementOnly,
        selected_application_commitment: [0x22; 32],
    };

    let make_field = |identity, field_type| StructuralFieldDeclaration {
        declaration_identity: TerminalIdentityIndex::default(),
        inline_carrier: None,
        id: field_id,
        identity,
        relevance: Default::default(),
        field_type,
        storage: None,
    };
    let make_type = |id, identity, multiplicity, shape| StructuralTypeDeclaration {
        declaration_identity: TerminalIdentityIndex::default(),
        quotient_carrier: None,
        id,
        identity,
        owns_linear_claim: false,
        multiplicity,
        no_code_affine_cleanup: false,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
        requires: Vec::new(),
    };

    let mut module = TerminalModule::declarations();
    module.identities = identities.build();
    module.types.structural_types = vec![
        make_type(
            word_id,
            word_name,
            StructuralMultiplicity::Unrestricted,
            StructuralTypeShape::Record {
                fields: vec![make_field(
                    field_name,
                    StructuralFieldType::Scalar(u32_scalar),
                )],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        make_type(
            opaque_id,
            opaque_name,
            StructuralMultiplicity::Affine,
            StructuralTypeShape::Opaque,
        ),
        make_type(
            box_id,
            box_name,
            StructuralMultiplicity::Affine,
            StructuralTypeShape::Record {
                fields: vec![make_field(
                    box_field_name,
                    StructuralFieldType::Structural(opaque_id),
                )],
                storage: StructuralRecordStorage::Packed,
            },
        ),
    ];
    module.types.opaque_representations = vec![TerminalOpaqueRepresentation {
        opaque: opaque_id,
        carrier: word_id,
        opaque_storage_identity: opaque_name,
        carrier_storage_identity: word_name,
        application: selected_app.clone(),
    }];

    let profile = target::TargetProfile::WindowsX64;
    let extents = |id| {
        Err(terminal_semantics::StorageGeometryError::UnresolvedExtent(
            id,
        ))
    };
    let mut recipes =
        crate::layout::TerminalBoundaryRecipes::new(&module, profile.target_name(), &extents);
    let parameter_recipe = recipes.value(box_id).unwrap();
    let result_recipe = recipes.value(opaque_id).unwrap();
    let mut values = crate::layout::BoundaryValueLayout::new(
        crate::layout::LayoutTarget::for_profile(profile).unwrap(),
    );
    let (_, parameter_root) = values
        .value_type(recipes.recipes(), parameter_recipe)
        .unwrap();
    let (_, result_root) = values.value_type(recipes.recipes(), result_recipe).unwrap();
    let (shapes, fields, occurrences) = values.into_parts();
    assert_eq!(occurrences.len(), 2);

    let plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
        CallingPolicy::MicrosoftX64,
        &CallSignature {
            parameters: vec![ValueShape::integer(4, 4)],
            result: Some(ValueShape::integer(4, 4)),
        },
    )
    .unwrap();
    let opaque_applications = occurrences
        .iter()
        .map(|occ| BoundaryOpaqueApplication {
            shape_root: occ.shape_root,
            application_report_fingerprint: selected_app.application_report_fingerprint,
            selected_application_commitment: selected_app.selected_application_commitment,
            conformance_application_commitment: selected_app.conformance_application_commitment,
            representation_schema_version: selected_app.schema_version,
            checked_semantic_copy: false,
        })
        .collect::<Vec<_>>();

    let application = BoundaryCallingApplication {
        abi: semantic_vocabulary::CallingAbiIdentity {
            requirement_identity: "pkg::AddressParts::round_trip".into(),
            declaring_application: "pkg::AddressParts".into(),
            operands: Vec::new(),
        },
        calling_owner_application: None,
        requirement_identity: "pkg::AddressParts::round_trip".into(),
        target: profile.native_target(),
        report_fingerprint: 1,
        commitment: [0; 32],
        plan,
        dispatch_only_formal: None,
        signature: BoundarySignatureGeometry {
            shapes,
            fields,
            parameters: vec![parameter_root],
            result: Some(result_root),
            native_parameters: Default::default(),
            native_parameter_rows: Default::default(),
            callback_layouts: Default::default(),
            callback_layout_rows: Default::default(),
            callback_bindings: Default::default(),
            callback_binding_rows: Default::default(),
        },
        opaque_applications,
        callback_context: Default::default(),
        callback_context_closed: false,
    };

    let boundary = BoundaryMachineDeclaration {
        id: BoundaryMachineId::new(1).unwrap(),
        declaration: None,
        numeric_intrinsic: None,
        role: BoundaryDeclarationRole::Callable,
        kind: BoundaryRequirementKind::Trait,
        completion: BoundaryCompletion::NormalReturn,
        unconditional_termination: true,
        identity: boundary_name,
        owner: NominalDeclarationIdentity::new(boundary_name),
        attachment: None,
        parameter_order: vec![BoundaryParameterKind::Structural],
        scalar_parameters: Vec::new(),
        crash_routes: Vec::new(),
        structural_parameters: vec![StructuralParameterDeclaration {
            place: PlaceId::new(1).unwrap(),
            position: 0,
            structural_type: box_id,
            multiplicity: StructuralMultiplicity::Affine,
            access: StructuralAccess::Owned,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }],
        result: BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
            structural_type: opaque_id,
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        }),
        result_reference_regions: Vec::new(),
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
    };

    // Positive: nested opaque parameter (AddressBox) and direct opaque result pass.
    validate_native_geometry(&module, profile, &boundary, &application).unwrap();

    // Negative twin 1: missing opaque application row rejects.
    let mut missing = application.clone();
    missing.opaque_applications.pop();
    assert!(validate_native_geometry(&module, profile, &boundary, &missing).is_err());

    // Negative twin 2: drifted selected_application_commitment rejects.
    let mut drifted = application.clone();
    drifted.opaque_applications[0].selected_application_commitment[0] ^= 1;
    assert!(validate_native_geometry(&module, profile, &boundary, &drifted).is_err());

    // Negative twin 3: drifted copy disposition rejects.
    let mut copy_drift = application.clone();
    copy_drift.opaque_applications[1].checked_semantic_copy = true;
    assert!(validate_native_geometry(&module, profile, &boundary, &copy_drift).is_err());

    // Negative twin 4: duplicate opaque row masking the second occurrence rejects.
    let mut duplicate = application.clone();
    duplicate.opaque_applications[1] = duplicate.opaque_applications[0].clone();
    assert!(validate_native_geometry(&module, profile, &boundary, &duplicate).is_err());

    // Negative twin 5: unclosed opaque (missing representation selection) rejects.
    let mut unclosed = module.clone();
    unclosed.types.opaque_representations.clear();
    let error = validate_native_geometry(&unclosed, profile, &boundary, &application).unwrap_err();
    assert!(error.contains("selected representation"), "{error}");
}

#[test]
fn entry_table_provenance_admits_external_entries_and_rejects_unadmitted_routes() {
    use semantic_vocabulary::{
        BlockId, BoundaryCompletion, BoundaryMachineId, BoundaryRequirementKind, DomainSemanticId,
        FieldInfoDescription, FunctionFieldBinding, IntegerType, MachineId, ParameterDescription,
        PlaceId, ScalarType, StructuralDomainId, StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        BoundaryParameterKind, CheckedBoundaryCallable, CheckedBoundaryExecution,
        CheckedMachineDeclaration, MachineContract, NominalDeclarationIdentity,
        ProviderCandidateConformance, ProviderExportMember, ProviderRefinement, ProviderSignature,
        StructuralAccess, StructuralDomainAccessPlan, StructuralDomainDeclaration,
        StructuralEstablishmentRoute, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralParameterDeclaration, StructuralPathQualification,
        StructuralPathSegment, StructuralRecordStorage, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityIndex, TerminalIdentityTableBuilder, TerminalMachine,
        TerminalMachineResult, TerminalModule, TerminalProgramEntryContract,
        TerminalProviderExport, TerminalServiceSchema,
    };

    let profile = target::TargetProfile::LinuxX64;
    let table_id = StructuralTypeId::new(1).unwrap();
    let wrapper_id = StructuralTypeId::new(2).unwrap();
    let field_id = StructuralFieldId::new(1).unwrap();
    let wrapper_field_id = StructuralFieldId::new(2).unwrap();
    let domain_id = StructuralDomainId::new(1).unwrap();
    let semantic_domain = DomainSemanticId::new(1).unwrap();
    let op_boundary_id = BoundaryMachineId::new(1).unwrap();
    let export_boundary_id = BoundaryMachineId::new(2).unwrap();
    let adapter_boundary_id = BoundaryMachineId::new(3).unwrap();
    let handoff_boundary_id = BoundaryMachineId::new(4).unwrap();
    let entry_machine_id = MachineId::new(1).unwrap();
    let export_machine_id = MachineId::new(2).unwrap();
    let adapter_machine_id = MachineId::new(3).unwrap();
    let helper_machine_id = MachineId::new(4).unwrap();

    let mut identities = TerminalIdentityTableBuilder::default();
    let table_declaration = identities.intern("pkg::Protocol");
    let table_name = identities.intern("pkg::Protocol");
    let wrapper_name = identities.intern("pkg::Gate");
    let apply_field = identities.intern("pkg::Protocol::apply");
    let low_field = identities.intern("low");
    let domain_name = identities.intern("pkg::Protocol::Initialized");
    let op_name = identities.intern("pkg::Operation::apply");
    let export_trait = identities.intern("pkg::PluginEntry");
    let export_req = identities.intern("pkg::PluginEntry::run");
    let export_provider = identities.intern("pkg::PluginProvider");
    let export_machine_name = identities.intern("pkg::PluginProvider::run");
    let adapter_req = identities.intern("pkg::PhysicalEntry::enter");
    let adapter_machine_name = identities.intern("pkg::BootAdapter::enter");
    let handoff_req = identities.intern("pkg::HandoffEntry::enter");
    let entry_machine_name = identities.intern("pkg::main");
    let helper_machine_name = identities.intern("pkg::internal_helper");
    let unit_type = identities.intern("()");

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
                crash_routes: Vec::new(),
                structural_parameters,
                result: BoundaryMachineResult::Unit,
                result_reference_regions: Vec::new(),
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
    let make_candidate = |boundary: BoundaryMachineId,
                          req: TerminalIdentityIndex,
                          candidate: MachineId,
                          candidate_name: TerminalIdentityIndex| {
        ProviderCandidateConformance {
            boundary,
            requirement_identity: req,
            source_requirement_identity: req,
            declaration_application: TerminalIdentityIndex::default(),
            receiving_application: TerminalIdentityIndex::default(),
            receiving_region_arguments: Vec::new(),
            provider_declaration: NominalDeclarationIdentity::new(export_provider),
            provider_identity: export_provider,
            candidate,
            candidate_identity: candidate_name,
            source_candidate_identity: candidate_name,
            source_candidate_package_identity: None,
            signature: ProviderSignature {
                parameters: Vec::new(),
            },
            refinement: ProviderRefinement {
                positional_parameters: Vec::new(),
                required_domains: Vec::new(),
                realized_service_ceiling: Vec::new(),
            },
        }
    };

    let table_parameter = StructuralParameterDeclaration {
        place: PlaceId::new(1).unwrap(),
        position: 0,
        structural_type: table_id,
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::SharedBorrow,
        qualifications: vec![domain_id].into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    };
    let projected_gate_parameter = StructuralParameterDeclaration {
        place: PlaceId::new(1).unwrap(),
        position: 0,
        structural_type: wrapper_id,
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::SharedBorrow,
        qualifications: Vec::new().into(),
        projected_qualifications: vec![StructuralPathQualification {
            path: [StructuralPathSegment::Field(low_field)].into(),
            domain: domain_id,
        }]
        .into(),
        additional_input_qualifications: Vec::new().into(),
    };

    let selector = FunctionFieldBinding {
        table: ParameterDescription {
            requirement_identity: b"pkg::Operation::apply".to_vec(),
            requirement_application: b"pkg::Operation::apply".to_vec(),
            parameter_identity: b"table".to_vec(),
            qualified_type: b"@Protocol".to_vec(),
            declaration_position: 0,
            source_revision: b"rev".to_vec(),
        },
        field: FieldInfoDescription {
            owner_identity: b"pkg::Protocol".to_vec(),
            owner_application: b"pkg::Protocol".to_vec(),
            member_identity: b"pkg::Protocol::apply".to_vec(),
            case_identity: Vec::new(),
            name: b"apply".to_vec(),
            qualified_type: b"address".to_vec(),
            declaration_position: 0,
            has_stable_number: false,
            is_erased: false,
            stable_number: 0,
            source_revision: b"rev".to_vec(),
        },
    };
    let mut receipt_ids = TerminalIdentityTableBuilder::default();
    let req_id = receipt_ids.intern("pkg::Operation::apply");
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

    let root_node = schema_reflection::SchemaNodeHandle::from_index(1);
    let schema = schema_reflection::SemanticSchemaGraph::from_nodes(
        vec![
            schema_reflection::SchemaNode::Invalid,
            schema_reflection::SchemaNode::Declaration(schema_reflection::DeclarationDescription {
                owner_identity: "pkg::Protocol".into(),
                identity_is_hermetic: true,
                name: "Protocol".into(),
                shape: schema_reflection::SchemaShape::Empty,
                supply: "Ordinary".into(),
                multiplicity: "Unrestricted".into(),
                type_parameters: Vec::new(),
                lifetime_parameters: Vec::new(),
                parameter_references: Vec::new(),
                application_identity: Some("pkg::Protocol".into()),
                members: Vec::new(),
                retired_identities: Vec::new(),
            }),
        ],
        root_node,
        schema_reflection::SchemaQueryAuthority::OwningScope {
            requester_identity: "pkg::Protocol".into(),
        },
        Vec::new(),
    )
    .unwrap();
    let closed_plan = StructuralDomainAccessPlan {
        schema,
        issuance: Some(Vec::new()),
        readers: Vec::new(),
        writers: Vec::new(),
        consumers: Vec::new(),
        auto_cleanup: None,
        observations: Vec::new(),
        reach: Default::default(),
    };

    let mut base = TerminalModule::declarations();
    base.identities = identities.build();
    base.types.structural_types = vec![
        StructuralTypeDeclaration {
            declaration_identity: table_declaration,
            quotient_carrier: None,
            id: table_id,
            identity: table_name,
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
                    id: field_id,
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
            declaration_identity: wrapper_name,
            quotient_carrier: None,
            id: wrapper_id,
            identity: wrapper_name,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: low_field,
                    inline_carrier: None,
                    id: wrapper_field_id,
                    identity: low_field,
                    relevance: Default::default(),
                    field_type: StructuralFieldType::Structural(table_id),
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
    ];
    base.types.structural_domains = vec![StructuralDomainDeclaration {
        required_memberships: Some(Vec::new()),
        complete_predicate_theory: true,
        predicate: None,
        id: domain_id,
        semantic_domain,
        identity: domain_name,
        carrier: table_id,
        subject_identity: table_name,
        content_projection: None,
        byte_predicate: None,
        establishment_routes: Some(Vec::new()),
        access_policy: Some(closed_plan),
    }];
    let op_boundary = make_boundary(op_boundary_id, op_name, vec![table_parameter.clone()]);
    // The selector names formal zero. An empty signature has no such formal.
    let empty_boundary = make_boundary(op_boundary_id, op_name, Vec::new());
    assert_eq!(
        function_field::resolve_function_field(&base, &empty_boundary, &evaluated).unwrap_err(),
        "function table formal is outside the boundary signature"
    );
    base.interfaces.boundary_machines = vec![op_boundary.clone()];
    base.machines = vec![make_machine(
        helper_machine_id,
        helper_machine_name,
        vec![table_parameter.clone()],
    )];

    let empty_retained = RetainedNativeBindings::default();

    // Negative 1: an internal helper alone never establishes entry origin.
    assert!(
        function_field::check_table_issuers(
            &base,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );

    let make_surface = |trait_name: &str, requirement: Option<&str>| {
        let mut surface = ServiceSurface::default();
        let trait_id = surface.identities.intern(trait_name);
        surface.trait_name = trait_id;
        let mut req_ids = Vec::new();
        if let Some(req) = requirement {
            let req_id = surface.identities.intern(req);
            req_ids.push(req_id);
            surface.methods.push(ServiceMethod {
                name: "run".into(),
                requirement_owner: trait_name.into(),
                requirement_identity: req_id,
                ..Default::default()
            });
        }
        surface
            .receiver_applications
            .push(service_surface::ServiceReceiverApplication {
                application: trait_id,
                trait_name: trait_id,
                trait_package_identity: None,
                argument_identities: Vec::new(),
                lifetime_argument_identities: Vec::new(),
                requirement_identities: req_ids,
            });
        Arc::new(surface)
    };

    // Positive 1: physical entry contract recorded directly in `TerminalModule`.
    let mut physical = base.clone();
    physical.machines.push(make_machine(
        entry_machine_id,
        entry_machine_name,
        vec![table_parameter.clone()],
    ));
    physical
        .interfaces
        .service_schemas
        .push(TerminalServiceSchema {
            declaration: export_trait,
            application: export_trait,
            surface: make_surface("pkg::PluginEntry", None),
        });
    physical
        .interfaces
        .program_entry_contracts
        .push(TerminalProgramEntryContract {
            target: profile.target_name().into(),
            entry: entry_machine_id,
            schema_declaration: export_trait,
            schema_application: export_trait,
            physical_source_digest: [9; 32],
        });
    function_field::check_table_issuers(
        &physical,
        &op_boundary,
        &evaluated,
        &empty_retained,
        profile,
    )
    .unwrap();

    // Negative 2: missing access policy fails.
    let mut unrun = physical.clone();
    unrun.types.structural_domains[0].access_policy = None;
    assert!(
        function_field::check_table_issuers(
            &unrun,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );

    // Negative 3: unrestricted predicate domain (`establishment_routes: None`) rejects.
    let mut unrestricted = physical.clone();
    unrestricted.types.structural_domains[0].establishment_routes = None;
    assert!(
        function_field::check_table_issuers(
            &unrestricted,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );

    // Negative 4: ExactMachine route rejects even when an entry also carries the domain.
    let mut exact_route = physical.clone();
    exact_route.types.structural_domains[0].establishment_routes =
        Some(vec![StructuralEstablishmentRoute::ExactMachine {
            declaration: NominalDeclarationIdentity::new(entry_machine_name),
            machine_identity: entry_machine_name,
        }]);
    assert!(
        function_field::check_table_issuers(
            &exact_route,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );

    // Positive 2: provider export supplying the table via a projected field
    // (`Gate { low: Protocol in Initialized }`) passes.
    let mut exported_component = base.clone();
    exported_component
        .interfaces
        .service_schemas
        .push(TerminalServiceSchema {
            declaration: export_trait,
            application: export_trait,
            surface: make_surface("pkg::PluginEntry", Some("pkg::PluginEntry::run")),
        });
    exported_component
        .interfaces
        .boundary_machines
        .push(make_boundary(
            export_boundary_id,
            export_req,
            vec![projected_gate_parameter.clone()],
        ));
    exported_component.machines.push(make_machine(
        export_machine_id,
        export_machine_name,
        vec![projected_gate_parameter.clone()],
    ));
    exported_component
        .interfaces
        .provider_candidates
        .push(make_candidate(
            export_boundary_id,
            export_req,
            export_machine_id,
            export_machine_name,
        ));
    exported_component
        .interfaces
        .provider_exports
        .push(TerminalProviderExport {
            schema_declaration: export_trait,
            schema_application: export_trait,
            provider_declaration: export_provider,
            provider_identity: export_provider,
            members: vec![ProviderExportMember {
                boundary: export_boundary_id,
                machine: export_machine_id,
            }],
        });
    function_field::check_table_issuers(
        &exported_component,
        &op_boundary,
        &evaluated,
        &empty_retained,
        profile,
    )
    .unwrap();

    // Positive 3: physical entry adapter (`EntryTableSupplier::PhysicalEntry { boundary: Some }`).
    let mut physical_adapter = base.clone();
    physical_adapter
        .interfaces
        .service_schemas
        .push(TerminalServiceSchema {
            declaration: export_trait,
            application: export_trait,
            surface: make_surface("pkg::PluginEntry", None),
        });
    physical_adapter.machines.push(make_machine(
        entry_machine_id,
        entry_machine_name,
        Vec::new(),
    ));
    physical_adapter
        .interfaces
        .program_entry_contracts
        .push(TerminalProgramEntryContract {
            target: profile.target_name().into(),
            entry: entry_machine_id,
            schema_declaration: export_trait,
            schema_application: export_trait,
            physical_source_digest: [9; 32],
        });
    physical_adapter
        .interfaces
        .boundary_machines
        .push(make_boundary(
            adapter_boundary_id,
            adapter_req,
            vec![table_parameter.clone()],
        ));
    physical_adapter.machines.push(make_machine(
        adapter_machine_id,
        adapter_machine_name,
        vec![table_parameter.clone()],
    ));
    physical_adapter
        .interfaces
        .provider_candidates
        .push(make_candidate(
            adapter_boundary_id,
            adapter_req,
            adapter_machine_id,
            adapter_machine_name,
        ));
    let adapter_retained = RetainedNativeBindings::default().with_entry_table_suppliers(vec![
        EntryTableSupplier::PhysicalEntry {
            machine: adapter_machine_id,
            boundary: Some(adapter_boundary_id),
        },
    ]);
    assert_ne!(
        empty_retained.identity_digest(),
        adapter_retained.identity_digest()
    );
    function_field::check_table_issuers(
        &physical_adapter,
        &op_boundary,
        &evaluated,
        &adapter_retained,
        profile,
    )
    .unwrap();

    // Negative 5: PhysicalEntry adapter without a checked provider candidate fails.
    let mut unbacked_adapter = physical_adapter.clone();
    unbacked_adapter.interfaces.provider_candidates.clear();
    assert!(
        function_field::check_table_issuers(
            &unbacked_adapter,
            &op_boundary,
            &evaluated,
            &adapter_retained,
            profile,
        )
        .is_err()
    );

    // Positive 4: bodyless handoff BoundaryRequirement route with an entry passes.
    let mut handoff = physical.clone();
    handoff.interfaces.boundary_machines.push(make_boundary(
        handoff_boundary_id,
        handoff_req,
        vec![table_parameter.clone()],
    ));
    handoff.types.structural_domains[0].establishment_routes =
        Some(vec![StructuralEstablishmentRoute::BoundaryRequirement {
            declaration: NominalDeclarationIdentity::new(handoff_req),
            requirement_identity: handoff_req,
        }]);
    function_field::check_table_issuers(
        &handoff,
        &op_boundary,
        &evaluated,
        &empty_retained,
        profile,
    )
    .unwrap();

    // Negative 6: handoff route implemented by an Omega body fails because that
    // body could mint lookalikes via `as +Domain`.
    let mut forgeable_handoff = handoff.clone();
    forgeable_handoff
        .interfaces
        .provider_candidates
        .push(make_candidate(
            handoff_boundary_id,
            handoff_req,
            helper_machine_id,
            helper_machine_name,
        ));
    assert!(
        function_field::check_table_issuers(
            &forgeable_handoff,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .is_err()
    );

    // Positive 5: Build-exported foreign shared-library entry (`ForeignExport`).
    let foreign_retained = RetainedNativeBindings::default().with_entry_table_suppliers(vec![
        EntryTableSupplier::ForeignExport {
            machine: helper_machine_id,
        },
    ]);
    function_field::check_table_issuers(
        &base,
        &op_boundary,
        &evaluated,
        &foreign_retained,
        profile,
    )
    .unwrap();
}

#[test]
fn retained_schema_table_deduplicates_small_and_indexed_rosters() {
    for count in [4usize, 24usize] {
        let mut schemas = Vec::with_capacity(count);
        for index in 0..count {
            let mut declaration = build_providers::plans::ServiceSurface::default();
            let name = declaration.identities.intern(&format!("pkg::Svc{index}"));
            declaration.trait_name = name;
            schemas.push(ServiceSchema::from_declaration(Arc::new(declaration)));
        }
        let mut table = RetainedSchemaTable::with_capacity(count * 2);
        let mut first_pass = Vec::with_capacity(count);
        for schema in &schemas {
            first_pass.push(table.intern(schema));
        }
        for (index, schema) in schemas.iter().enumerate() {
            let second = table.intern(schema);
            assert!(
                Arc::ptr_eq(&first_pass[index], &second),
                "schema {index} should reuse the same Arc in count={count}"
            );
            if index > 0 {
                assert!(!Arc::ptr_eq(&first_pass[0], &second));
            }
        }
    }
}

#[test]
fn opaque_application_set_check_preserves_error_precedence_across_thresholds() {
    let make_row = |root: u16| calling_conventions::BoundaryOpaqueApplication {
        shape_root: root,
        application_report_fingerprint: u64::from(root) + 100,
        selected_application_commitment: [root as u8; 32],
        conformance_application_commitment: [(root as u8).wrapping_add(1); 32],
        representation_schema_version: 1,
        checked_semantic_copy: root.is_multiple_of(2),
    };
    for count in [4u16, 16u16] {
        let expected: Vec<_> = (0..count).map(make_row).collect();
        check_opaque_application_sets(&expected, &expected).unwrap();
        let mut scrambled = expected.clone();
        scrambled.reverse();
        check_opaque_application_sets(&expected, &scrambled).unwrap();

        // Missing expected row (even when actual also repeats another row) must report missing custody first.
        let mut missing_and_dup = expected.clone();
        missing_and_dup[(count - 1) as usize] = expected[0].clone();
        let error = check_opaque_application_sets(&expected, &missing_and_dup).unwrap_err();
        assert_eq!(
            error,
            "native owned aggregate needs admitted opaque representation custody"
        );

        // Both expected and actual repeat row 0: every expected row is present in actual, so duplicate check fires.
        let mut both_dup = expected.clone();
        both_dup[(count - 1) as usize] = expected[0].clone();
        let error = check_opaque_application_sets(&both_dup, &both_dup).unwrap_err();
        assert_eq!(
            error,
            "native calling application has duplicate or unmatched opaque representation custody"
        );

        // Expected repeats row 0 while actual has all distinct rows including an unmatched row.
        let mut unmatched_actual = expected.clone();
        unmatched_actual[(count - 1) as usize] = make_row(count + 50);
        let error = check_opaque_application_sets(&both_dup, &unmatched_actual).unwrap_err();
        assert_eq!(
            error,
            "native calling application has duplicate or unmatched opaque representation custody"
        );

        // Extra unmatched row in actual with distinct expected and actual sets must also be rejected.
        let mut extra_actual = expected.clone();
        extra_actual.push(make_row(count + 99));
        let error = check_opaque_application_sets(&expected, &extra_actual).unwrap_err();
        assert_eq!(
            error,
            "native calling application has duplicate or unmatched opaque representation custody"
        );
    }
}
