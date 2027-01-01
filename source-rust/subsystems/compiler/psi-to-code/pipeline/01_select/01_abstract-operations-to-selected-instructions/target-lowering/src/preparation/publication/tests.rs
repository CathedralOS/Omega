// Unit tests for source publication capture, constant aggregate pooling, and read-only aliasing.

use super::*;
use abstract_operations::{AbstractBlock, AbstractFunction, AbstractFunctionResult};
use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId, ValueId};

fn source() -> AbstractOperationPlan {
    let machine = MachineId::new(1).unwrap();
    AbstractOperationPlan {
        psi: terminal_psi::TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([1; 32]),
        },
        entry: machine,
        structural_types: Vec::new().into(),
        boundary_machines: Vec::new(),
        provider_candidates: Vec::new(),
        callables: Default::default(),
        identities: terminal_psi::TerminalIdentityTableBuilder::default().build(),
        proved_value_ranges: Default::default(),
        functions: vec![AbstractFunction {
            machine,
            attachment: None,
            entry: BlockId::new(1).unwrap(),
            parameters: std::sync::Arc::from([]),
            structural_parameters: std::sync::Arc::from([]),
            result: AbstractFunctionResult::Unit,
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
            blocks: vec![AbstractBlock {
                block: BlockId::new(1).unwrap(),
                parameters: Vec::new(),
                structural_parameters: Vec::new(),
                operations: vec![
                    Operation::BooleanConstant {
                        result_type: semantic_vocabulary::ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                        psi_operation: OperationId::new(1).unwrap(),
                        result: ValueId::new(1).unwrap(),
                        value: true,
                    },
                    Operation::ReturnUnit {
                        psi_edge: EdgeId::new(1).unwrap(),
                        cleanup_actions: Vec::new(),
                    },
                ],
            }],
            place_facts: Default::default(),
            inlined_origins: Default::default(),
            secret_values: Default::default(),
        }],
    }
}

#[test]
fn resealed_boundary_ownership_must_match_the_source() {
    let source = source();
    let original = capture_source_publication(&source).unwrap();
    let forged = NativePublicationFacts::seal_with_boundary_owners(
        original.functions().to_vec(),
        original.code_catalogs().clone(),
        vec![source.entry],
    )
    .unwrap();
    assert_eq!(
        verify_source_publication(&source, &forged),
        Err("publication boundary ownership differs from its source")
    );
}

#[test]
fn a_resealed_call_at_a_noncall_operation_is_not_a_source_invocation() {
    let source = source();
    let original = capture_source_publication(&source).unwrap();
    verify_source_publication(&source, &original).unwrap();
    let mut functions = original.functions().to_vec();
    functions[0].call_targets.push((
        OperationId::new(1).unwrap(),
        target_vocabulary::AbstractCallTarget::Machine(source.entry),
    ));
    let forged = NativePublicationFacts::seal(functions, original.code_catalogs().clone()).unwrap();
    assert_ne!(forged.identity_bytes(), original.identity_bytes());
    assert_eq!(
        verify_source_publication(&source, &forged),
        Err("publication adds or drops a source call occurrence")
    );
}

#[test]
fn resealed_callable_catalogs_still_need_original_correspondence() {
    let mut source = source();
    source
        .callables
        .machine_envelopes
        .push(Some(terminal_psi::TerminalMachineEnvelope {
            machine: source.entry,
            envelope: terminal_psi::TerminalCallableEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: terminal_psi::TerminalCallableTermination::NotGuaranteed,
            },
        }));
    let original = capture_source_publication(&source).unwrap();
    verify_source_publication(&source, &original).unwrap();
    let mut changed_catalog = source.callables.clone();
    changed_catalog.machine_envelopes[0]
        .as_mut()
        .unwrap()
        .envelope
        .blocks = true;
    let changed = NativePublicationFacts::seal(
        original.functions().to_vec(),
        target_vocabulary::NativeCodeCatalogs::seal(changed_catalog).unwrap(),
    )
    .unwrap();
    assert_ne!(original.identity_bytes(), changed.identity_bytes());
    assert_eq!(
        verify_source_publication(&source, &changed),
        Err("publication code catalogs differ from their source")
    );
    let missing =
        NativePublicationFacts::seal(original.functions().to_vec(), Default::default()).unwrap();
    assert_eq!(
        verify_source_publication(&source, &missing),
        Err("publication code catalogs differ from their source")
    );
}

#[test]
fn resealed_source_ordinals_still_need_exact_original_correspondence() {
    let source = source();
    let facts = capture_source_publication(&source).unwrap();
    verify_source_publication(&source, &facts).unwrap();
    let mut changed = facts.functions().to_vec();
    changed[0].sites[1].1 = 0;
    let changed = NativePublicationFacts::seal(changed, facts.code_catalogs().clone()).unwrap();
    assert_ne!(facts.identity_bytes(), changed.identity_bytes());
    assert_eq!(
        verify_source_publication(&source, &changed),
        Err("publication edge site differs from its source ordinal")
    );
    let mut missing = facts.functions().to_vec();
    missing[0].sites.pop();
    let missing = NativePublicationFacts::seal(missing, facts.code_catalogs().clone()).unwrap();
    assert_eq!(
        verify_source_publication(&source, &missing),
        Err("publication edge site differs from its source ordinal")
    );
    let mut extra = facts.functions().to_vec();
    extra[0].sites.insert(
        1,
        (PsiProvenance::Operation(OperationId::new(2).unwrap()), 1),
    );
    let extra = NativePublicationFacts::seal(extra, facts.code_catalogs().clone()).unwrap();
    assert_eq!(
        verify_source_publication(&source, &extra),
        Err("publication adds or drops a source site or literal")
    );
}

#[test]
fn resealed_quoted_bytes_and_missing_literals_still_need_the_original_source() {
    let mut source = source();
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let structural_type = semantic_vocabulary::StructuralTypeId::new(1).unwrap();
    let view = terminal_psi::StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        quotient_carrier: None,
        id: structural_type,
        identity: names.intern("quoted bytes"),
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: terminal_psi::StructuralTypeShape::ByteSequence(
            terminal_psi::ByteSequenceCarrier::BorrowedView { access: None },
        ),
        scalar_restriction: None,
        requires: Vec::new(),
    };
    source.identities = names.build();
    source.structural_types = vec![view.clone()].into();
    let operation = OperationId::new(2).unwrap();
    source.functions[0].blocks[0].operations.insert(
        1,
        Operation::EstablishByteSequenceLiteral {
            psi_operation: operation,
            place: terminal_psi::StructuralPlaceDeclaration {
                id: semantic_vocabulary::PlaceId::new(1).unwrap(),
                kind: semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral {
                    declaration_ordinal: 0,
                    structural_type,
                },
            },
            structural_type: view,
            bytes: b"quoted\0octets".to_vec(),
            qualifications: Vec::new(),
        },
    );
    let facts = capture_source_publication(&source).unwrap();
    verify_source_publication(&source, &facts).unwrap();
    assert_eq!(
        facts.functions()[0]
            .byte_literal(operation)
            .unwrap()
            .bytes
            .as_ref(),
        b"quoted\0octets"
    );
    let mut changed = facts.functions().to_vec();
    changed[0].byte_literals[0].bytes = Arc::from(b"other".as_slice());
    let changed = NativePublicationFacts::seal(changed, facts.code_catalogs().clone()).unwrap();
    assert_eq!(
        verify_source_publication(&source, &changed),
        Err("publication literal differs from its source place or bytes")
    );
    let mut missing = facts.functions().to_vec();
    missing[0].byte_literals.clear();
    let missing = NativePublicationFacts::seal(missing, facts.code_catalogs().clone()).unwrap();
    assert_eq!(
        verify_source_publication(&source, &missing),
        Err("publication literal is missing from its source occurrence")
    );
}

fn scalar_array_plan(mutable: bool) -> (AbstractOperationPlan, OperationId) {
    let mut source = source();
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let u32_ty = semantic_vocabulary::StructuralTypeId::new(1).unwrap();
    let array_type = semantic_vocabulary::StructuralTypeId::new(2).unwrap();
    let reference_type = semantic_vocabulary::StructuralTypeId::new(3).unwrap();
    let scalar_declaration = terminal_psi::StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        quotient_carrier: None,
        id: u32_ty,
        identity: names.intern("u32"),
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
                .unwrap(),
        )),
        scalar_restriction: None,
        requires: Vec::new(),
    };
    let array_declaration = terminal_psi::StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        quotient_carrier: None,
        id: array_type,
        identity: names.intern("[u32; 2]"),
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::FixedArray {
            element: u32_ty,
            length: terminal_psi::ArrayExtent::Literal(2),
        },
        scalar_restriction: None,
        requires: Vec::new(),
    };
    let access = if mutable {
        StructuralAccess::MutableBorrow
    } else {
        StructuralAccess::SharedBorrow
    };
    let ref_declaration = terminal_psi::StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        quotient_carrier: None,
        id: reference_type,
        identity: names.intern("@[u32; 2]"),
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::Reference {
            referent: array_type,
            access,
        },
        scalar_restriction: None,
        requires: Vec::new(),
    };
    source.identities = names.build();
    source.structural_types = vec![scalar_declaration, array_declaration, ref_declaration].into();
    let u32_scalar = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
            .unwrap(),
    );
    let v0 = ValueId::new(2).unwrap();
    let v1 = ValueId::new(3).unwrap();
    let arr_place = PlaceId::new(1).unwrap();
    let ref_place = PlaceId::new(2).unwrap();
    let arr_op = OperationId::new(4).unwrap();
    source.functions[0].blocks[0].operations = vec![
        Operation::IntegerConstant {
            psi_operation: OperationId::new(2).unwrap(),
            observed: None,
            result: v0,
            scalar_type: u32_scalar,
            value: IntegerValue::Unsigned(0x1122_3344),
        },
        Operation::IntegerConstant {
            psi_operation: OperationId::new(3).unwrap(),
            observed: None,
            result: v1,
            scalar_type: u32_scalar,
            value: IntegerValue::Unsigned(0x5566_7788),
        },
        Operation::EstablishScalarArray {
            psi_operation: arr_op,
            result: terminal_psi::StructuralOperationResult {
                place: arr_place,
                structural_type: array_type,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            },
            elements: vec![v0, v1],
        },
        Operation::EstablishReference {
            psi_operation: OperationId::new(5).unwrap(),
            result: terminal_psi::StructuralOperationResult {
                place: ref_place,
                structural_type: reference_type,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            },
            source: terminal_psi::StructuralArgument::whole(arr_place, access),
            storage: None,
        },
        Operation::ReturnUnit {
            psi_edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new(),
        },
    ];
    (source, arr_op)
}

#[test]
fn read_only_constant_scalar_array_joins_publication_with_alignment_and_rejects_tampering() {
    let (plan, operation) = scalar_array_plan(false);
    let facts = capture_source_publication(&plan).unwrap();
    verify_source_publication(&plan, &facts).unwrap();
    let literal = facts.functions()[0].byte_literal(operation).unwrap();
    assert_eq!(literal.alignment, 4);
    assert_eq!(
        literal.bytes.as_ref(),
        [0x44, 0x33, 0x22, 0x11, 0x88, 0x77, 0x66, 0x55]
    );
    let mut wrong_align = facts.functions().to_vec();
    wrong_align[0].byte_literals[0].alignment = 1;
    let wrong_align =
        NativePublicationFacts::seal(wrong_align, facts.code_catalogs().clone()).unwrap();
    assert_eq!(
        verify_source_publication(&plan, &wrong_align),
        Err("publication literal differs from its source place or bytes")
    );
}

#[test]
fn mutably_borrowed_constant_scalar_array_stays_off_literal_pool() {
    let (plan, operation) = scalar_array_plan(true);
    let facts = capture_source_publication(&plan).unwrap();
    verify_source_publication(&plan, &facts).unwrap();
    assert!(facts.functions()[0].byte_literal(operation).is_none());
}

#[test]
fn address_observed_constant_scalar_array_stays_off_literal_pool() {
    let (mut plan, operation) = scalar_array_plan(false);
    let ref_place = PlaceId::new(2).unwrap();
    let address_op = Operation::ObserveStorageLocation {
        query: terminal_psi::StorageLocationQuery::Address,
        psi_operation: OperationId::new(6).unwrap(),
        result: abstract_operations::AbstractResult {
            value: ValueId::new(4).unwrap(),
            scalar_type: semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    64,
                )
                .unwrap(),
            ),
        },
        source: ref_place,
        path: Vec::new(),
    };
    let operations = &mut plan.functions[0].blocks[0].operations;
    let ret = operations.pop().unwrap();
    operations.push(address_op);
    operations.push(ret);
    let facts = capture_source_publication(&plan).unwrap();
    verify_source_publication(&plan, &facts).unwrap();
    assert!(facts.functions()[0].byte_literal(operation).is_none());
}

#[test]
fn element_view_passed_to_non_escaping_callee_joins_literal_pool_despite_unrelated_escape() {
    let (mut plan, operation) = scalar_array_plan(false);
    let arr_place = PlaceId::new(1).unwrap();
    let view_place = PlaceId::new(3).unwrap();
    let u32_ty = StructuralTypeId::new(1).unwrap();
    let view_type = StructuralTypeId::new(4).unwrap();
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let view_ident = names.intern("@[u32]");
    let mut types = plan.structural_types.as_slice().to_vec();
    types.push(terminal_psi::StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        quotient_carrier: None,
        id: view_type,
        identity: view_ident,
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::ElementView {
            element: u32_ty,
            access: Some(StructuralAccess::SharedBorrow),
        },
        scalar_restriction: None,
        requires: Vec::new(),
    });
    plan.structural_types = types.into();
    let helper = MachineId::new(2).unwrap();
    let unrelated = MachineId::new(3).unwrap();
    plan.functions.push(AbstractFunction {
        machine: helper,
        attachment: None,
        entry: BlockId::new(1).unwrap(),
        parameters: std::sync::Arc::from([]),
        structural_parameters: std::sync::Arc::from([]),
        result: AbstractFunctionResult::Unit,
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
        blocks: vec![AbstractBlock {
            block: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            structural_parameters: Vec::new(),
            operations: vec![Operation::ReturnUnit {
                psi_edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            }],
        }],
        place_facts: Default::default(),
        inlined_origins: Default::default(),
        secret_values: Default::default(),
    });
    plan.functions.push(AbstractFunction {
        machine: unrelated,
        attachment: None,
        entry: BlockId::new(1).unwrap(),
        parameters: std::sync::Arc::from([]),
        structural_parameters: std::sync::Arc::from([]),
        result: AbstractFunctionResult::Unit,
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
        blocks: vec![AbstractBlock {
            block: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            structural_parameters: Vec::new(),
            operations: vec![
                Operation::ObserveStorageLocation {
                    query: terminal_psi::StorageLocationQuery::Address,
                    psi_operation: OperationId::new(1).unwrap(),
                    result: abstract_operations::AbstractResult {
                        value: ValueId::new(1).unwrap(),
                        scalar_type: semantic_vocabulary::ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                64,
                            )
                            .unwrap(),
                        ),
                    },
                    source: PlaceId::new(1).unwrap(),
                    path: Vec::new(),
                },
                Operation::ReturnUnit {
                    psi_edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: Vec::new(),
                },
            ],
        }],
        place_facts: Default::default(),
        inlined_origins: Default::default(),
        secret_values: Default::default(),
    });
    let operations = &mut plan.functions[0].blocks[0].operations;
    let ret = operations.pop().unwrap();
    operations.push(Operation::EstablishElementView {
        psi_operation: OperationId::new(6).unwrap(),
        result: terminal_psi::StructuralOperationResult {
            place: view_place,
            structural_type: view_type,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        },
        destination: view_place,
        source: terminal_psi::StructuralArgument::whole(arr_place, StructuralAccess::SharedBorrow),
        element: u32_ty,
        region: terminal_psi::ElementViewRegion::WholeCollection,
    });
    operations.push(Operation::CallStructural {
        psi_operation: OperationId::new(7).unwrap(),
        suspension_crossing: None,
        callee: target_vocabulary::AbstractCallTarget::Machine(helper),
        opening: None,
        arguments: Vec::new(),
        structural_arguments: vec![terminal_psi::StructuralArgument::whole(
            view_place,
            StructuralAccess::SharedBorrow,
        )],
        claim_transfers: Vec::new(),
        result: abstract_operations::AbstractStructuralCallResult::Unit,
        requirement_obligations: Vec::new(),
        crash_continuations: Vec::new(),
    });
    operations.push(ret);
    let facts = capture_source_publication(&plan).unwrap();
    verify_source_publication(&plan, &facts).unwrap();
    assert!(facts.functions()[0].byte_literal(operation).is_some());

    // Passing the same view to an escaping callee must stay off the literal pool.
    let call_index = plan.functions[0].blocks[0].operations.len() - 2;
    if let Operation::CallStructural { callee, .. } =
        &mut plan.functions[0].blocks[0].operations[call_index]
    {
        *callee = target_vocabulary::AbstractCallTarget::Machine(unrelated);
    }
    let facts = capture_source_publication(&plan).unwrap();
    verify_source_publication(&plan, &facts).unwrap();
    assert!(facts.functions()[0].byte_literal(operation).is_none());
}

#[test]
fn constant_scalar_array_returned_by_value_joins_literal_pool() {
    let (mut plan, operation) = scalar_array_plan(false);
    let arr_place = PlaceId::new(1).unwrap();
    let array_type = StructuralTypeId::new(2).unwrap();
    plan.functions[0].result =
        AbstractFunctionResult::Structural(terminal_psi::StructuralResultDeclaration {
            place: PlaceId::new(9).unwrap(),
            structural_type: array_type,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            reference_sources: Vec::new().into(),
        });
    let operations = &mut plan.functions[0].blocks[0].operations;
    operations.pop();
    operations.push(Operation::ReturnStructural {
        psi_edge: EdgeId::new(1).unwrap(),
        source: arr_place,
        returned_claims: Vec::new(),
        trivial_affine_locals: Vec::new(),
        cleanup_actions: Vec::new(),
    });
    let facts = capture_source_publication(&plan).unwrap();
    verify_source_publication(&plan, &facts).unwrap();
    assert!(facts.functions()[0].byte_literal(operation).is_some());
}

#[test]
fn read_only_constant_record_joins_literal_pool_and_mutable_record_stays_off() {
    let build_record_plan = |mutable_record: bool| {
        let (mut plan, arr_op) = scalar_array_plan(false);
        let arr_place = PlaceId::new(1).unwrap();
        let u32_ty = StructuralTypeId::new(1).unwrap();
        let array_type = StructuralTypeId::new(2).unwrap();
        let record_type = StructuralTypeId::new(4).unwrap();
        let rec_ref_type = StructuralTypeId::new(5).unwrap();
        let u32_scalar = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
                .unwrap(),
        );
        let field_arr = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
        let field_tag = semantic_vocabulary::StructuralFieldId::new(2).unwrap();
        let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
        let _ = names.intern("u32");
        let _ = names.intern("[u32; 2]");
        let _ = names.intern("@[u32; 2]");
        let rec_ident = names.intern("ConstPair");
        let rec_ref_ident = names.intern("@ConstPair");
        let f_arr_ident = names.intern("lanes");
        let f_tag_ident = names.intern("tag");
        plan.identities = names.build();

        let mut types = plan.structural_types.to_vec();
        types.push(terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: record_type,
            identity: rec_ident,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![
                    terminal_psi::StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        id: field_arr,
                        identity: f_arr_ident,
                        relevance: language_core::BindingRelevance::Relevant,
                        field_type: terminal_psi::StructuralFieldType::Structural(array_type),
                        inline_carrier: None,
                        storage: None,
                    },
                    terminal_psi::StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        id: field_tag,
                        identity: f_tag_ident,
                        relevance: language_core::BindingRelevance::Relevant,
                        field_type: terminal_psi::StructuralFieldType::Scalar(u32_scalar),
                        inline_carrier: None,
                        storage: None,
                    },
                ],
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        });
        types.push(terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: rec_ref_type,
            identity: rec_ref_ident,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Reference {
                referent: record_type,
                access: if mutable_record {
                    StructuralAccess::MutableBorrow
                } else {
                    StructuralAccess::SharedBorrow
                },
            },
            scalar_restriction: None,
            requires: Vec::new(),
        });
        plan.structural_types = types.into();
        let _ = u32_ty;

        let v_tag = ValueId::new(4).unwrap();
        let rec_place = PlaceId::new(3).unwrap();
        let rec_ref_place = PlaceId::new(4).unwrap();
        let rec_op = OperationId::new(7).unwrap();
        let operations = &mut plan.functions[0].blocks[0].operations;
        let ret = operations.pop().unwrap();
        operations.push(Operation::IntegerConstant {
            psi_operation: OperationId::new(6).unwrap(),
            observed: None,
            result: v_tag,
            scalar_type: u32_scalar,
            value: IntegerValue::Unsigned(0x99aa_bbcc),
        });
        operations.push(Operation::EstablishRecord {
            psi_operation: rec_op,
            result: terminal_psi::StructuralOperationResult {
                place: rec_place,
                structural_type: record_type,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            },
            instantiated: Default::default(),
            fields: vec![
                terminal_psi::RecordFieldInitializer {
                    field: field_arr,
                    value: terminal_psi::RecordFieldValue::Structural(
                        terminal_psi::StructuralArgument::whole(arr_place, StructuralAccess::Owned),
                    ),
                },
                terminal_psi::RecordFieldInitializer {
                    field: field_tag,
                    value: terminal_psi::RecordFieldValue::Scalar {
                        value: v_tag,
                        range_obligation: None,
                    },
                },
            ],
        });
        operations.push(Operation::EstablishReference {
            psi_operation: OperationId::new(8).unwrap(),
            result: terminal_psi::StructuralOperationResult {
                place: rec_ref_place,
                structural_type: rec_ref_type,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            },
            source: terminal_psi::StructuralArgument::whole(
                rec_place,
                if mutable_record {
                    StructuralAccess::MutableBorrow
                } else {
                    StructuralAccess::SharedBorrow
                },
            ),
            storage: None,
        });
        operations.push(ret);
        (plan, arr_op, rec_op)
    };

    // Positive: read-only const struct joins .rodata with exact bytes & alignment.
    let (plan, arr_op, rec_op) = build_record_plan(false);
    let facts = capture_source_publication(&plan).unwrap();
    verify_source_publication(&plan, &facts).unwrap();
    assert!(facts.functions()[0].byte_literal(arr_op).is_some());
    let rec_lit = facts.functions()[0]
        .byte_literal(rec_op)
        .expect("read-only const record must join literal pool");
    assert_eq!(rec_lit.alignment, 4);
    assert_eq!(
        rec_lit.bytes.as_ref(),
        &[
            0x44, 0x33, 0x22, 0x11, 0x88, 0x77, 0x66, 0x55, 0xcc, 0xbb, 0xaa, 0x99
        ]
    );

    // Negative: mutably borrowed record stays off the literal pool (writable).
    let (mut_plan, _arr_op, mut_rec_op) = build_record_plan(true);
    let mut_facts = capture_source_publication(&mut_plan).unwrap();
    verify_source_publication(&mut_plan, &mut_facts).unwrap();
    assert!(
        mut_facts.functions()[0].byte_literal(mut_rec_op).is_none(),
        "mutably borrowed record must not be placed in read-only literal pool"
    );
}

#[test]
fn constant_structural_array_with_zeroed_and_bounded_record_joins_literal_pool() {
    let u8_type =
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
            .unwrap();
    let u8_scalar = semantic_vocabulary::ScalarType::Integer(u8_type);
    let bounded_u8 = semantic_vocabulary::BoundedIntegerType::new(
        u8_type,
        IntegerValue::Unsigned(0),
        IntegerValue::Unsigned(100),
    )
    .unwrap();
    let record_type = StructuralTypeId::new(4).unwrap();
    let array_type = StructuralTypeId::new(5).unwrap();
    let array_ref_type = StructuralTypeId::new(6).unwrap();
    let field_a = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
    let field_b = semantic_vocabulary::StructuralFieldId::new(2).unwrap();

    let build_array_plan = |mutable_array: bool| {
        let (mut plan, _) = scalar_array_plan(false);
        let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
        let _ = names.intern("u32");
        let _ = names.intern("[u32; 2]");
        let _ = names.intern("@[u32; 2]");
        let rec_ident = names.intern("InfixRow");
        let arr_ident = names.intern("[InfixRow; 2]");
        let arr_ref_ident = names.intern("@[InfixRow; 2]");
        let field_a_ident = names.intern("prec");
        let field_b_ident = names.intern("flags");
        plan.identities = names.build();

        let mut types = plan.structural_types.to_vec();
        types.push(terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: record_type,
            identity: rec_ident,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![
                    terminal_psi::StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        id: field_a,
                        identity: field_a_ident,
                        relevance: language_core::BindingRelevance::Relevant,
                        field_type: terminal_psi::StructuralFieldType::BoundedInteger(
                            std::sync::Arc::new(bounded_u8),
                        ),
                        inline_carrier: None,
                        storage: None,
                    },
                    terminal_psi::StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        id: field_b,
                        identity: field_b_ident,
                        relevance: language_core::BindingRelevance::Relevant,
                        field_type: terminal_psi::StructuralFieldType::Scalar(u8_scalar),
                        inline_carrier: None,
                        storage: None,
                    },
                ],
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        });
        types.push(terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: array_type,
            identity: arr_ident,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::FixedArray {
                element: record_type,
                length: terminal_psi::ArrayExtent::Literal(2),
            },
            scalar_restriction: None,
            requires: Vec::new(),
        });
        types.push(terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: array_ref_type,
            identity: arr_ref_ident,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Reference {
                referent: array_type,
                access: if mutable_array {
                    StructuralAccess::MutableBorrow
                } else {
                    StructuralAccess::SharedBorrow
                },
            },
            scalar_restriction: None,
            requires: Vec::new(),
        });
        plan.structural_types = types.into();

        let zero_place = PlaceId::new(10).unwrap();
        let rec_place = PlaceId::new(11).unwrap();
        let table_place = PlaceId::new(12).unwrap();
        let table_ref_place = PlaceId::new(13).unwrap();
        let v_a = ValueId::new(20).unwrap();
        let v_b = ValueId::new(21).unwrap();
        let zero_op = OperationId::new(20).unwrap();
        let rec_op = OperationId::new(21).unwrap();
        let table_op = OperationId::new(22).unwrap();

        let operations = &mut plan.functions[0].blocks[0].operations;
        let ret = operations.pop().unwrap();
        operations.push(Operation::EstablishZeroedStructural {
            psi_operation: zero_op,
            result: terminal_psi::StructuralOperationResult {
                place: zero_place,
                structural_type: record_type,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            },
        });
        operations.push(Operation::IntegerConstant {
            psi_operation: OperationId::new(23).unwrap(),
            observed: None,
            result: v_a,
            scalar_type: u8_scalar,
            value: IntegerValue::Unsigned(42),
        });
        operations.push(Operation::IntegerConstant {
            psi_operation: OperationId::new(24).unwrap(),
            observed: None,
            result: v_b,
            scalar_type: u8_scalar,
            value: IntegerValue::Unsigned(7),
        });
        operations.push(Operation::EstablishRecord {
            psi_operation: rec_op,
            result: terminal_psi::StructuralOperationResult {
                place: rec_place,
                structural_type: record_type,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            },
            instantiated: Default::default(),
            fields: vec![
                terminal_psi::RecordFieldInitializer {
                    field: field_a,
                    value: terminal_psi::RecordFieldValue::Scalar {
                        value: v_a,
                        range_obligation: None,
                    },
                },
                terminal_psi::RecordFieldInitializer {
                    field: field_b,
                    value: terminal_psi::RecordFieldValue::Scalar {
                        value: v_b,
                        range_obligation: None,
                    },
                },
            ],
        });
        operations.push(Operation::EstablishStructuralArray {
            psi_operation: table_op,
            result: terminal_psi::StructuralOperationResult {
                place: table_place,
                structural_type: array_type,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            },
            elements: vec![
                terminal_psi::StructuralArgument::whole(zero_place, StructuralAccess::Owned),
                terminal_psi::StructuralArgument::whole(rec_place, StructuralAccess::Owned),
            ],
        });
        operations.push(Operation::EstablishReference {
            psi_operation: OperationId::new(25).unwrap(),
            result: terminal_psi::StructuralOperationResult {
                place: table_ref_place,
                structural_type: array_ref_type,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            },
            source: terminal_psi::StructuralArgument::whole(
                table_place,
                if mutable_array {
                    StructuralAccess::MutableBorrow
                } else {
                    StructuralAccess::SharedBorrow
                },
            ),
            storage: None,
        });
        operations.push(ret);
        (plan, zero_op, table_op)
    };

    // Positive: const [Struct; 2] with BoundedInteger field and zeroed element joins .rodata.
    let (plan, zero_op, table_op) = build_array_plan(false);
    let facts = capture_source_publication(&plan).unwrap();
    verify_source_publication(&plan, &facts).unwrap();
    assert!(
        facts.functions()[0].byte_literal(zero_op).is_none(),
        "zeroed element contributes bytes to enclosing array without emitting standalone literal"
    );
    let table_lit = facts.functions()[0]
        .byte_literal(table_op)
        .expect("read-only const [Struct; 2] must join literal pool");
    assert_eq!(table_lit.alignment, 1);
    assert_eq!(table_lit.bytes.as_ref(), &[0, 0, 42, 7]);

    // Negative: mutably borrowed struct array stays off the literal pool.
    let (mut_plan, _zero_op, mut_table_op) = build_array_plan(true);
    let mut_facts = capture_source_publication(&mut_plan).unwrap();
    verify_source_publication(&mut_plan, &mut_facts).unwrap();
    assert!(
        mut_facts.functions()[0]
            .byte_literal(mut_table_op)
            .is_none(),
        "mutably borrowed const [Struct; 2] must stay off .rodata"
    );
}
