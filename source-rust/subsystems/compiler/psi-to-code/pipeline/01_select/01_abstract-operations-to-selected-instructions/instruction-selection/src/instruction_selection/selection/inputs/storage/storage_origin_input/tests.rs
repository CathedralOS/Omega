// Unit tests for `storage_origin_input` covering foreign scalar-reference
// widths, codec/home validation, returned-view expansion, and inline fields.

use super::*;
use calling_conventions::{CallSignature, CallingPolicy, ValueShape};
use legalized_operations::{
    LegalizedScalarInstruction, LegalizedScalarReturn, LegalizedScalarReturnValue,
    LegalizedScalarTerminator, LegalizedStructuralContract,
};
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType,
    StructuralTypeId,
};
use target_vocabulary::{
    LegalizedNormalizedForeignCall, NormalizedForeignCallBinding, NormalizedForeignCallMechanism,
    TargetBoundaryResult, TargetStructuralHomeLayout, TargetStructuralHomeOrigin,
    TargetStructuralHomeRequirement,
};
use terminal_psi::{
    StructuralAccess, StructuralArgument, StructuralMultiplicity, StructuralOperationResult,
    StructuralPathSegment, StructuralPlaceDeclaration, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalIdentityIndex,
};

fn result() -> StructuralOperationResult {
    StructuralOperationResult {
        place: PlaceId::new(1).unwrap(),
        structural_type: StructuralTypeId::new(2).unwrap(),
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
        qualification_establishments: Vec::new().into(),
        claims: Vec::new().into(),
    }
}

// These rows exercise only the current-form storage-origin query. The
// unused binding commitments are fixture data, not an admitted product.
fn fixture(bits: u16) -> crate::test_support::fixtures::FunctionFixture {
    let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, bits).unwrap());
    let declarations = [
        StructuralTypeShape::PrimitiveScalar(scalar),
        StructuralTypeShape::Reference {
            referent: StructuralTypeId::new(1).unwrap(),
            access: StructuralAccess::SharedBorrow,
        },
    ]
    .into_iter()
    .enumerate()
    .map(|(index, shape)| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        id: StructuralTypeId::new(index as u64 + 1).unwrap(),
        identity: TerminalIdentityIndex(index as u32 + 1),
        shape,
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
    })
    .collect::<Vec<_>>();
    let plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
        CallingPolicy::SystemVAMD64,
        &CallSignature {
            parameters: Vec::new(),
            result: Some(ValueShape::integer(8, 8)),
        },
    )
    .unwrap()
    .plan()
    .clone();
    let locator = target::normalize_foreign_locator(
        target::ForeignLocatorCandidate::ElfVersioned {
            object: b"liborigin.so".to_vec(),
            symbol: b"cell".to_vec(),
            version: b"ORIGIN_1".to_vec(),
        },
        target::TargetProfile::LinuxX64,
    )
    .unwrap();
    let execution =
        target_vocabulary::NativeBindingExecution::from_commitments([1; 32], [2; 32], [3; 32])
            .unwrap();
    let operation = OperationId::new(1).unwrap();
    let call = LegalizedNormalizedForeignCall {
        suspension_crossing: None,
        boundary: BoundaryMachineId::new(1).unwrap(),
        provider_execution: target_vocabulary::ExternalExecutionBinding::NativeBinding(execution),
        binding: NormalizedForeignCallBinding {
            boundary_entry_plan: plan,
            mechanism: NormalizedForeignCallMechanism::BuildImport {
                stack: target_vocabulary::NativeBindingStack::Hosted,
                locator,
                receipt: execution.receipt(),
                requirement_identity: "Origin::cell".into(),
            },
        },
        scalar_arguments: std::sync::Arc::from([]),
        structural_arguments: std::sync::Arc::from([]),
        structural_indices: std::sync::Arc::from([]),
        result: TargetBoundaryResult::ScalarReference {
            home: TargetStructuralHomeRequirement {
                origin: TargetStructuralHomeOrigin::OperationResult {
                    operation,
                    result: result(),
                },
                layout: TargetStructuralHomeLayout::Aggregate(ValueShape::integer(16, 8)),
            },
            codec: runtime_abi::ScalarStorageCodec::from_scalar(scalar)
                .unwrap()
                .encode()
                .unwrap(),
        },
        callbacks: std::sync::Arc::from([]),
        descriptor_input: None,
    };
    crate::test_support::fixtures::FunctionFixture {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan: calling_conventions::evaluate_call_plan(
            CallingPolicy::SystemVAMD64,
            &CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap(),
        parameters: Vec::new(),
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: declarations.into(),
            parameters: std::sync::Arc::from([]),
            structural_places: std::sync::Arc::from([StructuralPlaceDeclaration {
                id: result().place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: operation,
                    structural_type: result().structural_type,
                },
            }]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        entry_block: BlockId::new(1).unwrap(),
        blocks: vec![crate::test_support::fixtures::BlockFixture {
            id: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            structural_parameters: std::sync::Arc::from([]),
            instructions: vec![LegalizedScalarInstruction {
                operation,
                result: None,
                kind: I::NormalizedForeignCall(call.into()),
                work: Vec::new().into(),
                effect: operation_evidence::provenance::EffectLink {
                    input: 0,
                    output: 1,
                },
                ownership: Vec::new().into(),
            }],
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(1).unwrap(),
                value: LegalizedScalarReturnValue::Unit,
                work: Vec::new().into(),
                effect: operation_evidence::provenance::EffectLink {
                    input: 1,
                    output: 2,
                },
                ownership: Vec::new().into(),
            }),
        }],
    }
}

fn call(
    function: &mut crate::test_support::fixtures::FunctionFixture,
) -> &mut LegalizedNormalizedForeignCall {
    let I::NormalizedForeignCall(call) = &mut function.blocks[0].instructions[0].kind else {
        panic!("foreign result fixture");
    };
    std::sync::Arc::make_mut(call)
}

fn origins(
    function: &crate::test_support::fixtures::FunctionFixture,
    path: Vec<StructuralPathSegment>,
) -> Result<Option<Vec<ScalarStorageOrigin>>, SelectedInstructionError> {
    let declarations = &function.structural.as_ref().unwrap().structural_types;
    let geometry = crate::instruction_selection::native_geometry::NativeGeometry::new(
        declarations,
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    scalar_storage_origins(
        &crate::instruction_selection::native_geometry::NativeFunction::new(
            &crate::test_support::fixture_slab(function.clone()),
            &geometry,
        ),
        &StructuralArgument {
            place: result().place,
            access: StructuralAccess::SharedBorrow,
            path: path.into(),
        },
    )
}

#[test]
fn normalized_foreign_selection_reuses_the_worker_resolver_per_catalog() {
    use legalized_operations::native_geometry::{FrozenNativeGeometries, PhysicalInput};

    let slabs = [8, 32].map(|bits| crate::test_support::fixture_slab(fixture(bits)));
    let inputs = || {
        slabs
            .iter()
            .map(|slab| slab.header().native_layout_inputs())
    };
    let frozen = FrozenNativeGeometries::new_parallel::<crate::test_support::SingleRange>(
        inputs(),
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    let mut worker = frozen.worker(inputs()).unwrap();
    for index in [0, 1, 0] {
        let slab = &slabs[index];
        let row = slab.rows(0).at(0);
        let call = row.foreign_call().unwrap();
        assert!(std::ptr::eq(call, slab.cold_foreign_calls[0].as_ref()));
        let geometry = worker.for_selection(slab).unwrap();
        let PhysicalInput::Borrowed(resolver) = geometry.physical() else {
            panic!("the worker must retain the foreign ABI resolver");
        };
        let result = result();
        assert_eq!(
            geometry.shape(result.structural_type),
            resolver.shape(result.structural_type)
        );
        let (rows, inputs) = slab.header().native_layout_inputs();
        let independent =
            legalized_operations::native_geometry::NativeGeometry::with_storage_inputs(
                rows,
                inputs,
                target::NativeTarget::linux_x64(),
            )
            .unwrap();
        let layout = &call.result.structural_home().unwrap().layout;
        assert_eq!(
            layout.checked_shape(result.structural_type, resolver),
            layout.checked_shape(result.structural_type, &independent.physical())
        );
    }
}

#[test]
fn foreign_reference_origin_uses_only_the_retained_canonical_storage_width() {
    for (bits, width) in [(8, 1), (32, 4)] {
        let function = fixture(bits);
        for path in [Vec::new(), vec![StructuralPathSegment::Referent]] {
            let actual = origins(&function, path)
                .expect("checked reference endpoint")
                .expect("known backing width");
            assert!(
                matches!(actual.as_slice(), [ScalarStorageOrigin::Width(actual)] if *actual == width)
            );
            assert!(!matches!(
                actual.as_slice(),
                [ScalarStorageOrigin::Width(8)]
            ));
        }
    }
}

#[test]
fn foreign_reference_origin_rejects_invalid_or_different_valid_codecs() {
    let different = runtime_abi::ScalarStorageCodec::Integer {
        byte_size: 4,
        sign: IntegerSign::Unsigned,
    }
    .encode()
    .unwrap();
    let narrow = runtime_abi::ScalarStorageCodec::Integer {
        byte_size: 1,
        sign: IntegerSign::Signed,
    }
    .encode()
    .unwrap();
    for replacement in [0, u64::MAX, 1 << 63, different, narrow] {
        let mut function = fixture(32);
        let TargetBoundaryResult::ScalarReference { codec, .. } = &mut call(&mut function).result
        else {
            unreachable!()
        };
        *codec = replacement;
        assert!(origins(&function, vec![StructuralPathSegment::Referent]).is_err());
    }
}

#[test]
fn foreign_reference_origin_rejects_mismatched_homes_and_abi_results() {
    for change in 0..8 {
        let mut function = fixture(32);
        let call = call(&mut function);
        let TargetBoundaryResult::ScalarReference { home, .. } = &mut call.result else {
            unreachable!()
        };
        let TargetStructuralHomeOrigin::OperationResult { operation, result } = &mut home.origin
        else {
            unreachable!()
        };
        match change {
            0 => *operation = OperationId::new(2).unwrap(),
            1 => result.place = PlaceId::new(2).unwrap(),
            2 => result.structural_type = StructuralTypeId::new(1).unwrap(),
            3 => home.layout = TargetStructuralHomeLayout::Aggregate(ValueShape::integer(8, 8)),
            4 => call.binding.boundary_entry_plan.call.result = None,
            5 => {
                call.binding
                    .boundary_entry_plan
                    .call
                    .result
                    .as_mut()
                    .unwrap()
                    .shape = ValueShape::integer(16, 8)
            }
            6 => call
                .binding
                .boundary_entry_plan
                .call
                .result
                .as_mut()
                .unwrap()
                .locations
                .clear(),
            7 => call.result = TargetBoundaryResult::Structural(home.clone()),
            _ => unreachable!(),
        }
        assert!(
            origins(&function, vec![StructuralPathSegment::Referent]).is_err(),
            "change {change}"
        );
    }
    assert!(origins(&fixture(32), vec![StructuralPathSegment::FixedIndex(0)]).is_err());
}

#[test]
fn foreign_reference_origin_does_not_supply_unknown_or_cyclic_backing() {
    let mut function = fixture(32);
    function.blocks[0].instructions[0].kind = I::EstablishStructuralLocal {
        result: result(),
        shape: ValueShape::integer(16, 8),
    };
    assert!(origins(&function, vec![StructuralPathSegment::Referent]).is_err());
    function.blocks[0].instructions[0].kind = I::StructuralLeafCopy {
        result: result(),
        source: result().place,
        path: operation_operands::structural_stores::StructuralCopyPath::Ordinary(Vec::new()),
        byte_offset: 0,
        shape: ValueShape::integer(16, 8),
        indices: Vec::new().into(),
    };
    assert!(origins(&function, vec![StructuralPathSegment::Referent]).is_err());
}

#[test]
fn returned_views_preserve_read_order_and_only_expand_multiple_producers() {
    let producer = |number| {
        (
            OperationId::new(number).unwrap(),
            PlaceId::new(number).unwrap(),
        )
    };
    let original = |number: u32| SelectedMemoryAccess {
        instruction: selected_instructions::SelectedInstructionId(number),
        origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(u64::from(number)).unwrap()),
        place: PlaceId::new(u64::from(number)).unwrap(),
        byte_offset: 8,
        byte_count: 16,
        role: R::ReadReturnedView {
            producer: OperationId::new(u64::from(number)).unwrap(),
        },
    };
    let expected = |instruction, number| SelectedMemoryAccess {
        place: PlaceId::new(number).unwrap(),
        byte_offset: 0,
        byte_count: 0,
        role: R::ReadReturnedView {
            producer: OperationId::new(number).unwrap(),
        },
        ..original(instruction)
    };
    let mut reads: Vec<_> = (1..=5).map(original).collect();
    let storage = reads.as_ptr();
    let mut extra = Vec::new();
    resolve_returned_views(&mut reads[0], 0, &[], &mut extra);
    resolve_returned_views(&mut reads[1], 1, &[producer(8)], &mut extra);
    insert_additional_reads(&mut reads, extra);
    assert_eq!(reads.as_ptr(), storage);
    assert_eq!(reads[0], original(1));
    assert_eq!(reads[1], expected(2, 8));

    let mut extra = Vec::new();
    resolve_returned_views(
        &mut reads[2],
        2,
        &[producer(9), producer(10), producer(11)],
        &mut extra,
    );
    resolve_returned_views(&mut reads[4], 4, &[producer(6), producer(7)], &mut extra);
    insert_additional_reads(&mut reads, extra);
    assert_eq!(
        reads,
        [
            original(1),
            expected(2, 8),
            expected(3, 9),
            expected(3, 10),
            expected(3, 11),
            original(4),
            expected(5, 6),
            expected(5, 7),
        ]
    );
}

#[test]
fn missing_origins_only_allow_the_unborrowed_inline_field() {
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType, StructuralRecordStorage,
    };
    let function = fixture(32);
    let mut types = function.structural.unwrap().structural_types.to_vec();
    let mut record = types[0].clone();
    record.id = StructuralTypeId::new(3).unwrap();
    record.identity = TerminalIdentityIndex(3);
    let fields = types
        .iter()
        .enumerate()
        .map(|(index, row)| StructuralFieldDeclaration {
            id: semantic_vocabulary::StructuralFieldId::new(index as u64 + 1).unwrap(),
            declaration_identity: Default::default(),
            identity: TerminalIdentityIndex(index as u32 + 1),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Structural(row.id),
            inline_carrier: None,
            storage: None,
        })
        .collect();
    record.shape = StructuralTypeShape::Record {
        fields,
        storage: StructuralRecordStorage::Packed,
    };
    let root = record.id;
    types.push(record);
    let geometry = crate::instruction_selection::native_geometry::NativeGeometry::new(
        &types,
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    let check = |path: &[StructuralPathSegment]| require_unborrowed_result(&geometry, root, path);
    let field = |index| StructuralPathSegment::Field(TerminalIdentityIndex(index));
    assert!(check(&[field(1)]).is_ok());
    assert!(check(&[]).is_err());
    assert!(check(&[field(2)]).is_err());
    assert!(check(&[field(2), StructuralPathSegment::Referent]).is_err());
    assert!(check(&[field(3)]).is_err());
}

#[test]
fn reference_backing_coordinate_resolves_borrowed_element_view_parameter() {
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType,
        StructuralParameterDeclaration, StructuralRecordStorage,
    };
    let mut function = fixture(64);
    let record_id = StructuralTypeId::new(3).unwrap();
    let view_id = StructuralTypeId::new(4).unwrap();
    let reference_id = StructuralTypeId::new(5).unwrap();
    let field_identity = TerminalIdentityIndex(10);
    let mut types = function
        .structural
        .as_ref()
        .unwrap()
        .structural_types
        .to_vec();
    let template = types[0].clone();
    let push_type = |types: &mut Vec<StructuralTypeDeclaration>,
                     id: StructuralTypeId,
                     identity: u32,
                     shape: StructuralTypeShape| {
        let mut declaration = template.clone();
        declaration.id = id;
        declaration.identity = TerminalIdentityIndex(identity);
        declaration.shape = shape;
        types.push(declaration);
    };
    push_type(
        &mut types,
        record_id,
        3,
        StructuralTypeShape::Record {
            fields: vec![StructuralFieldDeclaration {
                id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                declaration_identity: Default::default(),
                identity: field_identity,
                relevance: BindingRelevance::Relevant,
                field_type: StructuralFieldType::Structural(StructuralTypeId::new(1).unwrap()),
                inline_carrier: None,
                storage: None,
            }],
            storage: StructuralRecordStorage::Packed,
        },
    );
    push_type(
        &mut types,
        view_id,
        4,
        StructuralTypeShape::ElementView {
            element: record_id,
            access: None,
        },
    );
    push_type(
        &mut types,
        reference_id,
        5,
        StructuralTypeShape::Reference {
            referent: record_id,
            access: StructuralAccess::SharedBorrow,
        },
    );
    let parameter_place = PlaceId::new(2).unwrap();
    let structural = function.structural.as_mut().unwrap();
    structural.structural_types = types.into();
    let mut places = structural.structural_places.to_vec();
    places.push(StructuralPlaceDeclaration {
        id: parameter_place,
        kind: StructuralPlaceKind::Parameter { position: 0 },
    });
    structural.structural_places = places.into();
    let index_segment = StructuralPathSegment::RuntimeIndex {
        index: semantic_vocabulary::ValueId::new(1).unwrap(),
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    };
    let field_segment = StructuralPathSegment::Field(field_identity);
    let parent = StructuralArgument {
        place: parameter_place,
        path: vec![index_segment.clone()].into(),
        access: StructuralAccess::SharedBorrow,
    };
    let suffix = [field_segment.clone()];

    // Positive twin: a SharedBorrow parameter formal unwraps ElementView { access: None }.
    let parameter_plan = calling_conventions::evaluate_call_plan(
        CallingPolicy::SystemVAMD64,
        &CallSignature {
            parameters: vec![ValueShape::integer(16, 8)],
            result: None,
        },
    )
    .unwrap();
    let mut parameters = structural.parameters.to_vec();
    parameters.push(target_vocabulary::LegalizedCallUnitParameter {
        semantic: StructuralParameterDeclaration {
            position: 0,
            place: parameter_place,
            structural_type: view_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        },
        target: target_vocabulary::TargetStructuralParameter {
            place: parameter_place,
            structural_type: view_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            projected_qualifications: Vec::new().into(),
            shape: ValueShape::integer(16, 8),
            placement: parameter_plan.parameters[0].clone(),
        },
    });
    structural.parameters = parameters.into();
    let geometry = crate::instruction_selection::native_geometry::NativeGeometry::new(
        &function.structural.as_ref().unwrap().structural_types,
        target::NativeTarget::macos_x64(),
    )
    .unwrap();
    let fixture = crate::test_support::fixture_slab(function.clone());
    let input =
        crate::instruction_selection::native_geometry::NativeFunction::new(&fixture, &geometry);
    let rebased_coordinate =
        reference_backing_coordinate(&input, reference_id, &parent, &suffix).unwrap();
    assert_eq!(rebased_coordinate.place, parameter_place);
    assert_eq!(rebased_coordinate.path, vec![index_segment, field_segment]);

    // Negative twin: without a borrowed slice formal, ElementView { access: None } stays refused.
    function.structural.as_mut().unwrap().parameters = std::sync::Arc::from([]);
    let geometry = crate::instruction_selection::native_geometry::NativeGeometry::new(
        &function.structural.as_ref().unwrap().structural_types,
        target::NativeTarget::macos_x64(),
    )
    .unwrap();
    let fixture = crate::test_support::fixture_slab(function.clone());
    let input =
        crate::instruction_selection::native_geometry::NativeFunction::new(&fixture, &geometry);
    assert!(matches!(
        reference_backing_coordinate(&input, reference_id, &parent, &suffix),
        Err(SelectedInstructionError::SourceCustodyMismatch { .. })
    ));
}
