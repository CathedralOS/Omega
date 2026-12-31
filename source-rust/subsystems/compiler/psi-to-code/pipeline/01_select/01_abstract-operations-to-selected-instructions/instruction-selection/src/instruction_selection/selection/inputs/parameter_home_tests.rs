// Unit tests verifying that entry parameter-home planning and dispatch/read
// sites agree on which owned structural parameters need local stack homes.

use super::aggregate_result_input::{owned_parameter_uses_local_home, parameter_homes};
use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
use legalized_operations::native_geometry::{NativeFunction, NativeGeometry};
use legalized_operations::*;
use operation_evidence::provenance::EffectLink;
use target_lowering::test_support::{
    HOST, block_id, case_id, edge, machine, op, parameter_at, place, sum_type, ty,
};
use target_vocabulary::{
    AbstractCallTarget, CallSiteOwner, NativeCallOrigin, TargetStructuralArgument,
    TargetStructuralArgumentSource, TargetStructuralParameter,
};
use terminal_psi::{
    StructuralAccess, StructuralArgument, StructuralPathSegment, TerminalIdentityTableBuilder,
};

#[test]
fn entry_and_dispatch_agree_on_which_parameter_uses_need_storage() {
    use StructuralAccess::{MutableBorrow, Owned, SharedBorrow, WriteOnlyBorrow};
    let mut names = TerminalIdentityTableBuilder::default();
    let mut primitive = sum_type(2, names.intern("Scalar"), &mut names, &[]);
    primitive.shape = terminal_psi::StructuralTypeShape::PrimitiveScalar(
        semantic_vocabulary::ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let types = vec![
        sum_type(1, names.intern("Choice"), &mut names, &[]),
        primitive,
    ];
    let shape = ValueShape::integer(8, 8);
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(HOST()),
        &CallSignature {
            parameters: vec![shape],
            result: None,
        },
    )
    .unwrap();
    let placement = call_plan.parameters[0].clone();
    // Parameter positions are dense even when the semantic place numbers are not.
    let cases = [
        // Place, entry access, type, byte size, expected entry home.
        (99, Owned, ty(1), 8, true),    // Projection.
        (5100, Owned, ty(1), 8, false), // Root membership.
        (4, SharedBorrow, ty(1), 8, false),
        (8, MutableBorrow, ty(1), 8, false),
        (21, WriteOnlyBorrow, ty(1), 8, false),
        (13, Owned, ty(2), 8, false), // Ineligible primitive.
        (81, Owned, ty(1), 8, false), // Cleanup forwards its register.
        (76, Owned, ty(1), 8, true),  // Cleanup needs a different byte range.
        (41, Owned, ty(1), 8, true),  // Case dispatch.
        (2, Owned, ty(1), 0, true),   // Entry can give an empty value an address.
        (23, Owned, ty(1), 8, true),  // Jump binding.
        (61, Owned, ty(1), 8, true),  // Borrowed at a normal call.
        (88, Owned, ty(1), 8, true),  // Borrowed at a call that never returns.
        (55, Owned, ty(1), 8, false), // Owned at a normal call.
        (72, Owned, ty(1), 8, false), // Unused.
        (73, Owned, ty(1), 8, false), // Stack-backed argument.
        (74, Owned, ty(1), 8, false), // Register forwarded to indirect transport.
        (75, Owned, ty(1), 8, true),  // Indirect transport needs different bytes.
        (77, Owned, ty(1), 8, true),  // Cleanup borrows the incoming value.
    ];
    let parameters: Vec<_> = cases
        .iter()
        .enumerate()
        .map(|(position, &(id, access, structural_type, byte_size, _))| {
            let mut semantic = parameter_at(id, structural_type);
            semantic.access = access;
            semantic.position = position as u32;
            let target = TargetStructuralParameter {
                place: semantic.place,
                structural_type,
                access,
                multiplicity: semantic.multiplicity,
                projected_qualifications: vec![].into(),
                shape: ValueShape::integer(byte_size, 8),
                placement: placement.clone(),
            };
            LegalizedCallUnitParameter { semantic, target }
        })
        .collect();
    let stack = calling_conventions::ValuePlacement {
        shape,
        locations: vec![calling_conventions::ValueLocation::stack(0, 0, 8, 8)],
    };
    let indirect = calling_conventions::ValuePlacement {
        shape,
        locations: vec![calling_conventions::ValueLocation::indirect(
            calling_conventions::IndirectPointerLocation::Stack {
                stack_byte_offset: 0,
                alignment: 8,
            },
            Some(8),
            8,
            8,
        )],
    };
    let argument = |id, access| StructuralArgument {
        place: place(id),
        access,
        path: vec![].into(),
    };
    let transport = |id, access, offset, source, destination| LegalizedScalarArgument::Structural {
        semantic: argument(id, access),
        indices: std::sync::Arc::from([]),
        target: TargetStructuralArgument {
            derivation: target_vocabulary::StructuralArgumentDerivation::whole(access),
            opened_referent: None,
            place: place(id),
            access,
            path: vec![].into(),
            root_structural_type: ty(1),
            structural_type: ty(1),
            shape,
            source_byte_offset: offset,
            fixed_array_length: None,
            element_stride: None,
            indices: vec![].into(),
            source: TargetStructuralArgumentSource::Placement(source),
            destination,
        },
    };
    let call_argument =
        |id, access, offset| transport(id, access, offset, placement.clone(), placement.clone());
    let call = |arguments| LegalizedScalarCall {
        suspension_crossing: None,
        arguments,
        call_plan: call_plan.clone(),
        source: NativeCallOrigin::Authored,
        target: AbstractCallTarget::Machine(machine()),
        result_placement: None,
        structural_result: None,
        claim_transfers: std::sync::Arc::from([]),
        requirement_obligations: std::sync::Arc::from([]),
        crash_continuations: std::sync::Arc::from([]),
        descriptor_origins: std::sync::Arc::from([]),
        access_bindings: std::sync::Arc::from([]),
    };
    let effect = EffectLink {
        input: 0,
        output: 0,
    };
    let instruction = |id, kind| LegalizedScalarInstruction {
        operation: op(id),
        result: None,
        kind,
        work: vec![].into(),
        effect,
        ownership: vec![].into(),
    };
    let membership = |id, path| {
        instruction(
            id,
            LegalizedScalarInstructionKind::StructuralCaseMembership {
                source: place(id),
                path,
                case: case_id(1),
                case_tag: 0,
                tag_byte_offset: 0,
                tag_byte_size: 4,
                discriminant: calling_conventions::SumDiscriminantEncoding::Tagged,
                indices: vec![].into(),
                pointer_slots: vec![].into(),
            },
        )
    };
    let block = |id, instructions, terminator| crate::test_support::fixtures::BlockFixture {
        id: block_id(id),
        parameters: vec![],
        structural_parameters: Default::default(),
        instructions,
        terminator,
    };
    let mut instructions: Vec<_> = [99, 4, 8, 21, 13, 2]
        .map(|id| membership(id, vec![StructuralPathSegment::Referent].into()))
        .into_iter()
        .collect();
    instructions.push(membership(5100, vec![].into()));
    instructions.push(instruction(
        100,
        LegalizedScalarInstructionKind::Call(std::sync::Arc::new(call(
            vec![
                call_argument(61, SharedBorrow, 0),
                call_argument(55, Owned, 1),
            ]
            .into(),
        ))),
    ));
    let geometry = NativeGeometry::new(&types, HOST()).unwrap();
    let dispatch = LegalizedScalarTerminator::StructuralCase {
        psi_block: block_id(2),
        source: LegalizedStructuralCaseSource::Parameter {
            declaration: parameters[8].semantic.clone(),
        },
        path: vec![].into(),
        indices: vec![].into(),
        root_shape: shape,
        byte_offset: 0,
        layout: geometry.sum_layout(ty(1)).unwrap().into(),
        pointer_slots: vec![].into(),
        region_byte_size: 8,
        cases: vec![].into(),
        effect,
        ownership: vec![].into(),
    };
    let jump = LegalizedScalarTerminator::Jump {
        successor: LegalizedScalarSuccessor {
            edge: edge(1),
            target: block_id(2),
            bindings: vec![],
            work: vec![].into(),
            structural_bindings: vec![LegalizedStructuralBinding {
                semantic: operation_operands::values::AbstractStructuralBinding {
                    parameter: place(211),
                    argument: argument(23, Owned),
                },
                indices: vec![].into(),
            }],
            cleanup_calls: vec![(
                CallSiteOwner::CleanupAction {
                    edge: edge(1),
                    action_ordinal: 0,
                },
                call(
                    vec![
                        call_argument(81, Owned, 0),
                        call_argument(76, Owned, 1),
                        transport(73, Owned, 1, stack, placement.clone()),
                        transport(74, Owned, 0, placement.clone(), indirect.clone()),
                        transport(75, Owned, 1, placement.clone(), indirect),
                        call_argument(77, SharedBorrow, 0),
                    ]
                    .into(),
                ),
            )]
            .into(),
        },
        effect,
        ownership: vec![].into(),
    };
    let terminal_call = LegalizedScalarTerminator::InvokeNoNormal {
        psi_edge: edge(3),
        call: std::sync::Arc::new(call(vec![call_argument(88, SharedBorrow, 0)].into())),
        declared_result: operation_operands::values::AbstractFunctionResult::Unit,
        work: vec![].into(),
        effect,
        ownership: vec![].into(),
    };
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: machine(),
        attachment: None,
        provenance: Default::default(),
        call_plan,
        parameters: vec![],
        entry_block: block_id(1),
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: types.clone().into(),
            parameters: parameters.into(),
            structural_places: std::sync::Arc::from([]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        blocks: vec![
            block(1, instructions, jump),
            block(2, vec![], dispatch),
            block(3, vec![], terminal_call),
        ],
    };
    let fixture = crate::test_support::fixture_slab(function.clone());
    let source = NativeFunction::new(&fixture, &geometry);
    let signature = source.structural.as_ref().unwrap();
    let required = parameter_homes(&source, signature);
    for (index, &(id, access, _, byte_size, needs_home)) in cases.iter().enumerate() {
        assert_eq!(required[index], needs_home, "entry for place {id}");
        let declaration = &signature.parameters[index].semantic;
        assert_eq!(
            owned_parameter_uses_local_home(&source, declaration, &required),
            (access == Owned).then_some(needs_home && byte_size != 0),
            "dispatch for place {id}"
        );
    }
    let mut mismatched = signature.parameters[8].semantic.clone();
    mismatched.place = place(99);
    assert_eq!(
        owned_parameter_uses_local_home(&source, &mismatched, &required),
        None
    );
}

#[test]
fn direct_fragment_and_indirect_owned_parameter_reads_skip_local_homes() {
    use calling_conventions::{IndirectPointerLocation, ValueLocation, ValuePlacement};
    use operation_evidence::provenance::ValueDefinitionSite;
    use semantic_vocabulary::{
        ClosedIntegerType, ClosedScalarType, IntegerSign, IntegerType, ScalarType,
        StructuralFieldId, ValueId,
    };
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
    };

    let mut names = TerminalIdentityTableBuilder::default();
    let u64_closed = ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let pair_type = ty(1);
    let structural_field_1 = StructuralFieldId::new(1).unwrap();
    let structural_field_2 = StructuralFieldId::new(2).unwrap();
    let lo_ident = names.intern("lo");
    let hi_ident = names.intern("hi");
    let types = vec![StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        quotient_carrier: None,
        id: pair_type,
        identity: names.intern("Pair"),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::Record {
            fields: vec![
                StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: structural_field_1,
                    identity: lo_ident,
                    field_type: StructuralFieldType::Scalar(u64_scalar),
                    relevance: BindingRelevance::Relevant,
                    storage: None,
                },
                StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: structural_field_2,
                    identity: hi_ident,
                    field_type: StructuralFieldType::Scalar(u64_scalar),
                    relevance: BindingRelevance::Relevant,
                    storage: None,
                },
            ],
            storage: StructuralRecordStorage::Packed,
        },
        scalar_restriction: None,
        requires: vec![],
    }];
    let shape = ValueShape::integer(16, 8);
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(HOST()),
        &CallSignature {
            parameters: vec![shape, shape],
            result: None,
        },
    )
    .unwrap();
    let register_placement = call_plan.parameters[0].clone();
    let indirect_placement = ValuePlacement {
        shape,
        locations: vec![ValueLocation::Indirect {
            pointer: IndirectPointerLocation::Stack {
                stack_byte_offset: 0,
                alignment: 8,
            },
            copy_stack_byte_offset: Some(0),
            byte_size: 16,
            alignment: 8,
        }],
    };
    let make_param = |pos: u32, id: u64, placement: ValuePlacement| {
        let mut semantic = parameter_at(id, pair_type);
        semantic.access = StructuralAccess::Owned;
        semantic.position = pos;
        let target = TargetStructuralParameter {
            place: semantic.place,
            structural_type: pair_type,
            access: StructuralAccess::Owned,
            multiplicity: semantic.multiplicity,
            projected_qualifications: vec![].into(),
            shape,
            placement,
        };
        LegalizedCallUnitParameter { semantic, target }
    };
    let parameters = vec![
        make_param(0, 10, register_placement.clone()), // register-passed, direct field read -> no home
        make_param(1, 11, register_placement), // register-passed, address observed -> needs home
        make_param(2, 12, indirect_placement), // indirect-pointer, direct read -> no home
    ];
    let effect = EffectLink {
        input: 0,
        output: 0,
    };
    let read_lo = |op_id: u64, place_id: u64, val_id: u64| LegalizedScalarInstruction {
        operation: op(op_id),
        result: Some(LegalizedValueDefinition {
            value: ValueId::new(val_id).unwrap(),
            definition_site: ValueDefinitionSite::Node {
                block: block_id(1),
                node: op_id as u32,
            },
            scalar_type: ClosedScalarType::Integer(u64_closed),
        }),
        kind: LegalizedScalarInstructionKind::PrimitiveScalarRead {
            source: place(place_id),
            path: vec![StructuralPathSegment::Field(lo_ident)].into(),
            indices: vec![].into(),
            storage_scalar: u64_scalar,
        },
        work: vec![].into(),
        effect,
        ownership: vec![].into(),
    };
    let observe = LegalizedScalarInstruction {
        operation: op(4),
        result: None,
        kind: LegalizedScalarInstructionKind::ObserveStorageLocation {
            query: terminal_psi::StorageLocationQuery::Address,
            source: place(11),
            path: vec![].into(),
            indices: vec![].into(),
        },
        work: vec![].into(),
        effect,
        ownership: vec![].into(),
    };
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: machine(),
        attachment: None,
        provenance: Default::default(),
        call_plan,
        parameters: vec![],
        entry_block: block_id(1),
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: types.clone().into(),
            parameters: parameters.into(),
            structural_places: std::sync::Arc::from([]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        blocks: vec![crate::test_support::fixtures::BlockFixture {
            id: block_id(1),
            parameters: vec![],
            structural_parameters: Default::default(),
            instructions: vec![
                read_lo(1, 10, 1),
                read_lo(2, 11, 2),
                read_lo(3, 12, 3),
                observe,
            ],
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: edge(1),
                value: LegalizedScalarReturnValue::Unit,
                work: vec![].into(),
                effect,
                ownership: vec![].into(),
            }),
        }],
    };
    let geometry = NativeGeometry::new(&types, HOST()).unwrap();
    let fixture = crate::test_support::fixture_slab(function.clone());
    let source = NativeFunction::new(&fixture, &geometry);
    let signature = source.structural.as_ref().unwrap();
    let required = parameter_homes(&source, signature);
    assert_eq!(required, vec![false, true, false]);
}

#[test]
fn direct_slice_parameters_skip_homes_for_writes_subslices_byte_ops_and_upgrade() {
    use semantic_vocabulary::{ObligationId, ValueId};
    use terminal_psi::{
        ByteSequenceCarrier, ByteSequencePredicate, StructuralMultiplicity,
        StructuralOperationResult, StructuralTypeDeclaration, StructuralTypeShape,
    };

    let mut names = TerminalIdentityTableBuilder::default();
    let bytes_decl = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        quotient_carrier: None,
        id: ty(1),
        identity: names.intern("MutBytes"),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::MutableBorrow),
        }),
        scalar_restriction: None,
        requires: Vec::new(),
    };
    let elem_decl = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        quotient_carrier: None,
        id: ty(2),
        identity: names.intern("MutElems"),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::ElementView {
            element: ty(1),
            access: Some(StructuralAccess::MutableBorrow),
        },
        scalar_restriction: None,
        requires: Vec::new(),
    };
    let types = vec![bytes_decl, elem_decl];
    let direct_slice_placement_shape = ValueShape::integer(16, 8);
    let indirect_descriptor_shape = ValueShape::integer(8, 8);
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(HOST()),
        &CallSignature {
            parameters: vec![direct_slice_placement_shape; 8],
            result: None,
        },
    )
    .unwrap();
    let make_param = |position: usize, place_id: u64, type_id: u64, direct_slice: bool| {
        let mut semantic = parameter_at(place_id, ty(type_id));
        semantic.access = StructuralAccess::MutableBorrow;
        semantic.position = position as u32;
        let placement = call_plan.parameters[position].clone();
        let target_shape = if direct_slice {
            indirect_descriptor_shape
        } else {
            placement.shape
        };
        LegalizedCallUnitParameter {
            semantic,
            target: TargetStructuralParameter {
                place: place(place_id),
                structural_type: ty(type_id),
                access: StructuralAccess::MutableBorrow,
                multiplicity: StructuralMultiplicity::Unrestricted,
                projected_qualifications: vec![].into(),
                shape: target_shape,
                placement,
            },
        }
    };
    // 0: ByteSequenceWrite (direct slice) -> false
    // 1: ElementViewWrite (direct slice) -> false
    // 2: ByteSequenceSubslice (direct slice) -> false
    // 3: ElementViewSubslice (direct slice) -> false
    // 4: ByteSequenceEqual + ByteSequencePredicate (direct slice Whole) -> false
    // 5: UpgradeMutability (direct slice) -> false
    // 6: ByteSequenceWrite with non-empty path (direct slice) -> true
    // 7: EstablishByteSequenceConcatenation with Field operand -> true
    let parameters = vec![
        make_param(0, 10, 1, true),
        make_param(1, 11, 2, true),
        make_param(2, 12, 1, true),
        make_param(3, 13, 2, true),
        make_param(4, 14, 1, true),
        make_param(5, 15, 1, true),
        make_param(6, 16, 1, true),
        make_param(7, 17, 1, true),
    ];
    let effect = EffectLink {
        input: 0,
        output: 1,
    };
    let val = |id: u64| ValueId::new(id).unwrap();
    let obl = ObligationId::new(1).unwrap();
    let fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]);
    let arg = |place_id: u64| StructuralArgument {
        place: place(place_id),
        access: StructuralAccess::MutableBorrow,
        path: vec![].into(),
    };
    let field_ident = names.intern("payload");
    let subslice_result = |place_id: u64, type_id: u64| StructuralOperationResult {
        place: place(place_id),
        structural_type: ty(type_id),
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: vec![].into(),
        projected_qualifications: vec![].into(),
        additional_input_qualifications: vec![].into(),
        qualification_establishments: vec![].into(),
        claims: vec![].into(),
    };
    let instr = |op_id: u64, kind: LegalizedScalarInstructionKind| LegalizedScalarInstruction {
        operation: op(op_id),
        result: None,
        kind,
        work: vec![].into(),
        effect,
        ownership: vec![].into(),
    };
    let instructions = vec![
        instr(
            1,
            LegalizedScalarInstructionKind::ByteSequenceWrite {
                destination: arg(10),
                indices: vec![].into(),
                index: val(1),
                value: val(2),
                length: val(3),
                obligation: obl,
                accepted_fact: fact,
            },
        ),
        instr(
            2,
            LegalizedScalarInstructionKind::ElementViewWrite {
                destination: arg(11),
                path: vec![].into(),
                indices: vec![].into(),
                index: val(1),
                value: val(2),
                length: val(3),
                obligation: obl,
                accepted_fact: fact,
            },
        ),
        instr(
            3,
            LegalizedScalarInstructionKind::ByteSequenceSubslice {
                result: subslice_result(100, 1),
                source: arg(12),
                indices: vec![].into(),
                start: val(1),
                end: val(2),
                length: val(3),
                obligation: obl,
                accepted_fact: fact,
            },
        ),
        instr(
            4,
            LegalizedScalarInstructionKind::ElementViewSubslice {
                result: subslice_result(101, 2),
                source: arg(13),
                indices: vec![].into(),
                start: val(1),
                end: val(2),
                length: val(3),
                obligation: obl,
                accepted_fact: fact,
            },
        ),
        instr(
            5,
            LegalizedScalarInstructionKind::ByteSequenceEqual {
                left: terminal_psi::control_flow::ByteSequenceOperand::Whole {
                    source: arg(14),
                    length: val(3),
                },
                right: terminal_psi::control_flow::ByteSequenceOperand::Whole {
                    source: arg(14),
                    length: val(3),
                },
            },
        ),
        instr(
            6,
            LegalizedScalarInstructionKind::ByteSequencePredicate {
                operand: terminal_psi::control_flow::ByteSequenceOperand::Whole {
                    source: arg(14),
                    length: val(3),
                },
                predicate: ByteSequencePredicate::AsciiOnly,
            },
        ),
        instr(
            7,
            LegalizedScalarInstructionKind::UpgradeMutability {
                result: subslice_result(102, 1),
                source: arg(15),
                indices: vec![].into(),
                shape: direct_slice_placement_shape,
            },
        ),
        instr(
            8,
            LegalizedScalarInstructionKind::ByteSequenceWrite {
                destination: StructuralArgument {
                    place: place(16),
                    access: StructuralAccess::MutableBorrow,
                    path: vec![StructuralPathSegment::Field(field_ident)].into(),
                },
                indices: vec![].into(),
                index: val(1),
                value: val(2),
                length: val(3),
                obligation: obl,
                accepted_fact: fact,
            },
        ),
        instr(
            9,
            LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation {
                result: subslice_result(103, 1),
                left: terminal_psi::control_flow::ByteSequenceOperand::Whole {
                    source: arg(14),
                    length: val(3),
                },
                right: terminal_psi::control_flow::ByteSequenceOperand::Field {
                    source: arg(17),
                    field: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                    length: val(3),
                },
                capacity_obligation: obl,
                accepted_fact: fact,
            },
        ),
    ];
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: machine(),
        attachment: None,
        provenance: Default::default(),
        call_plan,
        parameters: vec![],
        entry_block: block_id(1),
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: types.clone().into(),
            parameters: parameters.into(),
            structural_places: std::sync::Arc::from([]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        blocks: vec![crate::test_support::fixtures::BlockFixture {
            id: block_id(1),
            parameters: vec![],
            structural_parameters: Default::default(),
            instructions,
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: edge(1),
                value: LegalizedScalarReturnValue::Unit,
                work: vec![].into(),
                effect,
                ownership: vec![].into(),
            }),
        }],
    };
    let geometry = NativeGeometry::new(&types, HOST()).unwrap();
    let fixture = crate::test_support::fixture_slab(function.clone());
    let source = NativeFunction::new(&fixture, &geometry);
    let signature = source.structural.as_ref().unwrap();
    let required = parameter_homes(&source, signature);
    assert_eq!(
        required,
        vec![false, false, false, false, false, false, true, true]
    );
}
