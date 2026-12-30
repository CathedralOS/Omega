// Unit tests for packed vector SSA chunk selection.

use super::avx2_packed_input_chunk_bytes;
use legalized_operations::LegalizedScalarInstructionKind;
use semantic_vocabulary::{
    PackedFloatBinaryOperation as FloatBinary, PackedFloatUnaryOperation as FloatUnary,
    PackedIntegerBinaryOperation as IntBinary, PackedIntegerUnaryOperation as IntUnary, PlaceId,
    StructuralTypeId,
};
use terminal_psi::{
    StructuralAccess, StructuralArgument, StructuralMultiplicity, StructuralOperationResult,
};

fn dummy_arg() -> StructuralArgument {
    StructuralArgument {
        place: PlaceId::new(1).expect("nonzero place"),
        access: StructuralAccess::SharedBorrow,
        path: Vec::new().into(),
    }
}

fn dummy_result() -> StructuralOperationResult {
    StructuralOperationResult {
        place: PlaceId::new(2).expect("nonzero place"),
        structural_type: StructuralTypeId::new(1).expect("nonzero type"),
        multiplicity: StructuralMultiplicity::Unrestricted,
        claims: Vec::new().into(),
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
        qualification_establishments: Vec::new().into(),
    }
}

#[test]
fn avx2_packed_input_chunk_bytes_matches_consumer_width() {
    let bit_and_i64x4 = LegalizedScalarInstructionKind::PackedIntegerBinary {
        result: dummy_result(),
        operation: IntBinary::BitAndI64x4,
        left: dummy_arg(),
        right: dummy_arg(),
    };
    assert_eq!(
        avx2_packed_input_chunk_bytes(&bit_and_i64x4, true),
        Some(32)
    );
    assert_ne!(
        avx2_packed_input_chunk_bytes(&bit_and_i64x4, true),
        Some(16)
    );

    let widen_u8x16 = LegalizedScalarInstructionKind::PackedIntegerUnary {
        result: dummy_result(),
        operation: IntUnary::WidenU8x16ToI16x16,
        source: dummy_arg(),
    };
    assert_eq!(avx2_packed_input_chunk_bytes(&widen_u8x16, true), Some(16));

    let concat_u8 = LegalizedScalarInstructionKind::PackedIntegerBinary {
        result: dummy_result(),
        operation: IntBinary::ConcatPairU8x16ToU8x32,
        left: dummy_arg(),
        right: dummy_arg(),
    };
    assert_eq!(avx2_packed_input_chunk_bytes(&concat_u8, true), Some(16));

    let f16_to_f32 = LegalizedScalarInstructionKind::PackedFloatUnary {
        result: dummy_result(),
        operation: FloatUnary::ConvertF16x8ToF32x8,
        source: dummy_arg(),
    };
    assert_eq!(avx2_packed_input_chunk_bytes(&f16_to_f32, true), Some(16));

    let movemask = LegalizedScalarInstructionKind::PackedIntegerUnary {
        result: dummy_result(),
        operation: IntUnary::MovemaskU8x32,
        source: dummy_arg(),
    };
    assert_eq!(avx2_packed_input_chunk_bytes(&movemask, true), Some(32));
    assert_eq!(avx2_packed_input_chunk_bytes(&movemask, false), Some(16));

    for memory_only in [
        LegalizedScalarInstructionKind::PackedIntegerBinary {
            result: dummy_result(),
            operation: IntBinary::BroadcastPairI16x4ToI16x16,
            left: dummy_arg(),
            right: dummy_arg(),
        },
        LegalizedScalarInstructionKind::PackedIntegerUnary {
            result: dummy_result(),
            operation: IntUnary::WidenU8x8ToI32x8,
            source: dummy_arg(),
        },
        LegalizedScalarInstructionKind::PackedFloatUnary {
            result: dummy_result(),
            operation: FloatUnary::SplatF32x8,
            source: dummy_arg(),
        },
        LegalizedScalarInstructionKind::PackedFloatBinary {
            result: dummy_result(),
            operation: FloatBinary::ConcatPairF32x4ToF32x8,
            left: dummy_arg(),
            right: dummy_arg(),
        },
    ] {
        assert_eq!(avx2_packed_input_chunk_bytes(&memory_only, true), None);
    }
}

#[test]
fn vector_slice_compatible_enforces_alignment_bounds_and_chunk_width() {
    use super::{VectorSsaSpec, vector_slice_compatible};

    let triple_128 = VectorSsaSpec {
        total_bytes: 48,
        chunk_bytes: 16,
    };
    let quad_128 = VectorSsaSpec {
        total_bytes: 64,
        chunk_bytes: 16,
    };
    let single_128 = VectorSsaSpec {
        total_bytes: 16,
        chunk_bytes: 16,
    };
    let pair_128 = VectorSsaSpec {
        total_bytes: 32,
        chunk_bytes: 16,
    };
    let quad_256 = VectorSsaSpec {
        total_bytes: 64,
        chunk_bytes: 32,
    };

    assert!(vector_slice_compatible(triple_128, single_128, 0));
    assert!(vector_slice_compatible(triple_128, single_128, 16));
    assert!(vector_slice_compatible(triple_128, single_128, 32));
    assert!(vector_slice_compatible(quad_128, single_128, 48));
    assert!(vector_slice_compatible(quad_128, pair_128, 16));
    assert!(vector_slice_compatible(quad_128, pair_128, 32));
    assert!(vector_slice_compatible(quad_128, quad_128, 0));

    // Fail closed on unaligned offsets, out-of-range slices, mismatched chunks, and overflow.
    assert!(!vector_slice_compatible(triple_128, single_128, 8));
    assert!(!vector_slice_compatible(triple_128, single_128, 48));
    assert!(!vector_slice_compatible(triple_128, pair_128, 32));
    assert!(!vector_slice_compatible(quad_256, single_128, 0));
    assert!(!vector_slice_compatible(quad_128, single_128, u32::MAX));
}

#[test]
fn forward_packed_vector_slice_rebases_chunks_and_fails_closed() {
    use super::super::Transport;
    use selected_instructions::VirtualRegisterId;

    let mut transport = Transport::default();
    let quad_place = PlaceId::new(10).expect("nonzero place");
    let plane0_place = PlaceId::new(11).expect("nonzero place");
    let plane2_place = PlaceId::new(12).expect("nonzero place");
    let mid_pair_place = PlaceId::new(13).expect("nonzero place");
    let bad_place = PlaceId::new(14).expect("nonzero place");
    for chunk_index in 0u32..4 {
        transport.push_packed_vector(
            quad_place,
            chunk_index * 16,
            16,
            VirtualRegisterId(100 + chunk_index),
        );
    }

    assert!(transport.forward_packed_vector_slice(quad_place, 0, 16, plane0_place));
    assert_eq!(
        transport.packed_vector_chunk(plane0_place, 0, 16),
        Some(VirtualRegisterId(100))
    );
    assert!(transport.forward_packed_vector_slice(quad_place, 32, 16, plane2_place));
    assert_eq!(
        transport.packed_vector_chunk(plane2_place, 0, 16),
        Some(VirtualRegisterId(102))
    );
    assert!(transport.forward_packed_vector_slice(quad_place, 16, 32, mid_pair_place));
    assert_eq!(
        transport.packed_vector_chunk(mid_pair_place, 0, 16),
        Some(VirtualRegisterId(101))
    );
    assert_eq!(
        transport.packed_vector_chunk(mid_pair_place, 16, 16),
        Some(VirtualRegisterId(102))
    );

    let before_failed_count = transport.packed_vectors.len();
    assert!(!transport.forward_packed_vector_slice(quad_place, 0, 0, bad_place));
    assert!(!transport.forward_packed_vector_slice(quad_place, 8, 16, bad_place));
    assert!(!transport.forward_packed_vector_slice(quad_place, 48, 32, bad_place));
    assert!(!transport.forward_packed_vector_slice(quad_place, 64, 16, bad_place));
    assert_eq!(transport.packed_vectors.len(), before_failed_count);
}

#[test]
fn vector_ssa_promotes_simd_place_alongside_byte_sequence_literal_and_records_decisions() {
    use super::super::aggregates::place_aliasing::PlaceAliasingFacts;
    use super::super::aggregates::scalar_array::ByteSliceArrayAliasPlan;
    use super::{VectorMemoryReason, VectorResidencyDecision, VectorSsaPlan, VectorSsaSpec};
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometries};
    use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
    use legalized_operations::{
        LegalizedScalarInstruction, LegalizedScalarReturn, LegalizedScalarReturnValue,
        LegalizedScalarTerminator, LegalizedStructuralContract,
    };
    use operation_evidence::provenance::EffectLink;
    use operation_operands::place_facts::{PlaceFact, PlaceRegisterClass};
    use register_environment::baseline_target_register_environment;
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, OperationId, ScalarType,
    };
    use std::sync::Arc;
    use target::{NativeTarget, X86FeatureSet};
    use terminal_psi::{
        ArrayExtent, StructuralPlaceDeclaration, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityTableBuilder,
    };

    let target = NativeTarget::macos_arm64();
    let environment = baseline_target_register_environment(target).unwrap();
    let constraints = environment.selected_keys();
    let block_id = BlockId::new(1).unwrap();
    let element_type = StructuralTypeId::new(1).unwrap();
    let array_type = StructuralTypeId::new(2).unwrap();
    let literal_place = PlaceId::new(1).unwrap();
    let input_place = PlaceId::new(2).unwrap();
    let simd_place = PlaceId::new(3).unwrap();
    let unused_vector_place = PlaceId::new(4).unwrap();
    let mut names = TerminalIdentityTableBuilder::default();
    let byte_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let array_declaration = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        quotient_carrier: None,
        id: array_type,
        identity: names.intern("[u8; 16]"),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::FixedArray {
            element: element_type,
            length: ArrayExtent::Literal(16),
        },
        scalar_restriction: None,
        requires: Vec::new(),
    };
    let structural_types = vec![
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: element_type,
            identity: names.intern("u8"),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::PrimitiveScalar(byte_scalar),
            scalar_restriction: None,
            requires: Vec::new(),
        },
        array_declaration.clone(),
    ];
    let make_inst =
        |operation_raw: u64, kind: LegalizedScalarInstructionKind| LegalizedScalarInstruction {
            operation: OperationId::new(operation_raw).unwrap(),
            result: None,
            kind,
            work: Vec::new().into(),
            effect: EffectLink {
                input: operation_raw,
                output: operation_raw + 1,
            },
            ownership: Vec::new().into(),
        };
    let literal_declaration = StructuralPlaceDeclaration {
        id: literal_place,
        kind: semantic_vocabulary::StructuralPlaceKind::Result,
    };
    let simd_result = StructuralOperationResult {
        place: simd_place,
        structural_type: array_type,
        multiplicity: StructuralMultiplicity::Unrestricted,
        claims: Vec::new().into(),
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
        qualification_establishments: Vec::new().into(),
    };
    let input_argument = StructuralArgument {
        place: input_place,
        access: StructuralAccess::SharedBorrow,
        path: Vec::new().into(),
    };
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(target),
        &CallSignature {
            parameters: Vec::new(),
            result: None,
        },
    )
    .unwrap();
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan,
        parameters: Vec::new(),
        entry_block: block_id,
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: structural_types.into(),
            parameters: std::sync::Arc::from([]),
            structural_places: std::sync::Arc::from([]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        blocks: vec![crate::test_support::fixtures::BlockFixture {
            id: block_id,
            parameters: Vec::new(),
            structural_parameters: Arc::from([]),
            instructions: vec![
                make_inst(
                    1,
                    LegalizedScalarInstructionKind::EstablishByteSequenceLiteral {
                        destination: literal_declaration,
                        structural_type: array_declaration,
                        bytes: vec![0u8; 16].into(),
                    },
                ),
                make_inst(
                    2,
                    LegalizedScalarInstructionKind::PackedIntegerBinary {
                        result: simd_result,
                        operation: IntBinary::WrappingAddU8x16,
                        left: input_argument.clone(),
                        right: input_argument,
                    },
                ),
            ],
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(1).unwrap(),
                value: LegalizedScalarReturnValue::Unit,
                work: Vec::new().into(),
                effect: EffectLink {
                    input: 1,
                    output: 2,
                },
                ownership: Vec::new().into(),
            }),
        }],
    };
    let fixture = crate::test_support::fixture_slab(function.clone());
    let geometries = NativeGeometries::new(
        std::iter::once(fixture.header().native_layout_inputs()),
        target,
    )
    .unwrap();
    let (declaration, inputs) = fixture.header().native_layout_inputs();
    let source = NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
    let place_facts = vec![
        PlaceFact {
            place: literal_place,
            structural_type: array_type,
            byte_size: 16,
            alignment: 16,
            reg_class: PlaceRegisterClass::Vector128,
            escapes_address: false,
        },
        PlaceFact {
            place: simd_place,
            structural_type: array_type,
            byte_size: 16,
            alignment: 16,
            reg_class: PlaceRegisterClass::Vector128,
            escapes_address: false,
        },
        PlaceFact {
            place: unused_vector_place,
            structural_type: array_type,
            byte_size: 16,
            alignment: 16,
            reg_class: PlaceRegisterClass::Vector128,
            escapes_address: false,
        },
    ];
    let aliasing = PlaceAliasingFacts::analyze(&source, true);
    let byte_slice_aliases = ByteSliceArrayAliasPlan::analyze(
        &legalized_operations::native_geometry::NativeBody::from_slab(&fixture),
        &aliasing,
        None,
    );
    let plan = VectorSsaPlan::analyze(
        &source,
        super::VectorSsaAnalysisInputs {
            place_facts: &place_facts,
            selected_positions: &[0],
            wide_features: None,
            deployment_features: X86FeatureSet::EMPTY,
            target_env: target,
            constraints: &constraints,
            allow_vector128_copy: true,
            place_aliasing: &aliasing,
            publication: None,
            byte_slice_aliases: &byte_slice_aliases,
        },
    );
    assert_eq!(
        plan.decision(simd_place),
        Some(VectorResidencyDecision::RegisterSsa(VectorSsaSpec {
            total_bytes: 16,
            chunk_bytes: 16,
        }))
    );
    assert_eq!(
        plan.decision(literal_place),
        Some(VectorResidencyDecision::MemoryRequired(
            VectorMemoryReason::ByteLiteralOrAliasedByteSlice
        ))
    );
    assert_eq!(
        plan.decision(unused_vector_place),
        Some(VectorResidencyDecision::MemoryRequired(
            VectorMemoryReason::NonVectorProducerInstruction
        ))
    );
}

#[test]
fn vector_ssa_rejects_multiple_staged_scalar_lane_reads_on_same_chunk() {
    use super::super::aggregates::place_aliasing::PlaceAliasingFacts;
    use super::super::aggregates::scalar_array::ByteSliceArrayAliasPlan;
    use super::{VectorMemoryReason, VectorResidencyDecision, VectorSsaPlan, VectorSsaSpec};
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometries};
    use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
    use legalized_operations::{
        LegalizedScalarInstruction, LegalizedScalarReturn, LegalizedScalarReturnValue,
        LegalizedScalarTerminator, LegalizedStructuralContract, LegalizedValueDefinition,
    };
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use operation_operands::place_facts::{PlaceFact, PlaceRegisterClass};
    use register_environment::baseline_target_register_environment;
    use semantic_vocabulary::{
        BlockId, ClosedIntegerType, ClosedScalarType, EdgeId, IntegerSign, IntegerType, MachineId,
        OperationId, ScalarType, ValueId,
    };
    use std::sync::Arc;
    use target::{NativeTarget, X86FeatureSet};
    use terminal_psi::{
        ArrayExtent, StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityTableBuilder,
    };

    let run_case = |target: NativeTarget, read_count: usize| {
        let environment = baseline_target_register_environment(target).unwrap();
        let constraints = environment.selected_keys();
        let block_id = BlockId::new(1).unwrap();
        let element_type = StructuralTypeId::new(1).unwrap();
        let array_type = StructuralTypeId::new(2).unwrap();
        let input_place = PlaceId::new(1).unwrap();
        let simd_place = PlaceId::new(2).unwrap();
        let mut names = TerminalIdentityTableBuilder::default();
        let byte_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let closed_u8 =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let structural_types = vec![
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: element_type,
                identity: names.intern("u8"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(byte_scalar),
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: array_type,
                identity: names.intern("[u8; 16]"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::FixedArray {
                    element: element_type,
                    length: ArrayExtent::Literal(16),
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
        ];
        let simd_result = StructuralOperationResult {
            place: simd_place,
            structural_type: array_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            claims: Vec::new().into(),
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
        };
        let input_argument = StructuralArgument {
            place: input_place,
            access: StructuralAccess::SharedBorrow,
            path: Vec::new().into(),
        };
        let mut instructions = vec![LegalizedScalarInstruction {
            operation: OperationId::new(1).unwrap(),
            result: None,
            kind: LegalizedScalarInstructionKind::PackedIntegerBinary {
                result: simd_result,
                operation: IntBinary::WrappingAddU8x16,
                left: input_argument.clone(),
                right: input_argument,
            },
            work: Vec::new().into(),
            effect: EffectLink {
                input: 1,
                output: 2,
            },
            ownership: Vec::new().into(),
        }];
        for lane in 0..read_count {
            let op_raw = (lane + 2) as u64;
            instructions.push(LegalizedScalarInstruction {
                operation: OperationId::new(op_raw).unwrap(),
                result: Some(LegalizedValueDefinition {
                    value: ValueId::new(op_raw).unwrap(),
                    scalar_type: closed_u8,
                    definition_site: ValueDefinitionSite::Node {
                        block: block_id,
                        node: lane as u32,
                    },
                }),
                kind: LegalizedScalarInstructionKind::PrimitiveScalarRead {
                    storage_scalar: byte_scalar,
                    source: simd_place,
                    path: vec![StructuralPathSegment::FixedIndex(lane as u64)].into(),
                    indices: Vec::new().into(),
                },
                work: Vec::new().into(),
                effect: EffectLink {
                    input: op_raw,
                    output: op_raw + 1,
                },
                ownership: Vec::new().into(),
            });
        }
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(target),
            &CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap();
        let function = crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan,
            parameters: Vec::new(),
            entry_block: block_id,
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: structural_types.into(),
                parameters: std::sync::Arc::from([]),
                structural_places: std::sync::Arc::from([
                    terminal_psi::StructuralPlaceDeclaration {
                        id: simd_place,
                        kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                            producer: OperationId::new(1).unwrap(),
                            structural_type: array_type,
                        },
                    },
                ]),
                entry_claims: std::sync::Arc::from([]),
                block_entry_claims: std::sync::Arc::from([]),
                published_service_ceiling: std::sync::Arc::from([]),
            }),
            blocks: vec![crate::test_support::fixtures::BlockFixture {
                id: block_id,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions,
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    value: LegalizedScalarReturnValue::Unit,
                    work: Vec::new().into(),
                    effect: EffectLink {
                        input: 100,
                        output: 101,
                    },
                    ownership: Vec::new().into(),
                }),
            }],
        };
        let fixture = crate::test_support::fixture_slab(function.clone());
        let geometries = NativeGeometries::new(
            std::iter::once(fixture.header().native_layout_inputs()),
            target,
        )
        .unwrap();
        let (declaration, inputs) = fixture.header().native_layout_inputs();
        let source = NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
        let place_facts = vec![PlaceFact {
            place: simd_place,
            structural_type: array_type,
            byte_size: 16,
            alignment: 16,
            reg_class: PlaceRegisterClass::Vector128,
            escapes_address: false,
        }];
        let aliasing = PlaceAliasingFacts::analyze(&source, true);
        let byte_slice_aliases = ByteSliceArrayAliasPlan::analyze(
            &legalized_operations::native_geometry::NativeBody::from_slab(&fixture),
            &aliasing,
            None,
        );
        VectorSsaPlan::analyze(
            &source,
            super::VectorSsaAnalysisInputs {
                place_facts: &place_facts,
                selected_positions: &[0],
                wide_features: None,
                deployment_features: X86FeatureSet::EMPTY,
                target_env: target,
                constraints: &constraints,
                allow_vector128_copy: true,
                place_aliasing: &aliasing,
                publication: None,
                byte_slice_aliases: &byte_slice_aliases,
            },
        )
        .decision(simd_place)
    };

    // On x86-64, byte lane reads lack direct register extraction and spill via
    // BoundaryStaging: 1 read stays admitted, while >= 2 reads on the same chunk
    // fall back to a single memory home instead of N stack spills.
    assert_eq!(
        run_case(NativeTarget::linux_x64(), 1),
        Some(VectorResidencyDecision::RegisterSsa(VectorSsaSpec {
            total_bytes: 16,
            chunk_bytes: 16,
        }))
    );
    assert_eq!(
        run_case(NativeTarget::linux_x64(), 2),
        Some(VectorResidencyDecision::MemoryRequired(
            VectorMemoryReason::UnsupportedScalarLaneRead
        ))
    );
    // On AArch64, 16-byte aligned byte lane reads use direct `umov` extraction
    // without stack staging, so multiple lane reads remain register-resident.
    assert_eq!(
        run_case(NativeTarget::macos_arm64(), 4),
        Some(VectorResidencyDecision::RegisterSsa(VectorSsaSpec {
            total_bytes: 16,
            chunk_bytes: 16,
        }))
    );
}

#[test]
fn vector_ssa_retains_block_parameter_with_multiple_staged_lane_reads() {
    use super::super::aggregates::place_aliasing::PlaceAliasingFacts;
    use super::super::aggregates::scalar_array::ByteSliceArrayAliasPlan;
    use super::{VectorResidencyDecision, VectorSsaPlan, VectorSsaSpec};
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometries};
    use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
    use legalized_operations::{
        LegalizedScalarInstruction, LegalizedScalarReturn, LegalizedScalarReturnValue,
        LegalizedScalarSuccessor, LegalizedScalarTerminator, LegalizedStructuralBinding,
        LegalizedStructuralContract, LegalizedValueDefinition,
    };
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use operation_operands::place_facts::{PlaceFact, PlaceRegisterClass};
    use operation_operands::values::AbstractStructuralBinding;
    use register_environment::baseline_target_register_environment;
    use semantic_vocabulary::{
        BlockId, ClosedIntegerType, ClosedScalarType, EdgeId, IntegerSign, IntegerType, MachineId,
        OperationId, ScalarType, ValueId,
    };
    use std::sync::Arc;
    use target::{NativeTarget, X86FeatureSet};
    use terminal_psi::{
        ArrayExtent, StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityTableBuilder,
    };

    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let constraints = environment.selected_keys();
    let entry_block = BlockId::new(1).unwrap();
    let loop_block = BlockId::new(2).unwrap();
    let element_type = StructuralTypeId::new(1).unwrap();
    let array_type = StructuralTypeId::new(2).unwrap();
    let input_place = PlaceId::new(1).unwrap();
    let init_place = PlaceId::new(2).unwrap();
    let loop_param_place = PlaceId::new(3).unwrap();
    let mut names = TerminalIdentityTableBuilder::default();
    let byte_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let closed_u8 =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let structural_types = vec![
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: element_type,
            identity: names.intern("u8"),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::PrimitiveScalar(byte_scalar),
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: array_type,
            identity: names.intern("[u8; 16]"),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::FixedArray {
                element: element_type,
                length: ArrayExtent::Literal(16),
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
    ];
    let init_result = StructuralOperationResult {
        place: init_place,
        structural_type: array_type,
        multiplicity: StructuralMultiplicity::Unrestricted,
        claims: Vec::new().into(),
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
        qualification_establishments: Vec::new().into(),
    };
    let input_arg = StructuralArgument {
        place: input_place,
        access: StructuralAccess::SharedBorrow,
        path: Vec::new().into(),
    };
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(target),
        &CallSignature {
            parameters: Vec::new(),
            result: None,
        },
    )
    .unwrap();
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan,
        parameters: Vec::new(),
        entry_block,
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: structural_types.into(),
            parameters: std::sync::Arc::from([]),
            structural_places: std::sync::Arc::from([
                terminal_psi::StructuralPlaceDeclaration {
                    id: init_place,
                    kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                        producer: OperationId::new(1).unwrap(),
                        structural_type: array_type,
                    },
                },
                terminal_psi::StructuralPlaceDeclaration {
                    id: loop_param_place,
                    kind: semantic_vocabulary::StructuralPlaceKind::BlockParameter {
                        block: loop_block,
                        position: 0,
                    },
                },
            ]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        blocks: vec![
            crate::test_support::fixtures::BlockFixture {
                id: entry_block,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions: vec![LegalizedScalarInstruction {
                    operation: OperationId::new(1).unwrap(),
                    result: None,
                    kind: LegalizedScalarInstructionKind::PackedIntegerBinary {
                        result: init_result,
                        operation: IntBinary::WrappingAddU8x16,
                        left: input_arg.clone(),
                        right: input_arg,
                    },
                    work: Vec::new().into(),
                    effect: EffectLink {
                        input: 1,
                        output: 2,
                    },
                    ownership: Vec::new().into(),
                }],
                terminator: LegalizedScalarTerminator::Jump {
                    successor: LegalizedScalarSuccessor {
                        edge: EdgeId::new(1).unwrap(),
                        target: loop_block,
                        bindings: Vec::new(),
                        structural_bindings: vec![LegalizedStructuralBinding {
                            semantic: AbstractStructuralBinding {
                                parameter: loop_param_place,
                                argument: StructuralArgument {
                                    place: init_place,
                                    access: StructuralAccess::Owned,
                                    path: Vec::new().into(),
                                },
                            },
                            indices: Vec::new().into(),
                        }],
                        cleanup_calls: Vec::new().into(),
                        work: Vec::new().into(),
                    },
                    effect: EffectLink {
                        input: 2,
                        output: 3,
                    },
                    ownership: Vec::new().into(),
                },
            },
            crate::test_support::fixtures::BlockFixture {
                id: loop_block,
                parameters: Vec::new(),
                structural_parameters: Arc::from([terminal_psi::StructuralParameterDeclaration {
                    place: loop_param_place,
                    position: 0,
                    structural_type: array_type,
                    access: StructuralAccess::Owned,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                }]),
                instructions: (0..2usize)
                    .map(|lane| {
                        let op_raw = (lane + 10) as u64;
                        LegalizedScalarInstruction {
                            operation: OperationId::new(op_raw).unwrap(),
                            result: Some(LegalizedValueDefinition {
                                value: ValueId::new(op_raw).unwrap(),
                                scalar_type: closed_u8,
                                definition_site: ValueDefinitionSite::Node {
                                    block: loop_block,
                                    node: lane as u32,
                                },
                            }),
                            kind: LegalizedScalarInstructionKind::PrimitiveScalarRead {
                                storage_scalar: byte_scalar,
                                source: loop_param_place,
                                path: vec![StructuralPathSegment::FixedIndex(lane as u64)].into(),
                                indices: Vec::new().into(),
                            },
                            work: Vec::new().into(),
                            effect: EffectLink {
                                input: op_raw,
                                output: op_raw + 1,
                            },
                            ownership: Vec::new().into(),
                        }
                    })
                    .collect(),
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(2).unwrap(),
                    value: LegalizedScalarReturnValue::Unit,
                    work: Vec::new().into(),
                    effect: EffectLink {
                        input: 100,
                        output: 101,
                    },
                    ownership: Vec::new().into(),
                }),
            },
        ],
    };
    let fixture = crate::test_support::fixture_slab(function.clone());
    let geometries = NativeGeometries::new(
        std::iter::once(fixture.header().native_layout_inputs()),
        target,
    )
    .unwrap();
    let (decl, inputs) = fixture.header().native_layout_inputs();
    let source = NativeFunction::new(&fixture, geometries.get(decl, inputs).unwrap());
    let place_facts = vec![
        PlaceFact {
            place: init_place,
            structural_type: array_type,
            byte_size: 16,
            alignment: 16,
            reg_class: PlaceRegisterClass::Vector128,
            escapes_address: false,
        },
        PlaceFact {
            place: loop_param_place,
            structural_type: array_type,
            byte_size: 16,
            alignment: 16,
            reg_class: PlaceRegisterClass::Vector128,
            escapes_address: false,
        },
    ];
    let aliasing = PlaceAliasingFacts::analyze(&source, true);
    let byte_slice_aliases = ByteSliceArrayAliasPlan::analyze(
        &legalized_operations::native_geometry::NativeBody::from_slab(&fixture),
        &aliasing,
        None,
    );
    let plan = VectorSsaPlan::analyze(
        &source,
        super::VectorSsaAnalysisInputs {
            place_facts: &place_facts,
            selected_positions: &[0, 1],
            wide_features: None,
            deployment_features: X86FeatureSet::EMPTY,
            target_env: target,
            constraints: &constraints,
            allow_vector128_copy: true,
            place_aliasing: &aliasing,
            publication: None,
            byte_slice_aliases: &byte_slice_aliases,
        },
    );
    assert_eq!(
        plan.decision(loop_param_place),
        Some(VectorResidencyDecision::RegisterSsa(VectorSsaSpec {
            total_bytes: 16,
            chunk_bytes: 16,
        }))
    );
}

#[test]
fn vector_ssa_retains_block_parameter_across_memory_backed_leaf_copy_and_fails_closed() {
    use super::super::aggregates::place_aliasing::PlaceAliasingFacts;
    use super::super::aggregates::scalar_array::ByteSliceArrayAliasPlan;
    use super::{VectorMemoryReason, VectorResidencyDecision, VectorSsaPlan, VectorSsaSpec};
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometries};
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
    use legalized_operations::{
        LegalizedScalarInstruction, LegalizedScalarReturn, LegalizedScalarReturnValue,
        LegalizedScalarSuccessor, LegalizedScalarTerminator, LegalizedStructuralBinding,
        LegalizedStructuralContract, LegalizedValueDefinition,
    };
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use operation_operands::place_facts::{PlaceFact, PlaceRegisterClass};
    use operation_operands::structural_stores::StructuralCopyPath;
    use operation_operands::values::AbstractStructuralBinding;
    use register_environment::baseline_target_register_environment;
    use semantic_vocabulary::{
        BlockId, ClosedIntegerType, ClosedScalarType, EdgeId, IntegerSign, IntegerType, MachineId,
        OperationId, ScalarType, ValueId,
    };
    use std::sync::Arc;
    use target::{NativeTarget, X86FeatureSet};
    use terminal_psi::{
        ArrayExtent, StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityTableBuilder,
    };

    let run_case = |copy_byte_offset: u32,
                    copy_byte_size: u32,
                    use_reference_result: bool|
     -> (
        Option<VectorResidencyDecision>,
        Option<VectorResidencyDecision>,
        Option<VectorResidencyDecision>,
    ) {
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let constraints = environment.selected_keys();
        let entry_block = BlockId::new(1).unwrap();
        let loop_block = BlockId::new(2).unwrap();
        let element_type = StructuralTypeId::new(1).unwrap();
        let array_type = StructuralTypeId::new(2).unwrap();
        let ref_type = StructuralTypeId::new(3).unwrap();
        let input_place = PlaceId::new(1).unwrap();
        let init_place = PlaceId::new(2).unwrap();
        let loop_param_place = PlaceId::new(3).unwrap();
        let exit_copy_place = PlaceId::new(4).unwrap();
        let mut names = TerminalIdentityTableBuilder::default();
        let byte_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let closed_u8 =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let copy_result_type = if use_reference_result {
            ref_type
        } else {
            array_type
        };
        let structural_types = vec![
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: element_type,
                identity: names.intern("u8"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(byte_scalar),
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: array_type,
                identity: names.intern("[u8; 16]"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::FixedArray {
                    element: element_type,
                    length: ArrayExtent::Literal(16),
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: ref_type,
                identity: names.intern("@[u8; 16]"),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Reference {
                    referent: array_type,
                    access: StructuralAccess::SharedBorrow,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
        ];
        let init_result = StructuralOperationResult {
            place: init_place,
            structural_type: array_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            claims: Vec::new().into(),
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
        };
        let exit_copy_result = StructuralOperationResult {
            place: exit_copy_place,
            structural_type: copy_result_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            claims: Vec::new().into(),
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
        };
        let input_arg = StructuralArgument {
            place: input_place,
            access: StructuralAccess::SharedBorrow,
            path: Vec::new().into(),
        };
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(target),
            &CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap();
        let mut loop_instructions = vec![LegalizedScalarInstruction {
            operation: OperationId::new(2).unwrap(),
            result: None,
            kind: LegalizedScalarInstructionKind::StructuralLeafCopy {
                result: exit_copy_result,
                source: loop_param_place,
                path: StructuralCopyPath::Ordinary(Vec::new()),
                byte_offset: copy_byte_offset,
                shape: ValueShape::integer(copy_byte_size, 1),
                indices: Vec::new().into(),
            },
            work: Vec::new().into(),
            effect: EffectLink {
                input: 4,
                output: 5,
            },
            ownership: Vec::new().into(),
        }];
        for lane in 0..2usize {
            let op_raw = (lane + 10) as u64;
            loop_instructions.push(LegalizedScalarInstruction {
                operation: OperationId::new(op_raw).unwrap(),
                result: Some(LegalizedValueDefinition {
                    value: ValueId::new(op_raw).unwrap(),
                    scalar_type: closed_u8,
                    definition_site: ValueDefinitionSite::Node {
                        block: loop_block,
                        node: (lane + 1) as u32,
                    },
                }),
                kind: LegalizedScalarInstructionKind::PrimitiveScalarRead {
                    storage_scalar: byte_scalar,
                    source: exit_copy_place,
                    path: vec![StructuralPathSegment::FixedIndex(lane as u64)].into(),
                    indices: Vec::new().into(),
                },
                work: Vec::new().into(),
                effect: EffectLink {
                    input: op_raw,
                    output: op_raw + 1,
                },
                ownership: Vec::new().into(),
            });
        }
        let function = crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan,
            parameters: Vec::new(),
            entry_block,
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: structural_types.into(),
                parameters: std::sync::Arc::from([]),
                structural_places: std::sync::Arc::from([
                    terminal_psi::StructuralPlaceDeclaration {
                        id: init_place,
                        kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                            producer: OperationId::new(1).unwrap(),
                            structural_type: array_type,
                        },
                    },
                    terminal_psi::StructuralPlaceDeclaration {
                        id: loop_param_place,
                        kind: semantic_vocabulary::StructuralPlaceKind::BlockParameter {
                            block: loop_block,
                            position: 0,
                        },
                    },
                    terminal_psi::StructuralPlaceDeclaration {
                        id: exit_copy_place,
                        kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                            producer: OperationId::new(2).unwrap(),
                            structural_type: copy_result_type,
                        },
                    },
                ]),
                entry_claims: std::sync::Arc::from([]),
                block_entry_claims: std::sync::Arc::from([]),
                published_service_ceiling: std::sync::Arc::from([]),
            }),
            blocks: vec![
                crate::test_support::fixtures::BlockFixture {
                    id: entry_block,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions: vec![LegalizedScalarInstruction {
                        operation: OperationId::new(1).unwrap(),
                        result: None,
                        kind: LegalizedScalarInstructionKind::PackedIntegerBinary {
                            result: init_result,
                            operation: IntBinary::WrappingAddU8x16,
                            left: input_arg.clone(),
                            right: input_arg,
                        },
                        work: Vec::new().into(),
                        effect: EffectLink {
                            input: 1,
                            output: 2,
                        },
                        ownership: Vec::new().into(),
                    }],
                    terminator: LegalizedScalarTerminator::Jump {
                        successor: LegalizedScalarSuccessor {
                            edge: EdgeId::new(1).unwrap(),
                            target: loop_block,
                            bindings: Vec::new(),
                            structural_bindings: vec![LegalizedStructuralBinding {
                                semantic: AbstractStructuralBinding {
                                    parameter: loop_param_place,
                                    argument: StructuralArgument {
                                        place: init_place,
                                        access: StructuralAccess::Owned,
                                        path: Vec::new().into(),
                                    },
                                },
                                indices: Vec::new().into(),
                            }],
                            cleanup_calls: Vec::new().into(),
                            work: Vec::new().into(),
                        },
                        effect: EffectLink {
                            input: 2,
                            output: 3,
                        },
                        ownership: Vec::new().into(),
                    },
                },
                crate::test_support::fixtures::BlockFixture {
                    id: loop_block,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([
                        terminal_psi::StructuralParameterDeclaration {
                            place: loop_param_place,
                            position: 0,
                            structural_type: array_type,
                            access: StructuralAccess::Owned,
                            multiplicity: StructuralMultiplicity::Unrestricted,
                            qualifications: Vec::new().into(),
                            projected_qualifications: Vec::new().into(),
                            additional_input_qualifications: Vec::new().into(),
                        },
                    ]),
                    instructions: loop_instructions,
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: EdgeId::new(2).unwrap(),
                        value: LegalizedScalarReturnValue::Unit,
                        work: Vec::new().into(),
                        effect: EffectLink {
                            input: 100,
                            output: 101,
                        },
                        ownership: Vec::new().into(),
                    }),
                },
            ],
        };
        let fixture = crate::test_support::fixture_slab(function.clone());
        let geometries = NativeGeometries::new(
            std::iter::once(fixture.header().native_layout_inputs()),
            target,
        )
        .unwrap();
        let (declaration, inputs) = fixture.header().native_layout_inputs();
        let source = NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
        let place_facts = vec![
            PlaceFact {
                place: init_place,
                structural_type: array_type,
                byte_size: 16,
                alignment: 16,
                reg_class: PlaceRegisterClass::Vector128,
                escapes_address: false,
            },
            PlaceFact {
                place: loop_param_place,
                structural_type: array_type,
                byte_size: 16,
                alignment: 16,
                reg_class: PlaceRegisterClass::Vector128,
                escapes_address: false,
            },
            PlaceFact {
                place: exit_copy_place,
                structural_type: copy_result_type,
                byte_size: copy_byte_size,
                alignment: 16,
                reg_class: PlaceRegisterClass::Vector128,
                escapes_address: false,
            },
        ];
        let aliasing = PlaceAliasingFacts::analyze(&source, true);
        let byte_slice_aliases = ByteSliceArrayAliasPlan::analyze(
            &legalized_operations::native_geometry::NativeBody::from_slab(&fixture),
            &aliasing,
            None,
        );
        let plan = VectorSsaPlan::analyze(
            &source,
            super::VectorSsaAnalysisInputs {
                place_facts: &place_facts,
                selected_positions: &[0, 1],
                wide_features: None,
                deployment_features: X86FeatureSet::EMPTY,
                target_env: target,
                constraints: &constraints,
                allow_vector128_copy: true,
                place_aliasing: &aliasing,
                publication: None,
                byte_slice_aliases: &byte_slice_aliases,
            },
        );
        (
            plan.decision(init_place),
            plan.decision(loop_param_place),
            plan.decision(exit_copy_place),
        )
    };

    // Positive twin: a full-width offset-0 copy into a memory-backed post-loop
    // local with multiple staged scalar lane reads spills once into that local
    // while keeping the source loop-carried block parameter in vector SSA.
    let (init_ok, loop_ok, exit_ok) = run_case(0, 16, false);
    assert_eq!(
        init_ok,
        Some(VectorResidencyDecision::RegisterSsa(VectorSsaSpec {
            total_bytes: 16,
            chunk_bytes: 16,
        }))
    );
    assert_eq!(
        loop_ok,
        Some(VectorResidencyDecision::RegisterSsa(VectorSsaSpec {
            total_bytes: 16,
            chunk_bytes: 16,
        }))
    );
    assert_eq!(
        exit_ok,
        Some(VectorResidencyDecision::MemoryRequired(
            VectorMemoryReason::UnsupportedScalarLaneRead
        ))
    );

    // Negative twin 1: a non-zero offset copy cannot use full-value vector
    // store emission and must fail closed.
    let (_, loop_offset_reject, _) = run_case(4, 16, false);
    assert_eq!(
        loop_offset_reject,
        Some(VectorResidencyDecision::MemoryRequired(
            VectorMemoryReason::UnsupportedConsumerInstruction
        ))
    );

    // Negative twin 2: a mismatched copy byte size must fail closed.
    let (_, loop_size_reject, _) = run_case(0, 8, false);
    assert_eq!(
        loop_size_reject,
        Some(VectorResidencyDecision::MemoryRequired(
            VectorMemoryReason::UnsupportedConsumerInstruction
        ))
    );

    // Negative twin 3: copying into a reference-typed destination must fail
    // closed instead of storing raw vector bytes into a reference slot.
    let (_, loop_ref_reject, _) = run_case(0, 16, true);
    assert_eq!(
        loop_ref_reject,
        Some(VectorResidencyDecision::MemoryRequired(
            VectorMemoryReason::UnsupportedConsumerInstruction
        ))
    );
}
