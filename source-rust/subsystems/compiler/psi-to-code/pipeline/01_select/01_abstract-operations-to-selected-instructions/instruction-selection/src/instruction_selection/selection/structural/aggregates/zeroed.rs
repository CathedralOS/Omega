// Zeroed structural local (`EstablishZeroedStructural`) lowering: elides deferred or overwritten-before-read
// locals, coalesces contiguous leaf stores into wide vector/scalar chunks, and falls back to `whole_home`.

use super::super::{Builder, SelectedMemoryAccessRole};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::local_storage;
use crate::instruction_selection::selection::extent_copy;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;

const INLINE_MAX_LEAF_STORES: usize = 8;

pub(crate) fn establish(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (established, shape) =
        crate::instruction_selection::selection::zeroed_structural_input::home(
            source,
            Some(row.payload()),
            row.result,
        )
        .ok_or(SelectedInstructionError::custody())?;
    if builder
        .transport
        .place_aliasing
        .is_deferred_establish(row.operation, established.place)
        || builder
            .transport
            .place_aliasing
            .is_direct_zero_store_establish(row.operation, established.place)
    {
        builder
            .pending_provenance
            .extend_operations([row.operation]);
        builder
            .pending_provenance
            .extend_work(row.work.iter().cloned());
        return Ok(());
    }
    if let Some(vec_spec) = builder.transport.vector_ssa.spec(established.place)
        && shape.byte_size == vec_spec.total_bytes
        && super::super::vector_ssa::emit_zero_into_packed_vectors(
            builder,
            row,
            established.place,
            vec_spec,
        )?
    {
        return Ok(());
    }
    if builder
        .transport
        .place_aliasing
        .is_direct_indirect_return_record(row.operation, established.place)
        && let Some(result_pointer) = builder.transport.result_pointer
        && let Some(destination) = source
            .structural
            .as_ref()
            .and_then(|signature| signature.result.as_ref())
            .map(|returned| returned.place)
    {
        let before = builder.instructions.len();
        if shape.byte_size != 0 {
            zero_home(
                source,
                row,
                builder,
                established,
                destination,
                result_pointer,
                shape.byte_size,
            )?;
        }
        if builder.instructions.len() == before {
            builder
                .pending_provenance
                .extend_operations([row.operation]);
            builder
                .pending_provenance
                .extend_work(row.work.iter().cloned());
        }
        builder
            .transport
            .pointers
            .push((established.place, result_pointer));
        return Ok(());
    }
    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        established.place,
        shape.byte_size.max(1),
        shape.alignment,
    );
    let pointer = local_storage::address(builder, row, slot, 0, shape.byte_size.max(1), true)?;
    if shape.byte_size != 0
        && !builder
            .transport
            .place_aliasing
            .is_overwritten_before_read(row.operation, established.place)
    {
        zero_home(
            source,
            row,
            builder,
            established,
            established.place,
            pointer,
            shape.byte_size,
        )?;
    }
    builder
        .transport
        .pointers
        .push((established.place, pointer));
    Ok(())
}

fn zero_home(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
    established: &terminal_psi::StructuralOperationResult,
    destination: semantic_vocabulary::PlaceId,
    pointer: selected_instructions::VirtualRegisterId,
    byte_size: u32,
) -> Result<(), SelectedInstructionError> {
    let max_width = super::super::zero_fill::vector_zero_max_width(builder);
    let (inline_max_bytes, inline_max_stores) = if max_width >= 16 {
        (
            super::super::zero_fill::INLINE_HOME_MAX_BYTES,
            super::super::zero_fill::INLINE_VECTOR_MAX_STORES,
        )
    } else {
        (extent_copy::INLINE_MAX_BYTES, INLINE_MAX_LEAF_STORES)
    };
    let leaf_stores = (byte_size <= inline_max_bytes)
        .then(|| {
            crate::instruction_selection::selection::zeroed_structural_input::storage(
                source,
                established,
            )
            .map(|stores| coalesce_leaf_stores_with_max(stores, max_width))
        })
        .flatten()
        .filter(|stores| stores.len() <= inline_max_stores);
    match leaf_stores {
        Some(stores) => super::super::zero_fill::emit_zero_chunks(
            builder,
            row,
            destination,
            pointer,
            &stores,
            SelectedMemoryAccessRole::WritePlace,
        ),
        None => super::super::zero_fill::whole_home(
            builder,
            row,
            destination,
            pointer,
            byte_size,
            SelectedMemoryAccessRole::WritePlace,
        ),
    }
}

// Coalesce contiguous leaf zero writes into 16/8/4/2/1-byte chunks (or 8/4/2/1
// on scalar-only targets) before checking the inline store limit so arrays up
// to 256 bytes lower to straight-line SIMD zero stores instead of `ZeroBytes`
// loops (and expose their local slot cleanly to `SelectedPackedVectorPromotion`
// and dead-zero-init elision), without spanning across padding gaps between
// separated fields.
#[cfg(test)]
fn coalesce_leaf_stores(stores: Vec<(u32, u8)>) -> Vec<(u32, u8)> {
    coalesce_leaf_stores_with_max(stores, 8)
}

pub(crate) fn coalesce_leaf_stores_with_max(
    mut stores: Vec<(u32, u8)>,
    max_width: u32,
) -> Vec<(u32, u8)> {
    // Even a single leaf may exceed the target store width or need a partial tail.
    if !stores.is_sorted_by_key(|&(offset, width)| (offset, std::cmp::Reverse(width))) {
        stores.sort_unstable_by_key(|&(offset, width)| (offset, std::cmp::Reverse(width)));
    }
    let mut coalesced = Vec::new();
    let mut iter = stores.into_iter();
    if let Some((first_offset, first_width)) = iter.next() {
        let mut run_start = first_offset;
        let mut run_end = first_offset.saturating_add(u32::from(first_width));
        for (offset, width) in iter {
            let end = offset.saturating_add(u32::from(width));
            if offset <= run_end {
                run_end = run_end.max(end);
            } else {
                for (chunk_off, chunk_width) in
                    extent_copy::chunks_with_max(run_end - run_start, max_width)
                {
                    coalesced.push((run_start + chunk_off, chunk_width));
                }
                run_start = offset;
                run_end = end;
            }
        }
        for (chunk_off, chunk_width) in extent_copy::chunks_with_max(run_end - run_start, max_width)
        {
            coalesced.push((run_start + chunk_off, chunk_width));
        }
    }
    coalesced
}

#[cfg(test)]
mod tests {
    use super::{coalesce_leaf_stores, establish};
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometries};
    use crate::instruction_selection::selection::construction::scalar_graph::operation_control::OpenBlock;
    use crate::instruction_selection::selection::structural::access_lifecycles::tests::with_builder;
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
    use legalized_operations::{
        LegalizedScalarInstruction, LegalizedScalarInstructionKind, LegalizedScalarReturn,
        LegalizedScalarReturnValue, LegalizedScalarTerminator, LegalizedStructuralContract,
    };
    use operation_evidence::provenance::EffectLink;
    use selected_instructions::{SelectedBlockId, SelectedBlockOrigin, SelectedInstructionKind};
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, OperationId, PlaceId, ScalarType,
        StructuralTypeId,
    };
    use target::NativeTarget;
    use terminal_psi::{
        ArrayExtent, StructuralMultiplicity, StructuralOperationResult, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityTableBuilder,
    };

    fn run_zeroed_u8_array(length: u64) -> Vec<SelectedInstructionKind> {
        run_zeroed_u8_array_for_target_with_x86_features(
            NativeTarget::host(),
            length,
            true,
            target::X86FeatureSet::from_feature(target::X86TargetFeature::Avx2),
        )
    }

    fn run_zeroed_u8_array_with_vector_policy(
        length: u64,
        allow_vector128_copy: bool,
    ) -> Vec<SelectedInstructionKind> {
        run_zeroed_u8_array_for_target_with_x86_features(
            NativeTarget::host(),
            length,
            allow_vector128_copy,
            target::X86FeatureSet::from_feature(target::X86TargetFeature::Avx2),
        )
    }

    fn run_zeroed_u8_array_for_target(
        target: NativeTarget,
        length: u64,
        allow_vector128_copy: bool,
    ) -> Vec<SelectedInstructionKind> {
        run_zeroed_u8_array_for_target_with_x86_features(
            target,
            length,
            allow_vector128_copy,
            target::X86FeatureSet::from_feature(target::X86TargetFeature::Avx2),
        )
    }

    fn run_zeroed_u8_array_for_target_with_x86_features(
        target: NativeTarget,
        length: u64,
        allow_vector128_copy: bool,
        x86_deployment_features: target::X86FeatureSet,
    ) -> Vec<SelectedInstructionKind> {
        let mut kinds = Vec::new();
        with_builder(target, |builder, _| {
            builder.allow_vector128_copy = allow_vector128_copy;
            builder.x86_deployment_features = x86_deployment_features;
            let block_id = BlockId::new(1).unwrap();
            builder.open_block = Some(OpenBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(block_id),
                start: 0,
            });
            builder.next_block = 1;
            let mut names = TerminalIdentityTableBuilder::default();
            let u8_ty = StructuralTypeId::new(1).unwrap();
            let array_type = StructuralTypeId::new(2).unwrap();
            let u8_scalar =
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
            let types = vec![
                StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: u8_ty,
                    identity: names.intern("u8"),
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::PrimitiveScalar(u8_scalar),
                    scalar_restriction: None,
                    requires: Vec::new(),
                },
                StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: array_type,
                    identity: names.intern("[u8; N]"),
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::FixedArray {
                        element: u8_ty,
                        length: ArrayExtent::Literal(length),
                    },
                    scalar_restriction: None,
                    requires: Vec::new(),
                },
            ];
            let arr_op = OperationId::new(10).unwrap();
            let arr_place = PlaceId::new(1).unwrap();
            let row = LegalizedScalarInstruction {
                operation: arr_op,
                result: None,
                kind: LegalizedScalarInstructionKind::EstablishZeroedStructural {
                    result: StructuralOperationResult {
                        place: arr_place,
                        structural_type: array_type,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    },
                    shape: ValueShape::integer(length as u32, 1),
                },
                work: Vec::new().into(),
                effect: EffectLink {
                    input: 0,
                    output: 1,
                },
                ownership: Vec::new().into(),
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
                    structural_types: types.into(),
                    parameters: std::sync::Arc::from([]),
                    structural_places: std::sync::Arc::from([]),
                    entry_claims: std::sync::Arc::from([]),
                    block_entry_claims: std::sync::Arc::from([]),
                    published_service_ceiling: std::sync::Arc::from([]),
                }),
                blocks: vec![crate::test_support::fixtures::BlockFixture {
                    id: block_id,
                    parameters: Vec::new(),
                    structural_parameters: Default::default(),
                    instructions: vec![row.clone()],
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
            let source =
                NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
            establish(&source, &super::EmissionRow::fixture(&row), builder).unwrap();
            kinds = builder.instructions.iter().map(|ins| ins.kind).collect();
        });
        kinds
    }

    #[test]
    fn single_leaf_respects_store_width_and_exact_extent() {
        assert_eq!(coalesce_leaf_stores(vec![(8, 16)]), vec![(8, 8), (16, 8)]);
        assert_eq!(
            super::coalesce_leaf_stores_with_max(vec![(4, 19)], 16),
            vec![(4, 16), (20, 2), (22, 1)]
        );
    }

    #[test]
    fn coalesce_leaf_stores_merges_contiguous_bytes_without_crossing_padding() {
        let desc: Vec<(u32, u8)> = (0..16).rev().map(|byte_offset| (byte_offset, 1)).collect();
        assert_eq!(coalesce_leaf_stores(desc), vec![(0, 8), (8, 8)]);

        let bytes64: Vec<(u32, u8)> = (0..64).map(|byte_offset| (byte_offset, 1)).collect();
        assert_eq!(
            coalesce_leaf_stores(bytes64),
            (0..8)
                .map(|store_index| (store_index * 8, 8))
                .collect::<Vec<_>>()
        );

        let padded = vec![(4, 4), (0, 1)];
        assert_eq!(coalesce_leaf_stores(padded), vec![(0, 1), (4, 4)]);
    }

    #[test]
    fn u8x16_zero_init_selects_packed_16_byte_store_without_zero_bytes_loop() {
        let kinds = run_zeroed_u8_array(16);
        assert!(
            !kinds
                .iter()
                .any(|kind| matches!(kind, SelectedInstructionKind::ZeroBytes)),
            "16-byte array zero-init must not fall back to ZeroBytes: {kinds:?}"
        );
        assert!(
            kinds
                .iter()
                .any(|kind| matches!(kind, SelectedInstructionKind::PackedMaterializeZero)),
            "16-byte array zero-init should materialize a zero vector: {kinds:?}"
        );
        let packed_stores: Vec<u32> = kinds
            .iter()
            .filter_map(|kind| {
                if let SelectedInstructionKind::PackedStore128 { byte_offset } = *kind {
                    Some(byte_offset)
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(packed_stores, vec![0]);
    }

    #[test]
    fn u8x64_and_256b_zero_init_select_packed_256_byte_stores() {
        // x86-64 supports 256-bit zero stores (`PackedStore256`) with a 128-bit
        // tail for 48B; AArch64 NEON maxes out at 128-bit (`PackedStore128`).
        let kinds48 = run_zeroed_u8_array_for_target(NativeTarget::linux_x64(), 48, true);
        assert!(
            kinds48
                .iter()
                .any(|kind| matches!(kind, SelectedInstructionKind::PackedMaterializeZero256)),
            "48-byte array zero-init on x86_64 must materialize 256-bit zero vector: {kinds48:?}"
        );
        assert!(
            kinds48
                .iter()
                .any(|kind| matches!(kind, SelectedInstructionKind::PackedMaterializeZero)),
            "48-byte array zero-init on x86_64 must materialize 128-bit zero vector for 16B tail: {kinds48:?}"
        );
        let offsets48_256: Vec<u32> = kinds48
            .iter()
            .filter_map(|kind| {
                if let SelectedInstructionKind::PackedStore256 { byte_offset } = *kind {
                    Some(byte_offset)
                } else {
                    None
                }
            })
            .collect();
        let offsets48_128: Vec<u32> = kinds48
            .iter()
            .filter_map(|kind| {
                if let SelectedInstructionKind::PackedStore128 { byte_offset } = *kind {
                    Some(byte_offset)
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(offsets48_256, vec![0]);
        assert_eq!(offsets48_128, vec![32]);

        let kinds64 = run_zeroed_u8_array_for_target(NativeTarget::linux_x64(), 64, true);
        assert!(
            !kinds64
                .iter()
                .any(|kind| matches!(kind, SelectedInstructionKind::ZeroBytes)),
            "64-byte array zero-init on x86_64 must unroll PackedStore256: {kinds64:?}"
        );
        let offsets64: Vec<u32> = kinds64
            .iter()
            .filter_map(|kind| {
                if let SelectedInstructionKind::PackedStore256 { byte_offset } = *kind {
                    Some(byte_offset)
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(offsets64, vec![0, 32]);

        let kinds256 = run_zeroed_u8_array_for_target(NativeTarget::linux_x64(), 256, true);
        assert!(
            !kinds256
                .iter()
                .any(|kind| matches!(kind, SelectedInstructionKind::ZeroBytes)),
            "256-byte array zero-init on x86_64 must unroll PackedStore256: {kinds256:?}"
        );
        let offsets256: Vec<u32> = kinds256
            .iter()
            .filter_map(|kind| {
                if let SelectedInstructionKind::PackedStore256 { byte_offset } = *kind {
                    Some(byte_offset)
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(
            offsets256,
            (0..8)
                .map(|store_index| store_index * 32)
                .collect::<Vec<_>>()
        );

        for (length, expected_stores) in [(48u64, 3u32), (64, 4), (256, 16)] {
            let kinds_arm =
                run_zeroed_u8_array_for_target(NativeTarget::macos_arm64(), length, true);
            assert!(
                !kinds_arm
                    .iter()
                    .any(|kind| matches!(kind, SelectedInstructionKind::ZeroBytes)),
                "{length}-byte array zero-init on macos_arm64 must unroll PackedStore128: {kinds_arm:?}"
            );
            assert!(
                kinds_arm
                    .iter()
                    .any(|kind| matches!(kind, SelectedInstructionKind::PackedMaterializeZero)),
                "{length}-byte array zero-init on macos_arm64 must materialize 128-bit zero vector: {kinds_arm:?}"
            );
            let offsets_arm: Vec<u32> = kinds_arm
                .iter()
                .filter_map(|kind| {
                    if let SelectedInstructionKind::PackedStore128 { byte_offset } = *kind {
                        Some(byte_offset)
                    } else {
                        None
                    }
                })
                .collect();
            assert_eq!(
                offsets_arm,
                (0..expected_stores)
                    .map(|store_index| store_index * 16)
                    .collect::<Vec<_>>()
            );
        }
    }

    #[test]
    fn oversized_byte_array_still_uses_zero_bytes_loop() {
        let kinds = run_zeroed_u8_array(320);
        assert!(
            kinds
                .iter()
                .any(|kind| matches!(kind, SelectedInstructionKind::ZeroBytes)),
            "arrays larger than INLINE_HOME_MAX_BYTES should still use ZeroBytes: {kinds:?}"
        );
    }

    #[test]
    fn no_vector_zero_init_falls_back_to_scalar_stores_and_zero_bytes() {
        for length in [16u64, 64, 256] {
            let kinds = run_zeroed_u8_array_with_vector_policy(length, false);
            assert!(
                !kinds.iter().any(|kind| matches!(
                    kind,
                    SelectedInstructionKind::PackedMaterializeZero
                        | SelectedInstructionKind::PackedMaterializeZero256
                        | SelectedInstructionKind::PackedStore128 { .. }
                        | SelectedInstructionKind::PackedStore256 { .. }
                )),
                "{length}-byte zero-init must not emit vector instructions when vector copies are forbidden: {kinds:?}"
            );
            if length <= 64 {
                assert!(
                    kinds
                        .iter()
                        .any(|kind| matches!(kind, SelectedInstructionKind::Store { .. })),
                    "{length}-byte scalar zero-init should emit scalar Store instructions: {kinds:?}"
                );
            } else {
                assert!(
                    kinds
                        .iter()
                        .any(|kind| matches!(kind, SelectedInstructionKind::ZeroBytes)),
                    "{length}-byte scalar zero-init above scalar inline limit should emit ZeroBytes: {kinds:?}"
                );
            }
        }
    }

    #[test]
    fn x86_zero_init_gates_vex_and_avx2_forms_on_deployment_features() {
        for sse_features in [
            target::X86FeatureSet::EMPTY,
            target::X86FeatureSet::from_feature(target::X86TargetFeature::Sse4_1),
        ] {
            for length in [16_u64, 48, 64, 256] {
                let selected_kinds = run_zeroed_u8_array_for_target_with_x86_features(
                    NativeTarget::linux_x64(),
                    length,
                    true,
                    sse_features,
                );
                assert!(
                    !selected_kinds.iter().any(|instruction_kind| matches!(
                        instruction_kind,
                        SelectedInstructionKind::PackedMaterializeZero
                            | SelectedInstructionKind::PackedMaterializeZero256
                            | SelectedInstructionKind::PackedStore128 { .. }
                            | SelectedInstructionKind::PackedStore256 { .. }
                    )),
                    "SSE-only x86 zero-init of {length} bytes must not emit VEX zero materialization or YMM stores: {selected_kinds:?}"
                );
            }
        }

        let avx1_kinds = run_zeroed_u8_array_for_target_with_x86_features(
            NativeTarget::linux_x64(),
            64,
            true,
            target::X86FeatureSet::from_feature(target::X86TargetFeature::Avx),
        );
        assert!(avx1_kinds.iter().any(|instruction_kind| matches!(
            instruction_kind,
            SelectedInstructionKind::PackedMaterializeZero
        )));
        assert!(
            !avx1_kinds.iter().any(|instruction_kind| matches!(
                instruction_kind,
                SelectedInstructionKind::PackedMaterializeZero256
                    | SelectedInstructionKind::PackedStore256 { .. }
            )),
            "AVX1-only x86 zero-init must not emit AVX2 vpxor ymm: {avx1_kinds:?}"
        );
        assert_eq!(
            avx1_kinds
                .iter()
                .filter(|instruction_kind| matches!(
                    instruction_kind,
                    SelectedInstructionKind::PackedStore128 { .. }
                ))
                .count(),
            4
        );
    }

    #[test]
    fn direct_zero_store_elides_stack_slot_and_zeroes_parameter_in_place() {
        let target = NativeTarget::host();
        with_builder(target, |builder, _| {
            let block_id = BlockId::new(1).unwrap();
            builder.open_block = Some(OpenBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(block_id),
                start: 0,
            });
            builder.next_block = 1;
            let mut names = TerminalIdentityTableBuilder::default();
            let u32_ty = StructuralTypeId::new(1).unwrap();
            let array_type = StructuralTypeId::new(2).unwrap();
            let u32_scalar =
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
            let types = vec![
                StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: u32_ty,
                    identity: names.intern("u32"),
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::PrimitiveScalar(u32_scalar),
                    scalar_restriction: None,
                    requires: Vec::new(),
                },
                StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: array_type,
                    identity: names.intern("[u32; 1024]"),
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::FixedArray {
                        element: u32_ty,
                        length: ArrayExtent::Literal(1024),
                    },
                    scalar_restriction: None,
                    requires: Vec::new(),
                },
            ];
            let shape = ValueShape::integer(4096, 4);
            let parameter_place = PlaceId::new(1).unwrap();
            let zero_place = PlaceId::new(2).unwrap();
            let parameter_declaration = terminal_psi::StructuralParameterDeclaration {
                position: 0,
                place: parameter_place,
                structural_type: array_type,
                access: terminal_psi::StructuralAccess::MutableBorrow,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            };
            let establish_row = LegalizedScalarInstruction {
                operation: OperationId::new(10).unwrap(),
                result: None,
                kind: LegalizedScalarInstructionKind::EstablishZeroedStructural {
                    result: StructuralOperationResult {
                        place: zero_place,
                        structural_type: array_type,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    },
                    shape,
                },
                work: Vec::new().into(),
                effect: EffectLink {
                    input: 0,
                    output: 1,
                },
                ownership: Vec::new().into(),
            };
            let store_row = LegalizedScalarInstruction {
                operation: OperationId::new(11).unwrap(),
                result: None,
                kind: LegalizedScalarInstructionKind::StoreStructuralField {
                    streaming: false,
                    destination:
                        operation_operands::structural_stores::StructuralScalarStoreDestination::Parameter(
                            parameter_declaration.clone(),
                        ),
                    path: Vec::new().into(),
                    field: None,
                    value: zero_place,
                    byte_offset: 0,
                    shape,
                    indices: Vec::new().into(),
                },
                work: Vec::new().into(),
                effect: EffectLink {
                    input: 1,
                    output: 2,
                },
                ownership: Vec::new().into(),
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
                    structural_types: types.into(),
                    parameters: std::sync::Arc::from([]),
                    structural_places: std::sync::Arc::from([]),
                    entry_claims: std::sync::Arc::from([]),
                    block_entry_claims: std::sync::Arc::from([]),
                    published_service_ceiling: std::sync::Arc::from([]),
                }),
                blocks: vec![crate::test_support::fixtures::BlockFixture {
                    id: block_id,
                    parameters: Vec::new(),
                    structural_parameters: std::sync::Arc::from([parameter_declaration]),
                    instructions: vec![establish_row.clone(), store_row.clone()],
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: EdgeId::new(1).unwrap(),
                        value: LegalizedScalarReturnValue::Unit,
                        work: Vec::new().into(),
                        effect: EffectLink {
                            input: 2,
                            output: 3,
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
            let source =
                NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
            builder.transport.place_aliasing =
                crate::instruction_selection::selection::structural::aggregates::place_aliasing::PlaceAliasingFacts::analyze(&source, false);
            let parameter_pointer =
                crate::instruction_selection::selection::structural::transport_register(
                    builder,
                    parameter_place,
                    0,
                )
                .unwrap();
            builder
                .transport
                .pointers
                .push((parameter_place, parameter_pointer));
            establish(
                &source,
                &super::EmissionRow::fixture(&establish_row),
                builder,
            )
            .unwrap();
            assert!(
                builder.transport.local_slots.is_empty(),
                "direct zero store must not allocate a temporary stack slot"
            );
            crate::instruction_selection::selection::structural::leaf_copy::reseat(
                &source,
                &super::EmissionRow::fixture(&store_row),
                builder,
            )
            .unwrap();
            assert!(
                builder.transport.local_slots.is_empty(),
                "reseat direct zero store must not allocate a temporary stack slot"
            );
            assert!(
                builder
                    .instructions
                    .iter()
                    .any(|inst| inst.kind == SelectedInstructionKind::ZeroBytes),
                "expected direct ZeroBytes into parameter: {:?}",
                builder.instructions
            );
            assert!(
                !builder
                    .instructions
                    .iter()
                    .any(|inst| inst.kind == SelectedInstructionKind::CopyBytes),
                "direct zero store must not emit CopyBytes: {:?}",
                builder.instructions
            );
            assert!(
                builder.pending_provenance.is_empty(),
                "elided establish provenance must flush onto emitted zero-store instructions"
            );
        });
    }
}
