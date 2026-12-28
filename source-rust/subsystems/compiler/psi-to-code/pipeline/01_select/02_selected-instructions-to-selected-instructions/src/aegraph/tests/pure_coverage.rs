//! The target constraint catalog, independently of aegraph admission, selects
//! the concrete rows to test. Every pure total kind must round-trip even when
//! both targets constrain its operands or have no register row.

#![deny(unreachable_patterns)]

use super::admission::{is_pure_aegraph_inst, might_be_pure_aegraph_kind};
use super::egraph::{AeGraph, EClassId, ENode, RegFileClass};
use super::emit_rows::EmitRows;
use optimization_core::AcceptedObligationFactIdentity;
use register_environment::baseline_target_register_environment;
use register_model::RegisterOperandAccess;
use selected_instruction_analyses::{
    AvailableFeatures, machine_effects::machine_semantic_kind, rewriting::instruction,
};
use selected_instructions::instructions::{
    Bmi2ShiftDirection, IntegerBinary512, IntegerUnary512, SseIntegerOp, SseUnaryOp, VnniEncoding,
};
use selected_instructions::{
    AccessorScalarForm, AtomicForm, ByteSequencePredicate, FloatResultPolicyForm,
    FrameStorageSlotId, IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation, IeeeFloatFormat,
    IntegerWordExtension, LocalStorageSlotId, ObligationSafety, OperandValueWidth, PackedByteWidth,
    PackedDifferenceOp, PackedFloatReduceOp, PackedIntReduceOp, RegisterOperation,
    SaturatingCarrier, SelectArmTransform, SelectI64Condition, SelectedCallTarget,
    SelectedImageAddressReference, SelectedInstructionId, SelectedInstructionKind as Kind,
    ShiftDirection, ShiftedAluOp, TrappingForm, VirtualRegisterId,
};
use semantic_vocabulary::{
    BoundaryMachineId, IeeeFloatComparisonOperation, IntegerValue, MachineId, ObligationId,
    OperationId, PlaceId, ServiceId,
};
use target::{
    Aarch64FeatureSet, Aarch64TargetFeature, NativeTarget, X86FeatureSet, X86TargetFeature,
};

fn check_node(graph: &mut AeGraph, kind: Kind, bank: RegFileClass, inputs: &[EClassId]) -> ENode {
    let Some(node @ ENode::PureOp(operation, _)) = graph.pure_node(kind, bank, inputs) else {
        panic!("missing pure node for {kind:?}, {bank:?}, {inputs:?}");
    };
    assert_eq!(operation.kind(&graph.forms), kind);
    assert_eq!(operation.arity(), inputs.len(), "{kind:?}");
    assert_eq!(operation.result, bank, "{kind:?}");
    let class = graph.add(node);
    let duplicate = graph.pure_node(kind, bank, inputs).unwrap();
    assert_eq!(graph.add(duplicate), class, "CSE failed for {kind:?}");
    if let &[left, right] = inputs {
        let reversed = graph.pure_node(kind, bank, &[right, left]).unwrap();
        assert_eq!(
            graph.add(reversed) == class,
            kind.algebraic_properties().commutative,
            "operand order for {kind:?}"
        );
    }
    node
}

#[test]
fn every_pure_total_kind_round_trips_and_every_untied_row_is_admitted() {
    let targets = [
        (
            NativeTarget::linux_x64(),
            AvailableFeatures::X86_64(X86FeatureSet::from_slice(&X86TargetFeature::ALL)),
        ),
        (
            NativeTarget::linux_arm64(),
            AvailableFeatures::Aarch64(Aarch64FeatureSet::from_slice(&Aarch64TargetFeature::ALL)),
        ),
    ];
    let environments =
        targets.map(|(target, _)| baseline_target_register_environment(target).unwrap());
    let rows = environments.each_ref().map(|environment| {
        EmitRows::resolve(
            environment,
            environment.selected_keys_ref(),
            environment.target().architecture,
        )
        .unwrap()
    });
    let mut graph = AeGraph::with_capacity(665);
    let mut pure_count = 0;
    let mut admitted = [0; 2];
    let mut refused = Vec::new();
    for_each_kind(|kind| {
        let properties = kind.algebraic_properties();
        if !properties.is_pure_value_op
            || properties.obligation_safety != ObligationSafety::AlwaysTotal
        {
            return;
        }
        pure_count += 1;
        assert!(
            might_be_pure_aegraph_kind(kind),
            "missing pure candidate {kind:?}"
        );
        let mut exercised = false;
        for (index, (target, features)) in targets.iter().copied().enumerate() {
            let environment = &environments[index];
            let emit = &rows[index];
            let Some(key) = environment
                .selected_keys_ref()
                .for_semantic(machine_semantic_kind(kind))
            else {
                continue;
            };
            let row = environment.constraint(key).unwrap();
            let Some((destination, sources)) = row.operands.split_last() else {
                continue;
            };
            if destination.access != RegisterOperandAccess::Def
                || sources
                    .iter()
                    .any(|operand| operand.access != RegisterOperandAccess::Use)
                || !row.implicit_defs.is_empty()
                || row
                    .operands
                    .iter()
                    .any(|operand| operand.tied_to.is_some() || operand.fixed_view.is_some())
            {
                continue;
            }
            let registers: Vec<_> = (0..row.operands.len())
                .map(|position| VirtualRegisterId(position as u32))
                .collect();
            let selected = instruction(SelectedInstructionId(0), kind, row, &registers);
            let banks: Vec<_> = row
                .operands
                .iter()
                .map(|operand| emit.bank(operand.class))
                .collect();
            let definitions = vec![1; registers.len()];
            let edge_arguments = vec![false; registers.len()];
            let admits = |proof| {
                is_pure_aegraph_inst(
                    &selected,
                    &definitions,
                    &banks,
                    proof,
                    &edge_arguments,
                    &[],
                    &[],
                    emit,
                )
            };
            if !admits(features) {
                refused.push((target, kind, banks));
                continue;
            }
            let requires_feature = match features {
                AvailableFeatures::X86_64(_) => properties.required_x86_feature.is_some(),
                AvailableFeatures::Aarch64(_) => properties.required_aarch64_feature.is_some(),
                AvailableFeatures::None => unreachable!(),
            };
            if requires_feature {
                assert!(
                    !admits(AvailableFeatures::None),
                    "missing feature guard for {target:?} {kind:?}"
                );
            }
            let inputs: Vec<_> = sources
                .iter()
                .enumerate()
                .map(|(position, _)| {
                    graph.add(ENode::ExternalBank(
                        registers[position],
                        banks[position].unwrap(),
                    ))
                })
                .collect();
            let node = check_node(
                &mut graph,
                kind,
                emit.bank(destination.class).unwrap(),
                &inputs,
            );
            assert!(
                emit.can_emit_form(&graph.forms, node, &[]),
                "{target:?} {kind:?}"
            );
            let rebuilt = emit.build_form(
                &graph.forms,
                node,
                registers[sources.len()],
                selected.id,
                Default::default(),
                |child| {
                    inputs
                        .iter()
                        .position(|input| *input == child)
                        .map(|position| registers[position])
                },
            );
            assert_eq!(rebuilt.as_ref(), Some(&selected), "{target:?} {kind:?}");
            exercised = true;
            admitted[index] += 1;
        }
        if !exercised {
            // Constrained forms still need a lossless generic operator.
            // Width here only supplies a test bank in the absence of a result row.
            let bank = match properties.value_width {
                OperandValueWidth::Scalar32 | OperandValueWidth::Scalar64 => RegFileClass::Gpr,
                OperandValueWidth::Float32 => RegFileClass::Float32,
                OperandValueWidth::Float64 => RegFileClass::Float64,
                OperandValueWidth::Vec128 => RegFileClass::Vec128,
                OperandValueWidth::Vec256 => RegFileClass::Vec256,
                OperandValueWidth::Vec512 => RegFileClass::Vec512,
                OperandValueWidth::None => panic!("missing width for {kind:?}"),
            };
            check_node(&mut graph, kind, bank, &[]);
        }
    });
    assert!(
        refused.is_empty(),
        "pure untied rows rejected: {refused:#?}"
    );
    assert!(admitted.iter().all(|count| *count > 0));
    eprintln!("{pure_count} pure total kinds, admitted x86-64 and AArch64 rows {admitted:?}");
}

#[test]
fn float_temporaries_and_copies_preserve_the_selected_format() {
    use super::emit_rows::alloc_scratch_vreg;
    use semantic_vocabulary::ScalarType;

    for target in [NativeTarget::linux_arm64(), NativeTarget::linux_x64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        let rows = EmitRows::resolve(
            &environment,
            environment.selected_keys_ref(),
            target.architecture,
        )
        .unwrap();
        let class = rows.float_class.unwrap();
        let mut temporaries = Vec::new();
        let mut next_register = 0;
        for (format, bank) in [
            (IeeeFloatFormat::Binary32, RegFileClass::Float32),
            (IeeeFloatFormat::Binary64, RegFileClass::Float64),
        ] {
            let id = SelectedInstructionId(next_register);
            let temporary =
                alloc_scratch_vreg(&mut next_register, class, bank, id, &mut temporaries);
            let register = &temporaries[temporary.0 as usize];
            assert_eq!(register.scalar_type, ScalarType::IeeeFloat(format));
            assert_eq!(rows.value_bank(register), Some(bank));
            let copy = rows
                .build_vector_copy(
                    bank,
                    temporary,
                    VirtualRegisterId(4),
                    id,
                    Default::default(),
                )
                .unwrap();
            assert_eq!(copy.kind, Kind::CopyFloat64);
            assert!(copy.operands.iter().all(|operand| operand.class == class));
        }
    }
}

#[test]
fn image_address_cse_keeps_the_fixup_on_its_producer() {
    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys_ref();
    let operation = OperationId::new(7).unwrap();
    let reference = SelectedImageAddressReference::ByteLiteral {
        operation,
        place: PlaceId::new(1).unwrap(),
    };
    let address = |index| {
        let kind = Kind::ImageAddress { reference };
        let key = keys.for_semantic(machine_semantic_kind(kind)).unwrap();
        let mut row = instruction(
            SelectedInstructionId(index),
            kind,
            environment.constraint(key).unwrap(),
            &[VirtualRegisterId(index)],
        );
        row.provenance.operations.push(operation);
        row
    };
    let sum = instruction(
        SelectedInstructionId(2),
        Kind::WrappingAddI64,
        environment.constraint(keys.add_i64).unwrap(),
        &[
            VirtualRegisterId(0),
            VirtualRegisterId(1),
            VirtualRegisterId(2),
        ],
    );
    let mut copy = instruction(
        SelectedInstructionId(3),
        Kind::CopyI64,
        environment.constraint(keys.copy_i64).unwrap(),
        &[VirtualRegisterId(2), VirtualRegisterId(3)],
    );
    let unrelated = OperationId::new(8).unwrap();
    copy.provenance.operations.push(unrelated);
    let (mut function, environment, keys, class) = super::tests::build_single_block_fn(
        target,
        0,
        4,
        vec![address(0), address(1), sum, copy],
        VirtualRegisterId(3),
    );
    assert!(super::optimize_function_aegraph(
        &mut function,
        &environment,
        &keys,
        class,
        None
    ));
    let selected = &function.blocks[0].instructions;
    let mut addresses = selected
        .iter()
        .filter(|row| row.kind == Kind::ImageAddress { reference });
    assert_eq!(
        addresses.next().unwrap().provenance.operations.as_slice(),
        &[operation]
    );
    assert!(addresses.next().is_none());
    assert!(
        selected
            .iter()
            .any(|row| row.provenance.operations.contains(&unrelated))
    );
}

// One example per discriminant. The array size and exhaustive match make
// omissions, duplicates and additions to SelectedInstructionKind compile errors.
// Only the production table decides which examples have value semantics.
fn for_each_kind(mut check: impl FnMut(Kind)) {
    let local = LocalStorageSlotId::StructuralParameter {
        place: PlaceId::new(1).unwrap(),
    };
    let incoming = FrameStorageSlotId::Incoming {
        parameter_index: 0,
        abi_stack_byte_offset: 0,
    };
    let literal = SelectedImageAddressReference::ByteLiteral {
        operation: OperationId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let target = SelectedCallTarget::Machine(MachineId::new(1).unwrap());
    let obligation = ObligationId::new(1).unwrap();
    let accepted_fact = AcceptedObligationFactIdentity::from_bytes([1; 32]);
    let float = |operation| IeeeFloatArithmeticForm {
        operation,
        format: IeeeFloatFormat::Binary32,
    };

    macro_rules! examples {
        (units [$( $unit:ident ),+ $(,)?] $( [$( $name:ident ),+ $(,)?] $fields:tt )+) => {{
            let kinds: [Kind; 665] = [
                $( Kind::$unit, )+
                $( $( Kind::$name $fields, )+ )+
            ];
            for kind in kinds {
                match kind {
                    $( Kind::$unit | )+
                    $( $( Kind::$name { .. } )|+ )|+ => check(kind),
                }
            }
        }};
    }

    examples! {
        units [
            AtomicFence, CopyFloat64, Crash, PrivilegedCrash, PackedAddI16x8, PackedSubI16x8,
            PackedWidenU8x8ToI16x8, PackedNarrowI16x8ToU8x8Saturating, PackedLoadI16x4ZeroExtend,
            PackedWidenU8x4ToI16x8, PackedNarrowI16x8ToU8x4Saturating, PackedAddU8x16,
            PackedMinI16x8, PackedCmpGtI16x8, PackedBitAndI16x8, PackedBitAndNotI16x8,
            PackedAddU32x4, PackedUdotU8x16ToU32x4, PackedBitXorU64x2, PackedClmulStepU64x2,
            PackedAesEncryptRound, PackedAesEncryptLastRound, PackedAesDecryptRound,
            PackedAesDecryptLastRound, PackedSha256Message1, PackedSha256Message2,
            PackedAddF32x4, PackedInsertHigh256Of512Reg, PackedWidenU8x32ToI16x32Reg,
            PackedAddF32x16, PackedSubF32x4, PackedMulF32x4, PackedMulF32x16, PackedFmaF32x4,
            PackedUsdotAddU8I8x64ToI32x16, PackedFmaF32x16, PackedSha256Rounds2, PackedFmaF64x2,
            PackedTableLookup2U8x16, PackedAbsDiffI16x8, PackedMulI16x8, PackedTblU8x16,
            PackedBitOrU8x16, PackedMulI32x4, PackedWidenI16x4ToI32x4,
            PackedNarrowI32x4ToI16x4Saturating, PackedSubI32x4,
            PackedPackI32x4PairToI16x8Saturating, PackedDeinterleave3U8x16,
            PackedInterleave3U8x16, PackedDeinterleave4U8x16, PackedInterleave4U8x16,
            PackedInterleave4U8x8, PackedConcatU8x8, PackedWidenAddU8x8ToI16x8,
            PackedWidenAddLowU8x16ToI16x8, PackedWidenAddHighU8x16ToI16x8,
            PackedNarrowPairI16x8ToU8x16Saturating, PackedWidenDupU8x4ToI16x8,
            PackedWidenLowI16x8ToI32x4, PackedWidenHighI16x8ToI32x4, PackedCmpEqU8x16,
            PackedCmpGtI8x16, PackedBitAndU8x16, PackedMovemaskU8x16, PackedMovemaskU32x4,
            PackedMovemaskU64x2, PackedBitAndU32x4, PackedBitAndNotU32x4, PackedBitXorU32x4,
            PackedBitOrU32x4, PackedSubU8x16, PackedMinU8x16, PackedMaxU8x16, PackedCmpEqU32x4,
            PackedCmpGtI32x4, PackedDivF32x4, PackedAddF64x2, PackedSubF64x2, PackedMulF64x2,
            PackedDivF64x2, PackedMinF32x4, PackedMaxF32x4, PackedMinF64x2, PackedMaxF64x2,
            PackedNegF32x4, PackedBitSelectF32x4, PackedCmpEqF32x4, PackedCmpLtF32x4,
            PackedCmpLeF32x4, PackedCmpEqF64x2, PackedCmpLtF64x2, PackedCmpLeF64x2,
            PackedMulHighI16x8, PackedMulHighRoundScaleI16x8, PackedAddU64x2, PackedSubU64x2,
            PackedMaxI16x8, PackedCmpEqI16x8, PackedSaturatingAddU8x16, PackedSaturatingSubU8x16,
            PackedSaturatingAddI8x16, PackedSaturatingSubI8x16, PackedSaturatingAddI16x8,
            PackedSaturatingSubI16x8, PackedSaturatingAddU16x8, PackedSaturatingSubU16x8,
            PackedMinI8x16, PackedMaxI8x16, PackedMinU16x8, PackedMaxU16x8, PackedMinI32x4,
            PackedMaxI32x4, PackedMinU32x4, PackedMaxU32x4, PackedAvgU8x16, PackedAvgU16x8,
            PackedMulHighU16x8, PackedMulAddWordsToI32x4, PackedMulAddBytesU8I8SatToI16x8,
            PackedCmpEqU64x2, PackedCmpGtI64x2, PackedAbsI16x8, PackedAbsI8x16, PackedAbsI32x4,
            PackedSqrtF32x4, PackedSqrtF64x2, PackedConvertI32x4ToF32x4,
            PackedConvertF32x4ToI32x4Saturating, PackedUdotAddU8x16ToU32x4,
            PackedSdotAddI8x16ToI32x4, PackedUsdotAddU8I8x16ToI32x4,
            PackedLoad32ZeroExtendIndexed, PackedStore32Indexed, PackedMaterializeZero,
            PackedFromGpr64ZeroExtend, PackedToGpr64, PackedHighToGpr64, PackedMovemaskU8x16Reg,
            PackedMovemaskU8x32Reg, PackedMovemaskU32x4Reg, PackedMovemaskU64x2Reg,
            Float64ToVector128, Vector128ToFloat64, PackedFromGpr64Pair, PackedAddI16x8Reg,
            PackedSubI16x8Reg, PackedWidenU8x8ToI16x8Reg, PackedWidenHighU8x16ToI16x8Reg,
            PackedNarrowI16x8ToU8x8SaturatingReg, PackedAddU8x16Reg, PackedMinI16x8Reg,
            PackedCmpGtI16x8Reg, PackedBitAndI16x8Reg, PackedBitAndNotI16x8Reg,
            PackedAddU32x4Reg, PackedUdotU8x16ToU32x4Reg, PackedBitXorU64x2Reg,
            PackedClmulStepU64x2Reg, PackedClmulXorU64x2Reg, PackedAddF32x4Reg,
            PackedSubF32x4Reg, PackedMulF32x4Reg, PackedFmaF32x4Reg, PackedFmaF64x2Reg,
            PackedTableLookup2U8x16Reg, PackedAbsDiffI16x8Reg, PackedBitSelectI16x8Reg,
            PackedMulI16x8Reg, PackedTblU8x16Reg, PackedSanitizeTblIndicesU8x16Reg,
            PackedTblU8x16RawReg, PackedBitOrU8x16Reg, PackedMulI32x4Reg,
            PackedWidenI16x4ToI32x4Reg, PackedNarrowI32x4ToI16x4SaturatingReg,
            PackedNarrowI32x4ToI16x4WrappingReg, PackedSubI32x4Reg,
            PackedPackI32x4PairToI16x8SaturatingReg, PackedNarrowPairI16x8ToU8x16SaturatingReg,
            PackedWidenDupU8x4ToI16x8Reg, PackedWidenLowI16x8ToI32x4Reg,
            PackedWidenHighI16x8ToI32x4Reg, PackedCmpEqU8x16Reg, PackedCmpGtI8x16Reg,
            PackedBitAndU8x16Reg, PackedBitAndU32x4Reg, PackedBitAndNotU32x4Reg,
            PackedBitXorU32x4Reg, PackedBitOrU32x4Reg, PackedSubU8x16Reg, PackedMinU8x16Reg,
            PackedMaxU8x16Reg, PackedCmpEqU32x4Reg, PackedCmpGtI32x4Reg, PackedDivF32x4Reg,
            PackedAddF64x2Reg, PackedSubF64x2Reg, PackedMulF64x2Reg, PackedDivF64x2Reg,
            PackedMinF32x4Reg, PackedMaxF32x4Reg, PackedMinF64x2Reg, PackedMaxF64x2Reg,
            PackedNegF32x4Reg, PackedBitSelectF32x4Reg, PackedCmpEqF32x4Reg, PackedCmpLtF32x4Reg,
            PackedCmpLeF32x4Reg, PackedCmpEqF64x2Reg, PackedCmpLtF64x2Reg, PackedCmpLeF64x2Reg,
            PackedMulHighI16x8Reg, PackedMulHighRoundScaleI16x8Reg,
            PackedMulHighRoundScaleI16x8RawReg, PackedAddU64x2Reg, PackedSubU64x2Reg,
            PackedMaxI16x8Reg, PackedCmpEqI16x8Reg, PackedSaturatingAddU8x16Reg,
            PackedSaturatingSubU8x16Reg, PackedSaturatingAddI8x16Reg,
            PackedSaturatingSubI8x16Reg, PackedSaturatingAddI16x8Reg,
            PackedSaturatingSubI16x8Reg, PackedSaturatingAddU16x8Reg,
            PackedSaturatingSubU16x8Reg, PackedMinI8x16Reg, PackedMaxI8x16Reg, PackedMinU16x8Reg,
            PackedMaxU16x8Reg, PackedMinI32x4Reg, PackedMaxI32x4Reg, PackedMinU32x4Reg,
            PackedMaxU32x4Reg, PackedAvgU8x16Reg, PackedAvgU16x8Reg, PackedMulHighU16x8Reg,
            PackedMulAddWordsToI32x4Reg, PackedMulAddBytesU8I8SatToI16x8Reg, PackedCmpEqU64x2Reg,
            PackedCmpGtI64x2Reg, PackedAbsI16x8Reg, PackedAbsI8x16Reg, PackedAbsI32x4Reg,
            PackedSqrtF32x4Reg, PackedSqrtF64x2Reg, PackedConvertI32x4ToF32x4Reg,
            PackedConvertF16x4ToF32x4Reg, PackedConvertF32x4ToF16x4Reg,
            PackedConvertF32x4ToI32x4SaturatingReg, PackedMulAddI32x4Reg, PackedMulSubI32x4Reg,
            PackedMulAddI16x8Reg, PackedMulSubI16x8Reg, PackedCopy128Reg, VZeroUpper,
            PackedMaterializeZero256, PackedMaterializeZero512, PackedCopy512Reg,
            PackedCopy256Reg, PackedSplatF32x8Reg, PackedAddF32x8Reg, PackedSubF32x8Reg,
            PackedMulF32x8Reg, PackedFmaF32x8Reg, PackedUsdotAddU8I8x32ToI32x8Reg,
            PackedConvertF16x8ToF32x8Reg, PackedConvertF32x8ToF16x8Reg, PackedHsumF32x8ToF32Reg,
            PackedAddI16x16Reg, PackedSubI16x16Reg, PackedMaddI16x16ToI32x8Reg,
            PackedAddI32x8Reg, PackedSubI32x8Reg, PackedMulI32x8Reg, PackedPackI32x8ToI16x16Reg,
            PackedNarrowI16x16ToU8x32Reg, PackedMinI32x8Reg, PackedMaxI32x8Reg,
            PackedPermuteVarI32x8Reg, PackedMinI16x16Reg, PackedMaxI16x16Reg, PackedMinF32x8Reg,
            PackedMaxF32x8Reg, PackedConvertF32x8ToI32x8SaturatingReg,
            PackedConvertI32x8ToF32x8Reg, PackedCmpGtI16x16Reg, PackedAndNotU8x32Reg,
            PackedAbsDiffI16x16Reg, PackedWidenU8x16ToI16x16Reg, PackedWidenI16x8ToI32x8Reg,
            PackedAddU8x32Reg, PackedSubU8x32Reg, PackedSaturatingAddU8x32Reg,
            PackedSaturatingSubU8x32Reg, PackedSaturatingAddI16x16Reg,
            PackedSaturatingSubI16x16Reg, PackedXorU8x32Reg, PackedAndU8x32Reg, PackedOrU8x32Reg,
            PackedSaturatingAddI8x32Reg, PackedSaturatingAddU16x16Reg,
            PackedSaturatingSubU16x16Reg, PackedCmpEqI16x16Reg, PackedAddI64x4Reg,
            PackedSubI64x4Reg, PackedCmpEqI64x4Reg, PackedCmpGtI64x4Reg,
            PackedSaturatingSubI8x32Reg, PackedMinI8x32Reg, PackedMaxI8x32Reg,
            PackedCmpGtI8x32Reg, PackedMinU8x32Reg, PackedShuffleBytesU8x32Reg,
            PackedMaxU8x32Reg, PackedEqualU8x32Reg, PackedUnpackLowWordsI16x16Reg,
            PackedUnpackHighWordsI16x16Reg, PackedPackInLanesI32x8ToI16x16Reg,
            PackedUnpackLowDoublewordsI16x16Reg, PackedUnpackHighDoublewordsI16x16Reg,
            PackedUnpackLowQuadwordsI16x16Reg, PackedUnpackHighQuadwordsI16x16Reg,
            PackedNarrowPairInLanesI16x16ToU8x32Reg, PackedBlendHalvesI256Reg,
            PackedInsertHigh128Of256Reg, PackedExtractLow128Of256Reg,
            PackedExtractHigh128Of256Reg, PackedWidenLowInLanesU8x32Reg,
            PackedWidenHighInLanesU8x32Reg, PackedMulI16x16Reg, PackedMulHighI16x16Reg,
            PackedMulHighRoundScaleI16x16Reg, PackedMulHighRoundScaleI16x16RawReg,
            PackedMulAddBytesU8I8SatToI16x16Reg, PackedWidenU8x8ToI32x8Reg,
            PackedUnpackLowBytesU8x32Reg, PackedUnpackHighBytesU8x32Reg,
            PackedUnpackLowBytesU8x16Reg, PackedUnpackHighBytesU8x16Reg, PackedConcatU8x8Reg,
            PackedWidenAddU8x8ToI16x8Reg, PackedWidenAddHighU8x16ToI16x8Reg,
            PackedWidenMulU8x8ToU16x8Reg, PackedWidenMulHighU8x16ToU16x8Reg,
            PackedWidenMulAddU8x8ToU16x8Reg, PackedWidenMulAddHighU8x16ToU16x8Reg,
            PackedWidenMulI16x4ToI32x4Reg, PackedWidenMulHighI16x8ToI32x4Reg,
            PackedWidenMulAddI16x4ToI32x4Reg, PackedWidenMulAddHighI16x8ToI32x4Reg,
            PackedWidenMulI32x2ToI64x2Reg, PackedWidenMulHighI32x4ToI64x2Reg,
            PackedWidenMulU32x2ToU64x2Reg, PackedWidenMulHighU32x4ToU64x2Reg,
            PackedWidenMulAddI32x2ToI64x2Reg, PackedWidenMulAddHighI32x4ToI64x2Reg,
            PackedWidenMulAddU32x2ToU64x2Reg, PackedWidenMulAddHighU32x4ToU64x2Reg,
            PackedUdotAddU8x16ToU32x4Reg, PackedSdotAddI8x16ToI32x4Reg,
            PackedUsdotAddU8I8x16ToI32x4Reg, PackedCmpGeU16x8Reg, PackedCmpGtU16x8Reg,
            PackedSubHalvingU16x8Reg, PackedShiftLanesI16x8Reg, PackedShiftLanesU16x8Reg,
            PackedShiftLeftUniformI16x8Reg, PackedVexShiftLeftUniformI16x8Reg,
            PackedSseMaterializeZero, PackedSadU8x32Reg, PackedAbsI8x32Reg, PackedAbsI16x16Reg,
            PackedAbsI32x8Reg, PackedMinU16x16Reg, PackedMaxU16x16Reg, PackedMinU32x8Reg,
            PackedMaxU32x8Reg, PackedAbsF32x4Reg, PackedAbsF64x2Reg, PackedNegF64x2Reg,
            PackedDeinterleave3U8x16MemToRegs, PackedInterleave3U8x16RegsToMem,
            PackedDeinterleave4U8x16MemToRegs, PackedInterleave4U8x16RegsToMem,
            PackedInterleave4U8x8RegsToMem, CopyBytes, VectorCopyBytes, StreamingCopy, ZeroBytes,
            VectorZeroBytes, LoadEncodedScalar, StoreEncodedScalar, CompareByteSequences,
            HostedExitProcessI32, ByteViewAddress, MultiplyAddI64, Load8Indexed, Load16Indexed,
            Load32Indexed, Load64Indexed, CompareI64Zero, CompareI64, MultiplyHighU64,
            MultiplyHighI64, WrappingAddI64, WrappingSubtractI64, WrappingMultiplyI64, CopyI64,
            Bmi1AndnI64, Bmi1BlsrI64, Bmi2BzhiU64, BitwiseAndI64, BitwiseOrI64, BitwiseXorI64,
            BitwiseNotI64, Bmi1TrailingZerosU64, Bmi1TrailingZerosU32, LzcntU64, LzcntU32,
            LeadingZerosNonZeroU64, LeadingZerosNonZeroU32, TrailingZerosNonZeroU64,
            TrailingZerosNonZeroU32, TrailingZerosU64,
            TrailingZerosU32, LeadingZerosU64, LeadingZerosU32, SwapBytesU64, SwapBytesU32,
            CountOnesU64, CountOnesU32, Sse42CountOnesU64, Sse42CountOnesU32,
            WrappingShiftLeftI64, WrappingShiftRightI64, WrappingShiftRightU64, Float32ToBits,
            Float64ToBits, BitsToFloat32, BitsToFloat64, ZeroExtendU8, ZeroExtendU32,
            ZeroExtendU16, SignExtendI8, SignExtendI16, SignExtendI32, ConditionalBranchNonZero,
            ConditionalBranchZero, BranchIfNonZeroI64, BranchIfZeroI64,
            ConditionalBranchU64LessThan, ConditionalBranchI64LessThan,
            ConditionalBranchU64GreaterOrEqual, ConditionalBranchI64GreaterOrEqual,
            ConditionalBranchU64LessOrEqual, ConditionalBranchU64GreaterThan, Jump, ReturnScalar,
            ReturnUnit, MaterializeBooleanEqual, MaterializeBooleanNotEqual,
            MaterializeBooleanU64LessThan, MaterializeBooleanI64LessThan,
            MaterializeBooleanU64LessOrEqual, MaterializeBooleanI64LessOrEqual,
        ]
        [InvokeNoNormal, TailCall, CallUnit, CallScalar, CallAggregate] { target }
        [RegisterAccess] { operation: RegisterOperation::PortRead }
        [InstalledInterruptCpuCheck, InstalledInterruptTaskCommit] { gdt_bytes: 0 }
        [InstalledInterruptTablePublication] { table_bytes: 0 }
        [PortWrite] { service: ServiceId::new(1).unwrap(), port: 0, value: 0 }
        [AccessorScalarAccess]
            { form: AccessorScalarForm::ALL[0], contract: [0; 32], byte_offset: 0 }
        [AtomicAccess] { form: AtomicForm::ALL[0] }
        [ScalarFloatCompareFlags] { format: IeeeFloatFormat::Binary32 }
        [FloatResultPolicy] { form: FloatResultPolicyForm::ALL[0] }
        [
            PackedShuffleI16x8, PackedShuffleGeneralI16x8, PackedShuffleI16x8Reg,
            PackedShuffleGeneralI16x8Reg,
        ] { lanes: [0, 1, 2, 3, 4, 5, 6, 7] }
        [
            PackedShiftRightArithmeticI16x8, PackedShiftRightArithmeticI32x4,
            PackedRoundingShiftRightArithmeticI32x4, PackedShiftLeftU32x4,
            PackedShiftRightLogicalU32x4, PackedShiftLeftI16x8, PackedShiftRightLogicalI16x8,
            PackedShiftLeftU64x2, PackedShiftRightLogicalU64x2, PackedShiftLeftBytesU8x16,
            PackedShiftRightBytesU8x16, PackedAlignRightBytesU8x16,
            PackedShiftRightArithmeticI16x8Reg, PackedShiftRightArithmeticI32x4Reg,
            PackedRoundingShiftRightArithmeticI32x4Reg, PackedVexShiftLeftU32x4Reg,
            PackedVexShiftRightArithmeticI32x4Reg, PackedShiftLeftU32x4Reg,
            PackedShiftRightLogicalU32x4Reg, PackedShiftLeftI16x8Reg,
            PackedShiftRightLogicalI16x8Reg, PackedShiftLeftU64x2Reg,
            PackedShiftRightLogicalU64x2Reg, PackedShiftLeftBytesU8x16Reg,
            PackedShiftRightBytesU8x16Reg, PackedAlignRightBytesU8x16Reg,
            PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg,
            PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
            PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg,
            PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg, PackedSraI16x16Reg,
            PackedSraI32x8Reg, PackedSllI32x8Reg, PackedSrlI32x8Reg, PackedSllI16x16Reg,
            PackedSrlI16x16Reg, PackedAlignRightBytesU8x32Reg,
            PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg,
            PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
        ] { count: 1 }
        [PackedExtract256Of512Reg] { high: false, linear_pack: false }
        [Vpternlogd128, Vpternlogd256, Vpternlogd512] { imm8: 0 }
        [PackedShuffleU32x4, PackedShuffleU32x4Reg] { control: 0 }
        [AddressOffset, AddMemI64] { byte_offset: 0 }
        [
            PackedLoad32ScaledIndexed, PackedLoad64ZeroExtendIndexed, PackedLoad128Indexed,
            PackedStore128Indexed, PackedLoad256Indexed, PackedStore256Indexed,
            PackedStore64Indexed,
        ] { byte_offset: 0, scale: 1 }
        [PackedLaneToGpr] { lane_bytes: 1, lane_index: 0, sign_extend: false }
        [MaterializeScalarFloatImmediate] { format: IeeeFloatFormat::Binary32, bits: 0 }
        [PackedDifferenceReg] { op: PackedDifferenceOp::AbsDiffU8x16 }
        [PackedSdotAddI8x32ToI32x8Reg] { vnni_encoding: Some(VnniEncoding::Evex) }
        [PackedAvxVnniDotAddU8I8x32Reg] { encoding: VnniEncoding::Vex }
        [PackedCmpF32x8Reg] { predicate: 0 }
        [PackedPermute2x128I16x16Reg] { imm: 0 }
        [PackedReduceIntReg] { op: PackedIntReduceOp::AddU8x16 }
        [PackedReduceFloatReg] { op: PackedFloatReduceOp::SumF32x4 }
        [ScanByteSequence] { predicate: ByteSequencePredicate::NoNul }
        [LoadPacked, StorePacked] { byte_offset: 0, width: PackedByteWidth::Three }
        [
            AddShiftedLeftI64, ShiftLeftI64Immediate, ShiftRightU64Immediate,
            ShiftRightI64Immediate, RotateRightI64Immediate, RotateRightI32Immediate,
        ] { shift: 1 }
        [ShiftedAluI64, ShiftedAluI32]
            { op: ShiftedAluOp::Add, shift_kind: ShiftDirection::Left, shift: 1 }
        [LoadIndexed] { byte_offset: 0, byte_size: 1, scale: 1, signed: false }
        [StoreIndexed] { byte_offset: 0, byte_size: 1, scale: 1 }
        [CompareMemI64] { byte_offset: 0, mem_on_left: false }
        [CompareMemI64Immediate]
            { immediate: IntegerValue::Signed(0), byte_offset: 0, byte_size: 1 }
        [CompareShiftedI64, CompareShiftedI32, TestShiftedI64, TestShiftedI32]
            { shift_kind: ShiftDirection::Left, shift: 1 }
        [CompareI64Immediate, WrappingSubtractI64Immediate]
            { immediate: IntegerValue::Unsigned(1) }
        [ConditionalCompareI64] { condition: SelectI64Condition::Equal, nzcv: 0 }
        [ConditionalCompareI64Immediate]
            { immediate: 0, condition: SelectI64Condition::Equal, nzcv: 0 }
        [MaterializeI64] { value: IntegerValue::Signed(0) }
        [
            ExactDivideU64, ExactRemainderU64, WrappingRemainderI64, WrappingDivideI64,
            ExactDivideI64, ExactRemainderI64, ExactShiftLeftI64, ExactShiftRightI64,
            ExactShiftRightU64, ExactAddI64, ExactSubtractI64, ExactMultiplyI64,
        ] { obligation, accepted_fact }
        [SaturatingAdd, SaturatingSubtract, SaturatingMultiply] { carrier: SaturatingCarrier::I64 }
        [SaturatingDivide, SaturatingRemainder]
            { carrier: SaturatingCarrier::I64, obligation, accepted_fact }
        [TrappingInteger] { form: TrappingForm::ALL[0] }
        [Bmi2WrappingShiftI64] { direction: Bmi2ShiftDirection::Left }
        [Bmi2ExactShiftI64] { direction: Bmi2ShiftDirection::Left, obligation, accepted_fact }
        [ExactAddI64Immediate, ExactSubtractI64Immediate]
            { immediate: IntegerValue::Signed(0), obligation, accepted_fact }
        [ExactMultiplyI64Immediate] { immediate: 0, obligation, accepted_fact }
        [WrappingMultiplyI64Immediate] { immediate: 0 }
        [BitwiseAndI64Mask] { width: 1 }
        [ExtractBitsU64] { shift: 1, width: 1 }
        [WrappingAddI64Immediate] { offset: 1 }
        [BitwiseAndI64Immediate, BitwiseOrI64Immediate, BitwiseXorI64Immediate] { mask: 1 }
        [ReturnAggregate] { fragment_count: 1 }
        [NormalizedForeignCall] { boundary: BoundaryMachineId::new(1).unwrap(), ordinal: 0 }
        [SelectTransformedI64]
            { condition: SelectI64Condition::Equal, transform: SelectArmTransform::Invert }
        [SelectI64] { condition: SelectI64Condition::Equal }
        [NearestIeeeFloatArithmetic, ScalarFloatBinaryReg]
            { form: float(IeeeFloatArithmeticOperation::Add) }
        [PackedIntegerBinary512] { operation: IntegerBinary512::Xor }
        [PackedIntegerUnary512] { operation: IntegerUnary512::AbsWord }
        [PackedBroadcastGpr512, PackedLoadInteger512, PackedStoreInteger512, PackedBroadcastGpr256]
            { lane_bytes: 1 }
        [
            PackedLoad128, PackedStore128, PackedStore128Streaming, PackedLoad64ZeroExtend,
            PackedStore64, PackedLoad32ZeroExtend, PackedStore32, PackedLoad128Pair,
            PackedLoad512, PackedLoad256, PackedStore512, PackedStore256,
            PackedBroadcastLoad64To256, PackedBroadcastLoad128To256, Load64, Load64Pair,
            Store64Pair, Load8, Load16, Load32,
        ] { byte_offset: 0 }
        [PackedStore128Pair] { byte_offset: 0, streaming: false }
        [PackedBroadcastGpr] { lane_bytes: 1, half_width: false }
        [PackedSseBinary128Reg] { operation: SseIntegerOp::And }
        [PackedSseUnary128Reg] { operation: SseUnaryOp::AbsDoublewords }
        [HostedWriteByteI32, SaveFloatingControl, RestoreFloatingControl] { slot: local }
        [Store] { byte_offset: 0, byte_size: 1 }
        [
            Store64, Load8Frame, Load16Frame, Load32Frame, Load64Frame, Store8Frame,
            Store16Frame, Store32Frame, PackedLoad256Frame, PackedLoad512Frame,
            PackedLoad128Frame, PackedStore256Frame, PackedStore512Frame, PackedStore128Frame,
            PackedLoad128FramePair, PackedStore128FramePair, LoadFloat64Frame, StoreFloat64Frame,
            FrameAddress,
        ] { slot: incoming, byte_offset: 0 }
        [ImageAddress] { reference: literal }
        [ExtendIntegerWord] (IntegerWordExtension::for_integer(
            semantic_vocabulary::ClosedIntegerType::new(semantic_vocabulary::IntegerSign::Signed, 17).unwrap()
        ).unwrap())
        [ScalarFloatUnaryReg] { form: float(IeeeFloatArithmeticOperation::Negate) }
        [ScalarFloatCompareReg]
            { form: float(IeeeFloatArithmeticOperation::Compare(IeeeFloatComparisonOperation::Equal)) }
    }
}
