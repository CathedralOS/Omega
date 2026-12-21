// Declares x86-64 machine effects, operand sets, and size bounds for memory, frame-slot, packed-memory, bulk-byte, and `CallUnit` forms.

use register_model::{PreparedRegisterConstraintCatalog, RegisterConstraintKey};
use selected_instructions::{
    MachineAlternative, MachineAlternativeApplicability, MachineAlternativeKey, MachineBarrier,
    MachineCallEffect, MachineCleanupEffect, MachineEffectDeclaration, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior, MachineLatencyKnowledge, MachineMemoryEffect,
    MachineSemanticKind as Semantic, MachineSizeKnowledge as Size, MachineTrapBehavior,
};

// Single source of truth for memory-owned semantics, shared between dispatch in
// `machine_effects.rs` and the unreachable guards in `encoded_effects` and `size`.
#[rustfmt::skip]
macro_rules! declared_semantics {
    () => {
        Semantic::AccessorScalarAccess(_)
            | Semantic::PackedAddI16x8
            | Semantic::PackedSubI16x8
            | Semantic::PackedShuffleI16x8
            | Semantic::PackedShuffleGeneralI16x8
            | Semantic::PackedShiftRightArithmeticI16x8
            | Semantic::PackedWidenU8x8ToI16x8
            | Semantic::PackedNarrowI16x8ToU8x8Saturating
            | Semantic::PackedLoadI16x4ZeroExtend
            | Semantic::PackedWidenU8x4ToI16x8
            | Semantic::PackedNarrowI16x8ToU8x4Saturating
            | Semantic::PackedAddU8x16
            | Semantic::PackedMinI16x8
            | Semantic::PackedCmpGtI16x8
            | Semantic::PackedBitAndI16x8
            | Semantic::PackedBitAndNotI16x8
            | Semantic::PackedAbsI16x8
            | Semantic::PackedAbsI8x16
            | Semantic::PackedAbsI32x4
            | Semantic::PackedSqrtF32x4
            | Semantic::PackedNegF32x4
            | Semantic::PackedSqrtF64x2
            | Semantic::PackedConvertI32x4ToF32x4
            | Semantic::PackedConvertF32x4ToI32x4Saturating
            | Semantic::PackedAddU32x4
            | Semantic::PackedUdotU8x16ToU32x4
            | Semantic::PackedBitXorU64x2
            | Semantic::PackedClmulStepU64x2
            | Semantic::PackedAesEncryptRound
            | Semantic::PackedAesEncryptLastRound
            | Semantic::PackedAesDecryptRound
            | Semantic::PackedAesDecryptLastRound
            | Semantic::PackedSha256Message1
            | Semantic::PackedSha256Message2
            | Semantic::PackedSha256Rounds2
            | Semantic::PackedAddF32x4
            | Semantic::PackedCmpEqU8x16
            | Semantic::PackedCmpGtI8x16
            | Semantic::PackedBitAndU8x16
            | Semantic::PackedMovemaskU8x16
            | Semantic::PackedMovemaskU32x4
            | Semantic::PackedMovemaskU64x2
            | Semantic::PackedShiftLeftU32x4
            | Semantic::PackedShiftRightLogicalU32x4
            | Semantic::PackedShiftLeftI16x8
            | Semantic::PackedShiftRightLogicalI16x8
            | Semantic::PackedShiftLeftU64x2
            | Semantic::PackedShiftRightLogicalU64x2
            | Semantic::PackedShiftLeftBytesU8x16
            | Semantic::PackedShiftRightBytesU8x16
            | Semantic::PackedShuffleU32x4
            | Semantic::PackedBitAndU32x4
            | Semantic::PackedBitAndNotU32x4
            | Semantic::PackedBitXorU32x4
            | Semantic::PackedBitOrU32x4
            | Semantic::PackedSubU8x16
            | Semantic::PackedMinU8x16
            | Semantic::PackedMaxU8x16
            | Semantic::PackedCmpEqU32x4
            | Semantic::PackedCmpGtI32x4
            | Semantic::PackedDivF32x4
            | Semantic::PackedAddF64x2
            | Semantic::PackedSubF64x2
            | Semantic::PackedMulF64x2
            | Semantic::PackedDivF64x2
            | Semantic::PackedMinF32x4
            | Semantic::PackedMaxF32x4
            | Semantic::PackedMinF64x2
            | Semantic::PackedMaxF64x2
            | Semantic::PackedCmpEqF32x4
            | Semantic::PackedCmpLtF32x4
            | Semantic::PackedCmpLeF32x4
            | Semantic::PackedCmpEqF64x2
            | Semantic::PackedCmpLtF64x2
            | Semantic::PackedCmpLeF64x2
            | Semantic::PackedMulHighI16x8
            | Semantic::PackedAddU64x2
            | Semantic::PackedSubU64x2
            | Semantic::PackedMaxI16x8
            | Semantic::PackedCmpEqI16x8
            | Semantic::PackedSaturatingAddU8x16
            | Semantic::PackedSaturatingSubU8x16
            | Semantic::PackedSaturatingAddI8x16
            | Semantic::PackedSaturatingSubI8x16
            | Semantic::PackedSaturatingAddI16x8
            | Semantic::PackedSaturatingSubI16x8
            | Semantic::PackedSaturatingAddU16x8
            | Semantic::PackedSaturatingSubU16x8
            | Semantic::PackedMinI8x16
            | Semantic::PackedMaxI8x16
            | Semantic::PackedMinU16x8
            | Semantic::PackedMaxU16x8
            | Semantic::PackedMinI32x4
            | Semantic::PackedMaxI32x4
            | Semantic::PackedMinU32x4
            | Semantic::PackedMaxU32x4
            | Semantic::PackedAvgU8x16
            | Semantic::PackedAvgU16x8
            | Semantic::PackedMulHighU16x8
            | Semantic::PackedMulAddWordsToI32x4
            | Semantic::PackedMulAddBytesU8I8SatToI16x8
            | Semantic::PackedCmpEqU64x2
            | Semantic::PackedCmpGtI64x2
            | Semantic::PackedSubF32x4
            | Semantic::PackedMulF32x4
            | Semantic::PackedFmaF32x4
            | Semantic::PackedFmaF64x2
            | Semantic::PackedBitSelectF32x4
            | Semantic::PackedTableLookup2U8x16
            | Semantic::PackedUdotAddU8x16ToU32x4
            | Semantic::PackedSdotAddI8x16ToI32x4
            | Semantic::PackedUsdotAddU8I8x16ToI32x4
            | Semantic::PackedAbsDiffI16x8
            | Semantic::PackedMulHighRoundScaleI16x8
            | Semantic::PackedMulI16x8
            | Semantic::PackedTblU8x16
            | Semantic::PackedAlignRightBytesU8x16
            | Semantic::PackedBitOrU8x16
            | Semantic::PackedMulI32x4
            | Semantic::PackedShiftRightArithmeticI32x4
            | Semantic::PackedWidenI16x4ToI32x4
            | Semantic::PackedNarrowI32x4ToI16x4Saturating
            | Semantic::PackedSubI32x4
            | Semantic::PackedPackI32x4PairToI16x8Saturating
            | Semantic::PackedDeinterleave3U8x16
            | Semantic::PackedInterleave3U8x16
            | Semantic::PackedDeinterleave4U8x16
            | Semantic::PackedInterleave4U8x16
            | Semantic::PackedInterleave4U8x8
            | Semantic::PackedDeinterleave3U8x16MemToRegs
            | Semantic::PackedInterleave3U8x16RegsToMem
            | Semantic::PackedDeinterleave4U8x16MemToRegs
            | Semantic::PackedInterleave4U8x16RegsToMem
            | Semantic::PackedInterleave4U8x8RegsToMem
            | Semantic::PackedConcatU8x8
            | Semantic::PackedWidenAddU8x8ToI16x8
            | Semantic::PackedWidenAddLowU8x16ToI16x8
            | Semantic::PackedWidenAddHighU8x16ToI16x8
            | Semantic::PackedNarrowPairI16x8ToU8x16Saturating
            | Semantic::PackedWidenDupU8x4ToI16x8
            | Semantic::PackedRoundingShiftRightArithmeticI32x4
            | Semantic::PackedWidenLowI16x8ToI32x4
            | Semantic::PackedWidenHighI16x8ToI32x4
            | Semantic::PackedLoad128
            | Semantic::PackedStore128
            | Semantic::PackedLoad512
            | Semantic::PackedLoad256
            | Semantic::PackedStore512
            | Semantic::PackedStore256
            | Semantic::PackedBroadcastLoad64To256
            | Semantic::PackedBroadcastLoad128To256
            | Semantic::PackedLoad64ZeroExtend
            | Semantic::PackedStore64
            | Semantic::PackedLoad32ZeroExtend
            | Semantic::PackedStore32
            | Semantic::PackedLoad32ZeroExtendIndexed
            | Semantic::PackedLoad32ScaledIndexed
            | Semantic::PackedLoad64ZeroExtendIndexed
            | Semantic::PackedStore32Indexed
            | Semantic::PackedLoad128Indexed
            | Semantic::PackedStore128Indexed
            | Semantic::PackedStore64Indexed
            | Semantic::PackedLoad256Indexed
            | Semantic::PackedStore256Indexed
            | Semantic::CopyBytes
            | Semantic::VectorCopyBytes
            | Semantic::StreamingCopy
            | Semantic::ZeroBytes
            | Semantic::VectorZeroBytes
            | Semantic::LoadEncodedScalar
            | Semantic::StoreEncodedScalar
            | Semantic::ScanByteSequence
            | Semantic::CompareByteSequences
            | Semantic::LoadPacked3
            | Semantic::LoadPacked5
            | Semantic::LoadPacked6
            | Semantic::LoadPacked7
            | Semantic::StorePacked
            | Semantic::Store
            | Semantic::AddressOffset
            | Semantic::Load8Indexed
            | Semantic::Load16Indexed
            | Semantic::Load32Indexed
            | Semantic::Load64Indexed
            | Semantic::LoadIndexed8
            | Semantic::LoadIndexed16
            | Semantic::LoadIndexed32
            | Semantic::LoadIndexed64
            | Semantic::StoreIndexed
            | Semantic::CompareMemI64
            | Semantic::CompareMemByteImmediate
            | Semantic::CompareMemI64Immediate
            | Semantic::AddMemI64
            | Semantic::Load8
            | Semantic::Load16
            | Semantic::Load32
            | Semantic::Load64
            | Semantic::Store64
            | Semantic::Load8Frame
            | Semantic::Load16Frame
            | Semantic::Load32Frame
            | Semantic::Load64Frame
            | Semantic::Store8Frame
            | Semantic::Store16Frame
            | Semantic::Store32Frame
            | Semantic::PackedLoad256Frame
            | Semantic::PackedLoad512Frame
            | Semantic::PackedLoad128Frame
            | Semantic::PackedStore256Frame
            | Semantic::PackedStore512Frame
            | Semantic::PackedStore128Frame
            | Semantic::LoadFloat64Frame
            | Semantic::StoreFloat64Frame
            | Semantic::FrameAddress
            | Semantic::CallUnit
    };
}
pub(super) use declared_semantics;

pub(super) fn declaration(
    semantic: Semantic,
    constraint: RegisterConstraintKey,
    constraints: &PreparedRegisterConstraintCatalog,
) -> MachineEffectDeclaration {
    let row = constraints
        .catalog()
        .constraint(constraint)
        .expect("canonical memory instruction constraint");
    let stack_pointer = super::cached_units().rsp_view;
    #[allow(clippy::wildcard_enum_match_arm)] // Subset dispatch over 600+ variant ISA catalog enum.
    let (memory, trap, reads, writes, encoded_memory, size) = match semantic {
        Semantic::AccessorScalarAccess(form) => (
            if form.write {
                MachineMemoryEffect::WritePointerV1
            } else {
                MachineMemoryEffect::ReadPointerV1
            },
            MachineTrapBehavior::MayArchitecturalFaultV1,
            if form.write { vec![0, 1] } else { vec![0] },
            if form.write { vec![] } else { vec![1] },
            if form.write {
                MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 }
            } else {
                MachineEncodedMemoryEffect::ReadPointerV1 {
                    pointer_operand: 0,
                    byte_count: u16::from(form.bytes),
                }
            },
            // Accessor scalar accesses delegate to `ordinary_request` (`mov`/`movzx`),
            // where 32-bit loads and 8/32-bit stores with low GPRs and zero
            // displacement encode in 2 bytes.
            match (form.write, form.bytes) {
                (false, 1 | 2) => crate::encoder_resolved(3, Some(9)),
                (false, 4) => crate::encoder_resolved(2, Some(8)),
                (false, 8) => crate::encoder_resolved(3, Some(8)),
                (true, 1 | 4) => crate::encoder_resolved(2, Some(8)),
                (true, 2) => crate::encoder_resolved(3, Some(9)),
                (true, 8) => crate::encoder_resolved(3, Some(8)),
                _ => crate::encoder_resolved(2, Some(9)),
            },
        ),

        Semantic::PackedAddI16x8
        | Semantic::PackedSubI16x8
        | Semantic::PackedAddU8x16
        | Semantic::PackedMinI16x8
        | Semantic::PackedCmpGtI16x8
        | Semantic::PackedBitAndI16x8
        | Semantic::PackedBitAndNotI16x8
        | Semantic::PackedAddU32x4
        | Semantic::PackedUdotU8x16ToU32x4
        | Semantic::PackedBitXorU64x2
        | Semantic::PackedClmulStepU64x2
        | Semantic::PackedAesEncryptRound
        | Semantic::PackedAesEncryptLastRound
        | Semantic::PackedAesDecryptRound
        | Semantic::PackedAesDecryptLastRound
        | Semantic::PackedSha256Message1
        | Semantic::PackedSha256Message2
        | Semantic::PackedAddF32x4
        | Semantic::PackedCmpEqU8x16
        | Semantic::PackedCmpGtI8x16
        | Semantic::PackedBitAndU8x16
        | Semantic::PackedBitAndU32x4
        | Semantic::PackedBitAndNotU32x4
        | Semantic::PackedBitXorU32x4
        | Semantic::PackedBitOrU32x4
        | Semantic::PackedSubU8x16
        | Semantic::PackedMinU8x16
        | Semantic::PackedMaxU8x16
        | Semantic::PackedCmpEqU32x4
        | Semantic::PackedCmpGtI32x4
        | Semantic::PackedDivF32x4
        | Semantic::PackedAddF64x2
        | Semantic::PackedSubF64x2
        | Semantic::PackedMulF64x2
        | Semantic::PackedDivF64x2
        | Semantic::PackedMinF32x4
        | Semantic::PackedMaxF32x4
        | Semantic::PackedMinF64x2
        | Semantic::PackedMaxF64x2
        | Semantic::PackedCmpEqF32x4
        | Semantic::PackedCmpLtF32x4
        | Semantic::PackedCmpLeF32x4
        | Semantic::PackedCmpEqF64x2
        | Semantic::PackedCmpLtF64x2
        | Semantic::PackedCmpLeF64x2
        | Semantic::PackedMulHighI16x8
        | Semantic::PackedMulHighRoundScaleI16x8
        | Semantic::PackedAddU64x2
        | Semantic::PackedSubU64x2
        | Semantic::PackedMaxI16x8
        | Semantic::PackedCmpEqI16x8
        | Semantic::PackedSaturatingAddU8x16
        | Semantic::PackedSaturatingSubU8x16
        | Semantic::PackedSaturatingAddI8x16
        | Semantic::PackedSaturatingSubI8x16
        | Semantic::PackedSaturatingAddI16x8
        | Semantic::PackedSaturatingSubI16x8
        | Semantic::PackedSaturatingAddU16x8
        | Semantic::PackedSaturatingSubU16x8
        | Semantic::PackedMinI8x16
        | Semantic::PackedMaxI8x16
        | Semantic::PackedMinU16x8
        | Semantic::PackedMaxU16x8
        | Semantic::PackedMinI32x4
        | Semantic::PackedMaxI32x4
        | Semantic::PackedMinU32x4
        | Semantic::PackedMaxU32x4
        | Semantic::PackedAvgU8x16
        | Semantic::PackedAvgU16x8
        | Semantic::PackedMulHighU16x8
        | Semantic::PackedMulAddWordsToI32x4
        | Semantic::PackedMulAddBytesU8I8SatToI16x8
        | Semantic::PackedCmpEqU64x2
        | Semantic::PackedCmpGtI64x2
        | Semantic::PackedSubF32x4
        | Semantic::PackedMulF32x4
        | Semantic::PackedAbsDiffI16x8
        | Semantic::PackedMulI16x8
        | Semantic::PackedTblU8x16
        | Semantic::PackedAlignRightBytesU8x16
        | Semantic::PackedBitOrU8x16
        | Semantic::PackedMulI32x4
        | Semantic::PackedSubI32x4
        | Semantic::PackedPackI32x4PairToI16x8Saturating
        | Semantic::PackedConcatU8x8
        | Semantic::PackedWidenAddU8x8ToI16x8
        | Semantic::PackedWidenAddLowU8x16ToI16x8
        | Semantic::PackedWidenAddHighU8x16ToI16x8
        | Semantic::PackedNarrowPairI16x8ToU8x16Saturating => (
            MachineMemoryEffect::PackedBinary16BytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1, 2],
            vec![],
            MachineEncodedMemoryEffect::PackedBinary16BytesV1 {
                left_pointer_operand: 0,
                right_pointer_operand: 1,
                destination_pointer_operand: 2,
            },
            // The byte lookup normalizes indices before the shuffle. Each of
            // its three memory operands can also need a longer VEX or address.
            if semantic == Semantic::PackedTblU8x16 {
                crate::encoder_resolved(42, Some(48))
            } else if matches!(
                semantic,
                Semantic::PackedMinF32x4
                    | Semantic::PackedMaxF32x4
                    | Semantic::PackedMinF64x2
                    | Semantic::PackedMaxF64x2
            ) {
                crate::encoder_resolved(46, Some(56))
            } else if semantic == Semantic::PackedAlignRightBytesU8x16 {
                crate::encoder_resolved(18, Some(24))
            } else if matches!(
                semantic,
                Semantic::PackedMulI32x4
                    | Semantic::PackedMinI8x16
                    | Semantic::PackedMaxI8x16
                    | Semantic::PackedMinU16x8
                    | Semantic::PackedMaxU16x8
                    | Semantic::PackedMinI32x4
                    | Semantic::PackedMaxI32x4
                    | Semantic::PackedMinU32x4
                    | Semantic::PackedMaxU32x4
                    | Semantic::PackedCmpEqU64x2
                    | Semantic::PackedCmpGtI64x2
                    | Semantic::PackedCmpEqF32x4
                    | Semantic::PackedCmpLtF32x4
                    | Semantic::PackedCmpLeF32x4
                    | Semantic::PackedCmpEqF64x2
                    | Semantic::PackedCmpLtF64x2
                    | Semantic::PackedCmpLeF64x2
            ) {
                crate::encoder_resolved(17, Some(23))
            } else if semantic == Semantic::PackedUdotU8x16ToU32x4 {
                crate::encoder_resolved(53, Some(59))
            } else if semantic == Semantic::PackedAbsDiffI16x8 {
                crate::encoder_resolved(36, Some(42))
            } else if semantic == Semantic::PackedMulHighRoundScaleI16x8 {
                crate::encoder_resolved(34, Some(40))
            } else if matches!(
                semantic,
                Semantic::PackedAesEncryptRound
                    | Semantic::PackedAesEncryptLastRound
                    | Semantic::PackedAesDecryptRound
                    | Semantic::PackedAesDecryptLastRound
                    | Semantic::PackedSha256Message1
                    | Semantic::PackedSha256Message2
            ) {
                crate::encoder_resolved(16, Some(23))
            } else if semantic == Semantic::PackedClmulStepU64x2 {
                crate::encoder_resolved(28, Some(34))
            } else if matches!(
                semantic,
                Semantic::PackedWidenAddU8x8ToI16x8 | Semantic::PackedWidenAddLowU8x16ToI16x8
            ) {
                crate::encoder_resolved(24, Some(36))
            } else if semantic == Semantic::PackedWidenAddHighU8x16ToI16x8 {
                crate::encoder_resolved(32, Some(46))
            } else if matches!(
                semantic,
                Semantic::PackedPackI32x4PairToI16x8Saturating
                    | Semantic::PackedNarrowPairI16x8ToU8x16Saturating
                    | Semantic::PackedConcatU8x8
            ) {
                crate::encoder_resolved(16, Some(22))
            } else {
                crate::encoder_resolved(15, Some(22))
            },
        ),
        Semantic::PackedTableLookup2U8x16
        | Semantic::PackedUdotAddU8x16ToU32x4
        | Semantic::PackedSdotAddI8x16ToI32x4
        | Semantic::PackedUsdotAddU8I8x16ToI32x4 => (
            MachineMemoryEffect::PackedTernary16BytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1, 2, 3],
            vec![],
            MachineEncodedMemoryEffect::PackedTernary16BytesV1 {
                a_pointer_operand: 0,
                b_pointer_operand: 1,
                c_pointer_operand: 2,
                destination_pointer_operand: 3,
            },
            #[allow(clippy::wildcard_enum_match_arm)]
            // Subset dispatch over 600+ variant ISA catalog enum.
            match semantic {
                Semantic::PackedTableLookup2U8x16 => crate::encoder_resolved(96, Some(140)),
                Semantic::PackedUdotAddU8x16ToU32x4 => crate::encoder_resolved(64, Some(100)),
                Semantic::PackedUsdotAddU8I8x16ToI32x4 => crate::encoder_resolved(48, Some(96)),
                _ => crate::encoder_resolved(80, Some(124)),
            },
        ),
        Semantic::PackedSha256Rounds2
        | Semantic::PackedFmaF32x4
        | Semantic::PackedFmaF64x2
        | Semantic::PackedBitSelectF32x4 => (
            MachineMemoryEffect::PackedTernary16BytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1, 2, 3],
            vec![],
            MachineEncodedMemoryEffect::PackedTernary16BytesV1 {
                a_pointer_operand: 0,
                b_pointer_operand: 1,
                c_pointer_operand: 2,
                destination_pointer_operand: 3,
            },
            if semantic == Semantic::PackedSha256Rounds2 {
                crate::encoder_resolved(20, Some(28))
            } else {
                crate::encoder_resolved(21, Some(40))
            },
        ),
        Semantic::PackedShuffleI16x8 => (
            MachineMemoryEffect::PackedBinary16BytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1, 2],
            vec![],
            MachineEncodedMemoryEffect::PackedBinary16BytesV1 {
                left_pointer_operand: 0,
                right_pointer_operand: 1,
                destination_pointer_operand: 2,
            },
            crate::encoder_resolved(16, Some(26)),
        ),
        Semantic::PackedShuffleGeneralI16x8 => (
            MachineMemoryEffect::PackedBinary16BytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1, 2],
            vec![3],
            MachineEncodedMemoryEffect::PackedBinary16BytesV1 {
                left_pointer_operand: 0,
                right_pointer_operand: 1,
                destination_pointer_operand: 2,
            },
            crate::encoder_resolved(92, Some(114)),
        ),
        Semantic::PackedShiftRightArithmeticI16x8
        | Semantic::PackedShiftRightArithmeticI32x4
        | Semantic::PackedRoundingShiftRightArithmeticI32x4
        | Semantic::PackedShiftLeftU32x4
        | Semantic::PackedShiftRightLogicalU32x4
        | Semantic::PackedShiftLeftI16x8
        | Semantic::PackedShiftRightLogicalI16x8
        | Semantic::PackedShiftLeftU64x2
        | Semantic::PackedShiftRightLogicalU64x2
        | Semantic::PackedShiftLeftBytesU8x16
        | Semantic::PackedShiftRightBytesU8x16
        | Semantic::PackedShuffleU32x4
        | Semantic::PackedWidenLowI16x8ToI32x4
        | Semantic::PackedWidenHighI16x8ToI32x4
        | Semantic::PackedAbsI16x8
        | Semantic::PackedAbsI8x16
        | Semantic::PackedAbsI32x4
        | Semantic::PackedSqrtF32x4
        | Semantic::PackedNegF32x4
        | Semantic::PackedSqrtF64x2
        | Semantic::PackedConvertI32x4ToF32x4
        | Semantic::PackedConvertF32x4ToI32x4Saturating
        | Semantic::PackedDeinterleave3U8x16
        | Semantic::PackedInterleave3U8x16
        | Semantic::PackedDeinterleave4U8x16
        | Semantic::PackedInterleave4U8x16
        | Semantic::PackedInterleave4U8x8 => (
            MachineMemoryEffect::PackedUnary16To16BytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![],
            MachineEncodedMemoryEffect::PackedUnary16To16BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            #[allow(clippy::wildcard_enum_match_arm)]
            // Subset dispatch over 600+ variant ISA catalog enum.
            match semantic {
                Semantic::PackedSqrtF32x4
                | Semantic::PackedSqrtF64x2
                | Semantic::PackedConvertI32x4ToF32x4 => crate::encoder_resolved(12, Some(16)),
                Semantic::PackedNegF32x4 => crate::encoder_resolved(16, Some(32)),
                Semantic::PackedConvertF32x4ToI32x4Saturating => {
                    crate::encoder_resolved(34, Some(40))
                }
                Semantic::PackedWidenHighI16x8ToI32x4 => crate::encoder_resolved(17, Some(21)),
                Semantic::PackedRoundingShiftRightArithmeticI32x4 => {
                    crate::encoder_resolved(12, Some(31))
                }
                Semantic::PackedDeinterleave3U8x16 => crate::encoder_resolved(180, Some(210)),
                Semantic::PackedInterleave3U8x16 => crate::encoder_resolved(140, Some(152)),
                Semantic::PackedDeinterleave4U8x16 => crate::encoder_resolved(102, Some(128)),
                Semantic::PackedInterleave4U8x16 => crate::encoder_resolved(70, Some(86)),
                Semantic::PackedInterleave4U8x8 => crate::encoder_resolved(44, Some(56)),
                _ => crate::encoder_resolved(13, Some(17)),
            },
        ),
        Semantic::PackedWidenU8x8ToI16x8 | Semantic::PackedWidenI16x4ToI32x4 => (
            MachineMemoryEffect::PackedUnary8To16BytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![],
            MachineEncodedMemoryEffect::PackedUnary8To16BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            if semantic == Semantic::PackedWidenI16x4ToI32x4 {
                crate::encoder_resolved(13, Some(17))
            } else {
                crate::encoder_resolved(16, Some(20))
            },
        ),
        Semantic::PackedNarrowI16x8ToU8x8Saturating
        | Semantic::PackedNarrowI32x4ToI16x4Saturating => (
            MachineMemoryEffect::PackedUnary16To8BytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![],
            MachineEncodedMemoryEffect::PackedUnary16To8BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            crate::encoder_resolved(12, Some(16)),
        ),
        Semantic::PackedLoadI16x4ZeroExtend => (
            MachineMemoryEffect::PackedUnary8To16BytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![],
            MachineEncodedMemoryEffect::PackedUnary8To16BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            crate::encoder_resolved(8, Some(12)),
        ),
        Semantic::PackedWidenU8x4ToI16x8 | Semantic::PackedWidenDupU8x4ToI16x8 => (
            MachineMemoryEffect::PackedUnary4To16BytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![],
            MachineEncodedMemoryEffect::PackedUnary4To16BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            if semantic == Semantic::PackedWidenDupU8x4ToI16x8 {
                crate::encoder_resolved(17, Some(21))
            } else {
                crate::encoder_resolved(16, Some(20))
            },
        ),
        Semantic::PackedNarrowI16x8ToU8x4Saturating => (
            MachineMemoryEffect::PackedUnary16To4BytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![],
            MachineEncodedMemoryEffect::PackedUnary16To4BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            crate::encoder_resolved(12, Some(16)),
        ),
        Semantic::PackedMovemaskU8x16
        | Semantic::PackedMovemaskU32x4
        | Semantic::PackedMovemaskU64x2 => (
            MachineMemoryEffect::PackedUnary16To4BytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![2],
            MachineEncodedMemoryEffect::PackedUnary16To4BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            crate::encoder_resolved(10, Some(15)),
        ),
        Semantic::PackedLoad128 => (
            MachineMemoryEffect::PackedVectorLoadBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![1],
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 16,
            },
            crate::encoder_resolved(4, Some(11)),
        ),
        Semantic::PackedStore128 => (
            MachineMemoryEffect::PackedVectorStoreBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![],
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 16,
            },
            crate::encoder_resolved(4, Some(11)),
        ),
        Semantic::PackedLoad512 => (
            MachineMemoryEffect::PackedVectorLoadBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![1],
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 64,
            },
            crate::encoder_resolved(6, Some(11)),
        ),
        Semantic::PackedLoad256 => (
            MachineMemoryEffect::PackedVectorLoadBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![1],
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 32,
            },
            crate::encoder_resolved(4, Some(11)),
        ),
        Semantic::PackedStore512 => (
            MachineMemoryEffect::PackedVectorStoreBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![],
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 64,
            },
            crate::encoder_resolved(6, Some(11)),
        ),
        Semantic::PackedStore256 => (
            MachineMemoryEffect::PackedVectorStoreBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![],
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 32,
            },
            crate::encoder_resolved(4, Some(11)),
        ),
        Semantic::PackedBroadcastLoad64To256 | Semantic::PackedBroadcastLoad128To256 => (
            MachineMemoryEffect::PackedVectorLoadBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![1],
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: if matches!(semantic, Semantic::PackedBroadcastLoad64To256) {
                    8
                } else {
                    16
                },
            },
            crate::encoder_resolved(4, Some(10)),
        ),
        Semantic::PackedLoad64ZeroExtend => (
            MachineMemoryEffect::PackedVectorLoadBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![1],
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 8,
            },
            crate::encoder_resolved(4, Some(10)),
        ),
        Semantic::PackedStore64 => (
            MachineMemoryEffect::PackedVectorStoreBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![],
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 8,
            },
            crate::encoder_resolved(4, Some(10)),
        ),
        Semantic::PackedLoad32ZeroExtend => (
            MachineMemoryEffect::PackedVectorLoadBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![1],
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 4,
            },
            crate::encoder_resolved(4, Some(10)),
        ),
        Semantic::PackedStore32 => (
            MachineMemoryEffect::PackedVectorStoreBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![],
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 4,
            },
            crate::encoder_resolved(4, Some(10)),
        ),
        Semantic::PackedLoad32ZeroExtendIndexed => (
            MachineMemoryEffect::PackedVectorLoadBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![2],
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 4,
            },
            crate::encoder_resolved(5, Some(7)),
        ),
        Semantic::PackedLoad32ScaledIndexed => (
            MachineMemoryEffect::PackedVectorLoadBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![2],
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 4,
            },
            crate::encoder_resolved(5, Some(11)),
        ),
        Semantic::PackedLoad64ZeroExtendIndexed => (
            MachineMemoryEffect::PackedVectorLoadBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![2],
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 8,
            },
            crate::encoder_resolved(5, Some(11)),
        ),
        Semantic::PackedStore32Indexed => (
            MachineMemoryEffect::PackedVectorStoreBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1, 2],
            vec![],
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 4,
            },
            crate::encoder_resolved(5, Some(7)),
        ),
        Semantic::PackedLoad128Indexed | Semantic::PackedLoad256Indexed => (
            MachineMemoryEffect::PackedVectorLoadBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![2],
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: if matches!(semantic, Semantic::PackedLoad256Indexed) {
                    32
                } else {
                    16
                },
            },
            crate::encoder_resolved(5, Some(10)),
        ),
        Semantic::PackedStore64Indexed
        | Semantic::PackedStore128Indexed
        | Semantic::PackedStore256Indexed => (
            MachineMemoryEffect::PackedVectorStoreBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1, 2],
            vec![],
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: match semantic {
                    Semantic::PackedStore64Indexed => 8,
                    Semantic::PackedStore256Indexed => 32,
                    _ => 16,
                },
            },
            crate::encoder_resolved(5, Some(10)),
        ),
        Semantic::PackedDeinterleave3U8x16MemToRegs => (
            MachineMemoryEffect::PackedVectorLoadBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![1, 2, 3],
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 48,
            },
            crate::encoder_resolved(165, Some(205)),
        ),
        Semantic::PackedDeinterleave4U8x16MemToRegs => (
            MachineMemoryEffect::PackedVectorLoadBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![1, 2, 3, 4],
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 64,
            },
            crate::encoder_resolved(91, Some(117)),
        ),
        Semantic::PackedInterleave3U8x16RegsToMem => (
            MachineMemoryEffect::PackedVectorStoreBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1, 2, 3],
            vec![],
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 48,
            },
            crate::encoder_resolved(126, Some(138)),
        ),
        Semantic::PackedInterleave4U8x16RegsToMem => (
            MachineMemoryEffect::PackedVectorStoreBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1, 2, 3, 4],
            vec![],
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 64,
            },
            crate::encoder_resolved(51, Some(67)),
        ),
        Semantic::PackedInterleave4U8x8RegsToMem => (
            MachineMemoryEffect::PackedVectorStoreBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1, 2, 3, 4],
            vec![],
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 32,
            },
            crate::encoder_resolved(25, Some(33)),
        ),
        Semantic::CopyBytes | Semantic::VectorCopyBytes | Semantic::StreamingCopy => (
            MachineMemoryEffect::CopyBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1, 2],
            vec![3, 4],
            MachineEncodedMemoryEffect::CopyBytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
                count_operand: 2,
            },
            #[allow(clippy::wildcard_enum_match_arm)]
            // Subset dispatch over 600+ variant ISA catalog enum.
            match semantic {
                Semantic::StreamingCopy => crate::encoder_resolved(138, Some(150)),
                Semantic::VectorCopyBytes => Size::ExactBytes(94),
                _ => Size::ExactBytes(60),
            },
        ),
        Semantic::ZeroBytes | Semantic::VectorZeroBytes => (
            MachineMemoryEffect::ZeroBytesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![2],
            MachineEncodedMemoryEffect::ZeroBytesV1 {
                destination_pointer_operand: 0,
                count_operand: 1,
            },
            if semantic == Semantic::VectorZeroBytes {
                Size::ExactBytes(85)
            } else {
                Size::ExactBytes(54)
            },
        ),
        Semantic::LoadEncodedScalar => (
            MachineMemoryEffect::ReadEncodedScalarV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![2, 3, 4, 5],
            MachineEncodedMemoryEffect::ReadEncodedScalarV1 {
                pointer_operand: 0,
                codec_operand: 1,
            },
            crate::encoder_resolved(16, None),
        ),
        Semantic::StoreEncodedScalar => (
            MachineMemoryEffect::WriteEncodedScalarV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1, 2],
            vec![3, 4, 5],
            MachineEncodedMemoryEffect::WriteEncodedScalarV1 {
                pointer_operand: 0,
                codec_operand: 1,
            },
            crate::encoder_resolved(16, None),
        ),
        Semantic::ScanByteSequence => (
            MachineMemoryEffect::ScanByteSequenceV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![2, 3, 4],
            MachineEncodedMemoryEffect::ScanByteSequenceV1 {
                base_pointer_operand: 0,
                count_operand: 1,
            },
            crate::encoder_resolved(13, None),
        ),
        Semantic::CompareByteSequences => (
            MachineMemoryEffect::CompareByteSequencesV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1, 2, 3],
            vec![4, 5, 6, 7],
            MachineEncodedMemoryEffect::CompareByteSequencesV1 {
                left_base_operand: 0,
                left_count_operand: 1,
                right_base_operand: 2,
                right_count_operand: 3,
            },
            crate::encoder_resolved(16, None),
        ),
        Semantic::LoadPacked3
        | Semantic::LoadPacked5
        | Semantic::LoadPacked6
        | Semantic::LoadPacked7 => {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Subset dispatch over 600+ variant ISA catalog enum.
            let byte_count = match semantic {
                Semantic::LoadPacked3 => 3,
                Semantic::LoadPacked5 => 5,
                Semantic::LoadPacked6 => 6,
                _ => 7,
            };
            (
                MachineMemoryEffect::ReadPointerV1,
                MachineTrapBehavior::MayArchitecturalFaultV1,
                vec![0],
                vec![1, 2],
                MachineEncodedMemoryEffect::ReadPointerV1 {
                    pointer_operand: 0,
                    byte_count,
                },
                crate::encoder_resolved(
                    byte_count * 8 + (byte_count - 1) * 7,
                    Some(byte_count * 9 + (byte_count - 1) * 7),
                ),
            )
        }
        Semantic::StorePacked => (
            MachineMemoryEffect::WritePointerV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![2],
            MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 },
            crate::encoder_resolved(32, Some(83)),
        ),
        Semantic::Store => (
            MachineMemoryEffect::WritePointerV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![],
            MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 },
            crate::encoder_resolved(2, Some(9)),
        ),
        Semantic::AddressOffset => (
            MachineMemoryEffect::NoneV1,
            MachineTrapBehavior::NeverV1,
            vec![0],
            vec![1],
            MachineEncodedMemoryEffect::NoneV1,
            // A u32 offset can need two disp32 LEAs and a final +1.
            // An r12 base at each step adds a SIB byte to all three.
            crate::encoder_resolved(3, Some(8 + 8 + 5)),
        ),
        Semantic::Load16Indexed | Semantic::Load32Indexed | Semantic::Load64Indexed => {
            let element_bytes = semantic.indexed_load_bytes().expect("indexed load width");
            let (minimum_bytes, maximum_bytes) = match element_bytes {
                2 => (4, 6),
                4 => (3, 5),
                _ => (4, 5),
            };
            (
                MachineMemoryEffect::ReadPointerV1,
                MachineTrapBehavior::MayArchitecturalFaultV1,
                vec![0, 1],
                vec![2],
                MachineEncodedMemoryEffect::ReadScaledIndexV1 {
                    pointer_operand: 0,
                    index_operand: 1,
                    element_bytes,
                },
                crate::encoder_resolved(minimum_bytes, Some(maximum_bytes)),
            )
        }
        Semantic::Load8Indexed => (
            MachineMemoryEffect::ReadPointerV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![2],
            MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
                pointer_operand: 0,
                index_operand: 1,
                byte_count: 1,
            },
            crate::encoder_resolved(4, Some(6)),
        ),
        Semantic::LoadIndexed8
        | Semantic::LoadIndexed16
        | Semantic::LoadIndexed32
        | Semantic::LoadIndexed64 => {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Subset dispatch over 600+ variant ISA catalog enum.
            let byte_count = match semantic {
                Semantic::LoadIndexed8 => 1,
                Semantic::LoadIndexed16 => 2,
                Semantic::LoadIndexed32 => 4,
                _ => 8,
            };
            let (min_b, max_b) = match byte_count {
                1 | 2 => (4, 10),
                4 => (3, 9),
                _ => (4, 9),
            };
            (
                MachineMemoryEffect::ReadPointerV1,
                MachineTrapBehavior::MayArchitecturalFaultV1,
                vec![0, 1],
                vec![2],
                MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
                    pointer_operand: 0,
                    index_operand: 1,
                    byte_count,
                },
                crate::encoder_resolved(min_b, Some(max_b)),
            )
        }
        Semantic::StoreIndexed => (
            MachineMemoryEffect::WritePointerV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1, 2],
            vec![],
            MachineEncodedMemoryEffect::WriteIndexedPointerV1 {
                pointer_operand: 0,
                index_operand: 1,
            },
            crate::encoder_resolved(3, Some(10)),
        ),
        Semantic::CompareMemI64 => (
            MachineMemoryEffect::ReadPointerV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![],
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 1,
                byte_count: 8,
            },
            crate::encoder_resolved(3, Some(8)),
        ),
        Semantic::CompareMemByteImmediate | Semantic::CompareMemI64Immediate => {
            let is_byte = semantic == Semantic::CompareMemByteImmediate;
            (
                MachineMemoryEffect::ReadPointerV1,
                MachineTrapBehavior::MayArchitecturalFaultV1,
                vec![0],
                vec![],
                MachineEncodedMemoryEffect::ReadPointerV1 {
                    pointer_operand: 0,
                    byte_count: if is_byte { 1 } else { 8 },
                },
                crate::encoder_resolved(
                    if is_byte { 3 } else { 4 },
                    Some(if is_byte { 9 } else { 12 }),
                ),
            )
        }
        Semantic::AddMemI64 => (
            MachineMemoryEffect::ReadPointerV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0, 1],
            vec![2],
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 1,
                byte_count: 8,
            },
            crate::encoder_resolved(3, Some(11)),
        ),
        Semantic::Load8 | Semantic::Load16 => (
            MachineMemoryEffect::ReadPointerV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![1],
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: if semantic == Semantic::Load8 { 1 } else { 2 },
            },
            crate::encoder_resolved(3, Some(9)),
        ),
        Semantic::Load32 => (
            MachineMemoryEffect::ReadPointerV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![1],
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: 4,
            },
            crate::encoder_resolved(2, Some(8)),
        ),
        Semantic::Load64 => (
            MachineMemoryEffect::ReadPointerV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![1],
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: 8,
            },
            crate::encoder_resolved(2, Some(8)),
        ),
        Semantic::Store64 => (
            MachineMemoryEffect::WriteFrameStorageV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![1],
            MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                stack_pointer,
                byte_count: 8,
            },
            crate::encoder_resolved(4, Some(27)),
        ),
        Semantic::Load8Frame | Semantic::Load16Frame => (
            MachineMemoryEffect::ReadFrameStorageV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![],
            vec![0],
            MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                stack_pointer,
                byte_count: if semantic == Semantic::Load8Frame {
                    1
                } else {
                    2
                },
            },
            crate::encoder_resolved(4, Some(28)),
        ),
        Semantic::Load32Frame => (
            MachineMemoryEffect::ReadFrameStorageV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![],
            vec![0],
            MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                stack_pointer,
                byte_count: 4,
            },
            crate::encoder_resolved(3, Some(27)),
        ),
        Semantic::Load64Frame => (
            MachineMemoryEffect::ReadFrameStorageV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![],
            vec![0],
            MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                stack_pointer,
                byte_count: 8,
            },
            crate::encoder_resolved(4, Some(27)),
        ),
        Semantic::Store8Frame | Semantic::Store32Frame => (
            MachineMemoryEffect::WriteFrameStorageV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![1],
            MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                stack_pointer,
                byte_count: if semantic == Semantic::Store8Frame {
                    1
                } else {
                    4
                },
            },
            crate::encoder_resolved(3, Some(27)),
        ),
        Semantic::Store16Frame => (
            MachineMemoryEffect::WriteFrameStorageV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![1],
            MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                stack_pointer,
                byte_count: 2,
            },
            crate::encoder_resolved(4, Some(28)),
        ),
        Semantic::PackedLoad256Frame => (
            MachineMemoryEffect::ReadFrameStorageV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![],
            vec![0],
            MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                stack_pointer,
                byte_count: 32,
            },
            crate::encoder_resolved(5, Some(11)),
        ),
        Semantic::PackedLoad512Frame => (
            MachineMemoryEffect::ReadFrameStorageV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![],
            vec![0],
            MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                stack_pointer,
                byte_count: 64,
            },
            crate::encoder_resolved(7, Some(11)),
        ),
        Semantic::PackedLoad128Frame => (
            MachineMemoryEffect::ReadFrameStorageV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![],
            vec![0, 1],
            MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                stack_pointer,
                byte_count: 16,
            },
            crate::encoder_resolved(4, Some(30)),
        ),
        Semantic::PackedStore256Frame => (
            MachineMemoryEffect::WriteFrameStorageV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![],
            MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                stack_pointer,
                byte_count: 32,
            },
            crate::encoder_resolved(5, Some(11)),
        ),
        Semantic::PackedStore512Frame => (
            MachineMemoryEffect::WriteFrameStorageV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![],
            MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                stack_pointer,
                byte_count: 64,
            },
            crate::encoder_resolved(7, Some(11)),
        ),
        Semantic::PackedStore128Frame => (
            MachineMemoryEffect::WriteFrameStorageV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![1],
            MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                stack_pointer,
                byte_count: 16,
            },
            crate::encoder_resolved(4, Some(30)),
        ),
        Semantic::LoadFloat64Frame => (
            MachineMemoryEffect::ReadFrameStorageV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![],
            vec![0, 1],
            MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                stack_pointer,
                byte_count: 8,
            },
            crate::encoder_resolved(4, Some(30)),
        ),
        Semantic::StoreFloat64Frame => (
            MachineMemoryEffect::WriteFrameStorageV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            vec![0],
            vec![1],
            MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                stack_pointer,
                byte_count: 8,
            },
            crate::encoder_resolved(4, Some(30)),
        ),
        Semantic::FrameAddress => (
            MachineMemoryEffect::NoneV1,
            MachineTrapBehavior::NeverV1,
            vec![],
            vec![0],
            MachineEncodedMemoryEffect::NoneV1,
            crate::encoder_resolved(4, Some(23)),
        ),
        Semantic::CallUnit => (
            MachineMemoryEffect::NoneV1,
            MachineTrapBehavior::NeverV1,
            row.operands.iter().map(|operand| operand.operand).collect(),
            vec![],
            MachineEncodedMemoryEffect::WriteReturnAddressBelowStackPointerV1 {
                stack_pointer,
                byte_count: 8,
            },
            Size::ExactBytes(5),
        ),
        _ => unreachable!("ordinary address/call declaration only"),
    };
    let is_call = semantic == Semantic::CallUnit;
    MachineEffectDeclaration {
        semantic,
        constraint,
        memory,
        trap,
        barrier: if matches!(semantic, Semantic::AccessorScalarAccess(_)) {
            MachineBarrier::ExternalEffect
        } else if is_call {
            MachineBarrier::Call
        } else {
            MachineBarrier::None
        },
        call: if is_call {
            MachineCallEffect::InternalNormalReturnV1 {
                pre_call_stack_alignment: 16,
            }
        } else {
            MachineCallEffect::NoneV1
        },
        cleanup: MachineCleanupEffect::NoneV1,
        alternatives: std::sync::Arc::from([std::sync::Arc::new(MachineAlternative {
            key: MachineAlternativeKey {
                family: semantic.into(),
                variant: 0,
            },
            applicability: MachineAlternativeApplicability::Always,
            size,
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded: MachineEncodedEffects {
                external_operand_reads: reads,
                external_operand_writes: writes,
                implicit_state: selected_instructions::ImplicitMachineState::None,
                implicit_unit_uses: row.implicit_uses.clone(),
                implicit_unit_defs: row.implicit_defs.clone(),
                implicit_unit_clobbers: row.clobbers.clone(),
                memory: encoded_memory,
                stack: if is_call {
                    MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                        stack_pointer,
                        return_address_byte_count: 8,
                    }
                } else {
                    MachineEncodedStackEffect::UnchangedV1
                },
                trap: if matches!(semantic, Semantic::FrameAddress | Semantic::AddressOffset) {
                    MachineEncodedTrapBehavior::NeverV1
                } else {
                    MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                },
                control: if is_call {
                    MachineEncodedControlEffect::DirectRelativeCallV1
                } else {
                    MachineEncodedControlEffect::FallThroughV1
                },
            },
        })]),
    }
}
