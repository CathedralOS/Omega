use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedInstruction, SelectedInstructionKind,
};
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum UnrosteredReach {
    Private,
    Store,
    Unaccounted,
}

pub(crate) fn unrostered_reach(instruction: &SelectedInstruction) -> UnrosteredReach {
    use SelectedInstructionKind::*;
    match instruction.kind {
        Store64 {
            slot:
                FrameStorageSlotId::Local(
                    LocalStorageSlotId::Spill { .. } | LocalStorageSlotId::Boundary { .. },
                ),
            ..
        }
        | Load8 { .. }
        | Load16 { .. }
        | Load32 { .. }
        | Load64 { .. }
        | Load8Indexed
        | Load16Indexed
        | Load32Indexed
        | Load64Indexed
        | LoadPacked { .. }
        | FrameAddress { .. }
        | AddressOffset { .. }
        | ByteViewAddress
        | CopyI64
        | MaterializeI64 { .. }
        | CompareI64
        | CompareI64Zero
        | CompareI64Immediate { .. }
        | ExactAddI64 { .. }
        | ExactSubtractI64 { .. }
        | ExactMultiplyI64 { .. }
        | ExactAddI64Immediate { .. }
        | ExactSubtractI64Immediate { .. }
        | SaturatingAdd { .. }
        | WrappingAddI64
        | WrappingSubtractI64
        | WrappingMultiplyI64
        | SaturatingSubtract { .. }
        | SaturatingDivide { .. }
        | SaturatingRemainder { .. }
        | SaturatingMultiply { .. }
        | ExactDivideU64 { .. }
        | ExactRemainderU64 { .. }
        | WrappingRemainderI64 { .. }
        | WrappingDivideI64 { .. }
        | ExactDivideI64 { .. }
        | ExactRemainderI64 { .. }
        | BitwiseAndI64
        | BitwiseOrI64
        | BitwiseNotI64
        | BitwiseXorI64
        | ZeroExtendU8
        | ZeroExtendU16
        | ZeroExtendU32
        | SignExtendI8
        | SignExtendI16
        | SignExtendI32
        | Float32ToBits
        | Float64ToBits
        | BitsToFloat32
        | BitsToFloat64
        | MaterializeBooleanEqual
        | MaterializeBooleanU64LessThan
        | MaterializeBooleanI64LessThan
        | MaterializeBooleanU64LessOrEqual
        | MaterializeBooleanI64LessOrEqual
        | PackedLoad128 { .. }
        | PackedLoad64ZeroExtend { .. }
        | PackedLoad32ZeroExtend { .. }
        | PackedMaterializeZero
        | PackedFromGpr64ZeroExtend
        | PackedFromGpr64Pair
        | PackedAddI16x8Reg
        | PackedSubI16x8Reg
        | PackedShiftRightArithmeticI16x8Reg { .. }
        | PackedShuffleI16x8Reg { .. }
        | PackedWidenU8x8ToI16x8Reg
        | PackedNarrowI16x8ToU8x8SaturatingReg
        | PackedAddU8x16Reg
        | PackedMinI16x8Reg
        | PackedCmpGtI16x8Reg
        | PackedBitAndI16x8Reg
        | PackedBitAndNotI16x8Reg
        | PackedAbsI16x8Reg
        | PackedAddU32x4Reg
        | PackedUdotU8x16ToU32x4Reg
        | PackedBitXorU64x2Reg
        | PackedClmulStepU64x2Reg
        | PackedClmulXorU64x2Reg
        | PackedAddF32x4Reg
        | PackedSubF32x4Reg
        | PackedMulF32x4Reg
        | PackedFmaF32x4Reg => UnrosteredReach::Private,
        Store { .. }
        | StorePacked { .. }
        | Store64 { .. }
        | CopyBytes
        | ZeroBytes
        | PackedAddI16x8
        | PackedSubI16x8
        | PackedShuffleI16x8 { .. }
        | PackedShuffleGeneralI16x8 { .. }
        | PackedShiftRightArithmeticI16x8 { .. }
        | PackedWidenU8x8ToI16x8
        | PackedNarrowI16x8ToU8x8Saturating
        | PackedLoadI16x4ZeroExtend
        | PackedWidenU8x4ToI16x8
        | PackedNarrowI16x8ToU8x4Saturating
        | PackedAddU8x16
        | PackedMinI16x8
        | PackedCmpGtI16x8
        | PackedBitAndI16x8
        | PackedBitAndNotI16x8
        | PackedAbsI16x8
        | PackedAddU32x4
        | PackedUdotU8x16ToU32x4
        | PackedBitXorU64x2
        | PackedClmulStepU64x2
        | PackedAddF32x4
        | PackedSubF32x4
        | PackedMulF32x4
        | PackedFmaF32x4
        | PackedStore128 { .. }
        | PackedStore64 { .. }
        | PackedStore32 { .. } => UnrosteredReach::Store,
        _ => UnrosteredReach::Unaccounted,
    }
}
