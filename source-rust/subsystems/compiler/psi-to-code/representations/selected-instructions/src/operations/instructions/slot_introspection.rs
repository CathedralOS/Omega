#![deny(clippy::wildcard_enum_match_arm)]

// Exhaustive frame-slot and dedicated-local-slot introspection and remapping for `SelectedInstructionKind`; `#![deny(clippy::wildcard_enum_match_arm)]` forces every new variant to be classified at compile time.

use super::SelectedInstructionKind;
use crate::{FrameStorageSlotId, LocalStorageSlotId};

/// How a selected instruction accesses a `FrameStorageSlotId`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameSlotAccessKind {
    /// Direct load of `byte_width` bytes from `slot + byte_offset`.
    Load { byte_width: u8 },
    /// Direct store of `byte_width` bytes to `slot + byte_offset`.
    Store { byte_width: u8 },
    /// Computes the address of `slot + byte_offset` without dereferencing it.
    Address,
}

impl FrameSlotAccessKind {
    /// Whether this access writes memory in the frame slot.
    pub const fn writes(self) -> bool {
        match self {
            Self::Store { .. } => true,
            Self::Load { .. } | Self::Address => false,
        }
    }

    /// Whether this access reads memory in the frame slot.
    pub const fn reads(self) -> bool {
        match self {
            Self::Load { .. } => true,
            Self::Store { .. } | Self::Address => false,
        }
    }

    /// Whether this access may target an `Incoming` stack parameter slot directly.
    pub const fn allows_incoming(self) -> bool {
        match self {
            Self::Load { .. } | Self::Address => true,
            Self::Store { .. } => false,
        }
    }

    /// Byte width of a direct load or store; `None` for `Address`.
    pub const fn direct_byte_width(self) -> Option<u8> {
        match self {
            Self::Load { byte_width } | Self::Store { byte_width } => Some(byte_width),
            Self::Address => None,
        }
    }
}

/// Complete description of a `FrameStorageSlotId` reference carried by an instruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FrameSlotAccess {
    pub slot: FrameStorageSlotId,
    pub byte_offset: u32,
    pub access: FrameSlotAccessKind,
}

/// Complete description of any storage slot (frame slot or dedicated local slot)
/// referenced by a `SelectedInstructionKind`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InstructionSlotRef {
    Frame(FrameSlotAccess),
    /// Dedicated local-slot operation (`HostedWriteByteI32`,
    /// `SaveFloatingControl`, `RestoreFloatingControl`).
    DedicatedLocal {
        slot: LocalStorageSlotId,
        writes: bool,
    },
}

/// Exhaustive pattern listing every `SelectedInstructionKind` variant that does
/// NOT carry a `FrameStorageSlotId` or `LocalStorageSlotId`.
macro_rules! non_slot_instruction_kinds {
    () => {
        SelectedInstructionKind::InvokeNoNormal { .. }
        | SelectedInstructionKind::TailCall { .. }
        | SelectedInstructionKind::RegisterAccess { .. }
        | SelectedInstructionKind::InstalledInterruptCpuCheck { .. }
        | SelectedInstructionKind::InstalledInterruptTaskCommit { .. }
        | SelectedInstructionKind::InstalledInterruptTablePublication { .. }
        | SelectedInstructionKind::PortWrite { .. }
        | SelectedInstructionKind::AccessorScalarAccess { .. }
        | SelectedInstructionKind::AtomicFence
        | SelectedInstructionKind::AtomicAccess { .. }
        | SelectedInstructionKind::NearestIeeeFloatArithmetic { .. }
        | SelectedInstructionKind::ScalarFloatBinaryReg { .. }
        | SelectedInstructionKind::ScalarFloatUnaryReg { .. }
        | SelectedInstructionKind::ScalarFloatCompareReg { .. }
        | SelectedInstructionKind::CopyFloat64
        | SelectedInstructionKind::ScalarFloatCompareFlags { .. }
        | SelectedInstructionKind::FloatResultPolicy { .. }
        | SelectedInstructionKind::Crash
        | SelectedInstructionKind::PrivilegedCrash
        | SelectedInstructionKind::PackedAddI16x8
        | SelectedInstructionKind::PackedSubI16x8
        | SelectedInstructionKind::PackedShuffleI16x8 { .. }
        | SelectedInstructionKind::PackedShuffleGeneralI16x8 { .. }
        | SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { .. }
        | SelectedInstructionKind::PackedWidenU8x8ToI16x8
        | SelectedInstructionKind::PackedNarrowI16x8ToU8x8Saturating
        | SelectedInstructionKind::PackedLoadI16x4ZeroExtend
        | SelectedInstructionKind::PackedWidenU8x4ToI16x8
        | SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating
        | SelectedInstructionKind::PackedAddU8x16
        | SelectedInstructionKind::PackedMinI16x8
        | SelectedInstructionKind::PackedCmpGtI16x8
        | SelectedInstructionKind::PackedBitAndI16x8
        | SelectedInstructionKind::PackedBitAndNotI16x8
        | SelectedInstructionKind::PackedAddU32x4
        | SelectedInstructionKind::PackedUdotU8x16ToU32x4
        | SelectedInstructionKind::PackedBitXorU64x2
        | SelectedInstructionKind::PackedClmulStepU64x2
        | SelectedInstructionKind::PackedAesEncryptRound
        | SelectedInstructionKind::PackedAesEncryptLastRound
        | SelectedInstructionKind::PackedAesDecryptRound
        | SelectedInstructionKind::PackedAesDecryptLastRound
        | SelectedInstructionKind::PackedSha256Message1
        | SelectedInstructionKind::PackedSha256Message2
        | SelectedInstructionKind::PackedAddF32x4
        | SelectedInstructionKind::PackedIntegerBinary512 { .. }
        | SelectedInstructionKind::PackedIntegerUnary512 { .. }
        | SelectedInstructionKind::PackedInsertHigh256Of512Reg
        | SelectedInstructionKind::PackedExtract256Of512Reg { .. }
        | SelectedInstructionKind::PackedWidenU8x32ToI16x32Reg
        | SelectedInstructionKind::PackedBroadcastGpr512 { .. }
        | SelectedInstructionKind::PackedAddF32x16
        | SelectedInstructionKind::PackedSubF32x4
        | SelectedInstructionKind::PackedMulF32x4
        | SelectedInstructionKind::PackedMulF32x16
        | SelectedInstructionKind::PackedFmaF32x4
        | SelectedInstructionKind::PackedUsdotAddU8I8x64ToI32x16
        | SelectedInstructionKind::Vpternlogd128 { .. } | SelectedInstructionKind::Vpternlogd256 { .. } | SelectedInstructionKind::Vpternlogd512 { .. } | SelectedInstructionKind::PackedFmaF32x16
        | SelectedInstructionKind::PackedSha256Rounds2
        | SelectedInstructionKind::PackedFmaF64x2
        | SelectedInstructionKind::PackedTableLookup2U8x16
        | SelectedInstructionKind::PackedAbsDiffI16x8
        | SelectedInstructionKind::PackedMulI16x8
        | SelectedInstructionKind::PackedTblU8x16
        | SelectedInstructionKind::PackedBitOrU8x16
        | SelectedInstructionKind::PackedMulI32x4
        | SelectedInstructionKind::PackedShiftRightArithmeticI32x4 { .. }
        | SelectedInstructionKind::PackedWidenI16x4ToI32x4
        | SelectedInstructionKind::PackedNarrowI32x4ToI16x4Saturating
        | SelectedInstructionKind::PackedSubI32x4
        | SelectedInstructionKind::PackedPackI32x4PairToI16x8Saturating
        | SelectedInstructionKind::PackedDeinterleave3U8x16
        | SelectedInstructionKind::PackedInterleave3U8x16
        | SelectedInstructionKind::PackedDeinterleave4U8x16
        | SelectedInstructionKind::PackedInterleave4U8x16
        | SelectedInstructionKind::PackedInterleave4U8x8
        | SelectedInstructionKind::PackedConcatU8x8
        | SelectedInstructionKind::PackedWidenAddU8x8ToI16x8
        | SelectedInstructionKind::PackedWidenAddLowU8x16ToI16x8
        | SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8
        | SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16Saturating
        | SelectedInstructionKind::PackedWidenDupU8x4ToI16x8
        | SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4 { .. }
        | SelectedInstructionKind::PackedWidenLowI16x8ToI32x4
        | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4
        | SelectedInstructionKind::PackedCmpEqU8x16
        | SelectedInstructionKind::PackedCmpGtI8x16
        | SelectedInstructionKind::PackedBitAndU8x16
        | SelectedInstructionKind::PackedMovemaskU8x16
        | SelectedInstructionKind::PackedMovemaskU32x4
        | SelectedInstructionKind::PackedMovemaskU64x2
        | SelectedInstructionKind::PackedShiftLeftU32x4 { .. }
        | SelectedInstructionKind::PackedShiftRightLogicalU32x4 { .. }
        | SelectedInstructionKind::PackedShiftLeftI16x8 { .. }
        | SelectedInstructionKind::PackedShiftRightLogicalI16x8 { .. }
        | SelectedInstructionKind::PackedShiftLeftU64x2 { .. }
        | SelectedInstructionKind::PackedShiftRightLogicalU64x2 { .. }
        | SelectedInstructionKind::PackedShiftLeftBytesU8x16 { .. }
        | SelectedInstructionKind::PackedShiftRightBytesU8x16 { .. }
        | SelectedInstructionKind::PackedAlignRightBytesU8x16 { .. }
        | SelectedInstructionKind::PackedShuffleU32x4 { .. }
        | SelectedInstructionKind::PackedBitAndU32x4
        | SelectedInstructionKind::PackedBitAndNotU32x4
        | SelectedInstructionKind::PackedBitXorU32x4
        | SelectedInstructionKind::PackedBitOrU32x4
        | SelectedInstructionKind::PackedSubU8x16
        | SelectedInstructionKind::PackedMinU8x16
        | SelectedInstructionKind::PackedMaxU8x16
        | SelectedInstructionKind::PackedCmpEqU32x4
        | SelectedInstructionKind::PackedCmpGtI32x4
        | SelectedInstructionKind::PackedDivF32x4
        | SelectedInstructionKind::PackedAddF64x2
        | SelectedInstructionKind::PackedSubF64x2
        | SelectedInstructionKind::PackedMulF64x2
        | SelectedInstructionKind::PackedDivF64x2
        | SelectedInstructionKind::PackedMinF32x4
        | SelectedInstructionKind::PackedMaxF32x4
        | SelectedInstructionKind::PackedMinF64x2
        | SelectedInstructionKind::PackedMaxF64x2
        | SelectedInstructionKind::PackedNegF32x4
        | SelectedInstructionKind::PackedBitSelectF32x4
        | SelectedInstructionKind::PackedCmpEqF32x4
        | SelectedInstructionKind::PackedCmpLtF32x4
        | SelectedInstructionKind::PackedCmpLeF32x4
        | SelectedInstructionKind::PackedCmpEqF64x2
        | SelectedInstructionKind::PackedCmpLtF64x2
        | SelectedInstructionKind::PackedCmpLeF64x2
        | SelectedInstructionKind::PackedMulHighI16x8
        | SelectedInstructionKind::PackedMulHighRoundScaleI16x8
        | SelectedInstructionKind::PackedAddU64x2
        | SelectedInstructionKind::PackedSubU64x2
        | SelectedInstructionKind::PackedMaxI16x8
        | SelectedInstructionKind::PackedCmpEqI16x8
        | SelectedInstructionKind::PackedSaturatingAddU8x16
        | SelectedInstructionKind::PackedSaturatingSubU8x16
        | SelectedInstructionKind::PackedSaturatingAddI8x16
        | SelectedInstructionKind::PackedSaturatingSubI8x16
        | SelectedInstructionKind::PackedSaturatingAddI16x8
        | SelectedInstructionKind::PackedSaturatingSubI16x8
        | SelectedInstructionKind::PackedSaturatingAddU16x8
        | SelectedInstructionKind::PackedSaturatingSubU16x8
        | SelectedInstructionKind::PackedMinI8x16
        | SelectedInstructionKind::PackedMaxI8x16
        | SelectedInstructionKind::PackedMinU16x8
        | SelectedInstructionKind::PackedMaxU16x8
        | SelectedInstructionKind::PackedMinI32x4
        | SelectedInstructionKind::PackedMaxI32x4
        | SelectedInstructionKind::PackedMinU32x4
        | SelectedInstructionKind::PackedMaxU32x4
        | SelectedInstructionKind::PackedAvgU8x16
        | SelectedInstructionKind::PackedAvgU16x8
        | SelectedInstructionKind::PackedMulHighU16x8
        | SelectedInstructionKind::PackedMulAddWordsToI32x4
        | SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8
        | SelectedInstructionKind::PackedCmpEqU64x2
        | SelectedInstructionKind::PackedCmpGtI64x2
        | SelectedInstructionKind::PackedAbsI16x8
        | SelectedInstructionKind::PackedAbsI8x16
        | SelectedInstructionKind::PackedAbsI32x4
        | SelectedInstructionKind::PackedSqrtF32x4
        | SelectedInstructionKind::PackedSqrtF64x2
        | SelectedInstructionKind::PackedConvertI32x4ToF32x4
        | SelectedInstructionKind::PackedConvertF32x4ToI32x4Saturating
        | SelectedInstructionKind::PackedLoad128 { .. }
        | SelectedInstructionKind::PackedStore128 { .. }
        | SelectedInstructionKind::PackedUdotAddU8x16ToU32x4
        | SelectedInstructionKind::PackedSdotAddI8x16ToI32x4
        | SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4
        | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
        | SelectedInstructionKind::PackedStore64 { .. }
        | SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
        | SelectedInstructionKind::PackedStore32 { .. }
        | SelectedInstructionKind::PackedLoad32ZeroExtendIndexed
        | SelectedInstructionKind::PackedLoad32ScaledIndexed { .. }
        | SelectedInstructionKind::PackedStore32Indexed
        | SelectedInstructionKind::PackedLoad64ZeroExtendIndexed { .. }
        | SelectedInstructionKind::PackedLoad128Indexed { .. }
        | SelectedInstructionKind::PackedStore128Indexed { .. }
        | SelectedInstructionKind::PackedLoad256Indexed { .. }
        | SelectedInstructionKind::PackedStore256Indexed { .. }
        | SelectedInstructionKind::PackedStore64Indexed { .. }
        | SelectedInstructionKind::PackedLoad128Pair { .. }
        | SelectedInstructionKind::PackedStore128Pair { .. }
        | SelectedInstructionKind::PackedMaterializeZero
        | SelectedInstructionKind::PackedMaterializeZero256
        | SelectedInstructionKind::PackedBroadcastGpr256 { .. }
        | SelectedInstructionKind::PackedFromGpr64ZeroExtend
        | SelectedInstructionKind::PackedBroadcastGpr { .. }
        | SelectedInstructionKind::PackedToGpr64
        | SelectedInstructionKind::PackedHighToGpr64
        | SelectedInstructionKind::PackedMovemaskU8x16Reg
        | SelectedInstructionKind::PackedMovemaskU32x4Reg
        | SelectedInstructionKind::PackedMovemaskU64x2Reg
        | SelectedInstructionKind::Float64ToVector128
        | SelectedInstructionKind::Vector128ToFloat64
        | SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
        | SelectedInstructionKind::PackedFromGpr64Pair
        | SelectedInstructionKind::PackedAddI16x8Reg
        | SelectedInstructionKind::PackedSubI16x8Reg
        | SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { .. }
        | SelectedInstructionKind::PackedShuffleI16x8Reg { .. }
        | SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg
        | SelectedInstructionKind::PackedWidenHighU8x16ToI16x8Reg
        | SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg
        | SelectedInstructionKind::PackedAddU8x16Reg
        | SelectedInstructionKind::PackedMinI16x8Reg
        | SelectedInstructionKind::PackedCmpGtI16x8Reg
        | SelectedInstructionKind::PackedBitAndI16x8Reg
        | SelectedInstructionKind::PackedBitAndNotI16x8Reg
        | SelectedInstructionKind::PackedAddU32x4Reg
        | SelectedInstructionKind::PackedUdotU8x16ToU32x4Reg
        | SelectedInstructionKind::PackedBitXorU64x2Reg
        | SelectedInstructionKind::PackedClmulStepU64x2Reg
        | SelectedInstructionKind::PackedClmulXorU64x2Reg
        | SelectedInstructionKind::PackedAddF32x4Reg
        | SelectedInstructionKind::PackedSubF32x4Reg
        | SelectedInstructionKind::PackedMulF32x4Reg
        | SelectedInstructionKind::PackedFmaF32x4Reg
        | SelectedInstructionKind::PackedFmaF64x2Reg
        | SelectedInstructionKind::PackedTableLookup2U8x16Reg
        | SelectedInstructionKind::PackedAbsDiffI16x8Reg
        | SelectedInstructionKind::PackedDifferenceReg { .. }
        | SelectedInstructionKind::PackedBitSelectI16x8Reg
        | SelectedInstructionKind::PackedMulI16x8Reg
        | SelectedInstructionKind::PackedTblU8x16Reg
        | SelectedInstructionKind::PackedSanitizeTblIndicesU8x16Reg
        | SelectedInstructionKind::PackedTblU8x16RawReg
        | SelectedInstructionKind::PackedBitOrU8x16Reg
        | SelectedInstructionKind::PackedMulI32x4Reg
        | SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { .. }
        | SelectedInstructionKind::PackedVexShiftRightArithmeticI32x4Reg { .. }
        | SelectedInstructionKind::PackedWidenI16x4ToI32x4Reg
        | SelectedInstructionKind::PackedNarrowI32x4ToI16x4SaturatingReg
        | SelectedInstructionKind::PackedNarrowI32x4ToI16x4WrappingReg
        | SelectedInstructionKind::PackedSubI32x4Reg
        | SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg
        | SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg
        | SelectedInstructionKind::PackedWidenDupU8x4ToI16x8Reg
        | SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
        | SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg
        | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg
        | SelectedInstructionKind::PackedCmpEqU8x16Reg
        | SelectedInstructionKind::PackedCmpGtI8x16Reg
        | SelectedInstructionKind::PackedBitAndU8x16Reg
        | SelectedInstructionKind::PackedShiftLeftU32x4Reg { .. }
        | SelectedInstructionKind::PackedVexShiftLeftU32x4Reg { .. }
        | SelectedInstructionKind::PackedShiftRightLogicalU32x4Reg { .. }
        | SelectedInstructionKind::PackedShiftLeftI16x8Reg { .. }
        | SelectedInstructionKind::PackedShiftRightLogicalI16x8Reg { .. }
        | SelectedInstructionKind::PackedShiftLeftU64x2Reg { .. }
        | SelectedInstructionKind::PackedShiftRightLogicalU64x2Reg { .. }
        | SelectedInstructionKind::PackedShiftLeftBytesU8x16Reg { .. }
        | SelectedInstructionKind::PackedShiftRightBytesU8x16Reg { .. }
        | SelectedInstructionKind::PackedAlignRightBytesU8x16Reg { .. }
        | SelectedInstructionKind::PackedShuffleU32x4Reg { .. }
        | SelectedInstructionKind::PackedBitAndU32x4Reg
        | SelectedInstructionKind::PackedBitAndNotU32x4Reg
        | SelectedInstructionKind::PackedBitXorU32x4Reg
        | SelectedInstructionKind::PackedBitOrU32x4Reg
        | SelectedInstructionKind::PackedSubU8x16Reg
        | SelectedInstructionKind::PackedMinU8x16Reg
        | SelectedInstructionKind::PackedMaxU8x16Reg
        | SelectedInstructionKind::PackedCmpEqU32x4Reg
        | SelectedInstructionKind::PackedCmpGtI32x4Reg
        | SelectedInstructionKind::PackedDivF32x4Reg
        | SelectedInstructionKind::PackedAddF64x2Reg
        | SelectedInstructionKind::PackedSubF64x2Reg
        | SelectedInstructionKind::PackedMulF64x2Reg
        | SelectedInstructionKind::PackedDivF64x2Reg
        | SelectedInstructionKind::PackedMinF32x4Reg
        | SelectedInstructionKind::PackedMaxF32x4Reg
        | SelectedInstructionKind::PackedMinF64x2Reg
        | SelectedInstructionKind::PackedMaxF64x2Reg
        | SelectedInstructionKind::PackedNegF32x4Reg
        | SelectedInstructionKind::PackedBitSelectF32x4Reg
        | SelectedInstructionKind::PackedCmpEqF32x4Reg
        | SelectedInstructionKind::PackedCmpLtF32x4Reg
        | SelectedInstructionKind::PackedCmpLeF32x4Reg
        | SelectedInstructionKind::PackedCmpEqF64x2Reg
        | SelectedInstructionKind::PackedCmpLtF64x2Reg
        | SelectedInstructionKind::PackedCmpLeF64x2Reg
        | SelectedInstructionKind::PackedMulHighI16x8Reg
        | SelectedInstructionKind::PackedMulHighRoundScaleI16x8Reg
        | SelectedInstructionKind::PackedMulHighRoundScaleI16x8RawReg
        | SelectedInstructionKind::PackedAddU64x2Reg
        | SelectedInstructionKind::PackedSubU64x2Reg
        | SelectedInstructionKind::PackedMaxI16x8Reg
        | SelectedInstructionKind::PackedCmpEqI16x8Reg
        | SelectedInstructionKind::PackedSaturatingAddU8x16Reg
        | SelectedInstructionKind::PackedSaturatingSubU8x16Reg
        | SelectedInstructionKind::PackedSaturatingAddI8x16Reg
        | SelectedInstructionKind::PackedSaturatingSubI8x16Reg
        | SelectedInstructionKind::PackedSaturatingAddI16x8Reg
        | SelectedInstructionKind::PackedSaturatingSubI16x8Reg
        | SelectedInstructionKind::PackedSaturatingAddU16x8Reg
        | SelectedInstructionKind::PackedSaturatingSubU16x8Reg
        | SelectedInstructionKind::PackedMinI8x16Reg
        | SelectedInstructionKind::PackedMaxI8x16Reg
        | SelectedInstructionKind::PackedMinU16x8Reg
        | SelectedInstructionKind::PackedMaxU16x8Reg
        | SelectedInstructionKind::PackedMinI32x4Reg
        | SelectedInstructionKind::PackedMaxI32x4Reg
        | SelectedInstructionKind::PackedMinU32x4Reg
        | SelectedInstructionKind::PackedMaxU32x4Reg
        | SelectedInstructionKind::PackedAvgU8x16Reg
        | SelectedInstructionKind::PackedAvgU16x8Reg
        | SelectedInstructionKind::PackedMulHighU16x8Reg
        | SelectedInstructionKind::PackedMulAddWordsToI32x4Reg
        | SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8Reg
        | SelectedInstructionKind::PackedCmpEqU64x2Reg
        | SelectedInstructionKind::PackedCmpGtI64x2Reg
        | SelectedInstructionKind::PackedAbsI16x8Reg
        | SelectedInstructionKind::PackedAbsI8x16Reg
        | SelectedInstructionKind::PackedAbsI32x4Reg
        | SelectedInstructionKind::PackedSqrtF32x4Reg
        | SelectedInstructionKind::PackedSqrtF64x2Reg
        | SelectedInstructionKind::PackedConvertI32x4ToF32x4Reg
        | SelectedInstructionKind::PackedConvertF16x4ToF32x4Reg
        | SelectedInstructionKind::PackedConvertF32x4ToF16x4Reg
        | SelectedInstructionKind::PackedConvertF32x4ToI32x4SaturatingReg
        | SelectedInstructionKind::PackedMulAddI32x4Reg
        | SelectedInstructionKind::PackedMulAddI16x8Reg
        | SelectedInstructionKind::PackedMulSubI16x8Reg
        | SelectedInstructionKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
        | SelectedInstructionKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. }
        | SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
        | SelectedInstructionKind::PackedCopy128Reg
        | SelectedInstructionKind::VZeroUpper
        | SelectedInstructionKind::PackedLoad512 { .. } | SelectedInstructionKind::PackedLoadInteger512 { .. }
        | SelectedInstructionKind::PackedLoad256 { .. }
        | SelectedInstructionKind::PackedStore512 { .. } | SelectedInstructionKind::PackedStoreInteger512 { .. }
        | SelectedInstructionKind::PackedStore256 { .. }
        | SelectedInstructionKind::PackedBroadcastLoad64To256 { .. }
        | SelectedInstructionKind::PackedBroadcastLoad128To256 { .. }
        | SelectedInstructionKind::PackedCopy512Reg
        | SelectedInstructionKind::PackedCopy256Reg
        | SelectedInstructionKind::PackedSplatF32x8Reg
        | SelectedInstructionKind::PackedAddF32x8Reg
        | SelectedInstructionKind::PackedSubF32x8Reg
        | SelectedInstructionKind::PackedMulF32x8Reg
        | SelectedInstructionKind::PackedFmaF32x8Reg
        | SelectedInstructionKind::PackedSdotAddI8x32ToI32x8Reg { .. }
        | SelectedInstructionKind::PackedUsdotAddU8I8x32ToI32x8Reg
        | SelectedInstructionKind::PackedAvxVnniDotAddU8I8x32Reg { .. }
        | SelectedInstructionKind::PackedConvertF16x8ToF32x8Reg
        | SelectedInstructionKind::PackedConvertF32x8ToF16x8Reg
        | SelectedInstructionKind::PackedHsumF32x8ToF32Reg
        | SelectedInstructionKind::PackedAddI16x16Reg
        | SelectedInstructionKind::PackedSubI16x16Reg
        | SelectedInstructionKind::PackedMaddI16x16ToI32x8Reg
        | SelectedInstructionKind::PackedAddI32x8Reg
        | SelectedInstructionKind::PackedSubI32x8Reg
        | SelectedInstructionKind::PackedMulI32x8Reg
        | SelectedInstructionKind::PackedPackI32x8ToI16x16Reg
        | SelectedInstructionKind::PackedNarrowI16x16ToU8x32Reg
        | SelectedInstructionKind::PackedSraI16x16Reg { .. }
        | SelectedInstructionKind::PackedSraI32x8Reg { .. }
        | SelectedInstructionKind::PackedSllI32x8Reg { .. }
        | SelectedInstructionKind::PackedMinI32x8Reg
        | SelectedInstructionKind::PackedMaxI32x8Reg
        | SelectedInstructionKind::PackedSrlI32x8Reg { .. }
        | SelectedInstructionKind::PackedPermuteVarI32x8Reg
        | SelectedInstructionKind::PackedMinI16x16Reg
        | SelectedInstructionKind::PackedMaxI16x16Reg
        | SelectedInstructionKind::PackedSllI16x16Reg { .. }
        | SelectedInstructionKind::PackedMinF32x8Reg
        | SelectedInstructionKind::PackedMaxF32x8Reg
        | SelectedInstructionKind::PackedConvertF32x8ToI32x8SaturatingReg
        | SelectedInstructionKind::PackedConvertI32x8ToF32x8Reg
        | SelectedInstructionKind::PackedCmpGtI16x16Reg
        | SelectedInstructionKind::PackedCmpF32x8Reg { .. }
        | SelectedInstructionKind::PackedAndNotU8x32Reg
        | SelectedInstructionKind::PackedAbsDiffI16x16Reg
        | SelectedInstructionKind::PackedWidenU8x16ToI16x16Reg
        | SelectedInstructionKind::PackedWidenI16x8ToI32x8Reg
        | SelectedInstructionKind::PackedAddU8x32Reg
        | SelectedInstructionKind::PackedSubU8x32Reg
        | SelectedInstructionKind::PackedSaturatingAddU8x32Reg
        | SelectedInstructionKind::PackedSaturatingSubU8x32Reg
        | SelectedInstructionKind::PackedSaturatingAddI16x16Reg
        | SelectedInstructionKind::PackedSaturatingSubI16x16Reg
        | SelectedInstructionKind::PackedXorU8x32Reg
        | SelectedInstructionKind::PackedAndU8x32Reg
        | SelectedInstructionKind::PackedOrU8x32Reg
        | SelectedInstructionKind::PackedSaturatingAddI8x32Reg
        | SelectedInstructionKind::PackedSaturatingAddU16x16Reg
        | SelectedInstructionKind::PackedSaturatingSubU16x16Reg
        | SelectedInstructionKind::PackedCmpEqI16x16Reg
        | SelectedInstructionKind::PackedAddI64x4Reg
        | SelectedInstructionKind::PackedSubI64x4Reg
        | SelectedInstructionKind::PackedCmpEqI64x4Reg
        | SelectedInstructionKind::PackedCmpGtI64x4Reg
        | SelectedInstructionKind::PackedSaturatingSubI8x32Reg
        | SelectedInstructionKind::PackedMinI8x32Reg
        | SelectedInstructionKind::PackedMaxI8x32Reg
        | SelectedInstructionKind::PackedCmpGtI8x32Reg
        | SelectedInstructionKind::PackedMinU8x32Reg
        | SelectedInstructionKind::PackedShuffleBytesU8x32Reg
        | SelectedInstructionKind::PackedMaxU8x32Reg
        | SelectedInstructionKind::PackedEqualU8x32Reg
        | SelectedInstructionKind::PackedUnpackLowWordsI16x16Reg
        | SelectedInstructionKind::PackedUnpackHighWordsI16x16Reg
        | SelectedInstructionKind::PackedPackInLanesI32x8ToI16x16Reg
        | SelectedInstructionKind::PackedUnpackLowDoublewordsI16x16Reg
        | SelectedInstructionKind::PackedUnpackHighDoublewordsI16x16Reg
        | SelectedInstructionKind::PackedUnpackLowQuadwordsI16x16Reg
        | SelectedInstructionKind::PackedUnpackHighQuadwordsI16x16Reg
        | SelectedInstructionKind::PackedNarrowPairInLanesI16x16ToU8x32Reg
        | SelectedInstructionKind::PackedBlendHalvesI256Reg
        | SelectedInstructionKind::PackedInsertHigh128Of256Reg
        | SelectedInstructionKind::PackedExtractLow128Of256Reg
        | SelectedInstructionKind::PackedExtractHigh128Of256Reg
        | SelectedInstructionKind::PackedWidenLowInLanesU8x32Reg
        | SelectedInstructionKind::PackedWidenHighInLanesU8x32Reg
        | SelectedInstructionKind::PackedMulI16x16Reg
        | SelectedInstructionKind::PackedMulHighI16x16Reg
        | SelectedInstructionKind::PackedMulHighRoundScaleI16x16Reg
        | SelectedInstructionKind::PackedMulHighRoundScaleI16x16RawReg
        | SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x16Reg
        | SelectedInstructionKind::PackedAlignRightBytesU8x32Reg { .. }
        | SelectedInstructionKind::PackedPermute2x128I16x16Reg { .. }
        | SelectedInstructionKind::PackedWidenU8x8ToI32x8Reg
        | SelectedInstructionKind::PackedUnpackLowBytesU8x32Reg
        | SelectedInstructionKind::PackedUnpackHighBytesU8x32Reg
        | SelectedInstructionKind::PackedUnpackLowBytesU8x16Reg
        | SelectedInstructionKind::PackedUnpackHighBytesU8x16Reg
        | SelectedInstructionKind::PackedConcatU8x8Reg
        | SelectedInstructionKind::PackedWidenAddU8x8ToI16x8Reg
        | SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8Reg
        | SelectedInstructionKind::PackedWidenMulU8x8ToU16x8Reg
        | SelectedInstructionKind::PackedWidenMulHighU8x16ToU16x8Reg
        | SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg
        | SelectedInstructionKind::PackedWidenMulAddHighU8x16ToU16x8Reg
        | SelectedInstructionKind::PackedWidenMulI16x4ToI32x4Reg
        | SelectedInstructionKind::PackedWidenMulHighI16x8ToI32x4Reg
        | SelectedInstructionKind::PackedWidenMulAddI16x4ToI32x4Reg
        | SelectedInstructionKind::PackedWidenMulAddHighI16x8ToI32x4Reg
        | SelectedInstructionKind::PackedUdotAddU8x16ToU32x4Reg
        | SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg
        | SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4Reg
        | SelectedInstructionKind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. }
        | SelectedInstructionKind::PackedCmpGeU16x8Reg
        | SelectedInstructionKind::PackedCmpGtU16x8Reg
        | SelectedInstructionKind::PackedSubHalvingU16x8Reg
        | SelectedInstructionKind::PackedShiftLanesI16x8Reg
        | SelectedInstructionKind::PackedShiftLanesU16x8Reg
        | SelectedInstructionKind::PackedShiftLeftUniformI16x8Reg
        | SelectedInstructionKind::PackedVexShiftLeftUniformI16x8Reg
        | SelectedInstructionKind::PackedSseBinary128Reg { .. }
        | SelectedInstructionKind::PackedSseUnary128Reg { .. }
        | SelectedInstructionKind::PackedSseMaterializeZero
        | SelectedInstructionKind::PackedSadU8x32Reg
        | SelectedInstructionKind::PackedAbsI8x32Reg
        | SelectedInstructionKind::PackedAbsI16x16Reg
        | SelectedInstructionKind::PackedAbsI32x8Reg
        | SelectedInstructionKind::PackedMinU16x16Reg
        | SelectedInstructionKind::PackedMaxU16x16Reg
        | SelectedInstructionKind::PackedMinU32x8Reg
        | SelectedInstructionKind::PackedMaxU32x8Reg
        | SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
        | SelectedInstructionKind::PackedAbsF32x4Reg
        | SelectedInstructionKind::PackedAbsF64x2Reg
        | SelectedInstructionKind::PackedNegF64x2Reg
        | SelectedInstructionKind::PackedReduceIntReg { .. }
        | SelectedInstructionKind::PackedReduceFloatReg { .. }
        | SelectedInstructionKind::PackedShuffleGeneralI16x8Reg { .. }
        | SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs
        | SelectedInstructionKind::PackedInterleave3U8x16RegsToMem
        | SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs
        | SelectedInstructionKind::PackedInterleave4U8x16RegsToMem
        | SelectedInstructionKind::PackedInterleave4U8x8RegsToMem
        | SelectedInstructionKind::CopyBytes
        | SelectedInstructionKind::VectorCopyBytes
        | SelectedInstructionKind::StreamingCopy
        | SelectedInstructionKind::ZeroBytes
        | SelectedInstructionKind::VectorZeroBytes
        | SelectedInstructionKind::LoadEncodedScalar
        | SelectedInstructionKind::StoreEncodedScalar
        | SelectedInstructionKind::ScanByteSequence { .. }
        | SelectedInstructionKind::CompareByteSequences
        | SelectedInstructionKind::LoadPacked { .. }
        | SelectedInstructionKind::StorePacked { .. }
        | SelectedInstructionKind::HostedExitProcessI32
        | SelectedInstructionKind::Store { .. }
        | SelectedInstructionKind::AddressOffset { .. }
        | SelectedInstructionKind::ByteViewAddress
        | SelectedInstructionKind::AddShiftedLeftI64 { .. }
        | SelectedInstructionKind::MultiplyAddI64
        | SelectedInstructionKind::ShiftedAluI32 { .. } | SelectedInstructionKind::ShiftedAluI64 { .. }
        | SelectedInstructionKind::Load8Indexed
        | SelectedInstructionKind::Load16Indexed
        | SelectedInstructionKind::Load32Indexed
        | SelectedInstructionKind::Load64Indexed
        | SelectedInstructionKind::LoadIndexed { .. }
        | SelectedInstructionKind::StoreIndexed { .. }
        | SelectedInstructionKind::CompareMemI64 { .. }
        | SelectedInstructionKind::CompareMemI64Immediate { .. }
        | SelectedInstructionKind::AddMemI64 { .. }
        | SelectedInstructionKind::Load64 { .. }
        | SelectedInstructionKind::Load64Pair { .. }
        | SelectedInstructionKind::Store64Pair { .. }
        | SelectedInstructionKind::Load8 { .. }
        | SelectedInstructionKind::Load16 { .. }
        | SelectedInstructionKind::Load32 { .. }
        | SelectedInstructionKind::ImageAddress { .. }
        | SelectedInstructionKind::CallUnit { .. }
        | SelectedInstructionKind::CompareI64Zero
        | SelectedInstructionKind::CompareI64
            | SelectedInstructionKind::CompareShiftedI64 { .. }
            | SelectedInstructionKind::CompareShiftedI32 { .. }
            | SelectedInstructionKind::TestShiftedI64 { .. }
            | SelectedInstructionKind::TestShiftedI32 { .. }
        | SelectedInstructionKind::CompareI64Immediate { .. }
        | SelectedInstructionKind::ConditionalCompareI64 { .. }
        | SelectedInstructionKind::ConditionalCompareI64Immediate { .. }
        | SelectedInstructionKind::MaterializeI64 { .. }
        | SelectedInstructionKind::ExactDivideU64 { .. }
        | SelectedInstructionKind::ExactRemainderU64 { .. }
        | SelectedInstructionKind::WrappingRemainderI64 { .. }
        | SelectedInstructionKind::WrappingDivideI64 { .. }
        | SelectedInstructionKind::ExactDivideI64 { .. }
        | SelectedInstructionKind::ExactRemainderI64 { .. }
        | SelectedInstructionKind::MultiplyHighU64
        | SelectedInstructionKind::MultiplyHighI64
        | SelectedInstructionKind::SaturatingAdd { .. }
        | SelectedInstructionKind::SaturatingSubtract { .. }
        | SelectedInstructionKind::SaturatingDivide { .. }
        | SelectedInstructionKind::SaturatingRemainder { .. }
        | SelectedInstructionKind::SaturatingMultiply { .. }
        | SelectedInstructionKind::TrappingInteger { .. }
        | SelectedInstructionKind::WrappingAddI64
        | SelectedInstructionKind::WrappingSubtractI64
        | SelectedInstructionKind::WrappingMultiplyI64
        | SelectedInstructionKind::CopyI64
        | SelectedInstructionKind::Bmi1AndnI64 | SelectedInstructionKind::Bmi2BzhiU64 | SelectedInstructionKind::BitwiseAndI64
        | SelectedInstructionKind::BitwiseOrI64
        | SelectedInstructionKind::BitwiseXorI64
        | SelectedInstructionKind::BitwiseNotI64
        | SelectedInstructionKind::Bmi1TrailingZerosU64
        | SelectedInstructionKind::Bmi1TrailingZerosU32
        | SelectedInstructionKind::TrailingZerosU64
        | SelectedInstructionKind::TrailingZerosU32
        | SelectedInstructionKind::LeadingZerosU64
        | SelectedInstructionKind::LeadingZerosU32
        | SelectedInstructionKind::SwapBytesU64
        | SelectedInstructionKind::SwapBytesU32
        | SelectedInstructionKind::WrappingShiftLeftI64
        | SelectedInstructionKind::WrappingShiftRightI64
        | SelectedInstructionKind::WrappingShiftRightU64
        | SelectedInstructionKind::ExactShiftLeftI64 { .. }
        | SelectedInstructionKind::Bmi2WrappingShiftI64 { .. }
        | SelectedInstructionKind::Bmi2ExactShiftI64 { .. }
        | SelectedInstructionKind::ExactShiftRightI64 { .. }
        | SelectedInstructionKind::ExactShiftRightU64 { .. }
        | SelectedInstructionKind::Float32ToBits
        | SelectedInstructionKind::Float64ToBits
        | SelectedInstructionKind::BitsToFloat32
        | SelectedInstructionKind::BitsToFloat64
        | SelectedInstructionKind::ZeroExtendU8
        | SelectedInstructionKind::ZeroExtendU32
        | SelectedInstructionKind::ZeroExtendU16
        | SelectedInstructionKind::ExtendIntegerWord(..)
        | SelectedInstructionKind::SignExtendI8
        | SelectedInstructionKind::SignExtendI16
        | SelectedInstructionKind::SignExtendI32
        | SelectedInstructionKind::ExactAddI64 { .. }
        | SelectedInstructionKind::ExactSubtractI64 { .. }
        | SelectedInstructionKind::ExactMultiplyI64 { .. }
        | SelectedInstructionKind::ExactAddI64Immediate { .. }
        | SelectedInstructionKind::ExactMultiplyI64Immediate { .. }
        | SelectedInstructionKind::WrappingMultiplyI64Immediate { .. }
        | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
        | SelectedInstructionKind::WrappingAddI64Immediate { .. }
        | SelectedInstructionKind::WrappingSubtractI64Immediate { .. }
        | SelectedInstructionKind::ShiftLeftI64Immediate { .. }
        | SelectedInstructionKind::ShiftRightU64Immediate { .. }
        | SelectedInstructionKind::ShiftRightI64Immediate { .. }
        | SelectedInstructionKind::RotateRightI64Immediate { .. }
        | SelectedInstructionKind::RotateRightI32Immediate { .. }
        | SelectedInstructionKind::BitwiseAndI64Mask { .. }
        | SelectedInstructionKind::ExtractBitsU64 { .. }
        | SelectedInstructionKind::BitwiseAndI64Immediate { .. }
        | SelectedInstructionKind::BitwiseOrI64Immediate { .. }
        | SelectedInstructionKind::BitwiseXorI64Immediate { .. }
        | SelectedInstructionKind::ConditionalBranchNonZero
        | SelectedInstructionKind::ConditionalBranchZero
        | SelectedInstructionKind::BranchIfNonZeroI64
        | SelectedInstructionKind::BranchIfZeroI64
        | SelectedInstructionKind::ConditionalBranchU64LessThan
        | SelectedInstructionKind::ConditionalBranchI64LessThan
        | SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
        | SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual
        | SelectedInstructionKind::ConditionalBranchU64LessOrEqual
        | SelectedInstructionKind::ConditionalBranchU64GreaterThan
        | SelectedInstructionKind::Jump
        | SelectedInstructionKind::ReturnScalar
        | SelectedInstructionKind::ReturnAggregate { .. }
        | SelectedInstructionKind::ReturnUnit
        | SelectedInstructionKind::CallScalar { .. }
        | SelectedInstructionKind::NormalizedForeignCall { .. }
        | SelectedInstructionKind::CallAggregate { .. }
        | SelectedInstructionKind::MaterializeBooleanEqual
        | SelectedInstructionKind::MaterializeBooleanNotEqual
        | SelectedInstructionKind::MaterializeBooleanU64LessThan
        | SelectedInstructionKind::MaterializeBooleanI64LessThan
        | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
        | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
        | SelectedInstructionKind::SelectTransformedI64 { .. } | SelectedInstructionKind::SelectI64 { .. }
    };
}

impl SelectedInstructionKind {
    /// Returns the frame or local storage slot referenced by this instruction, if any.
    ///
    /// Matched exhaustively with no wildcard arm so adding a new instruction kind
    /// requires classifying its slot behavior at compile time.
    pub const fn slot_ref(&self) -> Option<InstructionSlotRef> {
        match *self {
            Self::Load8Frame { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Load { byte_width: 1 },
                }))
            }
            Self::Load16Frame { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Load { byte_width: 2 },
                }))
            }
            Self::Load32Frame { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Load { byte_width: 4 },
                }))
            }
            Self::Load64Frame { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Load { byte_width: 8 },
                }))
            }
            Self::PackedLoad256Frame { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Load { byte_width: 32 },
                }))
            }
            Self::PackedLoad512Frame { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Load { byte_width: 64 },
                }))
            }
            Self::PackedLoad128Frame { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Load { byte_width: 16 },
                }))
            }
            Self::PackedLoad128FramePair { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Load { byte_width: 32 },
                }))
            }
            Self::LoadFloat64Frame { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Load { byte_width: 8 },
                }))
            }
            Self::Store8Frame { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Store { byte_width: 1 },
                }))
            }
            Self::Store16Frame { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Store { byte_width: 2 },
                }))
            }
            Self::Store32Frame { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Store { byte_width: 4 },
                }))
            }
            Self::Store64 { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Store { byte_width: 8 },
                }))
            }
            Self::PackedStore256Frame { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Store { byte_width: 32 },
                }))
            }
            Self::PackedStore512Frame { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Store { byte_width: 64 },
                }))
            }
            Self::PackedStore128Frame { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Store { byte_width: 16 },
                }))
            }
            Self::PackedStore128FramePair { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Store { byte_width: 32 },
                }))
            }
            Self::StoreFloat64Frame { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Store { byte_width: 8 },
                }))
            }
            Self::FrameAddress { slot, byte_offset } => {
                Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot,
                    byte_offset,
                    access: FrameSlotAccessKind::Address,
                }))
            }
            Self::SaveFloatingControl { slot } => {
                Some(InstructionSlotRef::DedicatedLocal { slot, writes: true })
            }
            Self::HostedWriteByteI32 { slot } | Self::RestoreFloatingControl { slot } => {
                Some(InstructionSlotRef::DedicatedLocal {
                    slot,
                    writes: false,
                })
            }
            non_slot_instruction_kinds!() => None,
        }
    }

    /// Mutably visits any `FrameStorageSlotId` or `LocalStorageSlotId` carried by
    /// this instruction, allowing fallible remapping.
    ///
    /// Matched exhaustively with no wildcard arm.
    pub fn try_visit_slots_mut<E>(
        &mut self,
        mut visit_frame: impl FnMut(
            &mut FrameStorageSlotId,
            &mut u32,
            FrameSlotAccessKind,
        ) -> Result<(), E>,
        mut visit_local: impl FnMut(&mut LocalStorageSlotId, bool) -> Result<(), E>,
    ) -> Result<(), E> {
        match self {
            Self::Load8Frame { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 1 },
            ),
            Self::Load16Frame { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 2 },
            ),
            Self::Load32Frame { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 4 },
            ),
            Self::Load64Frame { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 8 },
            ),
            Self::PackedLoad256Frame { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 32 },
            ),
            Self::PackedLoad512Frame { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 64 },
            ),
            Self::PackedLoad128Frame { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 16 },
            ),
            Self::PackedLoad128FramePair { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 32 },
            ),
            Self::LoadFloat64Frame { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 8 },
            ),
            Self::Store8Frame { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 1 },
            ),
            Self::Store16Frame { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 2 },
            ),
            Self::Store32Frame { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 4 },
            ),
            Self::Store64 { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 8 },
            ),
            Self::PackedStore256Frame { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 32 },
            ),
            Self::PackedStore512Frame { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 64 },
            ),
            Self::PackedStore128Frame { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 16 },
            ),
            Self::PackedStore128FramePair { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 32 },
            ),
            Self::StoreFloat64Frame { slot, byte_offset } => visit_frame(
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 8 },
            ),
            Self::FrameAddress { slot, byte_offset } => {
                visit_frame(slot, byte_offset, FrameSlotAccessKind::Address)
            }
            Self::SaveFloatingControl { slot } => visit_local(slot, true),
            Self::HostedWriteByteI32 { slot } | Self::RestoreFloatingControl { slot } => {
                visit_local(slot, false)
            }
            non_slot_instruction_kinds!() => Ok(()),
        }
    }

    /// Mutable access to the `(slot, byte_offset, access_kind)` of any instruction
    /// carrying a `FrameStorageSlotId`.
    ///
    /// Matched exhaustively with no wildcard arm.
    pub fn frame_slot_mut(
        &mut self,
    ) -> Option<(&mut FrameStorageSlotId, &mut u32, FrameSlotAccessKind)> {
        match self {
            Self::Load8Frame { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 1 },
            )),
            Self::Load16Frame { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 2 },
            )),
            Self::Load32Frame { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 4 },
            )),
            Self::Load64Frame { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 8 },
            )),
            Self::PackedLoad256Frame { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 32 },
            )),
            Self::PackedLoad512Frame { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 64 },
            )),
            Self::PackedLoad128Frame { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 16 },
            )),
            Self::PackedLoad128FramePair { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 32 },
            )),
            Self::LoadFloat64Frame { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Load { byte_width: 8 },
            )),
            Self::Store8Frame { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 1 },
            )),
            Self::Store16Frame { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 2 },
            )),
            Self::Store32Frame { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 4 },
            )),
            Self::Store64 { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 8 },
            )),
            Self::PackedStore256Frame { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 32 },
            )),
            Self::PackedStore512Frame { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 64 },
            )),
            Self::PackedStore128Frame { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 16 },
            )),
            Self::PackedStore128FramePair { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 32 },
            )),
            Self::StoreFloat64Frame { slot, byte_offset } => Some((
                slot,
                byte_offset,
                FrameSlotAccessKind::Store { byte_width: 8 },
            )),
            Self::FrameAddress { slot, byte_offset } => {
                Some((slot, byte_offset, FrameSlotAccessKind::Address))
            }
            Self::HostedWriteByteI32 { .. }
            | Self::SaveFloatingControl { .. }
            | Self::RestoreFloatingControl { .. }
            | non_slot_instruction_kinds!() => None,
        }
    }

    /// Returns the `FrameStorageSlotId` access carried by this instruction, if any.
    pub const fn frame_slot_access(&self) -> Option<FrameSlotAccess> {
        match self.slot_ref() {
            Some(InstructionSlotRef::Frame(access)) => Some(access),
            Some(InstructionSlotRef::DedicatedLocal { .. }) | None => None,
        }
    }

    /// Returns `(slot, writes, byte_offset, byte_width)` for direct frame loads and
    /// stores (`Load*Frame`, `Store*Frame`, `Store64`, `Packed{Load,Store}128Frame`).
    pub const fn direct_frame_access(&self) -> Option<(FrameStorageSlotId, bool, u32, usize)> {
        match self.slot_ref() {
            Some(InstructionSlotRef::Frame(FrameSlotAccess {
                slot,
                byte_offset,
                access: FrameSlotAccessKind::Load { byte_width },
            })) => Some((slot, false, byte_offset, byte_width as usize)),
            Some(InstructionSlotRef::Frame(FrameSlotAccess {
                slot,
                byte_offset,
                access: FrameSlotAccessKind::Store { byte_width },
            })) => Some((slot, true, byte_offset, byte_width as usize)),
            Some(InstructionSlotRef::Frame(FrameSlotAccess {
                access: FrameSlotAccessKind::Address,
                ..
            }))
            | Some(InstructionSlotRef::DedicatedLocal { .. })
            | None => None,
        }
    }

    /// Returns the frame slot directly written by this instruction, if any.
    pub const fn writes_frame_slot(&self) -> Option<FrameStorageSlotId> {
        match self.slot_ref() {
            Some(InstructionSlotRef::Frame(FrameSlotAccess {
                slot,
                access: FrameSlotAccessKind::Store { .. },
                ..
            })) => Some(slot),
            Some(InstructionSlotRef::DedicatedLocal { slot, writes: true }) => {
                Some(FrameStorageSlotId::Local(slot))
            }
            Some(InstructionSlotRef::Frame(FrameSlotAccess {
                access: FrameSlotAccessKind::Load { .. } | FrameSlotAccessKind::Address,
                ..
            }))
            | Some(InstructionSlotRef::DedicatedLocal { writes: false, .. })
            | None => None,
        }
    }

    /// Returns the `LocalStorageSlotId` referenced by this instruction, whether via
    /// `FrameStorageSlotId::Local(slot)` or a dedicated local-slot instruction.
    pub const fn local_slot(&self) -> Option<LocalStorageSlotId> {
        match self.slot_ref() {
            Some(InstructionSlotRef::Frame(FrameSlotAccess {
                slot: FrameStorageSlotId::Local(slot),
                ..
            }))
            | Some(InstructionSlotRef::DedicatedLocal { slot, .. }) => Some(slot),
            Some(InstructionSlotRef::Frame(_)) | None => None,
        }
    }
}
