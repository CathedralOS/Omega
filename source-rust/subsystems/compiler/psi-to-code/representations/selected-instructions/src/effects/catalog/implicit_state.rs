// Architectural effects beyond operand views, register units, stack and flow.
// Selector-dependent MSR effects are resolved separately at the call site.
use super::MachineAlternativeFamily;
use calling_conventions::{MachineState, MachineStateSet};
use target::Architecture;

/// Stable tags participate in encoded effect identities.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum ImplicitMachineState {
    None = 0,
    ControlRead = 1,
    ControlWrite = 2,
    SegmentRead = 3,
    SegmentWrite = 4,
    SegmentReload = 5,
    FxSave = 6,
    FxRestore = 7,
    PrivilegeReturn = 8,
}

impl ImplicitMachineState {
    /// Returns all state used and the subset overwritten.
    pub fn effects(self) -> (MachineStateSet, MachineStateSet) {
        use MachineState::{
            ControlState, ExtendedState, Flags, InstructionPointer, SegmentState, StackPointer,
            VectorRegisters,
        };
        let empty = MachineStateSet::empty();
        let write = |states| (states, states);
        match self {
            Self::None => (empty, empty),
            Self::ControlRead => (MachineStateSet::new([ControlState]), empty),
            Self::ControlWrite => write(MachineStateSet::new([ControlState])),
            Self::SegmentRead => (MachineStateSet::new([SegmentState]), empty),
            Self::SegmentWrite => write(MachineStateSet::new([SegmentState])),
            Self::SegmentReload => (
                MachineStateSet::new([ControlState, SegmentState]),
                MachineStateSet::new([SegmentState]),
            ),
            Self::FxSave => (
                MachineStateSet::new([VectorRegisters, ExtendedState, ControlState]),
                empty,
            ),
            Self::FxRestore => write(MachineStateSet::new([
                VectorRegisters,
                ExtendedState,
                ControlState,
            ])),
            Self::PrivilegeReturn => write(MachineStateSet::new([
                ControlState,
                SegmentState,
                Flags,
                InstructionPointer,
                StackPointer,
            ])),
        }
    }
}

impl MachineAlternativeFamily {
    /// Every new family must declare its additional state, even when empty.
    pub const fn implicit_state(self, architecture: Architecture) -> ImplicitMachineState {
        use ImplicitMachineState as State;
        match self {
            Self::GlobalDescriptorTableLoad
            | Self::TaskRegisterActivate
            | Self::InstalledInterruptTaskCommit
            | Self::InstalledInterruptTablePublication
            | Self::ControlRegisterWrite => State::ControlWrite,
            Self::GlobalDescriptorTableStore
            | Self::TaskRegisterRead
            | Self::InstalledInterruptCpuCheck
            | Self::ControlRegisterRead => State::ControlRead,
            Self::CodeSegmentReload | Self::DataSegmentReload => State::SegmentReload,
            Self::SwapGsBase => State::SegmentWrite,
            Self::SegmentSelectorRead => State::SegmentRead,
            Self::FxStateSave => State::FxSave,
            Self::FxStateRestore => State::FxRestore,
            Self::PrivilegeInterruptReturn
            | Self::PrivilegeInterruptReturnFullContext
            | Self::PrivilegeSystemReturn
            | Self::PrivilegeSystemReturnFullContext => State::PrivilegeReturn,
            Self::SystemRegisterRead if matches!(architecture, Architecture::Aarch64) => {
                State::ControlRead
            }
            Self::SystemRegisterWrite if matches!(architecture, Architecture::Aarch64) => {
                State::ControlWrite
            }
            Self::SystemRegisterRead
            | Self::SystemRegisterWrite
            | Self::PortWrite
            | Self::PortRegisterRead
            | Self::PortRegisterWrite
            | Self::ModelSpecificRead
            | Self::ModelSpecificWrite
            | Self::ProcessorHalt
            | Self::CpuFeatureProbe
            | Self::TimeStampCounterRead
            | Self::SoftwareInterrupt
            | Self::InterruptControl
            | Self::MemoryFence
            | Self::CpuPause
            | Self::PrefetchRead
            | Self::AtomicFence
            | Self::AtomicAccess(_)
            | Self::AccessorScalarAccess(_)
            | Self::Crash
            | Self::PrivilegedCrash
            | Self::PackedAddI16x8
            | Self::PackedSubI16x8
            | Self::PackedShuffleI16x8
            | Self::PackedShuffleGeneralI16x8
            | Self::PackedShiftRightArithmeticI16x8
            | Self::PackedWidenU8x8ToI16x8
            | Self::PackedNarrowI16x8ToU8x8Saturating
            | Self::PackedLoadI16x4ZeroExtend
            | Self::PackedWidenU8x4ToI16x8
            | Self::PackedNarrowI16x8ToU8x4Saturating
            | Self::PackedAddU8x16
            | Self::PackedMinI16x8
            | Self::PackedCmpGtI16x8
            | Self::PackedBitAndI16x8
            | Self::PackedBitAndNotI16x8
            | Self::PackedAbsI16x8
            | Self::PackedAbsI8x16
            | Self::PackedAbsI32x4
            | Self::PackedSqrtF32x4
            | Self::PackedSqrtF64x2
            | Self::PackedConvertI32x4ToF32x4
            | Self::PackedConvertF32x4ToI32x4Saturating
            | Self::PackedAlignRightBytesU8x16
            | Self::PackedShiftLeftI16x8
            | Self::PackedShiftRightLogicalI16x8
            | Self::PackedShiftLeftU64x2
            | Self::PackedShiftRightLogicalU64x2
            | Self::PackedShiftLeftBytesU8x16
            | Self::PackedShiftRightBytesU8x16
            | Self::PackedShuffleU32x4
            | Self::PackedLoad128
            | Self::PackedStore128
            | Self::PackedUdotAddU8x16ToU32x4
            | Self::PackedSdotAddI8x16ToI32x4
            | Self::PackedUsdotAddU8I8x16ToI32x4
            | Self::PackedLoad64ZeroExtend
            | Self::PackedStore64
            | Self::PackedLoad32ZeroExtend
            | Self::PackedStore32
            | Self::PackedLoad32ZeroExtendIndexed
            | Self::PackedLoad32ScaledIndexed
            | Self::PackedStore32Indexed
            | Self::PackedLoad64ZeroExtendIndexed
            | Self::PackedLoad128Indexed
            | Self::PackedStore128Indexed
            | Self::PackedLoad256Indexed
            | Self::PackedStore256Indexed
            | Self::PackedStore64Indexed
            | Self::PackedLoad128Pair
            | Self::PackedStore128Pair
            | Self::PackedStore128Streaming
            | Self::PackedMaterializeZero
            | Self::PackedFromGpr64ZeroExtend
            | Self::PackedBroadcastGpr
            | Self::PackedToGpr64
            | Self::PackedHighToGpr64
            | Self::PackedLaneToGpr
            | Self::PackedMovemaskU8x16Reg
            | Self::PackedMovemaskU8x32Reg
            | Self::PackedMovemaskU32x4Reg
            | Self::PackedMovemaskU64x2Reg
            | Self::Float64ToVector128
            | Self::Vector128ToFloat64
            | Self::MaterializeScalarFloatImmediate
            | Self::PackedFromGpr64Pair
            | Self::PackedAddI16x8Reg
            | Self::PackedSubI16x8Reg
            | Self::PackedShiftRightArithmeticI16x8Reg
            | Self::PackedShuffleI16x8Reg
            | Self::PackedWidenU8x8ToI16x8Reg
            | Self::PackedWidenHighU8x16ToI16x8Reg
            | Self::PackedNarrowI16x8ToU8x8SaturatingReg
            | Self::PackedAddU8x16Reg
            | Self::PackedMinI16x8Reg
            | Self::PackedCmpGtI16x8Reg
            | Self::PackedBitAndI16x8Reg
            | Self::PackedBitAndNotI16x8Reg
            | Self::PackedAbsI16x8Reg
            | Self::PackedAbsI8x16Reg
            | Self::PackedAbsI32x4Reg
            | Self::PackedSqrtF32x4Reg
            | Self::PackedSqrtF64x2Reg
            | Self::PackedConvertI32x4ToF32x4Reg
            | Self::PackedConvertF16x4ToF32x4Reg
            | Self::PackedConvertF32x4ToF16x4Reg
            | Self::PackedConvertF32x4ToI32x4SaturatingReg
            | Self::PackedAlignRightBytesU8x16Reg
            | Self::PackedShiftLeftI16x8Reg
            | Self::PackedShiftRightLogicalI16x8Reg
            | Self::PackedShiftLeftU64x2Reg
            | Self::PackedShiftRightLogicalU64x2Reg
            | Self::PackedShiftLeftBytesU8x16Reg
            | Self::PackedShiftRightBytesU8x16Reg
            | Self::PackedShuffleU32x4Reg
            | Self::PackedAddU32x4
            | Self::PackedUdotU8x16ToU32x4
            | Self::PackedBitXorU64x2
            | Self::PackedClmulStepU64x2
            | Self::PackedAesEncryptRound
            | Self::PackedAesEncryptLastRound
            | Self::PackedAesDecryptRound
            | Self::PackedAesDecryptLastRound
            | Self::PackedSha256Message1
            | Self::PackedSha256Message2
            | Self::PackedAddF32x4
            | Self::PackedIntegerBinary512
            | Self::PackedIntegerUnary512
            | Self::PackedInsertHigh256Of512Reg
            | Self::PackedVexShiftLeftUniformI16x8Reg
            | Self::PackedExtract256Of512Reg
            | Self::PackedWidenU8x32ToI16x32Reg
            | Self::PackedBroadcastGpr512
            | Self::PackedAddF32x16
            | Self::PackedSubF32x4
            | Self::PackedMulF32x4
            | Self::PackedMulF32x16
            | Self::PackedFmaF32x4
            | Self::PackedUsdotAddU8I8x64ToI32x16
            | Self::Vpternlogd128
            | Self::Vpternlogd256
            | Self::Vpternlogd512
            | Self::PackedFmaF32x16
            | Self::PackedSha256Rounds2
            | Self::PackedFmaF64x2
            | Self::PackedTableLookup2U8x16
            | Self::PackedAbsDiffI16x8
            | Self::PackedMulI16x8
            | Self::PackedTblU8x16
            | Self::PackedBitOrU8x16
            | Self::PackedCmpEqU8x16
            | Self::PackedCmpGtI8x16
            | Self::PackedBitAndU8x16
            | Self::PackedMovemaskU8x16
            | Self::PackedMovemaskU32x4
            | Self::PackedMovemaskU64x2
            | Self::PackedShiftLeftU32x4
            | Self::PackedShiftRightLogicalU32x4
            | Self::PackedBitAndU32x4
            | Self::PackedBitAndNotU32x4
            | Self::PackedBitXorU32x4
            | Self::PackedBitOrU32x4
            | Self::PackedSubU8x16
            | Self::PackedMinU8x16
            | Self::PackedMaxU8x16
            | Self::PackedCmpEqU32x4
            | Self::PackedCmpGtI32x4
            | Self::PackedDivF32x4
            | Self::PackedAddF64x2
            | Self::PackedSubF64x2
            | Self::PackedMulF64x2
            | Self::PackedDivF64x2
            | Self::PackedMinF32x4
            | Self::PackedMaxF32x4
            | Self::PackedMinF64x2
            | Self::PackedMaxF64x2
            | Self::PackedNegF32x4
            | Self::PackedBitSelectF32x4
            | Self::PackedCmpEqF32x4
            | Self::PackedCmpLtF32x4
            | Self::PackedCmpLeF32x4
            | Self::PackedCmpEqF64x2
            | Self::PackedCmpLtF64x2
            | Self::PackedCmpLeF64x2
            | Self::PackedMulHighI16x8
            | Self::PackedMulHighRoundScaleI16x8
            | Self::PackedAddU64x2
            | Self::PackedSubU64x2
            | Self::PackedMaxI16x8
            | Self::PackedCmpEqI16x8
            | Self::PackedSaturatingAddU8x16
            | Self::PackedSaturatingSubU8x16
            | Self::PackedSaturatingAddI8x16
            | Self::PackedSaturatingSubI8x16
            | Self::PackedSaturatingAddI16x8
            | Self::PackedSaturatingSubI16x8
            | Self::PackedSaturatingAddU16x8
            | Self::PackedSaturatingSubU16x8
            | Self::PackedMinI8x16
            | Self::PackedMaxI8x16
            | Self::PackedMinU16x8
            | Self::PackedMaxU16x8
            | Self::PackedMinI32x4
            | Self::PackedMaxI32x4
            | Self::PackedMinU32x4
            | Self::PackedMaxU32x4
            | Self::PackedAvgU8x16
            | Self::PackedAvgU16x8
            | Self::PackedMulHighU16x8
            | Self::PackedMulAddWordsToI32x4
            | Self::PackedMulAddBytesU8I8SatToI16x8
            | Self::PackedCmpEqU64x2
            | Self::PackedCmpGtI64x2
            | Self::PackedMulI32x4
            | Self::PackedShiftRightArithmeticI32x4
            | Self::PackedWidenI16x4ToI32x4
            | Self::PackedNarrowI32x4ToI16x4Saturating
            | Self::PackedSubI32x4
            | Self::PackedPackI32x4PairToI16x8Saturating
            | Self::PackedDeinterleave3U8x16
            | Self::PackedInterleave3U8x16
            | Self::PackedDeinterleave4U8x16
            | Self::PackedInterleave4U8x16
            | Self::PackedInterleave4U8x8
            | Self::PackedConcatU8x8
            | Self::PackedWidenAddU8x8ToI16x8
            | Self::PackedWidenAddLowU8x16ToI16x8
            | Self::PackedWidenAddHighU8x16ToI16x8
            | Self::PackedNarrowPairI16x8ToU8x16Saturating
            | Self::PackedWidenDupU8x4ToI16x8
            | Self::PackedRoundingShiftRightArithmeticI32x4
            | Self::PackedWidenLowI16x8ToI32x4
            | Self::PackedWidenHighI16x8ToI32x4
            | Self::PackedAddU32x4Reg
            | Self::PackedUdotU8x16ToU32x4Reg
            | Self::PackedBitXorU64x2Reg
            | Self::PackedClmulStepU64x2Reg
            | Self::PackedClmulXorU64x2Reg
            | Self::PackedAddF32x4Reg
            | Self::ScalarFloatBinaryReg
            | Self::ScalarFloatUnaryReg
            | Self::ScalarFloatCompareReg
            | Self::ScalarFloatCompareFlags
            | Self::SelectI64
            | Self::CopyFloat64
            | Self::PackedSubF32x4Reg
            | Self::PackedMulF32x4Reg
            | Self::PackedFmaF32x4Reg
            | Self::PackedFmaF64x2Reg
            | Self::PackedTableLookup2U8x16Reg
            | Self::PackedAbsDiffI16x8Reg
            | Self::PackedDifferenceReg
            | Self::PackedBitSelectI16x8Reg
            | Self::PackedMulI16x8Reg
            | Self::PackedTblU8x16Reg
            | Self::PackedSanitizeTblIndicesU8x16Reg
            | Self::PackedTblU8x16RawReg
            | Self::PackedBitOrU8x16Reg
            | Self::PackedCmpEqU8x16Reg
            | Self::PackedCmpGtI8x16Reg
            | Self::PackedBitAndU8x16Reg
            | Self::PackedShiftLeftU32x4Reg
            | Self::PackedShiftRightLogicalU32x4Reg
            | Self::PackedBitAndU32x4Reg
            | Self::PackedBitAndNotU32x4Reg
            | Self::PackedBitXorU32x4Reg
            | Self::PackedBitOrU32x4Reg
            | Self::PackedSubU8x16Reg
            | Self::PackedMinU8x16Reg
            | Self::PackedMaxU8x16Reg
            | Self::PackedCmpEqU32x4Reg
            | Self::PackedCmpGtI32x4Reg
            | Self::PackedDivF32x4Reg
            | Self::PackedAddF64x2Reg
            | Self::PackedSubF64x2Reg
            | Self::PackedMulF64x2Reg
            | Self::PackedDivF64x2Reg
            | Self::PackedMinF32x4Reg
            | Self::PackedMaxF32x4Reg
            | Self::PackedMinF64x2Reg
            | Self::PackedMaxF64x2Reg
            | Self::PackedNegF32x4Reg
            | Self::PackedBitSelectF32x4Reg
            | Self::PackedCmpEqF32x4Reg
            | Self::PackedCmpLtF32x4Reg
            | Self::PackedCmpLeF32x4Reg
            | Self::PackedCmpEqF64x2Reg
            | Self::PackedCmpLtF64x2Reg
            | Self::PackedCmpLeF64x2Reg
            | Self::PackedMulHighI16x8Reg
            | Self::PackedMulHighRoundScaleI16x8Reg
            | Self::PackedMulHighRoundScaleI16x8RawReg
            | Self::PackedAddU64x2Reg
            | Self::PackedSubU64x2Reg
            | Self::PackedMaxI16x8Reg
            | Self::PackedCmpEqI16x8Reg
            | Self::PackedSaturatingAddU8x16Reg
            | Self::PackedSaturatingSubU8x16Reg
            | Self::PackedSaturatingAddI8x16Reg
            | Self::PackedSaturatingSubI8x16Reg
            | Self::PackedSaturatingAddI16x8Reg
            | Self::PackedSaturatingSubI16x8Reg
            | Self::PackedSaturatingAddU16x8Reg
            | Self::PackedSaturatingSubU16x8Reg
            | Self::PackedMinI8x16Reg
            | Self::PackedMaxI8x16Reg
            | Self::PackedMinU16x8Reg
            | Self::PackedMaxU16x8Reg
            | Self::PackedMinI32x4Reg
            | Self::PackedMaxI32x4Reg
            | Self::PackedMinU32x4Reg
            | Self::PackedMaxU32x4Reg
            | Self::PackedAvgU8x16Reg
            | Self::PackedAvgU16x8Reg
            | Self::PackedMulHighU16x8Reg
            | Self::PackedMulAddWordsToI32x4Reg
            | Self::PackedMulAddBytesU8I8SatToI16x8Reg
            | Self::PackedCmpEqU64x2Reg
            | Self::PackedCmpGtI64x2Reg
            | Self::PackedMulI32x4Reg
            | Self::PackedShiftRightArithmeticI32x4Reg
            | Self::PackedWidenI16x4ToI32x4Reg
            | Self::PackedNarrowI32x4ToI16x4SaturatingReg
            | Self::PackedNarrowI32x4ToI16x4WrappingReg
            | Self::PackedSubI32x4Reg
            | Self::PackedPackI32x4PairToI16x8SaturatingReg
            | Self::PackedNarrowPairI16x8ToU8x16SaturatingReg
            | Self::PackedWidenDupU8x4ToI16x8Reg
            | Self::PackedRoundingShiftRightArithmeticI32x4Reg
            | Self::PackedWidenLowI16x8ToI32x4Reg
            | Self::PackedWidenHighI16x8ToI32x4Reg
            | Self::PackedMulAddI32x4Reg
            | Self::PackedMulSubI32x4Reg
            | Self::PackedMulAddI16x8Reg
            | Self::PackedMulSubI16x8Reg
            | Self::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg
            | Self::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg
            | Self::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg
            | Self::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
            | Self::PackedCopy128Reg
            | Self::VZeroUpper
            | Self::PackedLoad512
            | Self::PackedLoad256
            | Self::PackedStore512
            | Self::PackedStore256
            | Self::PackedCopy512Reg
            | Self::PackedCopy256Reg
            | Self::PackedMaterializeZero256
            | Self::PackedMaterializeZero512
            | Self::PackedBroadcastGpr256
            | Self::PackedSplatF32x8Reg
            | Self::PackedAddF32x8Reg
            | Self::PackedSubF32x8Reg
            | Self::PackedMulF32x8Reg
            | Self::PackedFmaF32x8Reg
            | Self::PackedSdotAddI8x32ToI32x8Reg
            | Self::PackedUsdotAddU8I8x32ToI32x8Reg
            | Self::PackedAvxVnniDotAddU8I8x32Reg
            | Self::PackedConvertF16x8ToF32x8Reg
            | Self::PackedConvertF32x8ToF16x8Reg
            | Self::PackedHsumF32x8ToF32Reg
            | Self::PackedAddI16x16Reg
            | Self::PackedSubI16x16Reg
            | Self::PackedMaddI16x16ToI32x8Reg
            | Self::PackedAddI32x8Reg
            | Self::PackedSubI32x8Reg
            | Self::PackedMulI32x8Reg
            | Self::PackedPackI32x8ToI16x16Reg
            | Self::PackedNarrowI16x16ToU8x32Reg
            | Self::PackedSraI16x16Reg
            | Self::PackedSraI32x8Reg
            | Self::PackedSllI32x8Reg
            | Self::PackedMinI32x8Reg
            | Self::PackedMaxI32x8Reg
            | Self::PackedSrlI32x8Reg
            | Self::PackedPermuteVarI32x8Reg
            | Self::PackedMinI16x16Reg
            | Self::PackedMaxI16x16Reg
            | Self::PackedSllI16x16Reg
            | Self::PackedSrlI16x16Reg
            | Self::PackedMinF32x8Reg
            | Self::PackedMaxF32x8Reg
            | Self::PackedConvertF32x8ToI32x8SaturatingReg
            | Self::PackedConvertI32x8ToF32x8Reg
            | Self::PackedCmpGtI16x16Reg
            | Self::PackedCmpF32x8Reg
            | Self::PackedAndNotU8x32Reg
            | Self::PackedAbsDiffI16x16Reg
            | Self::PackedWidenU8x16ToI16x16Reg
            | Self::PackedWidenI16x8ToI32x8Reg
            | Self::PackedAddU8x32Reg
            | Self::PackedSubU8x32Reg
            | Self::PackedSaturatingAddU8x32Reg
            | Self::PackedSaturatingSubU8x32Reg
            | Self::PackedSaturatingAddI16x16Reg
            | Self::PackedSaturatingSubI16x16Reg
            | Self::PackedXorU8x32Reg
            | Self::PackedAndU8x32Reg
            | Self::PackedOrU8x32Reg
            | Self::PackedSaturatingAddI8x32Reg
            | Self::PackedSaturatingAddU16x16Reg
            | Self::PackedSaturatingSubU16x16Reg
            | Self::PackedCmpEqI16x16Reg
            | Self::PackedAddI64x4Reg
            | Self::PackedSubI64x4Reg
            | Self::PackedCmpEqI64x4Reg
            | Self::PackedCmpGtI64x4Reg
            | Self::PackedSaturatingSubI8x32Reg
            | Self::PackedMinI8x32Reg
            | Self::PackedMaxI8x32Reg
            | Self::PackedCmpGtI8x32Reg
            | Self::PackedMinU8x32Reg
            | Self::PackedShuffleBytesU8x32Reg
            | Self::PackedMaxU8x32Reg
            | Self::PackedEqualU8x32Reg
            | Self::PackedUnpackLowWordsI16x16Reg
            | Self::PackedUnpackHighWordsI16x16Reg
            | Self::PackedPackInLanesI32x8ToI16x16Reg
            | Self::PackedUnpackLowDoublewordsI16x16Reg
            | Self::PackedUnpackHighDoublewordsI16x16Reg
            | Self::PackedUnpackLowQuadwordsI16x16Reg
            | Self::PackedUnpackHighQuadwordsI16x16Reg
            | Self::PackedNarrowPairInLanesI16x16ToU8x32Reg
            | Self::PackedBroadcastLoad64To256
            | Self::PackedBroadcastLoad128To256
            | Self::PackedExtractLow128Of256Reg
            | Self::PackedExtractHigh128Of256Reg
            | Self::PackedBlendHalvesI256Reg
            | Self::PackedInsertHigh128Of256Reg
            | Self::PackedWidenLowInLanesU8x32Reg
            | Self::PackedWidenHighInLanesU8x32Reg
            | Self::PackedMulI16x16Reg
            | Self::PackedMulHighI16x16Reg
            | Self::PackedMulHighRoundScaleI16x16Reg
            | Self::PackedMulHighRoundScaleI16x16RawReg
            | Self::PackedMulAddBytesU8I8SatToI16x16Reg
            | Self::PackedAlignRightBytesU8x32Reg
            | Self::PackedPermute2x128I16x16Reg
            | Self::PackedWidenU8x8ToI32x8Reg
            | Self::PackedUnpackLowBytesU8x32Reg
            | Self::PackedUnpackHighBytesU8x32Reg
            | Self::PackedUnpackLowBytesU8x16Reg
            | Self::PackedUnpackHighBytesU8x16Reg
            | Self::PackedConcatU8x8Reg
            | Self::PackedWidenAddU8x8ToI16x8Reg
            | Self::PackedWidenAddHighU8x16ToI16x8Reg
            | Self::PackedWidenMulU8x8ToU16x8Reg
            | Self::PackedWidenMulHighU8x16ToU16x8Reg
            | Self::PackedWidenMulAddU8x8ToU16x8Reg
            | Self::PackedWidenMulAddHighU8x16ToU16x8Reg
            | Self::PackedWidenMulI16x4ToI32x4Reg
            | Self::PackedWidenMulHighI16x8ToI32x4Reg
            | Self::PackedWidenMulAddI16x4ToI32x4Reg
            | Self::PackedWidenMulAddHighI16x8ToI32x4Reg
            | Self::PackedWidenMulI32x2ToI64x2Reg
            | Self::PackedWidenMulHighI32x4ToI64x2Reg
            | Self::PackedWidenMulU32x2ToU64x2Reg
            | Self::PackedWidenMulHighU32x4ToU64x2Reg
            | Self::PackedWidenMulAddI32x2ToI64x2Reg
            | Self::PackedWidenMulAddHighI32x4ToI64x2Reg
            | Self::PackedWidenMulAddU32x2ToU64x2Reg
            | Self::PackedWidenMulAddHighU32x4ToU64x2Reg
            | Self::PackedUdotAddU8x16ToU32x4Reg
            | Self::PackedSdotAddI8x16ToI32x4Reg
            | Self::PackedUsdotAddU8I8x16ToI32x4Reg
            | Self::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg
            | Self::PackedCmpGeU16x8Reg
            | Self::PackedCmpGtU16x8Reg
            | Self::PackedSubHalvingU16x8Reg
            | Self::PackedShiftLanesI16x8Reg
            | Self::PackedShiftLeftUniformI16x8Reg
            | Self::PackedSseBinary128Reg
            | Self::PackedSseUnary128Reg
            | Self::PackedSseMaterializeZero
            | Self::PackedSadU8x32Reg
            | Self::PackedAbsI8x32Reg
            | Self::PackedAbsI16x16Reg
            | Self::PackedAbsI32x8Reg
            | Self::PackedMinU16x16Reg
            | Self::PackedMaxU16x16Reg
            | Self::PackedMinU32x8Reg
            | Self::PackedMaxU32x8Reg
            | Self::PackedShiftLanesU16x8Reg
            | Self::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
            | Self::PackedAbsF32x4Reg
            | Self::PackedAbsF64x2Reg
            | Self::PackedNegF64x2Reg
            | Self::PackedReduceIntReg
            | Self::PackedReduceFloatReg
            | Self::PackedShuffleGeneralI16x8Reg
            | Self::PackedDeinterleave3U8x16MemToRegs
            | Self::PackedInterleave3U8x16RegsToMem
            | Self::PackedDeinterleave4U8x16MemToRegs
            | Self::PackedInterleave4U8x16RegsToMem
            | Self::PackedInterleave4U8x8RegsToMem
            | Self::CopyBytes
            | Self::VectorCopyBytes
            | Self::StreamingCopy
            | Self::Bmi1AndnI64
            | Self::Bmi1BlsrI64
            | Self::Bmi2BzhiU64
            | Self::BitwiseAndI64
            | Self::BitwiseXorI64
            | Self::CallAggregate
            | Self::ReturnAggregate
            | Self::HostedExitProcessI32
            | Self::LoadPacked3
            | Self::LoadPacked5
            | Self::LoadPacked6
            | Self::LoadPacked7
            | Self::StorePacked
            | Self::Load8
            | Self::Load16
            | Self::Load32
            | Self::Float32ToBits
            | Self::Float64ToBits
            | Self::BitsToFloat32
            | Self::BitsToFloat64
            | Self::Load8Indexed
            | Self::Load16Indexed
            | Self::Load32Indexed
            | Self::Load64Indexed
            | Self::LoadIndexed8
            | Self::LoadIndexed16
            | Self::LoadIndexed32
            | Self::LoadIndexed64
            | Self::StoreIndexed
            | Self::CompareMemI64
            | Self::CompareMemByteImmediate
            | Self::CompareMemI64Immediate
            | Self::AddMemI64
            | Self::CompareI64Zero
            | Self::MaterializeI64
            | Self::CopyI64
            | Self::ExactAddI64
            | Self::ExactAddI64Immediate
            | Self::ExactSubtractI64
            | Self::ExactDivideU64
            | Self::MultiplyHighU64
            | Self::MultiplyHighI64
            | Self::ExactMultiplyI64Immediate
            | Self::WrappingMultiplyI64Immediate
            | Self::ExactSubtractI64Immediate
            | Self::WrappingSubtractI64Immediate
            | Self::ShiftLeftI64Immediate
            | Self::ShiftRightU64Immediate
            | Self::ShiftRightI64Immediate
            | Self::RotateRightI64Immediate
            | Self::RotateRightI32Immediate
            | Self::BitwiseAndI64Mask
            | Self::ExtractBitsU64
            | Self::WrappingAddI64Immediate
            | Self::BitwiseAndI64Immediate
            | Self::BitwiseOrI64Immediate
            | Self::BitwiseXorI64Immediate
            | Self::ConditionalBranchNonZero
            | Self::ConditionalBranchZero
            | Self::BranchIfNonZeroI64
            | Self::BranchIfZeroI64
            | Self::ReturnScalar
            | Self::ReturnUnit
            | Self::CompareI64
            | Self::CompareShiftedI64
            | Self::CompareShiftedI32
            | Self::TestShiftedI64
            | Self::TestShiftedI32
            | Self::CompareI64Immediate
            | Self::ConditionalCompareI64
            | Self::ConditionalCompareI64Immediate
            | Self::ConditionalBranchU64LessThan
            | Self::ConditionalBranchI64LessThan
            | Self::ConditionalBranchU64GreaterOrEqual
            | Self::ConditionalBranchI64GreaterOrEqual
            | Self::ConditionalBranchU64LessOrEqual
            | Self::ConditionalBranchU64GreaterThan
            | Self::CallScalar
            | Self::Jump
            | Self::ZeroExtendU8
            | Self::ZeroExtendU32
            | Self::ZeroExtendU16
            | Self::ExtendIntegerWord
            | Self::SignExtendI8
            | Self::SignExtendI16
            | Self::SignExtendI32
            | Self::Load64
            | Self::Load64Pair
            | Self::Store64Pair
            | Self::Store64
            | Self::Load8Frame
            | Self::Load16Frame
            | Self::Load32Frame
            | Self::Load64Frame
            | Self::Store8Frame
            | Self::Store16Frame
            | Self::Store32Frame
            | Self::PackedLoad256Frame
            | Self::PackedLoad512Frame
            | Self::PackedLoad128Frame
            | Self::PackedStore256Frame
            | Self::PackedStore512Frame
            | Self::PackedStore128Frame
            | Self::PackedLoad128FramePair
            | Self::PackedStore128FramePair
            | Self::LoadFloat64Frame
            | Self::StoreFloat64Frame
            | Self::FrameAddress
            | Self::CallUnit
            | Self::ByteViewAddress
            | Self::AddShiftedLeftI64
            | Self::MultiplyAddI64
            | Self::ShiftedAluI64
            | Self::ShiftedAluI32
            | Self::HostedWriteByteI32
            | Self::Store
            | Self::AddressOffset
            | Self::MaterializeBooleanEqual
            | Self::MaterializeBooleanNotEqual
            | Self::MaterializeBooleanU64LessThan
            | Self::MaterializeBooleanI64LessThan
            | Self::MaterializeBooleanU64LessOrEqual
            | Self::MaterializeBooleanI64LessOrEqual
            | Self::WrappingRemainderI64
            | Self::WrappingAddI64
            | Self::SaturatingAdd(_)
            | Self::SaturatingSubtract(_)
            | Self::SaturatingDivide(_)
            | Self::SaturatingRemainder(_)
            | Self::NormalizedForeignCall
            | Self::ExactMultiplyI64
            | Self::ExactRemainderU64
            | Self::WrappingSubtractI64
            | Self::WrappingMultiplyI64
            | Self::WrappingDivideI64
            | Self::BitwiseOrI64
            | Self::BitwiseNotI64
            | Self::Bmi1TrailingZerosU64
            | Self::Bmi1TrailingZerosU32
            | Self::CountOnesU64
            | Self::CountOnesU32
            | Self::Sse42CountOnesU64
            | Self::Sse42CountOnesU32
            | Self::TrailingZerosU64
            | Self::TrailingZerosU32
            | Self::LeadingZerosU64
            | Self::LeadingZerosU32
            | Self::SwapBytesU64
            | Self::SwapBytesU32
            | Self::SaveFloatingControl
            | Self::RestoreFloatingControl
            | Self::WrappingShiftLeftI64
            | Self::WrappingShiftRightI64
            | Self::WrappingShiftRightU64
            | Self::Bmi2WrappingShiftI64
            | Self::Bmi2ExactShiftI64
            | Self::ExactShiftLeftI64
            | Self::ExactShiftRightI64
            | Self::ExactShiftRightU64
            | Self::ExactDivideI64
            | Self::ExactRemainderI64
            | Self::SaturatingMultiply(_)
            | Self::ImageAddress
            | Self::ScanByteSequence
            | Self::LoadEncodedScalar
            | Self::StoreEncodedScalar
            | Self::CompareByteSequences
            | Self::ZeroBytes
            | Self::VectorZeroBytes
            | Self::TrappingInteger(_)
            | Self::NearestIeeeFloatArithmetic(_)
            | Self::FloatResultPolicy(_)
            | Self::InvokeNoNormal
            | Self::TailCall => State::None,
        }
    }
}
