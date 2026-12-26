#![deny(clippy::wildcard_enum_match_arm)]

// Exhaustive static effect, rematerialization, and pointer-access classification for `SelectedInstructionKind`; `#![deny(clippy::wildcard_enum_match_arm)]` forces every new variant to be classified at compile time.

use super::SelectedInstructionKind;

/// Memory side-effect class of a `SelectedInstructionKind`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MemoryEffect {
    /// Touches no memory (register-only computation, flag compare, branch, or jump).
    None,
    /// Reads memory without modifying it.
    Read,
    /// Writes (or reads and writes) memory.
    Write,
    /// Call, foreign call, atomic fence/access, hosted I/O, floating-control
    /// save/restore, privileged operation, or crash barrier.
    CallOrBarrier,
}

/// Exhaustive rematerialization classification for a `SelectedInstructionKind`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RematerializationClass {
    /// Not rematerializable (depends on mutable registers, memory, or side effects).
    None,
    /// Zero-input 64-bit scalar constant (`MaterializeI64`).
    MaterializeI64,
    /// Zero-input scalar IEEE float constant (`MaterializeScalarFloatImmediate`).
    MaterializeScalarFloatImmediate,
    /// Zero-input 128-bit zero vector (`PackedMaterializeZero`).
    PackedMaterializeZero,
    /// Zero-input 256-bit zero vector (`PackedMaterializeZero256`).
    PackedMaterializeZero256,
    /// Zero-input 512-bit zero vector (`PackedMaterializeZero512`).
    PackedMaterializeZero512,
    /// Broadcast of a single stable general-purpose register.
    PackedBroadcastGpr,
    /// Constant local frame-slot address (`FrameAddress` of a non-spill local slot).
    LocalFrameAddress,
    /// Constant incoming stack-argument slot address (`FrameAddress` of `Incoming`).
    IncomingFrameAddress,
    /// Constant read-only byte-literal image address (`ImageAddress` of `ByteLiteral` / `InlinedByteLiteral`).
    ByteLiteralImageAddress,
    /// Immutable load from an incoming stack-argument slot (`Load*Frame` of `Incoming`).
    IncomingFrameLoad,
    /// 1-input packed vector load (`PackedLoad128`/`PackedLoad256`/`PackedLoad512`) eligible for
    /// rematerialization when admission proves the base pointer is read-only.
    ReadOnlyPackedLoad,
}

/// Complete static effect summary for a `SelectedInstructionKind`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InstructionEffect {
    pub memory: MemoryEffect,
    /// Whether this instruction can trap (division/remainder, trapping arithmetic,
    /// explicit crash, or privileged/host trap).
    pub may_trap: bool,
    /// Whether this instruction reads or modifies architectural condition flags.
    pub touches_flags: bool,
    /// Pure scalar register-only op eligible for DCE when provenance carries no
    /// work or edges.
    pub pure_scalar_dce: bool,
    /// Pure packed/float register-only op eligible for DCE when provenance carries
    /// no obligations, work, or edges.
    pub pure_packed_dce: bool,
    /// Pure register-only op safe for LICM hoisting.
    pub licm_hoistable: bool,
    /// Pure scalar op safe for diamond if-conversion.
    pub if_convert_pure: bool,
    /// Pure flag-setting comparison (`CompareI64*`, `ScalarFloatCompareFlags`).
    pub pure_flag_setter: bool,
    /// Call, foreign call, atomic, hosted I/O, floating-control, privileged, or
    /// crash barrier.
    pub call_or_barrier: bool,
    /// Control-flow terminator (`Jump`, `ConditionalBranch*`, `BranchIf*`,
    /// `Return*`, `TailCall`, `InvokeNoNormal`, `Crash`, `PrivilegedCrash`,
    /// `HostedExitProcessI32`).
    pub control_flow: bool,
    /// Exhaustive rematerialization class for register-pressure recovery.
    pub rematerialization: RematerializationClass,
}

impl SelectedInstructionKind {
    /// Exhaustive static effect summary for this instruction kind.
    ///
    /// Matched exhaustively with no wildcard arm so adding a new instruction kind
    /// requires classifying its effects at compile time.
    pub const fn effect(&self) -> InstructionEffect {
        match *self {
            Self::InvokeNoNormal { .. } | Self::TailCall { .. } => InstructionEffect {
                memory: MemoryEffect::CallOrBarrier,
                may_trap: false,
                touches_flags: true,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: true,
                control_flow: true,
                rematerialization: RematerializationClass::None,
            },
            Self::AtomicFence
            | Self::AtomicAccess { .. }
            | Self::HostedWriteByteI32 { .. }
            | Self::CallUnit { .. }
            | Self::CallScalar { .. }
            | Self::NormalizedForeignCall { .. }
            | Self::CallAggregate { .. }
            | Self::SaveFloatingControl { .. }
            | Self::RestoreFloatingControl { .. } => InstructionEffect {
                memory: MemoryEffect::CallOrBarrier,
                may_trap: false,
                touches_flags: true,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: true,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::Crash | Self::PrivilegedCrash | Self::HostedExitProcessI32 => InstructionEffect {
                memory: MemoryEffect::CallOrBarrier,
                may_trap: true,
                touches_flags: true,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: true,
                control_flow: true,
                rematerialization: RematerializationClass::None,
            },
            Self::RegisterAccess { .. }
            | Self::InstalledInterruptCpuCheck { .. }
            | Self::InstalledInterruptTaskCommit { .. }
            | Self::InstalledInterruptTablePublication { .. }
            | Self::PortWrite { .. }
            | Self::AccessorScalarAccess { .. } => InstructionEffect {
                memory: MemoryEffect::CallOrBarrier,
                may_trap: true,
                touches_flags: true,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: true,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::PackedAddI16x8
            | Self::PackedSubI16x8
            | Self::PackedShuffleI16x8 { .. }
            | Self::PackedShuffleGeneralI16x8 { .. }
            | Self::PackedShiftRightArithmeticI16x8 { .. }
            | Self::PackedWidenU8x8ToI16x8
            | Self::PackedNarrowI16x8ToU8x8Saturating
            | Self::PackedWidenU8x4ToI16x8
            | Self::PackedNarrowI16x8ToU8x4Saturating
            | Self::PackedAddU8x16
            | Self::PackedMinI16x8
            | Self::PackedCmpGtI16x8
            | Self::PackedBitAndI16x8
            | Self::PackedBitAndNotI16x8
            | Self::PackedAddU32x4
            | Self::PackedUdotU8x16ToU32x4
            | Self::PackedUdotAddU8x16ToU32x4
            | Self::PackedSdotAddI8x16ToI32x4
            | Self::PackedUsdotAddU8I8x16ToI32x4
            | Self::PackedBitXorU64x2
            | Self::PackedClmulStepU64x2
            | Self::PackedAesEncryptRound
            | Self::PackedAesEncryptLastRound
            | Self::PackedAesDecryptRound
            | Self::PackedAesDecryptLastRound
            | Self::PackedSha256Message1
            | Self::PackedSha256Message2
            | Self::PackedAddF32x4
            | Self::PackedSubF32x4
            | Self::PackedMulF32x4
            | Self::PackedFmaF32x4
            | Self::PackedSha256Rounds2
            | Self::PackedFmaF64x2
            | Self::PackedTableLookup2U8x16
            | Self::PackedAbsDiffI16x8
            | Self::PackedMulI16x8
            | Self::PackedTblU8x16
            | Self::PackedBitOrU8x16
            | Self::PackedMulI32x4
            | Self::PackedShiftRightArithmeticI32x4 { .. }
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
            | Self::PackedRoundingShiftRightArithmeticI32x4 { .. }
            | Self::PackedWidenLowI16x8ToI32x4
            | Self::PackedWidenHighI16x8ToI32x4
            | Self::PackedCmpEqU8x16
            | Self::PackedCmpGtI8x16
            | Self::PackedBitAndU8x16
            | Self::PackedMovemaskU8x16
            | Self::PackedMovemaskU32x4
            | Self::PackedMovemaskU64x2
            | Self::PackedShiftLeftU32x4 { .. }
            | Self::PackedShiftRightLogicalU32x4 { .. }
            | Self::PackedShiftLeftI16x8 { .. }
            | Self::PackedShiftRightLogicalI16x8 { .. }
            | Self::PackedShiftLeftU64x2 { .. }
            | Self::PackedShiftRightLogicalU64x2 { .. }
            | Self::PackedShiftLeftBytesU8x16 { .. }
            | Self::PackedShiftRightBytesU8x16 { .. }
            | Self::PackedAlignRightBytesU8x16 { .. }
            | Self::PackedShuffleU32x4 { .. }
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
            | Self::PackedAbsI16x8
            | Self::PackedAbsI8x16
            | Self::PackedAbsI32x4
            | Self::PackedSqrtF32x4
            | Self::PackedSqrtF64x2
            | Self::PackedConvertI32x4ToF32x4
            | Self::PackedConvertF32x4ToI32x4Saturating
            | Self::PackedStore128 { .. }
            | Self::PackedStore128Streaming { .. }
            | Self::PackedStore64 { .. }
            | Self::PackedStore32 { .. }
            | Self::PackedStore32Indexed
            | Self::PackedStore128Indexed { .. }
            | Self::PackedStore256Indexed { .. }
            | Self::PackedStore64Indexed { .. }
            | Self::PackedStore128Pair { .. }
            | Self::PackedStore512 { .. }
            | Self::PackedStoreInteger512 { .. }
            | Self::PackedStore256 { .. }
            | Self::PackedInterleave3U8x16RegsToMem
            | Self::PackedInterleave4U8x16RegsToMem
            | Self::PackedInterleave4U8x8RegsToMem
            | Self::StoreEncodedScalar
            | Self::StorePacked { .. }
            | Self::Store { .. }
            | Self::StoreIndexed { .. }
            | Self::Store64Pair { .. }
            | Self::Store64 { .. }
            | Self::Store8Frame { .. }
            | Self::Store16Frame { .. }
            | Self::Store32Frame { .. }
            | Self::PackedStore256Frame { .. }
            | Self::PackedStore512Frame { .. }
            | Self::PackedStore128Frame { .. }
            | Self::PackedStore128FramePair { .. }
            | Self::StoreFloat64Frame { .. } => InstructionEffect {
                memory: MemoryEffect::Write,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::ReturnScalar | Self::ReturnAggregate { .. } | Self::ReturnUnit => {
                InstructionEffect {
                    memory: MemoryEffect::Write,
                    may_trap: false,
                    touches_flags: false,
                    pure_scalar_dce: false,
                    pure_packed_dce: false,
                    licm_hoistable: false,
                    if_convert_pure: false,
                    pure_flag_setter: false,
                    call_or_barrier: false,
                    control_flow: true,
                    rematerialization: RematerializationClass::None,
                }
            }
            Self::ScalarFloatBinaryReg { .. }
            | Self::ScalarFloatUnaryReg { .. }
            | Self::ScalarFloatCompareReg { .. }
            | Self::CopyFloat64
            | Self::PackedAddI16x8Reg
            | Self::PackedSubI16x8Reg
            | Self::PackedShiftRightArithmeticI16x8Reg { .. }
            | Self::PackedShuffleI16x8Reg { .. }
            | Self::PackedWidenU8x8ToI16x8Reg
            | Self::PackedWidenHighU8x16ToI16x8Reg
            | Self::PackedNarrowI16x8ToU8x8SaturatingReg
            | Self::PackedAddU8x16Reg
            | Self::PackedMinI16x8Reg
            | Self::PackedCmpGtI16x8Reg
            | Self::PackedBitAndI16x8Reg
            | Self::PackedBitAndNotI16x8Reg
            | Self::PackedAddU32x4Reg
            | Self::PackedUdotU8x16ToU32x4Reg
            | Self::PackedUdotAddU8x16ToU32x4Reg
            | Self::PackedSdotAddI8x16ToI32x4Reg
            | Self::PackedUsdotAddU8I8x16ToI32x4Reg
            | Self::PackedBitXorU64x2Reg
            | Self::PackedClmulStepU64x2Reg
            | Self::PackedClmulXorU64x2Reg
            | Self::PackedAddF32x4Reg
            | Self::PackedSubF32x4Reg
            | Self::PackedMulF32x4Reg
            | Self::PackedFmaF32x4Reg
            | Self::PackedFmaF64x2Reg
            | Self::PackedTableLookup2U8x16Reg
            | Self::PackedAbsDiffI16x8Reg
            | Self::PackedDifferenceReg { .. }
            | Self::PackedBitSelectI16x8Reg
            | Self::PackedMulI16x8Reg
            | Self::PackedTblU8x16Reg
            | Self::PackedSanitizeTblIndicesU8x16Reg
            | Self::PackedTblU8x16RawReg
            | Self::PackedBitOrU8x16Reg
            | Self::PackedMulI32x4Reg
            | Self::PackedShiftRightArithmeticI32x4Reg { .. }
            | Self::PackedVexShiftRightArithmeticI32x4Reg { .. }
            | Self::PackedWidenI16x4ToI32x4Reg
            | Self::PackedNarrowI32x4ToI16x4SaturatingReg
            | Self::PackedNarrowI32x4ToI16x4WrappingReg
            | Self::PackedSubI32x4Reg
            | Self::PackedPackI32x4PairToI16x8SaturatingReg
            | Self::PackedNarrowPairI16x8ToU8x16SaturatingReg
            | Self::PackedWidenDupU8x4ToI16x8Reg
            | Self::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
            | Self::PackedWidenLowI16x8ToI32x4Reg
            | Self::PackedWidenHighI16x8ToI32x4Reg
            | Self::PackedCmpEqU8x16Reg
            | Self::PackedCmpGtI8x16Reg
            | Self::PackedBitAndU8x16Reg
            | Self::PackedShiftLeftU32x4Reg { .. }
            | Self::PackedVexShiftLeftU32x4Reg { .. }
            | Self::PackedShiftRightLogicalU32x4Reg { .. }
            | Self::PackedShiftLeftI16x8Reg { .. }
            | Self::PackedShiftRightLogicalI16x8Reg { .. }
            | Self::PackedShiftLeftU64x2Reg { .. }
            | Self::PackedShiftRightLogicalU64x2Reg { .. }
            | Self::PackedShiftLeftBytesU8x16Reg { .. }
            | Self::PackedShiftRightBytesU8x16Reg { .. }
            | Self::PackedAlignRightBytesU8x16Reg { .. }
            | Self::PackedShuffleU32x4Reg { .. }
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
            | Self::PackedAbsI16x8Reg
            | Self::PackedAbsI8x16Reg
            | Self::PackedAbsI32x4Reg
            | Self::PackedSqrtF32x4Reg
            | Self::PackedSqrtF64x2Reg
            | Self::PackedConvertI32x4ToF32x4Reg
            | Self::PackedConvertF16x4ToF32x4Reg
            | Self::PackedConvertF32x4ToF16x4Reg
            | Self::PackedConvertF32x4ToI32x4SaturatingReg
            | Self::PackedMulAddI32x4Reg
            | Self::PackedMulSubI32x4Reg
            | Self::PackedMulAddI16x8Reg
            | Self::PackedMulSubI16x8Reg
            | Self::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
            | Self::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. }
            | Self::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg {
                ..
            }
            | Self::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | Self::PackedCopy128Reg
            | Self::PackedIntegerBinary512 { .. }
            | Self::PackedIntegerUnary512 { .. }
            | Self::PackedInsertHigh256Of512Reg
            | Self::PackedExtract256Of512Reg { .. }
            | Self::PackedWidenU8x32ToI16x32Reg
            | Self::PackedAddF32x16
            | Self::PackedMulF32x16
            | Self::Vpternlogd128 { .. }
            | Self::Vpternlogd256 { .. }
            | Self::Vpternlogd512 { .. }
            | Self::PackedFmaF32x16
            | Self::PackedUsdotAddU8I8x64ToI32x16
            | Self::PackedCopy512Reg
            | Self::PackedCopy256Reg
            | Self::PackedSplatF32x8Reg
            | Self::PackedAddF32x8Reg
            | Self::PackedSubF32x8Reg
            | Self::PackedMulF32x8Reg
            | Self::PackedFmaF32x8Reg
            | Self::PackedSdotAddI8x32ToI32x8Reg { .. }
            | Self::PackedUsdotAddU8I8x32ToI32x8Reg
            | Self::PackedAvxVnniDotAddU8I8x32Reg { .. }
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
            | Self::PackedSraI16x16Reg { .. }
            | Self::PackedSraI32x8Reg { .. }
            | Self::PackedSllI32x8Reg { .. }
            | Self::PackedMinI32x8Reg
            | Self::PackedMaxI32x8Reg
            | Self::PackedSrlI32x8Reg { .. }
            | Self::PackedPermuteVarI32x8Reg
            | Self::PackedMinI16x16Reg
            | Self::PackedMaxI16x16Reg
            | Self::PackedSllI16x16Reg { .. }
            | Self::PackedSrlI16x16Reg { .. }
            | Self::PackedMinF32x8Reg
            | Self::PackedMaxF32x8Reg
            | Self::PackedConvertF32x8ToI32x8SaturatingReg
            | Self::PackedConvertI32x8ToF32x8Reg
            | Self::PackedCmpGtI16x16Reg
            | Self::PackedCmpF32x8Reg { .. }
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
            | Self::PackedBlendHalvesI256Reg
            | Self::PackedInsertHigh128Of256Reg
            | Self::PackedExtractLow128Of256Reg
            | Self::PackedExtractHigh128Of256Reg
            | Self::PackedWidenLowInLanesU8x32Reg
            | Self::PackedWidenHighInLanesU8x32Reg
            | Self::PackedMulI16x16Reg
            | Self::PackedMulHighI16x16Reg
            | Self::PackedMulHighRoundScaleI16x16Reg
            | Self::PackedMulHighRoundScaleI16x16RawReg
            | Self::PackedMulAddBytesU8I8SatToI16x16Reg
            | Self::PackedAlignRightBytesU8x32Reg { .. }
            | Self::PackedPermute2x128I16x16Reg { .. }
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
            | Self::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. }
            | Self::PackedCmpGeU16x8Reg
            | Self::PackedCmpGtU16x8Reg
            | Self::PackedSubHalvingU16x8Reg
            | Self::PackedShiftLanesI16x8Reg
            | Self::PackedShiftLanesU16x8Reg
            | Self::PackedShiftLeftUniformI16x8Reg
            | Self::PackedVexShiftLeftUniformI16x8Reg
            | Self::PackedSseBinary128Reg { .. }
            | Self::PackedSseUnary128Reg { .. }
            | Self::PackedSseMaterializeZero
            | Self::PackedSadU8x32Reg
            | Self::PackedAbsI8x32Reg
            | Self::PackedAbsI16x16Reg
            | Self::PackedAbsI32x8Reg
            | Self::PackedMinU16x16Reg
            | Self::PackedMaxU16x16Reg
            | Self::PackedMinU32x8Reg
            | Self::PackedMaxU32x8Reg
            | Self::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | Self::PackedAbsF32x4Reg
            | Self::PackedAbsF64x2Reg
            | Self::PackedNegF64x2Reg
            | Self::PackedReduceIntReg { .. }
            | Self::PackedReduceFloatReg { .. }
            | Self::PackedShuffleGeneralI16x8Reg { .. } => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: false,
                pure_packed_dce: true,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::ScalarFloatCompareFlags { .. }
            | Self::CompareI64Zero
            | Self::CompareI64
            | Self::CompareShiftedI64 { .. }
            | Self::CompareShiftedI32 { .. }
            | Self::TestShiftedI64 { .. }
            | Self::TestShiftedI32 { .. }
            | Self::CompareI64Immediate { .. } => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: true,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: true,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::FloatResultPolicy { .. } => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: true,
                touches_flags: false,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::Load8Frame {
                slot: crate::FrameStorageSlotId::Incoming { .. },
                ..
            }
            | Self::Load16Frame {
                slot: crate::FrameStorageSlotId::Incoming { .. },
                ..
            }
            | Self::Load32Frame {
                slot: crate::FrameStorageSlotId::Incoming { .. },
                ..
            }
            | Self::Load64Frame {
                slot: crate::FrameStorageSlotId::Incoming { .. },
                ..
            }
            | Self::LoadFloat64Frame {
                slot: crate::FrameStorageSlotId::Incoming { .. },
                ..
            } => InstructionEffect {
                memory: MemoryEffect::Read,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::IncomingFrameLoad,
            },
            Self::PackedLoad128 { .. }
            | Self::PackedLoad256 { .. }
            | Self::PackedLoad512 { .. } => InstructionEffect {
                memory: MemoryEffect::Read,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::ReadOnlyPackedLoad,
            },
            Self::PackedLoadI16x4ZeroExtend
            | Self::PackedLoad64ZeroExtend { .. }
            | Self::PackedLoad32ZeroExtend { .. }
            | Self::PackedLoad32ZeroExtendIndexed
            | Self::PackedLoad32ScaledIndexed { .. }
            | Self::PackedLoad64ZeroExtendIndexed { .. }
            | Self::PackedLoad128Indexed { .. }
            | Self::PackedLoad256Indexed { .. }
            | Self::PackedLoad128Pair { .. }
            | Self::PackedLoadInteger512 { .. }
            | Self::PackedBroadcastLoad64To256 { .. }
            | Self::PackedBroadcastLoad128To256 { .. }
            | Self::PackedDeinterleave3U8x16MemToRegs
            | Self::PackedDeinterleave4U8x16MemToRegs
            | Self::LoadEncodedScalar
            | Self::LoadPacked { .. }
            | Self::Load8Indexed
            | Self::Load16Indexed
            | Self::Load32Indexed
            | Self::Load64Indexed
            | Self::LoadIndexed { .. }
            | Self::Load64 { .. }
            | Self::Load64Pair { .. }
            | Self::Load8 { .. }
            | Self::Load16 { .. }
            | Self::Load32 { .. }
            | Self::Load8Frame { .. }
            | Self::Load16Frame { .. }
            | Self::Load32Frame { .. }
            | Self::Load64Frame { .. }
            | Self::PackedLoad256Frame { .. }
            | Self::PackedLoad512Frame { .. }
            | Self::PackedLoad128Frame { .. }
            | Self::PackedLoad128FramePair { .. }
            | Self::LoadFloat64Frame { .. } => InstructionEffect {
                memory: MemoryEffect::Read,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::PackedMaterializeZero => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: false,
                pure_packed_dce: true,
                licm_hoistable: true,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::PackedMaterializeZero,
            },
            Self::PackedMaterializeZero256 => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: false,
                pure_packed_dce: true,
                licm_hoistable: true,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::PackedMaterializeZero256,
            },
            Self::PackedMaterializeZero512 => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: false,
                pure_packed_dce: true,
                licm_hoistable: true,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::PackedMaterializeZero512,
            },
            Self::MaterializeScalarFloatImmediate { .. } => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: false,
                pure_packed_dce: true,
                licm_hoistable: true,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::MaterializeScalarFloatImmediate,
            },
            Self::PackedBroadcastGpr { .. }
            | Self::PackedBroadcastGpr256 { .. }
            | Self::PackedBroadcastGpr512 { .. } => InstructionEffect {
                rematerialization: RematerializationClass::PackedBroadcastGpr,
                licm_hoistable: !matches!(self, Self::PackedBroadcastGpr512 { .. }),
                ..Self::PackedFromGpr64ZeroExtend.effect()
            },
            Self::PackedFromGpr64ZeroExtend
            | Self::PackedToGpr64
            | Self::PackedHighToGpr64
            | Self::PackedLaneToGpr { .. }
            | Self::PackedMovemaskU8x16Reg
            | Self::PackedMovemaskU8x32Reg
            | Self::PackedMovemaskU32x4Reg
            | Self::PackedMovemaskU64x2Reg
            | Self::Float64ToVector128
            | Self::Vector128ToFloat64
            | Self::PackedFromGpr64Pair => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: false,
                pure_packed_dce: true,
                licm_hoistable: true,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::ImageAddress {
                reference:
                    crate::SelectedImageAddressReference::ByteLiteral { .. }
                    | crate::SelectedImageAddressReference::InlinedByteLiteral { .. },
            } => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: true,
                pure_packed_dce: false,
                licm_hoistable: true,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::ByteLiteralImageAddress,
            },
            Self::Jump => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: true,
                rematerialization: RematerializationClass::None,
            },
            Self::NearestIeeeFloatArithmetic { .. }
            | Self::VZeroUpper
            | Self::ImageAddress { .. } => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::CopyBytes
            | Self::VectorCopyBytes
            | Self::StreamingCopy
            | Self::ZeroBytes
            | Self::VectorZeroBytes => InstructionEffect {
                memory: MemoryEffect::Write,
                may_trap: false,
                touches_flags: true,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: matches!(self, Self::StreamingCopy),
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::ScanByteSequence { .. }
            | Self::CompareByteSequences
            | Self::CompareMemI64 { .. }
            | Self::CompareMemI64Immediate { .. }
            | Self::AddMemI64 { .. } => InstructionEffect {
                memory: MemoryEffect::Read,
                may_trap: false,
                touches_flags: true,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::MaterializeI64 { .. } => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: true,
                pure_packed_dce: false,
                licm_hoistable: true,
                if_convert_pure: true,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::MaterializeI64,
            },
            Self::AddressOffset { .. } | Self::CopyI64 | Self::Bmi2WrappingShiftI64 { .. } => {
                InstructionEffect {
                    memory: MemoryEffect::None,
                    may_trap: false,
                    touches_flags: false,
                    pure_scalar_dce: true,
                    pure_packed_dce: false,
                    licm_hoistable: true,
                    if_convert_pure: true,
                    pure_flag_setter: false,
                    call_or_barrier: false,
                    control_flow: false,
                    rematerialization: RematerializationClass::None,
                }
            }
            Self::Bmi2ExactShiftI64 { .. } => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: true,
                if_convert_pure: true,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::ByteViewAddress | Self::AddShiftedLeftI64 { .. } | Self::MultiplyAddI64 => {
                InstructionEffect {
                    memory: MemoryEffect::None,
                    may_trap: false,
                    touches_flags: false,
                    pure_scalar_dce: true,
                    pure_packed_dce: false,
                    licm_hoistable: true,
                    if_convert_pure: false,
                    pure_flag_setter: false,
                    call_or_barrier: false,
                    control_flow: false,
                    rematerialization: RematerializationClass::None,
                }
            }
            Self::ShiftedAluI32 { .. }
            | Self::ShiftedAluI64 { .. }
            | Self::WrappingAddI64
            | Self::WrappingSubtractI64
            | Self::WrappingMultiplyI64
            | Self::ExactAddI64 { .. }
            | Self::ExactSubtractI64 { .. }
            | Self::ExactAddI64Immediate { .. }
            | Self::ExactMultiplyI64Immediate { .. }
            | Self::WrappingMultiplyI64Immediate { .. }
            | Self::ExactSubtractI64Immediate { .. }
            | Self::WrappingAddI64Immediate { .. }
            | Self::WrappingSubtractI64Immediate { .. }
            | Self::ShiftLeftI64Immediate { .. }
            | Self::ShiftRightU64Immediate { .. }
            | Self::ShiftRightI64Immediate { .. }
            | Self::RotateRightI64Immediate { .. }
            | Self::RotateRightI32Immediate { .. }
            | Self::BitwiseAndI64Mask { .. }
            | Self::BitwiseAndI64Immediate { .. }
            | Self::BitwiseOrI64Immediate { .. }
            | Self::BitwiseXorI64Immediate { .. }
            | Self::ExtractBitsU64 { .. } => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: true,
                pure_scalar_dce: true,
                pure_packed_dce: false,
                licm_hoistable: true,
                if_convert_pure: true,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::FrameAddress {
                slot: crate::FrameStorageSlotId::Local(slot),
                ..
            } if !matches!(slot, crate::LocalStorageSlotId::Spill { .. }) => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: true,
                pure_packed_dce: false,
                licm_hoistable: true,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::LocalFrameAddress,
            },
            Self::FrameAddress {
                slot: crate::FrameStorageSlotId::Incoming { .. },
                ..
            } => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: true,
                pure_packed_dce: false,
                licm_hoistable: true,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::IncomingFrameAddress,
            },
            Self::FrameAddress { .. }
            | Self::Float32ToBits
            | Self::Float64ToBits
            | Self::BitsToFloat32
            | Self::BitsToFloat64 => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: true,
                pure_packed_dce: false,
                licm_hoistable: true,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::MultiplyHighU64 | Self::MultiplyHighI64 => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: true,
                pure_scalar_dce: true,
                pure_packed_dce: false,
                licm_hoistable: true,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::ExactDivideU64 { .. }
            | Self::ExactRemainderU64 { .. }
            | Self::WrappingRemainderI64 { .. }
            | Self::WrappingDivideI64 { .. }
            | Self::ExactDivideI64 { .. }
            | Self::ExactRemainderI64 { .. }
            | Self::SaturatingDivide { .. }
            | Self::SaturatingRemainder { .. }
            | Self::TrappingInteger { .. } => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: true,
                touches_flags: true,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::ConditionalBranchNonZero
            | Self::ConditionalBranchZero
            | Self::BranchIfNonZeroI64
            | Self::BranchIfZeroI64
            | Self::ConditionalBranchU64LessThan
            | Self::ConditionalBranchI64LessThan
            | Self::ConditionalBranchU64GreaterOrEqual
            | Self::ConditionalBranchI64GreaterOrEqual
            | Self::ConditionalBranchU64LessOrEqual
            | Self::ConditionalBranchU64GreaterThan => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: true,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: true,
                rematerialization: RematerializationClass::None,
            },
            Self::SaturatingAdd { .. }
            | Self::SaturatingSubtract { .. }
            | Self::SaturatingMultiply { .. }
            | Self::MaterializeBooleanEqual
            | Self::MaterializeBooleanNotEqual
            | Self::MaterializeBooleanU64LessThan
            | Self::MaterializeBooleanI64LessThan
            | Self::MaterializeBooleanU64LessOrEqual
            | Self::MaterializeBooleanI64LessOrEqual
            | Self::SelectTransformedI64 { .. }
            | Self::SelectI64 { .. }
            | Self::ConditionalCompareI64 { .. }
            | Self::ConditionalCompareI64Immediate { .. } => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: true,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: false,
                if_convert_pure: false,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::Bmi1AndnI64
            | Self::Bmi1BlsrI64
            | Self::Bmi2BzhiU64
            | Self::BitwiseAndI64
            | Self::BitwiseOrI64
            | Self::BitwiseXorI64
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
            | Self::WrappingShiftLeftI64
            | Self::WrappingShiftRightI64
            | Self::WrappingShiftRightU64 => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: true,
                pure_scalar_dce: true,
                pure_packed_dce: false,
                licm_hoistable: true,
                if_convert_pure: true,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::ExactShiftLeftI64 { .. }
            | Self::ExactShiftRightI64 { .. }
            | Self::ExactShiftRightU64 { .. }
            | Self::ExactMultiplyI64 { .. } => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: true,
                pure_scalar_dce: false,
                pure_packed_dce: false,
                licm_hoistable: true,
                if_convert_pure: true,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
            Self::BitwiseNotI64
            | Self::SwapBytesU64
            | Self::SwapBytesU32
            | Self::ZeroExtendU8
            | Self::ZeroExtendU32
            | Self::ZeroExtendU16
            | Self::ExtendIntegerWord(..)
            | Self::SignExtendI8
            | Self::SignExtendI16
            | Self::SignExtendI32 => InstructionEffect {
                memory: MemoryEffect::None,
                may_trap: false,
                touches_flags: false,
                pure_scalar_dce: true,
                pure_packed_dce: false,
                licm_hoistable: true,
                if_convert_pure: true,
                pure_flag_setter: false,
                call_or_barrier: false,
                control_flow: false,
                rematerialization: RematerializationClass::None,
            },
        }
    }

    /// Memory side-effect class of this instruction kind.
    pub const fn memory_effect(&self) -> MemoryEffect {
        self.effect().memory
    }

    /// Whether this instruction may write memory or act as a call/barrier.
    pub const fn may_write_memory(&self) -> bool {
        match self.effect().memory {
            MemoryEffect::Write | MemoryEffect::CallOrBarrier => true,
            MemoryEffect::None | MemoryEffect::Read => false,
        }
    }

    /// Whether this instruction can trap.
    pub const fn may_trap(&self) -> bool {
        self.effect().may_trap
    }

    /// Whether this instruction reads or clobbers architectural condition flags.
    #[cfg(test)]
    pub const fn clobbers_flags(&self) -> bool {
        self.effect().touches_flags
    }

    /// Whether this instruction is a call, foreign call, atomic, hosted I/O,
    /// floating-control, privileged, or crash barrier.
    pub const fn is_call_or_barrier(&self) -> bool {
        self.effect().call_or_barrier
    }

    /// Whether this instruction is a control-flow terminator (branch, jump,
    /// return, tail call, invoke-no-normal, crash, or process exit).
    pub const fn is_control_flow_terminator(&self) -> bool {
        self.effect().control_flow
    }

    /// Exhaustive rematerialization class for register-pressure recovery.
    pub const fn rematerialization_class(&self) -> RematerializationClass {
        self.effect().rematerialization
    }

    /// Whether this instruction is a pure zero-input constant materialization
    /// (`MaterializeI64`, `MaterializeScalarFloatImmediate`, or `PackedMaterializeZero`).
    pub const fn is_pure_constant_rematerialization(&self) -> bool {
        matches!(
            self.effect().rematerialization,
            RematerializationClass::MaterializeI64
                | RematerializationClass::MaterializeScalarFloatImmediate
                | RematerializationClass::PackedMaterializeZero
                | RematerializationClass::PackedMaterializeZero256
                | RematerializationClass::PackedMaterializeZero512
        )
    }

    /// Register-only DCE eligibility:
    /// - `Some(true)`: pure scalar address/arithmetic op
    /// - `Some(false)`: pure packed/float register op
    /// - `None`: not a pure register-only DCE candidate
    pub const fn is_pure_dce_eligible(&self) -> Option<bool> {
        let effect = self.effect();
        if effect.pure_scalar_dce {
            Some(true)
        } else if effect.pure_packed_dce {
            Some(false)
        } else {
            None
        }
    }

    /// Whether this instruction is a pure register-only op safe to hoist in LICM.
    pub const fn is_licm_safe(&self) -> bool {
        self.effect().licm_hoistable
    }

    /// Whether this instruction is a pure scalar op safe for diamond if-conversion.
    pub const fn is_if_convert_pure(&self) -> bool {
        self.effect().if_convert_pure
    }

    /// Whether this instruction is a pure flag-setting compare.
    pub const fn is_pure_flag_setter(&self) -> bool {
        self.effect().pure_flag_setter
    }

    /// Whether this instruction cannot write external memory or trap, so cached
    /// external loads remain valid across it.
    pub const fn preserves_external_loads(&self) -> bool {
        let effect = self.effect();
        match effect.memory {
            MemoryEffect::None | MemoryEffect::Read => !effect.call_or_barrier && !effect.may_trap,
            MemoryEffect::Write | MemoryEffect::CallOrBarrier => false,
        }
    }

    /// The byte window a pointer-based load or store reaches through operand 0:
    /// `(writes, byte_offset, byte_width)`.
    ///
    /// Matched exhaustively with no wildcard arm.
    pub const fn pointer_access(&self) -> Option<(bool, u32, usize)> {
        match *self {
            Self::Load8 { byte_offset } => Some((false, byte_offset, 1)),
            Self::Load16 { byte_offset } => Some((false, byte_offset, 2)),
            Self::Load32 { byte_offset } => Some((false, byte_offset, 4)),
            Self::Load64 { byte_offset } => Some((false, byte_offset, 8)),
            Self::Load64Pair { byte_offset } => Some((false, byte_offset, 16)),
            Self::PackedLoadInteger512 { .. } => Some((false, 0, 64)),
            Self::PackedStoreInteger512 { .. } => Some((true, 0, 64)),
            Self::PackedLoad512 { byte_offset } => Some((false, byte_offset, 64)),
            Self::PackedLoad256 { byte_offset } => Some((false, byte_offset, 32)),
            Self::PackedBroadcastLoad64To256 { byte_offset } => Some((false, byte_offset, 8)),
            Self::PackedBroadcastLoad128To256 { byte_offset } => Some((false, byte_offset, 16)),
            Self::PackedLoad128Pair { byte_offset } => Some((false, byte_offset, 32)),
            Self::PackedLoad128 { byte_offset } => Some((false, byte_offset, 16)),
            Self::PackedLoad64ZeroExtend { byte_offset } => Some((false, byte_offset, 8)),
            Self::PackedLoad32ZeroExtend { byte_offset } => Some((false, byte_offset, 4)),
            Self::Store {
                byte_offset,
                byte_size,
            } => Some((true, byte_offset, byte_size as usize)),
            Self::Store64Pair { byte_offset } => Some((true, byte_offset, 16)),
            Self::PackedStore512 { byte_offset } => Some((true, byte_offset, 64)),
            Self::PackedStore256 { byte_offset } => Some((true, byte_offset, 32)),
            Self::PackedStore128Pair { byte_offset, .. } => Some((true, byte_offset, 32)),
            Self::PackedStore128 { byte_offset }
            | Self::PackedStore128Streaming { byte_offset } => Some((true, byte_offset, 16)),
            Self::PackedStore64 { byte_offset } => Some((true, byte_offset, 8)),
            Self::PackedStore32 { byte_offset } => Some((true, byte_offset, 4)),
            Self::InvokeNoNormal { .. }
            | Self::TailCall { .. }
            | Self::RegisterAccess { .. }
            | Self::InstalledInterruptCpuCheck { .. }
            | Self::InstalledInterruptTaskCommit { .. }
            | Self::InstalledInterruptTablePublication { .. }
            | Self::PortWrite { .. }
            | Self::AccessorScalarAccess { .. }
            | Self::AtomicFence
            | Self::AtomicAccess { .. }
            | Self::NearestIeeeFloatArithmetic { .. }
            | Self::ScalarFloatBinaryReg { .. }
            | Self::ScalarFloatUnaryReg { .. }
            | Self::ScalarFloatCompareReg { .. }
            | Self::CopyFloat64
            | Self::ScalarFloatCompareFlags { .. }
            | Self::FloatResultPolicy { .. }
            | Self::Crash
            | Self::PrivilegedCrash
            | Self::PackedAddI16x8
            | Self::PackedSubI16x8
            | Self::PackedShuffleI16x8 { .. }
            | Self::PackedShuffleGeneralI16x8 { .. }
            | Self::PackedShiftRightArithmeticI16x8 { .. }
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
            | Self::PackedAddU32x4
            | Self::PackedUdotU8x16ToU32x4
            | Self::PackedUdotAddU8x16ToU32x4
            | Self::PackedSdotAddI8x16ToI32x4
            | Self::PackedUsdotAddU8I8x16ToI32x4
            | Self::PackedBitXorU64x2
            | Self::PackedClmulStepU64x2
            | Self::PackedAesEncryptRound
            | Self::PackedAesEncryptLastRound
            | Self::PackedAesDecryptRound
            | Self::PackedAesDecryptLastRound
            | Self::PackedSha256Message1
            | Self::PackedSha256Message2
            | Self::PackedAddF32x4
            | Self::PackedSubF32x4
            | Self::PackedMulF32x4
            | Self::PackedFmaF32x4
            | Self::PackedSha256Rounds2
            | Self::PackedFmaF64x2
            | Self::PackedTableLookup2U8x16
            | Self::PackedAbsDiffI16x8
            | Self::PackedMulI16x8
            | Self::PackedTblU8x16
            | Self::PackedBitOrU8x16
            | Self::PackedMulI32x4
            | Self::PackedShiftRightArithmeticI32x4 { .. }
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
            | Self::PackedRoundingShiftRightArithmeticI32x4 { .. }
            | Self::PackedWidenLowI16x8ToI32x4
            | Self::PackedWidenHighI16x8ToI32x4
            | Self::PackedCmpEqU8x16
            | Self::PackedCmpGtI8x16
            | Self::PackedBitAndU8x16
            | Self::PackedMovemaskU8x16
            | Self::PackedMovemaskU32x4
            | Self::PackedMovemaskU64x2
            | Self::PackedShiftLeftU32x4 { .. }
            | Self::PackedShiftRightLogicalU32x4 { .. }
            | Self::PackedShiftLeftI16x8 { .. }
            | Self::PackedShiftRightLogicalI16x8 { .. }
            | Self::PackedShiftLeftU64x2 { .. }
            | Self::PackedShiftRightLogicalU64x2 { .. }
            | Self::PackedShiftLeftBytesU8x16 { .. }
            | Self::PackedShiftRightBytesU8x16 { .. }
            | Self::PackedAlignRightBytesU8x16 { .. }
            | Self::PackedShuffleU32x4 { .. }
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
            | Self::PackedAbsI16x8
            | Self::PackedAbsI8x16
            | Self::PackedAbsI32x4
            | Self::PackedSqrtF32x4
            | Self::PackedSqrtF64x2
            | Self::PackedConvertI32x4ToF32x4
            | Self::PackedConvertF32x4ToI32x4Saturating
            | Self::PackedLoad32ZeroExtendIndexed
            | Self::PackedLoad32ScaledIndexed { .. }
            | Self::PackedStore32Indexed
            | Self::PackedLoad64ZeroExtendIndexed { .. }
            | Self::PackedLoad128Indexed { .. }
            | Self::PackedStore128Indexed { .. }
            | Self::PackedLoad256Indexed { .. }
            | Self::PackedStore256Indexed { .. }
            | Self::PackedStore64Indexed { .. }
            | Self::PackedMaterializeZero
            | Self::PackedMaterializeZero256
            | Self::PackedMaterializeZero512
            | Self::PackedBroadcastGpr256 { .. }
            | Self::PackedFromGpr64ZeroExtend
            | Self::PackedBroadcastGpr { .. }
            | Self::PackedToGpr64
            | Self::PackedHighToGpr64
            | Self::PackedLaneToGpr { .. }
            | Self::PackedMovemaskU8x16Reg
            | Self::PackedMovemaskU8x32Reg
            | Self::PackedMovemaskU32x4Reg
            | Self::PackedMovemaskU64x2Reg
            | Self::Float64ToVector128
            | Self::Vector128ToFloat64
            | Self::MaterializeScalarFloatImmediate { .. }
            | Self::PackedFromGpr64Pair
            | Self::PackedAddI16x8Reg
            | Self::PackedSubI16x8Reg
            | Self::PackedShiftRightArithmeticI16x8Reg { .. }
            | Self::PackedShuffleI16x8Reg { .. }
            | Self::PackedWidenU8x8ToI16x8Reg
            | Self::PackedWidenHighU8x16ToI16x8Reg
            | Self::PackedNarrowI16x8ToU8x8SaturatingReg
            | Self::PackedAddU8x16Reg
            | Self::PackedMinI16x8Reg
            | Self::PackedCmpGtI16x8Reg
            | Self::PackedBitAndI16x8Reg
            | Self::PackedBitAndNotI16x8Reg
            | Self::PackedAddU32x4Reg
            | Self::PackedUdotU8x16ToU32x4Reg
            | Self::PackedUdotAddU8x16ToU32x4Reg
            | Self::PackedSdotAddI8x16ToI32x4Reg
            | Self::PackedUsdotAddU8I8x16ToI32x4Reg
            | Self::PackedBitXorU64x2Reg
            | Self::PackedClmulStepU64x2Reg
            | Self::PackedClmulXorU64x2Reg
            | Self::PackedAddF32x4Reg
            | Self::PackedSubF32x4Reg
            | Self::PackedMulF32x4Reg
            | Self::PackedFmaF32x4Reg
            | Self::PackedFmaF64x2Reg
            | Self::PackedTableLookup2U8x16Reg
            | Self::PackedAbsDiffI16x8Reg
            | Self::PackedDifferenceReg { .. }
            | Self::PackedBitSelectI16x8Reg
            | Self::PackedMulI16x8Reg
            | Self::PackedTblU8x16Reg
            | Self::PackedSanitizeTblIndicesU8x16Reg
            | Self::PackedTblU8x16RawReg
            | Self::PackedBitOrU8x16Reg
            | Self::PackedMulI32x4Reg
            | Self::PackedShiftRightArithmeticI32x4Reg { .. }
            | Self::PackedVexShiftRightArithmeticI32x4Reg { .. }
            | Self::PackedWidenI16x4ToI32x4Reg
            | Self::PackedNarrowI32x4ToI16x4SaturatingReg
            | Self::PackedNarrowI32x4ToI16x4WrappingReg
            | Self::PackedSubI32x4Reg
            | Self::PackedPackI32x4PairToI16x8SaturatingReg
            | Self::PackedNarrowPairI16x8ToU8x16SaturatingReg
            | Self::PackedWidenDupU8x4ToI16x8Reg
            | Self::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
            | Self::PackedWidenLowI16x8ToI32x4Reg
            | Self::PackedWidenHighI16x8ToI32x4Reg
            | Self::PackedCmpEqU8x16Reg
            | Self::PackedCmpGtI8x16Reg
            | Self::PackedBitAndU8x16Reg
            | Self::PackedShiftLeftU32x4Reg { .. }
            | Self::PackedVexShiftLeftU32x4Reg { .. }
            | Self::PackedShiftRightLogicalU32x4Reg { .. }
            | Self::PackedShiftLeftI16x8Reg { .. }
            | Self::PackedShiftRightLogicalI16x8Reg { .. }
            | Self::PackedShiftLeftU64x2Reg { .. }
            | Self::PackedShiftRightLogicalU64x2Reg { .. }
            | Self::PackedShiftLeftBytesU8x16Reg { .. }
            | Self::PackedShiftRightBytesU8x16Reg { .. }
            | Self::PackedAlignRightBytesU8x16Reg { .. }
            | Self::PackedShuffleU32x4Reg { .. }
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
            | Self::PackedAbsI16x8Reg
            | Self::PackedAbsI8x16Reg
            | Self::PackedAbsI32x4Reg
            | Self::PackedSqrtF32x4Reg
            | Self::PackedSqrtF64x2Reg
            | Self::PackedConvertI32x4ToF32x4Reg
            | Self::PackedConvertF16x4ToF32x4Reg
            | Self::PackedConvertF32x4ToF16x4Reg
            | Self::PackedConvertF32x4ToI32x4SaturatingReg
            | Self::PackedMulAddI32x4Reg
            | Self::PackedMulSubI32x4Reg
            | Self::PackedMulAddI16x8Reg
            | Self::PackedMulSubI16x8Reg
            | Self::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
            | Self::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. }
            | Self::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg {
                ..
            }
            | Self::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | Self::PackedCopy128Reg
            | Self::VZeroUpper
            | Self::PackedIntegerBinary512 { .. }
            | Self::PackedIntegerUnary512 { .. }
            | Self::PackedInsertHigh256Of512Reg
            | Self::PackedExtract256Of512Reg { .. }
            | Self::PackedWidenU8x32ToI16x32Reg
            | Self::PackedBroadcastGpr512 { .. }
            | Self::PackedAddF32x16
            | Self::PackedMulF32x16
            | Self::Vpternlogd128 { .. }
            | Self::Vpternlogd256 { .. }
            | Self::Vpternlogd512 { .. }
            | Self::PackedFmaF32x16
            | Self::PackedUsdotAddU8I8x64ToI32x16
            | Self::PackedCopy512Reg
            | Self::PackedCopy256Reg
            | Self::PackedSplatF32x8Reg
            | Self::PackedAddF32x8Reg
            | Self::PackedSubF32x8Reg
            | Self::PackedMulF32x8Reg
            | Self::PackedFmaF32x8Reg
            | Self::PackedSdotAddI8x32ToI32x8Reg { .. }
            | Self::PackedUsdotAddU8I8x32ToI32x8Reg
            | Self::PackedAvxVnniDotAddU8I8x32Reg { .. }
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
            | Self::PackedSraI16x16Reg { .. }
            | Self::PackedSraI32x8Reg { .. }
            | Self::PackedSllI32x8Reg { .. }
            | Self::PackedMinI32x8Reg
            | Self::PackedMaxI32x8Reg
            | Self::PackedSrlI32x8Reg { .. }
            | Self::PackedPermuteVarI32x8Reg
            | Self::PackedMinI16x16Reg
            | Self::PackedMaxI16x16Reg
            | Self::PackedSllI16x16Reg { .. }
            | Self::PackedSrlI16x16Reg { .. }
            | Self::PackedMinF32x8Reg
            | Self::PackedMaxF32x8Reg
            | Self::PackedConvertF32x8ToI32x8SaturatingReg
            | Self::PackedConvertI32x8ToF32x8Reg
            | Self::PackedCmpGtI16x16Reg
            | Self::PackedCmpF32x8Reg { .. }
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
            | Self::PackedBlendHalvesI256Reg
            | Self::PackedInsertHigh128Of256Reg
            | Self::PackedExtractLow128Of256Reg
            | Self::PackedExtractHigh128Of256Reg
            | Self::PackedWidenLowInLanesU8x32Reg
            | Self::PackedWidenHighInLanesU8x32Reg
            | Self::PackedMulI16x16Reg
            | Self::PackedMulHighI16x16Reg
            | Self::PackedMulHighRoundScaleI16x16Reg
            | Self::PackedMulHighRoundScaleI16x16RawReg
            | Self::PackedMulAddBytesU8I8SatToI16x16Reg
            | Self::PackedAlignRightBytesU8x32Reg { .. }
            | Self::PackedPermute2x128I16x16Reg { .. }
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
            | Self::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. }
            | Self::PackedCmpGeU16x8Reg
            | Self::PackedCmpGtU16x8Reg
            | Self::PackedSubHalvingU16x8Reg
            | Self::PackedShiftLanesI16x8Reg
            | Self::PackedShiftLanesU16x8Reg
            | Self::PackedShiftLeftUniformI16x8Reg
            | Self::PackedVexShiftLeftUniformI16x8Reg
            | Self::PackedSseBinary128Reg { .. }
            | Self::PackedSseUnary128Reg { .. }
            | Self::PackedSseMaterializeZero
            | Self::PackedSadU8x32Reg
            | Self::PackedAbsI8x32Reg
            | Self::PackedAbsI16x16Reg
            | Self::PackedAbsI32x8Reg
            | Self::PackedMinU16x16Reg
            | Self::PackedMaxU16x16Reg
            | Self::PackedMinU32x8Reg
            | Self::PackedMaxU32x8Reg
            | Self::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | Self::PackedAbsF32x4Reg
            | Self::PackedAbsF64x2Reg
            | Self::PackedNegF64x2Reg
            | Self::PackedReduceIntReg { .. }
            | Self::PackedReduceFloatReg { .. }
            | Self::PackedShuffleGeneralI16x8Reg { .. }
            | Self::PackedDeinterleave3U8x16MemToRegs
            | Self::PackedInterleave3U8x16RegsToMem
            | Self::PackedDeinterleave4U8x16MemToRegs
            | Self::PackedInterleave4U8x16RegsToMem
            | Self::PackedInterleave4U8x8RegsToMem
            | Self::CopyBytes
            | Self::VectorCopyBytes
            | Self::StreamingCopy
            | Self::ZeroBytes
            | Self::VectorZeroBytes
            | Self::LoadEncodedScalar
            | Self::StoreEncodedScalar
            | Self::ScanByteSequence { .. }
            | Self::CompareByteSequences
            | Self::LoadPacked { .. }
            | Self::StorePacked { .. }
            | Self::HostedExitProcessI32
            | Self::HostedWriteByteI32 { .. }
            | Self::AddressOffset { .. }
            | Self::ByteViewAddress
            | Self::AddShiftedLeftI64 { .. }
            | Self::MultiplyAddI64
            | Self::ShiftedAluI32 { .. }
            | Self::ShiftedAluI64 { .. }
            | Self::Load8Indexed
            | Self::Load16Indexed
            | Self::Load32Indexed
            | Self::Load64Indexed
            | Self::LoadIndexed { .. }
            | Self::StoreIndexed { .. }
            | Self::CompareMemI64 { .. }
            | Self::CompareMemI64Immediate { .. }
            | Self::AddMemI64 { .. }
            | Self::Store64 { .. }
            | Self::Load8Frame { .. }
            | Self::Load16Frame { .. }
            | Self::Load32Frame { .. }
            | Self::Load64Frame { .. }
            | Self::Store8Frame { .. }
            | Self::Store16Frame { .. }
            | Self::Store32Frame { .. }
            | Self::PackedLoad256Frame { .. }
            | Self::PackedLoad512Frame { .. }
            | Self::PackedLoad128Frame { .. }
            | Self::PackedStore256Frame { .. }
            | Self::PackedStore512Frame { .. }
            | Self::PackedStore128Frame { .. }
            | Self::PackedLoad128FramePair { .. }
            | Self::PackedStore128FramePair { .. }
            | Self::LoadFloat64Frame { .. }
            | Self::StoreFloat64Frame { .. }
            | Self::FrameAddress { .. }
            | Self::ImageAddress { .. }
            | Self::CallUnit { .. }
            | Self::CompareI64Zero
            | Self::CompareI64
            | Self::CompareShiftedI64 { .. }
            | Self::CompareShiftedI32 { .. }
            | Self::TestShiftedI64 { .. }
            | Self::TestShiftedI32 { .. }
            | Self::CompareI64Immediate { .. }
            | Self::ConditionalCompareI64 { .. }
            | Self::ConditionalCompareI64Immediate { .. }
            | Self::MaterializeI64 { .. }
            | Self::ExactDivideU64 { .. }
            | Self::ExactRemainderU64 { .. }
            | Self::WrappingRemainderI64 { .. }
            | Self::WrappingDivideI64 { .. }
            | Self::ExactDivideI64 { .. }
            | Self::ExactRemainderI64 { .. }
            | Self::MultiplyHighU64
            | Self::MultiplyHighI64
            | Self::SaturatingAdd { .. }
            | Self::SaturatingSubtract { .. }
            | Self::SaturatingDivide { .. }
            | Self::SaturatingRemainder { .. }
            | Self::SaturatingMultiply { .. }
            | Self::TrappingInteger { .. }
            | Self::WrappingAddI64
            | Self::Bmi2WrappingShiftI64 { .. }
            | Self::Bmi2ExactShiftI64 { .. }
            | Self::WrappingSubtractI64
            | Self::WrappingMultiplyI64
            | Self::CopyI64
            | Self::Bmi1AndnI64
            | Self::Bmi1BlsrI64
            | Self::Bmi2BzhiU64
            | Self::BitwiseAndI64
            | Self::BitwiseOrI64
            | Self::BitwiseXorI64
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
            | Self::WrappingShiftLeftI64
            | Self::WrappingShiftRightI64
            | Self::WrappingShiftRightU64
            | Self::ExactShiftLeftI64 { .. }
            | Self::ExactShiftRightI64 { .. }
            | Self::ExactShiftRightU64 { .. }
            | Self::Float32ToBits
            | Self::Float64ToBits
            | Self::BitsToFloat32
            | Self::BitsToFloat64
            | Self::ZeroExtendU8
            | Self::ZeroExtendU32
            | Self::ZeroExtendU16
            | Self::ExtendIntegerWord(..)
            | Self::SignExtendI8
            | Self::SignExtendI16
            | Self::SignExtendI32
            | Self::ExactAddI64 { .. }
            | Self::ExactSubtractI64 { .. }
            | Self::ExactMultiplyI64 { .. }
            | Self::ExactAddI64Immediate { .. }
            | Self::ExactMultiplyI64Immediate { .. }
            | Self::WrappingMultiplyI64Immediate { .. }
            | Self::ExactSubtractI64Immediate { .. }
            | Self::WrappingAddI64Immediate { .. }
            | Self::WrappingSubtractI64Immediate { .. }
            | Self::ShiftLeftI64Immediate { .. }
            | Self::ShiftRightU64Immediate { .. }
            | Self::ShiftRightI64Immediate { .. }
            | Self::RotateRightI64Immediate { .. }
            | Self::RotateRightI32Immediate { .. }
            | Self::BitwiseAndI64Mask { .. }
            | Self::BitwiseAndI64Immediate { .. }
            | Self::BitwiseOrI64Immediate { .. }
            | Self::BitwiseXorI64Immediate { .. }
            | Self::ExtractBitsU64 { .. }
            | Self::ConditionalBranchNonZero
            | Self::ConditionalBranchZero
            | Self::BranchIfNonZeroI64
            | Self::BranchIfZeroI64
            | Self::ConditionalBranchU64LessThan
            | Self::ConditionalBranchI64LessThan
            | Self::ConditionalBranchU64GreaterOrEqual
            | Self::ConditionalBranchI64GreaterOrEqual
            | Self::ConditionalBranchU64LessOrEqual
            | Self::ConditionalBranchU64GreaterThan
            | Self::Jump
            | Self::ReturnScalar
            | Self::ReturnAggregate { .. }
            | Self::ReturnUnit
            | Self::CallScalar { .. }
            | Self::NormalizedForeignCall { .. }
            | Self::CallAggregate { .. }
            | Self::MaterializeBooleanEqual
            | Self::MaterializeBooleanNotEqual
            | Self::MaterializeBooleanU64LessThan
            | Self::MaterializeBooleanI64LessThan
            | Self::MaterializeBooleanU64LessOrEqual
            | Self::MaterializeBooleanI64LessOrEqual
            | Self::SelectTransformedI64 { .. }
            | Self::SelectI64 { .. }
            | Self::SaveFloatingControl { .. }
            | Self::RestoreFloatingControl { .. } => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{FrameStorageSlotId, LocalStorageSlotId, SelectedCallTarget, VirtualRegisterId};
    use semantic_vocabulary::{BoundaryMachineId, MachineId};

    #[test]
    fn memory_writes_and_barriers_are_never_pure_or_load_preserving() {
        let spill = FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
            register: VirtualRegisterId(0),
        });
        let machine = MachineId::new(1).expect("nonzero machine");
        let boundary = BoundaryMachineId::new(1).expect("nonzero boundary");

        let barriers = [
            SelectedInstructionKind::CallUnit {
                target: SelectedCallTarget::Machine(machine),
            },
            SelectedInstructionKind::CallScalar {
                target: SelectedCallTarget::Machine(machine),
            },
            SelectedInstructionKind::TailCall {
                target: SelectedCallTarget::Machine(machine),
            },
            SelectedInstructionKind::NormalizedForeignCall {
                boundary,
                ordinal: 0,
            },
            SelectedInstructionKind::AtomicFence,
            SelectedInstructionKind::Crash,
        ];
        for kind in barriers {
            assert!(kind.is_call_or_barrier(), "{kind:?} must be call/barrier");
            assert!(kind.may_write_memory(), "{kind:?} must may_write_memory");
            assert_eq!(kind.is_pure_dce_eligible(), None);
            assert!(!kind.is_licm_safe());
            assert!(!kind.is_if_convert_pure());
            assert!(!kind.preserves_external_loads());
        }

        let writes = [
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            SelectedInstructionKind::Store64 {
                slot: spill,
                byte_offset: 0,
            },
            SelectedInstructionKind::PackedStore128Frame {
                slot: spill,
                byte_offset: 0,
            },
            SelectedInstructionKind::CopyBytes,
            SelectedInstructionKind::ZeroBytes,
        ];
        for kind in writes {
            assert!(kind.may_write_memory(), "{kind:?} must may_write_memory");
            assert_eq!(kind.is_pure_dce_eligible(), None);
            assert!(!kind.is_licm_safe());
            assert!(!kind.is_if_convert_pure());
            assert!(!kind.preserves_external_loads());
        }
    }

    #[test]
    fn pure_ops_and_reads_preserve_external_loads() {
        let spill = FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
            register: VirtualRegisterId(0),
        });
        assert_eq!(
            SelectedInstructionKind::CopyI64.is_pure_dce_eligible(),
            Some(true)
        );
        assert!(SelectedInstructionKind::CopyI64.is_licm_safe());
        assert!(SelectedInstructionKind::CopyI64.is_if_convert_pure());
        assert!(SelectedInstructionKind::CopyI64.preserves_external_loads());
        assert!(!SelectedInstructionKind::CopyI64.clobbers_flags());

        let load_frame = SelectedInstructionKind::Load64Frame {
            slot: spill,
            byte_offset: 0,
        };
        assert_eq!(load_frame.memory_effect(), MemoryEffect::Read);
        assert!(!load_frame.may_write_memory());
        assert!(load_frame.preserves_external_loads());
        assert_eq!(load_frame.is_pure_dce_eligible(), None);

        assert!(SelectedInstructionKind::CompareI64.is_pure_flag_setter());
        assert!(SelectedInstructionKind::CompareI64.clobbers_flags());
        assert!(SelectedInstructionKind::CompareI64.preserves_external_loads());

        assert!(
            SelectedInstructionKind::PackedMaterializeZero512.is_pure_constant_rematerialization()
        );
        for broadcast in [
            SelectedInstructionKind::PackedBroadcastGpr {
                lane_bytes: 4,
                half_width: false,
            },
            SelectedInstructionKind::PackedBroadcastGpr256 { lane_bytes: 4 },
            SelectedInstructionKind::PackedBroadcastGpr512 { lane_bytes: 4 },
        ] {
            assert_eq!(
                broadcast.rematerialization_class(),
                RematerializationClass::PackedBroadcastGpr
            );
            assert!(!broadcast.is_pure_constant_rematerialization());
            assert_eq!(broadcast.memory_effect(), MemoryEffect::None);
        }
        for packed_load in [
            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            SelectedInstructionKind::PackedLoad512 { byte_offset: 0 },
        ] {
            assert_eq!(packed_load.memory_effect(), MemoryEffect::Read);
            assert!(!packed_load.may_trap());
            assert!(!packed_load.may_write_memory());
            assert!(packed_load.preserves_external_loads());
            assert_eq!(
                packed_load.effect().rematerialization,
                RematerializationClass::ReadOnlyPackedLoad
            );
        }
    }

    #[test]
    fn control_flow_terminators_are_classified_exhaustively() {
        let machine = MachineId::new(1).expect("nonzero machine");
        let boundary = BoundaryMachineId::new(1).expect("nonzero boundary");
        let terminators = [
            SelectedInstructionKind::InvokeNoNormal {
                target: SelectedCallTarget::Machine(machine),
            },
            SelectedInstructionKind::TailCall {
                target: SelectedCallTarget::Machine(machine),
            },
            SelectedInstructionKind::Crash,
            SelectedInstructionKind::PrivilegedCrash,
            SelectedInstructionKind::HostedExitProcessI32,
            SelectedInstructionKind::ReturnScalar,
            SelectedInstructionKind::ReturnAggregate { fragment_count: 2 },
            SelectedInstructionKind::ReturnUnit,
            SelectedInstructionKind::Jump,
            SelectedInstructionKind::ConditionalBranchNonZero,
            SelectedInstructionKind::ConditionalBranchZero,
            SelectedInstructionKind::BranchIfNonZeroI64,
            SelectedInstructionKind::BranchIfZeroI64,
            SelectedInstructionKind::ConditionalBranchU64LessThan,
            SelectedInstructionKind::ConditionalBranchI64LessThan,
            SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
            SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual,
            SelectedInstructionKind::ConditionalBranchU64LessOrEqual,
            SelectedInstructionKind::ConditionalBranchU64GreaterThan,
        ];
        for kind in terminators {
            assert!(
                kind.is_control_flow_terminator(),
                "{kind:?} must be classified as a control-flow terminator"
            );
        }

        let non_terminators = [
            SelectedInstructionKind::CallUnit {
                target: SelectedCallTarget::Machine(machine),
            },
            SelectedInstructionKind::CallScalar {
                target: SelectedCallTarget::Machine(machine),
            },
            SelectedInstructionKind::NormalizedForeignCall {
                boundary,
                ordinal: 0,
            },
            SelectedInstructionKind::AtomicFence,
            SelectedInstructionKind::CopyI64,
            SelectedInstructionKind::CompareI64,
        ];
        for kind in non_terminators {
            assert!(
                !kind.is_control_flow_terminator(),
                "{kind:?} must not be classified as a control-flow terminator"
            );
        }
    }

    #[test]
    fn mmio_port_io_and_hardware_barriers_are_non_pure_call_or_barriers() {
        use crate::{AccessorScalarForm, MachineAlternativeFamily, RegisterOperation};

        let service = semantic_vocabulary::ServiceId::new(1).unwrap();
        let mmio_read = SelectedInstructionKind::AccessorScalarAccess {
            form: AccessorScalarForm {
                write: false,
                bytes: 4,
            },
            contract: [0; 32],
            byte_offset: 0,
        };
        let mmio_write = SelectedInstructionKind::AccessorScalarAccess {
            form: AccessorScalarForm {
                write: true,
                bytes: 4,
            },
            contract: [0; 32],
            byte_offset: 4,
        };
        let port_write = SelectedInstructionKind::PortWrite {
            service,
            port: 0x3f8,
            value: 0x41,
        };
        let port_reg_read = SelectedInstructionKind::RegisterAccess {
            operation: RegisterOperation::PortRead,
        };
        let port_reg_write = SelectedInstructionKind::RegisterAccess {
            operation: RegisterOperation::PortWrite,
        };
        let fence = SelectedInstructionKind::RegisterAccess {
            operation: RegisterOperation::ProcessorHalt,
        };

        for kind in [
            mmio_read,
            mmio_write,
            port_write,
            port_reg_read,
            port_reg_write,
            fence,
            SelectedInstructionKind::AtomicFence,
        ] {
            assert_eq!(
                kind.memory_effect(),
                MemoryEffect::CallOrBarrier,
                "{kind:?} must be MemoryEffect::CallOrBarrier"
            );
            assert!(
                kind.is_call_or_barrier(),
                "{kind:?} must be is_call_or_barrier()"
            );
            assert!(
                !kind.preserves_external_loads(),
                "{kind:?} must invalidate cached external loads"
            );
            assert!(!kind.is_licm_safe(), "{kind:?} must not be LICM-hoistable");
            assert!(
                !kind.is_if_convert_pure(),
                "{kind:?} must not be if-convert pure"
            );
            assert!(
                kind.is_pure_dce_eligible().is_none(),
                "{kind:?} must not be DCE-eligible"
            );
        }

        for kind in [
            mmio_read,
            mmio_write,
            port_write,
            port_reg_read,
            port_reg_write,
            fence,
        ] {
            assert!(kind.may_trap(), "{kind:?} must report may_trap()");
        }

        assert!(
            MachineAlternativeFamily::AccessorScalarAccess(AccessorScalarForm {
                write: false,
                bytes: 4,
            })
            .is_external_effect_barrier()
        );
        assert!(
            MachineAlternativeFamily::AccessorScalarAccess(AccessorScalarForm {
                write: true,
                bytes: 8,
            })
            .is_external_effect_barrier()
        );
        assert!(MachineAlternativeFamily::PortWrite.is_external_effect_barrier());
        assert!(MachineAlternativeFamily::PortRegisterRead.is_external_effect_barrier());
        assert!(MachineAlternativeFamily::PortRegisterWrite.is_external_effect_barrier());
        assert!(MachineAlternativeFamily::MemoryFence.is_external_effect_barrier());
        assert!(MachineAlternativeFamily::AtomicFence.is_external_effect_barrier());
        assert!(!MachineAlternativeFamily::Load64.is_external_effect_barrier());
        assert!(!MachineAlternativeFamily::Store.is_external_effect_barrier());
        assert!(!MachineAlternativeFamily::CopyI64.is_external_effect_barrier());
    }
}
