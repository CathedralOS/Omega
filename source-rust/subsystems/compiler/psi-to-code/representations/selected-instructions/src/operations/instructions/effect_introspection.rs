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
    /// Zero-input 128-bit zero vector (including the legacy SSE form).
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

const NONE: InstructionEffect = InstructionEffect {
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
};

macro_rules! effect_presets {
    ($( $name:ident : { $($field:ident : $value:expr),+ $(,)? } .. $base:ident; )+) => {
        $( const $name: InstructionEffect = InstructionEffect { $($field: $value,)+ ..$base }; )+
    };
}

effect_presets! {
    CALL_BARRIER: { memory: MemoryEffect::CallOrBarrier, touches_flags: true, call_or_barrier: true } .. NONE;
    CALL_BARRIER_FLOW: { control_flow: true } .. CALL_BARRIER;
    TRAP_BARRIER: { may_trap: true } .. CALL_BARRIER;
    TRAP_BARRIER_FLOW: { control_flow: true } .. TRAP_BARRIER;
    WRITE_MEM: { memory: MemoryEffect::Write } .. NONE;
    WRITE_FLOW: { control_flow: true } .. WRITE_MEM;
    WRITE_FLAGS: { touches_flags: true } .. WRITE_MEM;
    WRITE_FLAGS_BARRIER: { call_or_barrier: true } .. WRITE_FLAGS;
    READ_MEM: { memory: MemoryEffect::Read } .. NONE;
    READ_FLAGS: { touches_flags: true } .. READ_MEM;
    READ_INCOMING_FRAME: { rematerialization: RematerializationClass::IncomingFrameLoad } .. READ_MEM;
    READ_PACKED_RO: { rematerialization: RematerializationClass::ReadOnlyPackedLoad } .. READ_MEM;
    PURE_PACKED: { pure_packed_dce: true } .. NONE;
    PURE_PACKED_FLAGS: { touches_flags: true } .. PURE_PACKED;
    PURE_PACKED_LICM: { licm_hoistable: true } .. PURE_PACKED;
    PACKED_ZERO_128: { rematerialization: RematerializationClass::PackedMaterializeZero } .. PURE_PACKED_LICM;
    PACKED_ZERO_256: { rematerialization: RematerializationClass::PackedMaterializeZero256 } .. PURE_PACKED_LICM;
    PACKED_ZERO_512: { rematerialization: RematerializationClass::PackedMaterializeZero512 } .. PURE_PACKED_LICM;
    PURE_FLOAT_IMM: { rematerialization: RematerializationClass::MaterializeScalarFloatImmediate } .. PURE_PACKED_LICM;
    PURE_BROADCAST_LICM: { rematerialization: RematerializationClass::PackedBroadcastGpr } .. PURE_PACKED_LICM;
    PURE_BROADCAST_NO_LICM: { licm_hoistable: false } .. PURE_BROADCAST_LICM;
    PURE_SCALAR_LICM: { pure_scalar_dce: true, licm_hoistable: true } .. NONE;
    PURE_SCALAR_IF: { if_convert_pure: true } .. PURE_SCALAR_LICM;
    PURE_I64_IMM: { rematerialization: RematerializationClass::MaterializeI64 } .. PURE_SCALAR_IF;
    PURE_SCALAR_FLAGS_LICM: { touches_flags: true } .. PURE_SCALAR_LICM;
    PURE_SCALAR_FLAGS_IF: { if_convert_pure: true } .. PURE_SCALAR_FLAGS_LICM;
    PURE_IMAGE_ADDR: { rematerialization: RematerializationClass::ByteLiteralImageAddress } .. PURE_SCALAR_LICM;
    PURE_LOCAL_ADDR: { rematerialization: RematerializationClass::LocalFrameAddress } .. PURE_SCALAR_LICM;
    PURE_INCOMING_ADDR: { rematerialization: RematerializationClass::IncomingFrameAddress } .. PURE_SCALAR_LICM;
    LICM_IF_ONLY: { licm_hoistable: true, if_convert_pure: true } .. NONE;
    FLAGS_ONLY: { touches_flags: true } .. NONE;
    FLAGS_FLOW: { control_flow: true } .. FLAGS_ONLY;
    FLAGS_LICM_IF: { licm_hoistable: true, if_convert_pure: true } .. FLAGS_ONLY;
    PURE_FLAG_SETTER: { pure_flag_setter: true } .. FLAGS_ONLY;
    FLOW_ONLY: { control_flow: true } .. NONE;
    MAY_TRAP: { may_trap: true } .. NONE;
    MAY_TRAP_FLAGS: { touches_flags: true } .. MAY_TRAP;
}

// Single source of truth for non-slot, non-pointer, non-field-dispatched
// `SelectedInstructionKind` variants. Shared by `effect()`,
// `pointer_access()`, `scheduling_class()`, and `slot_introspection`.
macro_rules! with_plain_instruction_groups {
    ($callback:ident $(, $arg:tt)*) => {
        $callback! {
            $($arg;)*
            (TRAP_BARRIER, CallOrBarrier) => [
                AccessorScalarAccess { .. }, InstalledInterruptCpuCheck { .. },
                InstalledInterruptTablePublication { .. }, InstalledInterruptTaskCommit { .. },
                PortWrite { .. }, RegisterAccess { .. },
            ];
            (READ_FLAGS, ScalarLoad) => [
                AddMemI64 { .. }, CompareMemI64 { .. }, CompareMemI64Immediate { .. },
            ];
            (PURE_SCALAR_IF, ScalarLea) => [AddShiftedLeftI64 { .. }, AddressOffset { .. }];
            (CALL_BARRIER, CallOrBarrier) => [
                AtomicAccess { .. }, AtomicFence, CallAggregate { .. }, CallScalar { .. },
                CallUnit { .. }, NormalizedForeignCall { .. },
            ];
            (PURE_SCALAR_LICM, ScalarFpMove) => [
                BitsToFloat32, BitsToFloat64, Float32ToBits, Float64ToBits,
            ];
            (PURE_SCALAR_FLAGS_IF, ScalarAlu) => [
                BitwiseAndI64, BitwiseAndI64Immediate { .. }, BitwiseOrI64,
                BitwiseOrI64Immediate { .. }, BitwiseXorI64, BitwiseXorI64Immediate { .. },
                LzcntU64, LzcntU32, LeadingZerosNonZeroU64, LeadingZerosNonZeroU32,
                TrailingZerosNonZeroU64, TrailingZerosNonZeroU32,
                Bmi1AndnI64, Bmi1BlsrI64, Bmi1TrailingZerosU32, Bmi1TrailingZerosU64, Bmi2BzhiU64,
                CountOnesU32, CountOnesU64, ExactAddI64 { .. }, ExactAddI64Immediate { .. },
                ExactSubtractI64 { .. }, ExactSubtractI64Immediate { .. }, ExtendIntegerWord(..), LeadingZerosU32,
                LeadingZerosU64, Sse42CountOnesU32, Sse42CountOnesU64, TrailingZerosU32,
                TrailingZerosU64, WrappingAddI64, WrappingAddI64Immediate { .. },
                WrappingSubtractI64, WrappingSubtractI64Immediate { .. },
            ];
            (PURE_SCALAR_FLAGS_IF, ScalarShift) => [
                BitwiseAndI64Mask { .. }, ExtractBitsU64 { .. }, RotateRightI32Immediate { .. },
                RotateRightI64Immediate { .. }, ShiftLeftI64Immediate { .. },
                ShiftRightI64Immediate { .. }, ShiftRightU64Immediate { .. },
                WrappingShiftLeftI64, WrappingShiftRightI64, WrappingShiftRightU64,
            ];
            (PURE_SCALAR_IF, ScalarAlu) => [
                BitwiseNotI64, SignExtendI16, SignExtendI32, SignExtendI8,
                SwapBytesU32, SwapBytesU64, ZeroExtendU16, ZeroExtendU32, ZeroExtendU8,
            ];
            (LICM_IF_ONLY, ScalarShift) => [Bmi2ExactShiftI64 { .. }];
            (PURE_SCALAR_IF, ScalarShift) => [Bmi2WrappingShiftI64 { .. }];
            (FLAGS_FLOW, Branch) => [
                BranchIfNonZeroI64, BranchIfZeroI64, ConditionalBranchI64GreaterOrEqual,
                ConditionalBranchI64LessThan, ConditionalBranchNonZero,
                ConditionalBranchU64GreaterOrEqual, ConditionalBranchU64GreaterThan,
                ConditionalBranchU64LessOrEqual, ConditionalBranchU64LessThan,
                ConditionalBranchZero,
            ];
            (PURE_SCALAR_IF, ScalarMove) => [ByteViewAddress];
            (READ_FLAGS, CallOrBarrier) => [CompareByteSequences, ScanByteSequence { .. }];
            (PURE_FLAG_SETTER, ScalarAlu) => [
                CompareI64, CompareI64Immediate { .. }, CompareI64Zero,
            ];
            (PURE_FLAG_SETTER, ScalarShiftedAlu) => [
                CompareShiftedI32 { .. }, CompareShiftedI64 { .. }, TestShiftedI32 { .. },
                TestShiftedI64 { .. },
            ];
            (FLAGS_ONLY, ScalarSelect) => [
                ConditionalCompareI64 { .. }, ConditionalCompareI64Immediate { .. },
                MaterializeBooleanEqual, MaterializeBooleanI64LessOrEqual,
                MaterializeBooleanI64LessThan, MaterializeBooleanNotEqual,
                MaterializeBooleanU64LessOrEqual, MaterializeBooleanU64LessThan, SelectI64 { .. },
                SelectTransformedI64 { .. },
            ];
            (WRITE_FLAGS, CallOrBarrier) => [
                CopyBytes, VectorCopyBytes, VectorZeroBytes, ZeroBytes,
            ];
            (PURE_PACKED, ScalarFpMove) => [CopyFloat64];
            (PURE_SCALAR_IF, ScalarMove) => [CopyI64];
            (TRAP_BARRIER_FLOW, CallOrBarrier) => [Crash, HostedExitProcessI32, PrivilegedCrash];
            (MAY_TRAP_FLAGS, ScalarDiv) => [
                ExactDivideI64 { .. }, ExactDivideU64 { .. }, ExactRemainderI64 { .. },
                ExactRemainderU64 { .. }, SaturatingDivide { .. }, SaturatingRemainder { .. },
                WrappingDivideI64 { .. }, WrappingRemainderI64 { .. },
            ];
            (FLAGS_LICM_IF, ScalarMul) => [ExactMultiplyI64 { .. }];
            (PURE_SCALAR_FLAGS_IF, ScalarMul) => [
                ExactMultiplyI64Immediate { .. }, WrappingMultiplyI64,
                WrappingMultiplyI64Immediate { .. },
            ];
            (FLAGS_LICM_IF, ScalarShift) => [
                ExactShiftLeftI64 { .. }, ExactShiftRightI64 { .. }, ExactShiftRightU64 { .. },
            ];
            (PURE_PACKED_LICM, ScalarFpMove) => [Float64ToVector128, Vector128ToFloat64];
            (MAY_TRAP_FLAGS, CallOrBarrier) => [FloatResultPolicy { .. }];
            (CALL_BARRIER_FLOW, CallOrBarrier) => [InvokeNoNormal { .. }, TailCall { .. }];
            (FLOW_ONLY, Branch) => [Jump];
            (READ_MEM, ScalarLoad) => [
                Load16Indexed, Load32Indexed, Load64Indexed, Load8Indexed, LoadEncodedScalar,
                LoadIndexed { .. }, LoadPacked { .. },
            ];
            (PURE_I64_IMM, ScalarMove) => [MaterializeI64 { .. }];
            (PURE_FLOAT_IMM, ScalarFpMove) => [MaterializeScalarFloatImmediate { .. }];
            (PURE_SCALAR_IF, ScalarMadd) => [MultiplyAddI64];
            (PURE_SCALAR_FLAGS_LICM, ScalarMul) => [MultiplyHighI64, MultiplyHighU64];
            (PURE_PACKED, VecIntAlu) => [
                PackedAbsDiffI16x16Reg, PackedAbsDiffI16x8Reg, PackedAbsI16x16Reg,
                PackedAbsI16x8Reg, PackedAbsI32x4Reg, PackedAbsI32x8Reg, PackedAbsI8x16Reg,
                PackedAbsI8x32Reg, PackedAddI16x16Reg, PackedAddI16x8Reg, PackedAddI32x8Reg,
                PackedAddI64x4Reg, PackedAddU32x4Reg, PackedAddU64x2Reg, PackedAddU8x16Reg,
                PackedAddU8x32Reg, PackedAndNotU8x32Reg, PackedAndU8x32Reg, PackedAvgU16x8Reg,
                PackedAvgU8x16Reg, PackedBitAndI16x8Reg, PackedBitAndNotI16x8Reg,
                PackedBitAndNotU32x4Reg, PackedBitAndU32x4Reg, PackedBitAndU8x16Reg,
                PackedBitOrU32x4Reg, PackedBitOrU8x16Reg, PackedBitSelectI16x8Reg,
                PackedBitXorU32x4Reg, PackedBitXorU64x2Reg, PackedCmpEqI16x16Reg,
                PackedCmpEqI16x8Reg, PackedCmpEqI64x4Reg, PackedCmpEqU32x4Reg,
                PackedCmpEqU64x2Reg, PackedCmpEqU8x16Reg, PackedCmpGeU16x8Reg,
                PackedCmpGtI16x16Reg, PackedCmpGtI16x8Reg, PackedCmpGtI32x4Reg,
                PackedCmpGtI64x2Reg, PackedCmpGtI64x4Reg, PackedCmpGtI8x16Reg,
                PackedCmpGtI8x32Reg, PackedCmpGtU16x8Reg, PackedDifferenceReg { .. },
                PackedEqualU8x32Reg, PackedMaxI16x16Reg, PackedMaxI16x8Reg, PackedMaxI32x4Reg,
                PackedMaxI32x8Reg, PackedMaxI8x16Reg, PackedMaxI8x32Reg, PackedMaxU16x16Reg,
                PackedMaxU16x8Reg, PackedMaxU32x4Reg, PackedMaxU32x8Reg, PackedMaxU8x16Reg,
                PackedMaxU8x32Reg, PackedMinI16x16Reg, PackedMinI16x8Reg, PackedMinI32x4Reg,
                PackedMinI32x8Reg, PackedMinI8x16Reg, PackedMinI8x32Reg, PackedMinU16x16Reg,
                PackedMinU16x8Reg, PackedMinU32x4Reg, PackedMinU32x8Reg, PackedMinU8x16Reg,
                PackedMinU8x32Reg, PackedOrU8x32Reg, PackedSadU8x32Reg, PackedSubHalvingU16x8Reg,
                PackedSubI16x16Reg, PackedSubI16x8Reg, PackedSubI32x4Reg, PackedSubI32x8Reg,
                PackedSubI64x4Reg, PackedSubU64x2Reg, PackedSubU8x16Reg, PackedSubU8x32Reg,
                PackedXorU8x32Reg,
            ];
            (WRITE_MEM, VecIntAlu) => [
                PackedAbsDiffI16x8, PackedAbsI16x8, PackedAbsI32x4, PackedAbsI8x16,
                PackedAddI16x8, PackedAddU32x4, PackedAddU64x2, PackedAddU8x16, PackedAvgU16x8,
                PackedAvgU8x16, PackedBitAndI16x8, PackedBitAndNotI16x8, PackedBitAndNotU32x4,
                PackedBitAndU32x4, PackedBitAndU8x16, PackedBitOrU32x4, PackedBitOrU8x16,
                PackedBitXorU32x4, PackedBitXorU64x2, PackedCmpEqI16x8, PackedCmpEqU32x4,
                PackedCmpEqU64x2, PackedCmpEqU8x16, PackedCmpGtI16x8, PackedCmpGtI32x4,
                PackedCmpGtI64x2, PackedCmpGtI8x16, PackedMaxI16x8, PackedMaxI32x4,
                PackedMaxI8x16, PackedMaxU16x8, PackedMaxU32x4, PackedMaxU8x16, PackedMinI16x8,
                PackedMinI32x4, PackedMinI8x16, PackedMinU16x8, PackedMinU32x4, PackedMinU8x16,
                PackedSubI16x8, PackedSubI32x4, PackedSubU64x2, PackedSubU8x16,
            ];
            (PURE_PACKED, VecF32Alu) => [
                PackedAbsF32x4Reg, PackedAddF32x16, PackedAddF32x4Reg, PackedAddF32x8Reg,
                PackedBitSelectF32x4Reg, PackedCmpEqF32x4Reg, PackedCmpF32x8Reg { .. },
                PackedCmpLeF32x4Reg, PackedCmpLtF32x4Reg, PackedMaxF32x4Reg, PackedMaxF32x8Reg,
                PackedMinF32x4Reg, PackedMinF32x8Reg, PackedNegF32x4Reg, PackedSubF32x4Reg,
                PackedSubF32x8Reg,
            ];
            (PURE_PACKED, VecF64Alu) => [
                PackedAbsF64x2Reg, PackedAddF64x2Reg, PackedCmpEqF64x2Reg, PackedCmpLeF64x2Reg,
                PackedCmpLtF64x2Reg, PackedMaxF64x2Reg, PackedMinF64x2Reg, PackedNegF64x2Reg,
                PackedSubF64x2Reg,
            ];
            (WRITE_MEM, VecF32Alu) => [
                PackedAddF32x4, PackedBitSelectF32x4, PackedCmpEqF32x4, PackedCmpLeF32x4,
                PackedCmpLtF32x4, PackedMaxF32x4, PackedMinF32x4, PackedNegF32x4, PackedSubF32x4,
            ];
            (WRITE_MEM, VecF64Alu) => [
                PackedAddF64x2, PackedCmpEqF64x2, PackedCmpLeF64x2, PackedCmpLtF64x2,
                PackedMaxF64x2, PackedMinF64x2, PackedSubF64x2,
            ];
            (WRITE_MEM, VecCrypto) => [
                PackedAesDecryptLastRound, PackedAesDecryptRound, PackedAesEncryptLastRound,
                PackedAesEncryptRound, PackedClmulStepU64x2, PackedSha256Message1,
                PackedSha256Message2, PackedSha256Rounds2,
            ];
            (WRITE_MEM, VecShuffleInLane) => [
                PackedAlignRightBytesU8x16 { .. }, PackedConcatU8x8, PackedDeinterleave3U8x16,
                PackedDeinterleave4U8x16, PackedInterleave3U8x16, PackedInterleave4U8x16,
                PackedInterleave4U8x8, PackedShiftLeftBytesU8x16 { .. },
                PackedShiftRightBytesU8x16 { .. }, PackedShuffleGeneralI16x8 { .. },
                PackedShuffleI16x8 { .. }, PackedShuffleU32x4 { .. }, PackedTableLookup2U8x16,
                PackedTblU8x16,
            ];
            (PURE_PACKED, VecShuffleInLane) => [
                PackedAlignRightBytesU8x16Reg { .. }, PackedAlignRightBytesU8x32Reg { .. },
                PackedBlendHalvesI256Reg, PackedConcatU8x8Reg, PackedSanitizeTblIndicesU8x16Reg,
                PackedShiftLeftBytesU8x16Reg { .. }, PackedShiftRightBytesU8x16Reg { .. },
                PackedShuffleBytesU8x32Reg, PackedShuffleGeneralI16x8Reg { .. },
                PackedShuffleI16x8Reg { .. }, PackedShuffleU32x4Reg { .. }, PackedSplatF32x8Reg,
                PackedTableLookup2U8x16Reg, PackedTblU8x16RawReg, PackedTblU8x16Reg,
                PackedUnpackHighBytesU8x16Reg, PackedUnpackHighBytesU8x32Reg,
                PackedUnpackHighDoublewordsI16x16Reg, PackedUnpackHighQuadwordsI16x16Reg,
                PackedUnpackHighWordsI16x16Reg, PackedUnpackLowBytesU8x16Reg,
                PackedUnpackLowBytesU8x32Reg, PackedUnpackLowDoublewordsI16x16Reg,
                PackedUnpackLowQuadwordsI16x16Reg, PackedUnpackLowWordsI16x16Reg,
            ];
            (PURE_PACKED, VecMlaI16) => [
                PackedAvxVnniDotAddU8I8x32Reg { .. }, PackedMaddI16x16ToI32x8Reg,
                PackedMulAddBytesU8I8SatToI16x16Reg, PackedMulAddBytesU8I8SatToI16x8Reg,
                PackedMulAddI16x8Reg, PackedMulAddWordsToI32x4Reg, PackedMulSubI16x8Reg,
                PackedSdotAddI8x16ToI32x4Reg, PackedSdotAddI8x32ToI32x8Reg { .. },
                PackedUdotAddU8x16ToU32x4Reg, PackedUdotU8x16ToU32x4Reg,
                PackedUsdotAddU8I8x16ToI32x4Reg, PackedUsdotAddU8I8x32ToI32x8Reg,
                PackedUsdotAddU8I8x64ToI32x16, PackedWidenMulAddHighI16x8ToI32x4Reg,
                PackedWidenMulAddHighI32x4ToI64x2Reg, PackedWidenMulAddHighU32x4ToU64x2Reg,
                PackedWidenMulAddHighU8x16ToU16x8Reg, PackedWidenMulAddI16x4ToI32x4Reg,
                PackedWidenMulAddI32x2ToI64x2Reg, PackedWidenMulAddU32x2ToU64x2Reg,
                PackedWidenMulAddU8x8ToU16x8Reg,
            ];
            (PURE_PACKED, VecCrypto) => [PackedClmulStepU64x2Reg, PackedClmulXorU64x2Reg];
            (PURE_PACKED, VecConvert) => [
                PackedConvertF16x4ToF32x4Reg, PackedConvertF16x8ToF32x8Reg,
                PackedConvertF32x4ToF16x4Reg, PackedConvertF32x4ToI32x4SaturatingReg,
                PackedConvertF32x8ToF16x8Reg, PackedConvertF32x8ToI32x8SaturatingReg,
                PackedConvertI32x4ToF32x4Reg, PackedConvertI32x8ToF32x8Reg,
            ];
            (WRITE_MEM, VecConvert) => [
                PackedConvertF32x4ToI32x4Saturating, PackedConvertI32x4ToF32x4,
            ];
            (PURE_PACKED, VecCopy) => [PackedCopy128Reg, PackedCopy256Reg, PackedCopy512Reg];
            (READ_MEM, VecLoad) => [
                PackedDeinterleave3U8x16MemToRegs, PackedDeinterleave4U8x16MemToRegs,
                PackedLoad128Indexed { .. }, PackedLoad256Indexed { .. },
                PackedLoad32ScaledIndexed { .. }, PackedLoad32ZeroExtendIndexed,
                PackedLoad64ZeroExtendIndexed { .. }, PackedLoadI16x4ZeroExtend,
            ];
            (WRITE_MEM, VecFpDiv) => [
                PackedDivF32x4, PackedDivF64x2, PackedSqrtF32x4, PackedSqrtF64x2,
            ];
            (PURE_PACKED, VecFpDiv) => [
                PackedDivF32x4Reg, PackedDivF64x2Reg, PackedSqrtF32x4Reg, PackedSqrtF64x2Reg,
            ];
            (PURE_PACKED, VecLaneExtractReg) => [
                PackedExtract256Of512Reg { .. }, PackedExtractHigh128Of256Reg,
                PackedExtractLow128Of256Reg,
            ];
            (PURE_PACKED, VecFpFma) => [
                PackedFmaF32x16, PackedFmaF32x4Reg, PackedFmaF32x8Reg, PackedFmaF64x2Reg,
            ];
            (WRITE_MEM, VecFpFma) => [PackedFmaF32x4, PackedFmaF64x2];
            (PURE_PACKED_LICM, VecGprTransfer) => [
                PackedFromGpr64Pair, PackedFromGpr64ZeroExtend, PackedHighToGpr64,
                PackedLaneToGpr { .. }, PackedMovemaskU32x4Reg, PackedMovemaskU64x2Reg,
                PackedMovemaskU8x16Reg, PackedMovemaskU8x32Reg, PackedToGpr64,
            ];
            (PURE_PACKED, VecReduce) => [
                PackedHsumF32x8ToF32Reg, PackedReduceFloatReg { .. }, PackedReduceIntReg { .. },
            ];
            (PURE_PACKED, VecLaneInsertReg) => [
                PackedInsertHigh128Of256Reg, PackedInsertHigh256Of512Reg,
            ];
            (WRITE_MEM, VecStore) => [
                PackedInterleave3U8x16RegsToMem, PackedInterleave4U8x16RegsToMem,
                PackedInterleave4U8x8RegsToMem, PackedStore128Indexed { .. },
                PackedStore256Indexed { .. }, PackedStore32Indexed, PackedStore64Indexed { .. },
            ];
            (PACKED_ZERO_128, VecZero) => [PackedMaterializeZero, PackedSseMaterializeZero];
            (PACKED_ZERO_256, VecZero) => [PackedMaterializeZero256];
            (PACKED_ZERO_512, VecZero) => [PackedMaterializeZero512];
            (WRITE_MEM, VecGprTransfer) => [
                PackedMovemaskU32x4, PackedMovemaskU64x2, PackedMovemaskU8x16,
            ];
            (WRITE_MEM, VecMlaI16) => [
                PackedMulAddBytesU8I8SatToI16x8, PackedMulAddWordsToI32x4,
                PackedSdotAddI8x16ToI32x4, PackedUdotAddU8x16ToU32x4, PackedUdotU8x16ToU32x4,
                PackedUsdotAddU8I8x16ToI32x4,
            ];
            (PURE_PACKED, VecMlaI32) => [PackedMulAddI32x4Reg, PackedMulSubI32x4Reg];
            (PURE_PACKED, VecF32Mul) => [PackedMulF32x16, PackedMulF32x4Reg, PackedMulF32x8Reg];
            (WRITE_MEM, VecF32Mul) => [PackedMulF32x4];
            (WRITE_MEM, VecF64Mul) => [PackedMulF64x2];
            (PURE_PACKED, VecF64Mul) => [PackedMulF64x2Reg];
            (PURE_PACKED, VecMulI16) => [
                PackedMulHighI16x16Reg, PackedMulHighI16x8Reg,
                PackedMulHighRoundScaleI16x16RawReg, PackedMulHighRoundScaleI16x16Reg,
                PackedMulHighRoundScaleI16x8RawReg, PackedMulHighRoundScaleI16x8Reg,
                PackedMulHighU16x8Reg, PackedMulI16x16Reg, PackedMulI16x8Reg,
                PackedWidenMulHighI16x8ToI32x4Reg, PackedWidenMulHighI32x4ToI64x2Reg,
                PackedWidenMulHighU32x4ToU64x2Reg, PackedWidenMulHighU8x16ToU16x8Reg,
                PackedWidenMulI16x4ToI32x4Reg, PackedWidenMulI32x2ToI64x2Reg,
                PackedWidenMulU32x2ToU64x2Reg, PackedWidenMulU8x8ToU16x8Reg,
            ];
            (WRITE_MEM, VecMulI16) => [
                PackedMulHighI16x8, PackedMulHighRoundScaleI16x8, PackedMulHighU16x8,
                PackedMulI16x8,
            ];
            (WRITE_MEM, VecMulI32) => [PackedMulI32x4];
            (PURE_PACKED, VecMulI32) => [PackedMulI32x4Reg, PackedMulI32x8Reg];
            (PURE_PACKED, VecNarrow) => [
                PackedNarrowI16x16ToU8x32Reg, PackedNarrowI16x8ToU8x8SaturatingReg,
                PackedNarrowI32x4ToI16x4SaturatingReg, PackedNarrowI32x4ToI16x4WrappingReg,
                PackedNarrowPairI16x8ToU8x16SaturatingReg,
                PackedNarrowPairInLanesI16x16ToU8x32Reg, PackedPackI32x4PairToI16x8SaturatingReg,
                PackedPackI32x8ToI16x16Reg, PackedPackInLanesI32x8ToI16x16Reg,
                PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { .. },
                PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. },
                PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. },
                PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. },
                PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. },
                PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. },
            ];
            (WRITE_MEM, VecNarrow) => [
                PackedNarrowI16x8ToU8x4Saturating, PackedNarrowI16x8ToU8x8Saturating,
                PackedNarrowI32x4ToI16x4Saturating, PackedNarrowPairI16x8ToU8x16Saturating,
                PackedPackI32x4PairToI16x8Saturating,
            ];
            (PURE_PACKED, VecPermuteCrossLane) => [
                PackedPermute2x128I16x16Reg { .. }, PackedPermuteVarI32x8Reg,
            ];
            (WRITE_MEM, VecShift) => [
                PackedRoundingShiftRightArithmeticI32x4 { .. }, PackedShiftLeftI16x8 { .. },
                PackedShiftLeftU32x4 { .. }, PackedShiftLeftU64x2 { .. },
                PackedShiftRightArithmeticI16x8 { .. }, PackedShiftRightArithmeticI32x4 { .. },
                PackedShiftRightLogicalI16x8 { .. }, PackedShiftRightLogicalU32x4 { .. },
                PackedShiftRightLogicalU64x2 { .. },
            ];
            (PURE_PACKED, VecShift) => [
                PackedRoundingShiftRightArithmeticI32x4Reg { .. }, PackedShiftLanesI16x8Reg,
                PackedShiftLanesU16x8Reg, PackedShiftLeftI16x8Reg { .. },
                PackedShiftLeftU32x4Reg { .. }, PackedShiftLeftU64x2Reg { .. },
                PackedShiftLeftUniformI16x8Reg, PackedShiftRightArithmeticI16x8Reg { .. },
                PackedShiftRightArithmeticI32x4Reg { .. }, PackedShiftRightLogicalI16x8Reg { .. },
                PackedShiftRightLogicalU32x4Reg { .. }, PackedShiftRightLogicalU64x2Reg { .. },
                PackedSllI16x16Reg { .. }, PackedSllI32x8Reg { .. }, PackedSraI16x16Reg { .. },
                PackedSraI32x8Reg { .. }, PackedSrlI16x16Reg { .. }, PackedSrlI32x8Reg { .. },
                PackedVexShiftLeftU32x4Reg { .. }, PackedVexShiftLeftUniformI16x8Reg,
                PackedVexShiftRightArithmeticI32x4Reg { .. },
            ];
            (PURE_PACKED, VecSatAlu) => [
                PackedSaturatingAddI16x16Reg, PackedSaturatingAddI16x8Reg,
                PackedSaturatingAddI8x16Reg, PackedSaturatingAddI8x32Reg,
                PackedSaturatingAddU16x16Reg, PackedSaturatingAddU16x8Reg,
                PackedSaturatingAddU8x16Reg, PackedSaturatingAddU8x32Reg,
                PackedSaturatingSubI16x16Reg, PackedSaturatingSubI16x8Reg,
                PackedSaturatingSubI8x16Reg, PackedSaturatingSubI8x32Reg,
                PackedSaturatingSubU16x16Reg, PackedSaturatingSubU16x8Reg,
                PackedSaturatingSubU8x16Reg, PackedSaturatingSubU8x32Reg,
            ];
            (WRITE_MEM, VecSatAlu) => [
                PackedSaturatingAddI16x8, PackedSaturatingAddI8x16, PackedSaturatingAddU16x8,
                PackedSaturatingAddU8x16, PackedSaturatingSubI16x8, PackedSaturatingSubI8x16,
                PackedSaturatingSubU16x8, PackedSaturatingSubU8x16,
            ];
            (WRITE_MEM, VecWidenHigh) => [
                PackedWidenAddHighU8x16ToI16x8, PackedWidenHighI16x8ToI32x4,
            ];
            (PURE_PACKED, VecWidenHigh) => [
                PackedWidenAddHighU8x16ToI16x8Reg, PackedWidenHighI16x8ToI32x4Reg,
                PackedWidenHighInLanesU8x32Reg, PackedWidenHighU8x16ToI16x8Reg,
            ];
            (WRITE_MEM, VecWiden) => [
                PackedWidenAddLowU8x16ToI16x8, PackedWidenAddU8x8ToI16x8,
                PackedWidenDupU8x4ToI16x8, PackedWidenI16x4ToI32x4, PackedWidenLowI16x8ToI32x4,
                PackedWidenU8x4ToI16x8, PackedWidenU8x8ToI16x8,
            ];
            (PURE_PACKED, VecWiden) => [
                PackedWidenAddU8x8ToI16x8Reg, PackedWidenDupU8x4ToI16x8Reg,
                PackedWidenI16x4ToI32x4Reg, PackedWidenI16x8ToI32x8Reg,
                PackedWidenLowI16x8ToI32x4Reg, PackedWidenLowInLanesU8x32Reg,
                PackedWidenU8x16ToI16x16Reg, PackedWidenU8x32ToI16x32Reg,
                PackedWidenU8x8ToI16x8Reg, PackedWidenU8x8ToI32x8Reg,
            ];
            (WRITE_FLOW, Branch) => [ReturnAggregate { .. }, ReturnScalar, ReturnUnit];
            (FLAGS_ONLY, ScalarAlu) => [SaturatingAdd { .. }, SaturatingSubtract { .. }];
            (FLAGS_ONLY, ScalarMul) => [SaturatingMultiply { .. }];
            (PURE_FLAG_SETTER, ScalarFpAlu) => [ScalarFloatCompareFlags { .. }];
            (PURE_SCALAR_FLAGS_IF, ScalarShiftedAlu) => [
                ShiftedAluI32 { .. }, ShiftedAluI64 { .. },
            ];
            (WRITE_MEM, ScalarStore) => [
                StoreEncodedScalar, StoreIndexed { .. }, StorePacked { .. },
            ];
            (MAY_TRAP_FLAGS, CallOrBarrier) => [TrappingInteger { .. }];
            (NONE, CallOrBarrier) => [VZeroUpper];
            (PURE_PACKED, VecTernlog) => [
                Vpternlogd128 { .. }, Vpternlogd256 { .. }, Vpternlogd512 { .. },
            ];
        }
    };
}
pub(crate) use with_plain_instruction_groups;

macro_rules! expand_plain_patterns {
    ($( ($eff:ident, $sched:ident) => [ $( $variant:ident $({ $($br:tt)* })? $(( $($tp:tt)* ))? ),+ $(,)? ]; )+) => {
        $( $( SelectedInstructionKind::$variant $({ $($br)* })? $(( $($tp)* ))? )|+ )|+
    };
}
pub(crate) use expand_plain_patterns;

macro_rules! plain_instruction_patterns {
    () => {
        with_plain_instruction_groups!(expand_plain_patterns)
            | SelectedInstructionKind::ImageAddress { .. }
            | SelectedInstructionKind::NearestIeeeFloatArithmetic { .. }
            | SelectedInstructionKind::PackedBroadcastGpr { .. }
            | SelectedInstructionKind::PackedBroadcastGpr256 { .. }
            | SelectedInstructionKind::PackedBroadcastGpr512 { .. }
            | SelectedInstructionKind::PackedIntegerBinary512 { .. }
            | SelectedInstructionKind::PackedIntegerUnary512 { .. }
            | SelectedInstructionKind::PackedSseBinary128Reg { .. }
            | SelectedInstructionKind::PackedSseUnary128Reg { .. }
            | SelectedInstructionKind::ScalarFloatBinaryReg { .. }
            | SelectedInstructionKind::ScalarFloatCompareReg { .. }
            | SelectedInstructionKind::ScalarFloatUnaryReg { .. }
            | SelectedInstructionKind::StreamingCopy
    };
}
pub(crate) use plain_instruction_patterns;

macro_rules! pointer_instruction_patterns {
    () => {
        SelectedInstructionKind::Load8 { .. }
            | SelectedInstructionKind::Load16 { .. }
            | SelectedInstructionKind::Load32 { .. }
            | SelectedInstructionKind::Load64 { .. }
            | SelectedInstructionKind::Load64Pair { .. }
            | SelectedInstructionKind::PackedLoadInteger512 { .. }
            | SelectedInstructionKind::PackedStoreInteger512 { .. }
            | SelectedInstructionKind::PackedLoad512 { .. }
            | SelectedInstructionKind::PackedLoad256 { .. }
            | SelectedInstructionKind::PackedBroadcastLoad64To256 { .. }
            | SelectedInstructionKind::PackedBroadcastLoad128To256 { .. }
            | SelectedInstructionKind::PackedLoad128Pair { .. }
            | SelectedInstructionKind::PackedLoad128 { .. }
            | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
            | SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
            | SelectedInstructionKind::Store { .. }
            | SelectedInstructionKind::Store64Pair { .. }
            | SelectedInstructionKind::PackedStore512 { .. }
            | SelectedInstructionKind::PackedStore256 { .. }
            | SelectedInstructionKind::PackedStore128Pair { .. }
            | SelectedInstructionKind::PackedStore128 { .. }
            | SelectedInstructionKind::PackedStore128Streaming { .. }
            | SelectedInstructionKind::PackedStore64 { .. }
            | SelectedInstructionKind::PackedStore32 { .. }
    };
}
pub(crate) use pointer_instruction_patterns;

macro_rules! match_plain_effect {
    ($value:expr; $($extra:tt)*) => {
        with_plain_instruction_groups!(match_plain_effect_inner, $value, { $($extra)* })
    };
}
macro_rules! match_plain_effect_inner {
    ($value:expr; { $($extra:tt)* }; $( ($eff:ident, $sched:ident) => [ $( $variant:ident $({ $($br:tt)* })? $(( $($tp:tt)* ))? ),+ $(,)? ]; )+) => {
        match $value {
            $($extra)*
            $( $( SelectedInstructionKind::$variant $({ $($br)* })? $(( $($tp)* ))? => $eff, )+ )+
        }
    };
}

impl SelectedInstructionKind {
    /// Exhaustive static effect summary for this instruction kind.
    ///
    /// Matched exhaustively with no wildcard arm so adding a new instruction kind
    /// requires classifying its effects at compile time.
    pub const fn effect(&self) -> InstructionEffect {
        use crate::{FrameStorageSlotId, LocalStorageSlotId, SelectedImageAddressReference};
        match_plain_effect! {
            *self;
            // Special plain variants with field-dependent effect or scheduling class.
            Self::StreamingCopy => WRITE_FLAGS_BARRIER,
            Self::PackedBroadcastGpr { .. } | Self::PackedBroadcastGpr256 { .. } => PURE_BROADCAST_LICM,
            Self::PackedBroadcastGpr512 { .. } => PURE_BROADCAST_NO_LICM,
            // Directed rounding can save MXCSR through temporary stack memory.
            // A trapping conversion must retain its crash site even if its result dies.
            Self::NearestIeeeFloatArithmetic { form }
            | Self::ScalarFloatBinaryReg { form }
            | Self::ScalarFloatUnaryReg { form }
            | Self::ScalarFloatCompareReg { form } => {
                if form.operation.rounding_direction().is_some() {
                    TRAP_BARRIER
                } else if crate::ieee_float_arithmetic_is_trapping(form) {
                    MAY_TRAP_FLAGS
                } else if matches!(self, Self::ScalarFloatUnaryReg { .. }) {
                    PURE_PACKED
                } else {
                    PURE_PACKED_FLAGS
                }
            }
            Self::FloatResultPolicy { form } if !form.can_trap() => PURE_PACKED_FLAGS,
            // x86 can lower a zero immediate to a flag-clobbering XOR.
            Self::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Signed(0)
                    | semantic_vocabulary::IntegerValue::Unsigned(0),
            } => InstructionEffect { touches_flags: true, ..PURE_I64_IMM },
            Self::PackedIntegerBinary512 { .. }
            | Self::PackedIntegerUnary512 { .. }
            | Self::PackedSseBinary128Reg { .. }
            | Self::PackedSseUnary128Reg { .. } => PURE_PACKED,
            Self::ImageAddress {
                reference:
                    SelectedImageAddressReference::ByteLiteral { .. }
                    | SelectedImageAddressReference::InlinedByteLiteral { .. },
            } => PURE_IMAGE_ADDR,
            Self::ImageAddress { .. } => NONE,
            // Slot-bearing variants (22).
            Self::HostedWriteByteI32 { .. }
            | Self::SaveFloatingControl { .. }
            | Self::RestoreFloatingControl { .. } => CALL_BARRIER,
            Self::Load8Frame { slot: FrameStorageSlotId::Incoming { .. }, .. }
            | Self::Load16Frame { slot: FrameStorageSlotId::Incoming { .. }, .. }
            | Self::Load32Frame { slot: FrameStorageSlotId::Incoming { .. }, .. }
            | Self::Load64Frame { slot: FrameStorageSlotId::Incoming { .. }, .. }
            | Self::LoadFloat64Frame { slot: FrameStorageSlotId::Incoming { .. }, .. } => {
                READ_INCOMING_FRAME
            }
            Self::Load8Frame { .. }
            | Self::Load16Frame { .. }
            | Self::Load32Frame { .. }
            | Self::Load64Frame { .. }
            | Self::PackedLoad256Frame { .. }
            | Self::PackedLoad512Frame { .. }
            | Self::PackedLoad128Frame { .. }
            | Self::PackedLoad128FramePair { .. }
            | Self::LoadFloat64Frame { .. } => READ_MEM,
            Self::Store64 { .. }
            | Self::Store8Frame { .. }
            | Self::Store16Frame { .. }
            | Self::Store32Frame { .. }
            | Self::PackedStore256Frame { .. }
            | Self::PackedStore512Frame { .. }
            | Self::PackedStore128Frame { .. }
            | Self::PackedStore128FramePair { .. }
            | Self::StoreFloat64Frame { .. } => WRITE_MEM,
            Self::FrameAddress { slot: FrameStorageSlotId::Local(slot), .. }
                if !matches!(slot, LocalStorageSlotId::Spill { .. }) => PURE_LOCAL_ADDR,
            Self::FrameAddress { slot: FrameStorageSlotId::Incoming { .. }, .. } => PURE_INCOMING_ADDR,
            Self::FrameAddress { .. } => PURE_SCALAR_LICM,
            // Pointer-access variants (24).
            Self::PackedLoad128 { .. }
            | Self::PackedLoad256 { .. }
            | Self::PackedLoad512 { .. } => READ_PACKED_RO,
            Self::PackedLoad64ZeroExtend { .. }
            | Self::PackedLoad32ZeroExtend { .. }
            | Self::PackedLoad128Pair { .. }
            | Self::PackedLoadInteger512 { .. }
            | Self::PackedBroadcastLoad64To256 { .. }
            | Self::PackedBroadcastLoad128To256 { .. }
            | Self::Load64 { .. }
            | Self::Load64Pair { .. }
            | Self::Load8 { .. }
            | Self::Load16 { .. }
            | Self::Load32 { .. } => READ_MEM,
            Self::PackedStore128 { .. }
            | Self::PackedStore128Streaming { .. }
            | Self::PackedStore64 { .. }
            | Self::PackedStore32 { .. }
            | Self::PackedStore128Pair { .. }
            | Self::PackedStore512 { .. }
            | Self::PackedStoreInteger512 { .. }
            | Self::PackedStore256 { .. }
            | Self::Store { .. }
            | Self::Store64Pair { .. } => WRITE_MEM,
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
            plain_instruction_patterns!()
            | super::slot_introspection::slot_instruction_patterns!() => None,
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
