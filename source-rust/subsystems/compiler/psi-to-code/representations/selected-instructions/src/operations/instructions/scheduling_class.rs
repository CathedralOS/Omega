#![deny(clippy::wildcard_enum_match_arm)]

// Exhaustive hardware execution/scheduling class for every `SelectedInstructionKind`.
//
// Each selected instruction declares its microarchitectural execution class once here so
// downstream cost models (`selected-instruction-analyses::simd_cost::MicroarchModel`),
// AEGraph DP extraction (`01_select`), and post-allocation latency/port scheduling
// (`03_emit`) share one single-source-of-truth classification. Adding a new opcode variant
// to `SelectedInstructionKind` fails to compile until its scheduling class is assigned.

use super::{
    IeeeFloatArithmeticOperation, IeeeFloatBinaryOperation, IntegerBinary512, IntegerUnary512,
    SelectedInstructionKind, SseIntegerOp, SseUnaryOp,
};

/// Hardware execution/scheduling class indexed into a `MicroarchModel` schedule table.
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum InstructionSchedulingClass {
    /// Zero-cost register zeroing idioms (`xor r, r`).
    ZeroIdiom = 0,
    /// Scalar GPR move / constant materialization (`mov r, r`, `mov r, imm`, `movz`/`movn`).
    ScalarMove,
    /// Simple scalar integer ALU (`add`, `sub`, `and`, `or`, `xor`, `not`, `cmp`, `test`, `zext`, `sext`, `bmi1/2`).
    ScalarAlu,
    /// Scalar address calculation / 3-operand LEA (`lea r, [base + idx*scale]`, `add Xd, Xn, Xm, lsl #k`).
    ScalarLea,
    /// Scalar integer shift / rotate / bitfield extract (`shl`, `shr`, `sar`, `ror`, `ubfm`, `shlx`).
    ScalarShift,
    /// Scalar shifted-operand ALU (AArch64 `add/sub/and/orr/eor Xd, Xn, Xm, shift #k`).
    ScalarShiftedAlu,
    /// Scalar conditional select / boolean materialization (`cmovcc`, `setcc`, `csel`, `ccmp`).
    ScalarSelect,
    /// Scalar integer multiply (`imul`, `mul`, `mulh`).
    ScalarMul,
    /// Scalar integer multiply-add (`madd`, `msub`).
    ScalarMadd,
    /// Scalar integer divide / remainder (`idiv`, `div`, `sdiv`, `udiv`).
    ScalarDiv,
    /// Scalar load from memory or frame slot.
    ScalarLoad,
    /// Scalar store to memory or frame slot.
    ScalarStore,
    /// Scalar floating-point move / bitcast / immediate materialization.
    ScalarFpMove,
    /// Scalar floating-point add / sub / min / max / compare / convert.
    ScalarFpAlu,
    /// Scalar floating-point multiply.
    ScalarFpMul,
    /// Scalar floating-point fused multiply-add.
    ScalarFpFma,
    /// Scalar floating-point divide / sqrt.
    ScalarFpDiv,
    /// Vector register zeroing (`vpxor`, `movi #0`).
    VecZero,
    /// Vector register-to-register copy (`vmovdqa`, `mov v.16b`).
    VecCopy,
    /// Vector integer ALU / bitwise / compare / abs / min / max / avg (`vpadd`, `vpsub`, `vpand`, `vpmin`, `vpmax`, `vpcmp`).
    VecIntAlu,
    /// Vector saturating integer add / sub (`vpaddsw`, `vpaddusb`, `sqadd`, `uqsub`).
    VecSatAlu,
    /// Vector integer shift (`vpsraw`, `vpslld`, `vpsrlq`, `sshr`, `shl`).
    VecShift,
    /// Vector 16-bit integer multiply (`vpmullw`, `vpmulhw`, `vpmulhrsw`, `mul.8h`, `sqrdmulh`).
    VecMulI16,
    /// Vector 32-bit integer multiply (`vpmulld`, `mul.4s`).
    VecMulI32,
    /// Vector 16-bit integer multiply-add / dot-product (`vpmaddubsw`, `vpmaddwd`, `mla.8h`, `udot`, `sdot`).
    VecMlaI16,
    /// Vector 32-bit integer multiply-add (`mla.4s`, `vpmulld + vpaddd`).
    VecMlaI32,
    /// Vector 32-bit floating-point ALU (`vaddps`, `vsubps`, `vminps`, `vcmpps`, `fadd.4s`).
    VecF32Alu,
    /// Vector 64-bit floating-point ALU (`vaddpd`, `vsubpd`, `fadd.2d`).
    VecF64Alu,
    /// Vector 32-bit floating-point multiply (`vmulps`, `fmul.4s`).
    VecF32Mul,
    /// Vector 64-bit floating-point multiply (`vmulpd`, `fmul.2d`).
    VecF64Mul,
    /// Vector floating-point FMA (`vfmadd231ps`, `vfmadd231pd`, `fmla.4s`, `fmla.2d`).
    VecFpFma,
    /// Vector floating-point divide / sqrt (`vdivps`, `vsqrtps`, `fdiv`, `fsqrt`).
    VecFpDiv,
    /// Vector floating-point / integer conversion (`vcvtdq2ps`, `vcvtps2dq`, `scvtf`, `fcvtzs`, `fcvt`).
    VecConvert,
    /// Vector narrowing / pack (`vpackuswb`, `vpackssdw`, `sqxtn`, `uqxtn`).
    VecNarrow,
    /// Vector widening (low lanes) (`vpmovzxbw`, `vpmovsxwd`, `uxtl`, `sxtl`).
    VecWiden,
    /// Vector widening (high lanes: unpack-high + widen on x86, `uxtl2`/`sxtl2` on AArch64).
    VecWidenHigh,
    /// Vector in-lane shuffle / unpack / align / table-lookup (`vpshufb`, `vpunpck*`, `vpalignr`, `vpshufd`, `tbl`, `uzp`, `trn`).
    VecShuffleInLane,
    /// Vector cross-128-bit-lane permute (`vpermq`, `vpermd`, `vperm2i128`, `vperm2f128`).
    VecPermuteCrossLane,
    /// Vector 128-bit/256-bit lane insert from register (`vinserti128`, `vinserti64x4`).
    VecLaneInsertReg,
    /// Vector 128-bit lane insert from memory (`vinserti128 ymm, ymm, m128, 1`).
    VecLaneInsertMem,
    /// Vector 128-bit/256-bit lane extract to register (`vextracti128`, `vextracti64x4`).
    VecLaneExtractReg,
    /// Vector 128-bit lane extract to memory (`vextracti128 m128, ymm, 1`).
    VecLaneExtractMem,
    /// Vector ternary logic (`vpternlogd`).
    VecTernlog,
    /// Vector crypto / carryless multiply (`aesenc`, `sha256*`, `pclmulqdq`, `pmull`).
    VecCrypto,
    /// Vector-to-GPR or GPR-to-vector transfer / movemask / broadcast (`vmovq`, `vpmovmskb`, `vpbroadcast*`, `dup`, `umov`).
    VecGprTransfer,
    /// Vector horizontal reduction (`addv`, `maxv`, `faddp` tree).
    VecReduce,
    /// Vector load from memory or frame slot (`vmovdqu`, `ldr q`, `ldp q`).
    VecLoad,
    /// Vector store to memory or frame slot (`vmovdqu`, `str q`, `stp q`).
    VecStore,
    /// Branch / jump / return control-flow instruction.
    Branch,
    /// Call / barrier / atomic / bulk memory / trap / privileged / pseudo-op.
    CallOrBarrier,
}

impl InstructionSchedulingClass {
    pub const COUNT: usize = 50;

    pub const ALL: [Self; Self::COUNT] = [
        Self::ZeroIdiom,
        Self::ScalarMove,
        Self::ScalarAlu,
        Self::ScalarLea,
        Self::ScalarShift,
        Self::ScalarShiftedAlu,
        Self::ScalarSelect,
        Self::ScalarMul,
        Self::ScalarMadd,
        Self::ScalarDiv,
        Self::ScalarLoad,
        Self::ScalarStore,
        Self::ScalarFpMove,
        Self::ScalarFpAlu,
        Self::ScalarFpMul,
        Self::ScalarFpFma,
        Self::ScalarFpDiv,
        Self::VecZero,
        Self::VecCopy,
        Self::VecIntAlu,
        Self::VecSatAlu,
        Self::VecShift,
        Self::VecMulI16,
        Self::VecMulI32,
        Self::VecMlaI16,
        Self::VecMlaI32,
        Self::VecF32Alu,
        Self::VecF64Alu,
        Self::VecF32Mul,
        Self::VecF64Mul,
        Self::VecFpFma,
        Self::VecFpDiv,
        Self::VecConvert,
        Self::VecNarrow,
        Self::VecWiden,
        Self::VecWidenHigh,
        Self::VecShuffleInLane,
        Self::VecPermuteCrossLane,
        Self::VecLaneInsertReg,
        Self::VecLaneInsertMem,
        Self::VecLaneExtractReg,
        Self::VecLaneExtractMem,
        Self::VecTernlog,
        Self::VecCrypto,
        Self::VecGprTransfer,
        Self::VecReduce,
        Self::VecLoad,
        Self::VecStore,
        Self::Branch,
        Self::CallOrBarrier,
    ];

    #[inline]
    pub const fn index(self) -> usize {
        self as usize
    }
}

const fn classify_ieee_float_operation(
    operation: IeeeFloatArithmeticOperation,
) -> InstructionSchedulingClass {
    match operation {
        IeeeFloatArithmeticOperation::DirectedBinary { operation, .. } => match operation {
            IeeeFloatBinaryOperation::Add | IeeeFloatBinaryOperation::Subtract => {
                InstructionSchedulingClass::ScalarFpAlu
            }
            IeeeFloatBinaryOperation::Multiply => InstructionSchedulingClass::ScalarFpMul,
            IeeeFloatBinaryOperation::Divide => InstructionSchedulingClass::ScalarFpDiv,
        },
        IeeeFloatArithmeticOperation::DirectedSquareRoot { .. }
        | IeeeFloatArithmeticOperation::Divide
        | IeeeFloatArithmeticOperation::SquareRoot => InstructionSchedulingClass::ScalarFpDiv,
        IeeeFloatArithmeticOperation::DirectedFusedMultiplyAdd { .. }
        | IeeeFloatArithmeticOperation::FusedMultiplyAdd => InstructionSchedulingClass::ScalarFpFma,
        IeeeFloatArithmeticOperation::Multiply | IeeeFloatArithmeticOperation::MultiplyThenAdd => {
            InstructionSchedulingClass::ScalarFpMul
        }
        IeeeFloatArithmeticOperation::Add
        | IeeeFloatArithmeticOperation::Subtract
        | IeeeFloatArithmeticOperation::Minimum
        | IeeeFloatArithmeticOperation::Maximum
        | IeeeFloatArithmeticOperation::Negate
        | IeeeFloatArithmeticOperation::ConvertFormat
        | IeeeFloatArithmeticOperation::FromInteger(_)
        | IeeeFloatArithmeticOperation::TruncateToInteger { .. }
        | IeeeFloatArithmeticOperation::IsNan
        | IeeeFloatArithmeticOperation::IsInfinite
        | IeeeFloatArithmeticOperation::IsFinite
        | IeeeFloatArithmeticOperation::IsNormal
        | IeeeFloatArithmeticOperation::IsSubnormal
        | IeeeFloatArithmeticOperation::Classify
        | IeeeFloatArithmeticOperation::Compare(_) => InstructionSchedulingClass::ScalarFpAlu,
    }
}

const fn classify_integer_binary_512(operation: IntegerBinary512) -> InstructionSchedulingClass {
    match operation {
        IntegerBinary512::AddByte
        | IntegerBinary512::SubByte
        | IntegerBinary512::AddWord
        | IntegerBinary512::SubWord
        | IntegerBinary512::AddDword
        | IntegerBinary512::SubDword
        | IntegerBinary512::AddQword
        | IntegerBinary512::SubQword
        | IntegerBinary512::MinUnsignedWord
        | IntegerBinary512::MaxUnsignedWord
        | IntegerBinary512::MinSignedByte
        | IntegerBinary512::MaxSignedByte
        | IntegerBinary512::MinUnsignedByte
        | IntegerBinary512::MaxUnsignedByte
        | IntegerBinary512::AverageUnsignedByte
        | IntegerBinary512::MinSignedWord
        | IntegerBinary512::MaxSignedWord
        | IntegerBinary512::MinSignedDword
        | IntegerBinary512::MaxSignedDword
        | IntegerBinary512::And
        | IntegerBinary512::AndNot
        | IntegerBinary512::Or
        | IntegerBinary512::Xor
        | IntegerBinary512::CmpEqByte
        | IntegerBinary512::CmpGtSignedByte
        | IntegerBinary512::CmpEqWord
        | IntegerBinary512::CmpGtSignedWord
        | IntegerBinary512::CmpEqDword
        | IntegerBinary512::CmpGtSignedDword
        | IntegerBinary512::CmpEqQword
        | IntegerBinary512::CmpGtSignedQword => InstructionSchedulingClass::VecIntAlu,
        IntegerBinary512::AddUnsignedWordSaturating
        | IntegerBinary512::SubUnsignedWordSaturating
        | IntegerBinary512::AddSignedByteSaturating
        | IntegerBinary512::SubSignedByteSaturating
        | IntegerBinary512::AddUnsignedByteSaturating
        | IntegerBinary512::SubUnsignedByteSaturating
        | IntegerBinary512::AddSignedWordSaturating
        | IntegerBinary512::SubSignedWordSaturating => InstructionSchedulingClass::VecSatAlu,
        IntegerBinary512::MulLowWord | IntegerBinary512::MulHighRoundScaleWord => {
            InstructionSchedulingClass::VecMulI16
        }
        IntegerBinary512::MulLowDword => InstructionSchedulingClass::VecMulI32,
        IntegerBinary512::MulAddWords | IntegerBinary512::MulAddBytesSaturating => {
            InstructionSchedulingClass::VecMlaI16
        }
        IntegerBinary512::PackUnsignedBytes | IntegerBinary512::PackSignedWords => {
            InstructionSchedulingClass::VecNarrow
        }
    }
}

const fn classify_integer_unary_512(operation: IntegerUnary512) -> InstructionSchedulingClass {
    match operation {
        IntegerUnary512::AbsByte | IntegerUnary512::AbsWord | IntegerUnary512::AbsDword => {
            InstructionSchedulingClass::VecIntAlu
        }
        IntegerUnary512::LeftWord(_)
        | IntegerUnary512::RightWord(_)
        | IntegerUnary512::RightArithmeticWord(_)
        | IntegerUnary512::LeftDword(_)
        | IntegerUnary512::RightDword(_)
        | IntegerUnary512::RightArithmeticDword(_) => InstructionSchedulingClass::VecShift,
    }
}

const fn classify_sse_integer_op(operation: SseIntegerOp) -> InstructionSchedulingClass {
    match operation {
        SseIntegerOp::AddBytesUnsignedSaturating
        | SseIntegerOp::SubBytesUnsignedSaturating
        | SseIntegerOp::AddWordsSignedSaturating
        | SseIntegerOp::SubWordsSignedSaturating => InstructionSchedulingClass::VecSatAlu,
        SseIntegerOp::AddBytes
        | SseIntegerOp::SubBytes
        | SseIntegerOp::AddWords
        | SseIntegerOp::SubWords
        | SseIntegerOp::AddDoublewords
        | SseIntegerOp::SubDoublewords
        | SseIntegerOp::And
        | SseIntegerOp::Or
        | SseIntegerOp::Xor
        | SseIntegerOp::SadUnsignedBytes
        | SseIntegerOp::MinBytesUnsigned
        | SseIntegerOp::MaxBytesUnsigned
        | SseIntegerOp::MinWordsSigned
        | SseIntegerOp::MaxWordsSigned
        | SseIntegerOp::MinWordsUnsigned
        | SseIntegerOp::MaxWordsUnsigned
        | SseIntegerOp::MinDoublewordsSigned
        | SseIntegerOp::MaxDoublewordsSigned
        | SseIntegerOp::MinDoublewordsUnsigned
        | SseIntegerOp::MaxDoublewordsUnsigned => InstructionSchedulingClass::VecIntAlu,
        SseIntegerOp::MulLowWords => InstructionSchedulingClass::VecMulI16,
        SseIntegerOp::MulLowDoublewords => InstructionSchedulingClass::VecMulI32,
        SseIntegerOp::AddFloat32 | SseIntegerOp::SubFloat32 => {
            InstructionSchedulingClass::VecF32Alu
        }
        SseIntegerOp::MulFloat32 => InstructionSchedulingClass::VecF32Mul,
        SseIntegerOp::UnpackLowQuadwords => InstructionSchedulingClass::VecShuffleInLane,
    }
}

const fn classify_sse_unary_op(operation: SseUnaryOp) -> InstructionSchedulingClass {
    match operation {
        SseUnaryOp::SplatFloat32 => InstructionSchedulingClass::VecShuffleInLane,
        SseUnaryOp::AbsWords | SseUnaryOp::AbsDoublewords => InstructionSchedulingClass::VecIntAlu,
        SseUnaryOp::SignExtendWordsToDoublewords
        | SseUnaryOp::ZeroExtendBytesToWords
        | SseUnaryOp::ZeroExtendBytesToDoublewords => InstructionSchedulingClass::VecWiden,
    }
}

impl SelectedInstructionKind {
    /// Exhaustive hardware execution/scheduling class for this selected instruction.
    pub const fn scheduling_class(self) -> InstructionSchedulingClass {
        use InstructionSchedulingClass as Class;
        match self {
            // Calls, barriers, traps, atomics, privileged ops, and bulk memory loops.
            Self::InvokeNoNormal { .. }
            | Self::TailCall { .. }
            | Self::CallUnit { .. }
            | Self::CallScalar { .. }
            | Self::CallAggregate { .. }
            | Self::NormalizedForeignCall { .. }
            | Self::RegisterAccess { .. }
            | Self::InstalledInterruptCpuCheck { .. }
            | Self::InstalledInterruptTaskCommit { .. }
            | Self::InstalledInterruptTablePublication { .. }
            | Self::PortWrite { .. }
            | Self::AccessorScalarAccess { .. }
            | Self::AtomicFence
            | Self::AtomicAccess { .. }
            | Self::Crash
            | Self::PrivilegedCrash
            | Self::HostedExitProcessI32
            | Self::HostedWriteByteI32 { .. }
            | Self::VZeroUpper
            | Self::CopyBytes
            | Self::VectorCopyBytes
            | Self::StreamingCopy
            | Self::ZeroBytes
            | Self::VectorZeroBytes
            | Self::ScanByteSequence { .. }
            | Self::CompareByteSequences
            | Self::SaveFloatingControl { .. }
            | Self::RestoreFloatingControl { .. }
            | Self::TrappingInteger { .. }
            | Self::FloatResultPolicy { .. } => Class::CallOrBarrier,

            // Control-flow terminators.
            Self::ConditionalBranchNonZero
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
            | Self::ReturnUnit => Class::Branch,

            // Scalar floating-point operations.
            Self::NearestIeeeFloatArithmetic { form }
            | Self::ScalarFloatBinaryReg { form }
            | Self::ScalarFloatUnaryReg { form }
            | Self::ScalarFloatCompareReg { form } => classify_ieee_float_operation(form.operation),
            Self::ScalarFloatCompareFlags { .. } => Class::ScalarFpAlu,
            Self::CopyFloat64
            | Self::Float64ToVector128
            | Self::Vector128ToFloat64
            | Self::MaterializeScalarFloatImmediate { .. }
            | Self::Float32ToBits
            | Self::Float64ToBits
            | Self::BitsToFloat32
            | Self::BitsToFloat64 => Class::ScalarFpMove,

            // Scalar loads and stores.
            Self::LoadEncodedScalar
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
            | Self::LoadFloat64Frame { .. }
            | Self::CompareMemI64 { .. }
            | Self::CompareMemI64Immediate { .. }
            | Self::AddMemI64 { .. } => Class::ScalarLoad,
            Self::StoreEncodedScalar
            | Self::StorePacked { .. }
            | Self::Store { .. }
            | Self::StoreIndexed { .. }
            | Self::Store64Pair { .. }
            | Self::Store64 { .. }
            | Self::Store8Frame { .. }
            | Self::Store16Frame { .. }
            | Self::Store32Frame { .. }
            | Self::StoreFloat64Frame { .. } => Class::ScalarStore,

            // Scalar moves, address calculation, and constants.
            Self::CopyI64
            | Self::MaterializeI64 { .. }
            | Self::ImageAddress { .. }
            | Self::ByteViewAddress => Class::ScalarMove,
            Self::AddressOffset { .. }
            | Self::FrameAddress { .. }
            | Self::AddShiftedLeftI64 { .. } => Class::ScalarLea,

            // Scalar ALU, shifts, selects, multiplies, and divides.
            Self::CompareI64Zero
            | Self::CompareI64
            | Self::CompareI64Immediate { .. }
            | Self::WrappingAddI64
            | Self::WrappingSubtractI64
            | Self::ExactAddI64 { .. }
            | Self::ExactSubtractI64 { .. }
            | Self::ExactAddI64Immediate { .. }
            | Self::ExactSubtractI64Immediate { .. }
            | Self::WrappingSubtractI64Immediate { .. }
            | Self::WrappingAddI64Immediate { .. }
            | Self::SaturatingAdd { .. }
            | Self::SaturatingSubtract { .. }
            | Self::Bmi1AndnI64
            | Self::Bmi1BlsrI64
            | Self::Bmi2BzhiU64
            | Self::BitwiseAndI64
            | Self::BitwiseOrI64
            | Self::BitwiseXorI64
            | Self::BitwiseNotI64
            | Self::BitwiseAndI64Immediate { .. }
            | Self::BitwiseOrI64Immediate { .. }
            | Self::BitwiseXorI64Immediate { .. }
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
            | Self::ZeroExtendU8
            | Self::ZeroExtendU16
            | Self::ZeroExtendU32
            | Self::ExtendIntegerWord(_)
            | Self::SignExtendI8
            | Self::SignExtendI16
            | Self::SignExtendI32 => Class::ScalarAlu,
            Self::ShiftedAluI64 { .. }
            | Self::ShiftedAluI32 { .. }
            | Self::CompareShiftedI64 { .. }
            | Self::CompareShiftedI32 { .. }
            | Self::TestShiftedI64 { .. }
            | Self::TestShiftedI32 { .. } => Class::ScalarShiftedAlu,
            Self::WrappingShiftLeftI64
            | Self::WrappingShiftRightI64
            | Self::WrappingShiftRightU64
            | Self::Bmi2WrappingShiftI64 { .. }
            | Self::Bmi2ExactShiftI64 { .. }
            | Self::ExactShiftLeftI64 { .. }
            | Self::ExactShiftRightI64 { .. }
            | Self::ExactShiftRightU64 { .. }
            | Self::ShiftLeftI64Immediate { .. }
            | Self::ShiftRightU64Immediate { .. }
            | Self::ShiftRightI64Immediate { .. }
            | Self::RotateRightI64Immediate { .. }
            | Self::RotateRightI32Immediate { .. }
            | Self::BitwiseAndI64Mask { .. }
            | Self::ExtractBitsU64 { .. } => Class::ScalarShift,
            Self::ConditionalCompareI64 { .. }
            | Self::ConditionalCompareI64Immediate { .. }
            | Self::MaterializeBooleanEqual
            | Self::MaterializeBooleanNotEqual
            | Self::MaterializeBooleanU64LessThan
            | Self::MaterializeBooleanI64LessThan
            | Self::MaterializeBooleanU64LessOrEqual
            | Self::MaterializeBooleanI64LessOrEqual
            | Self::SelectTransformedI64 { .. }
            | Self::SelectI64 { .. } => Class::ScalarSelect,
            Self::WrappingMultiplyI64
            | Self::ExactMultiplyI64 { .. }
            | Self::ExactMultiplyI64Immediate { .. }
            | Self::WrappingMultiplyI64Immediate { .. }
            | Self::MultiplyHighU64
            | Self::MultiplyHighI64
            | Self::SaturatingMultiply { .. } => Class::ScalarMul,
            Self::MultiplyAddI64 => Class::ScalarMadd,
            Self::ExactDivideU64 { .. }
            | Self::ExactRemainderU64 { .. }
            | Self::WrappingRemainderI64 { .. }
            | Self::WrappingDivideI64 { .. }
            | Self::ExactDivideI64 { .. }
            | Self::ExactRemainderI64 { .. }
            | Self::SaturatingDivide { .. }
            | Self::SaturatingRemainder { .. } => Class::ScalarDiv,

            // Vector zero and copy.
            Self::PackedMaterializeZero
            | Self::PackedMaterializeZero256
            | Self::PackedMaterializeZero512
            | Self::PackedSseMaterializeZero => Class::VecZero,
            Self::PackedCopy128Reg | Self::PackedCopy256Reg | Self::PackedCopy512Reg => {
                Class::VecCopy
            }

            // Vector loads and stores.
            Self::PackedLoadI16x4ZeroExtend
            | Self::PackedLoad128 { .. }
            | Self::PackedLoad64ZeroExtend { .. }
            | Self::PackedLoad32ZeroExtend { .. }
            | Self::PackedLoad32ZeroExtendIndexed
            | Self::PackedLoad32ScaledIndexed { .. }
            | Self::PackedLoad64ZeroExtendIndexed { .. }
            | Self::PackedLoad128Indexed { .. }
            | Self::PackedLoad256Indexed { .. }
            | Self::PackedLoad128Pair { .. }
            | Self::PackedLoadInteger512 { .. }
            | Self::PackedLoad512 { .. }
            | Self::PackedLoad256 { .. }
            | Self::PackedBroadcastLoad64To256 { .. }
            | Self::PackedBroadcastLoad128To256 { .. }
            | Self::PackedLoad256Frame { .. }
            | Self::PackedLoad512Frame { .. }
            | Self::PackedLoad128Frame { .. }
            | Self::PackedLoad128FramePair { .. }
            | Self::PackedDeinterleave3U8x16MemToRegs
            | Self::PackedDeinterleave4U8x16MemToRegs => Class::VecLoad,
            Self::PackedStore128 { .. }
            | Self::PackedStore128Streaming { .. }
            | Self::PackedStore64 { .. }
            | Self::PackedStore32 { .. }
            | Self::PackedStore32Indexed
            | Self::PackedStore128Indexed { .. }
            | Self::PackedStore256Indexed { .. }
            | Self::PackedStore64Indexed { .. }
            | Self::PackedStore128Pair { .. }
            | Self::PackedStoreInteger512 { .. }
            | Self::PackedStore512 { .. }
            | Self::PackedStore256 { .. }
            | Self::PackedStore256Frame { .. }
            | Self::PackedStore512Frame { .. }
            | Self::PackedStore128Frame { .. }
            | Self::PackedStore128FramePair { .. }
            | Self::PackedInterleave3U8x16RegsToMem
            | Self::PackedInterleave4U8x16RegsToMem
            | Self::PackedInterleave4U8x8RegsToMem => Class::VecStore,

            // Vector integer ALU / bitwise / min / max / abs / compare / avg.
            Self::PackedIntegerBinary512 { operation } => classify_integer_binary_512(operation),
            Self::PackedIntegerUnary512 { operation } => classify_integer_unary_512(operation),
            Self::PackedSseBinary128Reg { operation } => classify_sse_integer_op(operation),
            Self::PackedSseUnary128Reg { operation } => classify_sse_unary_op(operation),
            Self::PackedAddI16x8
            | Self::PackedSubI16x8
            | Self::PackedAddU8x16
            | Self::PackedMinI16x8
            | Self::PackedCmpGtI16x8
            | Self::PackedBitAndI16x8
            | Self::PackedBitAndNotI16x8
            | Self::PackedAddU32x4
            | Self::PackedBitXorU64x2
            | Self::PackedAbsDiffI16x8
            | Self::PackedBitOrU8x16
            | Self::PackedSubI32x4
            | Self::PackedCmpEqU8x16
            | Self::PackedCmpGtI8x16
            | Self::PackedBitAndU8x16
            | Self::PackedBitAndU32x4
            | Self::PackedBitAndNotU32x4
            | Self::PackedBitXorU32x4
            | Self::PackedBitOrU32x4
            | Self::PackedSubU8x16
            | Self::PackedMinU8x16
            | Self::PackedMaxU8x16
            | Self::PackedCmpEqU32x4
            | Self::PackedCmpGtI32x4
            | Self::PackedAddU64x2
            | Self::PackedSubU64x2
            | Self::PackedMaxI16x8
            | Self::PackedCmpEqI16x8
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
            | Self::PackedCmpEqU64x2
            | Self::PackedCmpGtI64x2
            | Self::PackedAbsI16x8
            | Self::PackedAbsI8x16
            | Self::PackedAbsI32x4
            | Self::PackedAddI16x8Reg
            | Self::PackedSubI16x8Reg
            | Self::PackedAddU8x16Reg
            | Self::PackedMinI16x8Reg
            | Self::PackedCmpGtI16x8Reg
            | Self::PackedBitAndI16x8Reg
            | Self::PackedBitAndNotI16x8Reg
            | Self::PackedAddU32x4Reg
            | Self::PackedBitXorU64x2Reg
            | Self::PackedAbsDiffI16x8Reg
            | Self::PackedDifferenceReg { .. }
            | Self::PackedBitSelectI16x8Reg
            | Self::PackedBitOrU8x16Reg
            | Self::PackedSubI32x4Reg
            | Self::PackedCmpEqU8x16Reg
            | Self::PackedCmpGtI8x16Reg
            | Self::PackedBitAndU8x16Reg
            | Self::PackedBitAndU32x4Reg
            | Self::PackedBitAndNotU32x4Reg
            | Self::PackedBitXorU32x4Reg
            | Self::PackedBitOrU32x4Reg
            | Self::PackedSubU8x16Reg
            | Self::PackedMinU8x16Reg
            | Self::PackedMaxU8x16Reg
            | Self::PackedCmpEqU32x4Reg
            | Self::PackedCmpGtI32x4Reg
            | Self::PackedAddU64x2Reg
            | Self::PackedSubU64x2Reg
            | Self::PackedMaxI16x8Reg
            | Self::PackedCmpEqI16x8Reg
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
            | Self::PackedCmpEqU64x2Reg
            | Self::PackedCmpGtI64x2Reg
            | Self::PackedAbsI16x8Reg
            | Self::PackedAbsI8x16Reg
            | Self::PackedAbsI32x4Reg
            | Self::PackedAddI16x16Reg
            | Self::PackedSubI16x16Reg
            | Self::PackedAddI32x8Reg
            | Self::PackedSubI32x8Reg
            | Self::PackedMinI32x8Reg
            | Self::PackedMaxI32x8Reg
            | Self::PackedMinI16x16Reg
            | Self::PackedMaxI16x16Reg
            | Self::PackedCmpGtI16x16Reg
            | Self::PackedAndNotU8x32Reg
            | Self::PackedAbsDiffI16x16Reg
            | Self::PackedAddU8x32Reg
            | Self::PackedSubU8x32Reg
            | Self::PackedXorU8x32Reg
            | Self::PackedAndU8x32Reg
            | Self::PackedOrU8x32Reg
            | Self::PackedCmpEqI16x16Reg
            | Self::PackedAddI64x4Reg
            | Self::PackedSubI64x4Reg
            | Self::PackedCmpEqI64x4Reg
            | Self::PackedCmpGtI64x4Reg
            | Self::PackedMinI8x32Reg
            | Self::PackedMaxI8x32Reg
            | Self::PackedCmpGtI8x32Reg
            | Self::PackedMinU8x32Reg
            | Self::PackedMaxU8x32Reg
            | Self::PackedEqualU8x32Reg
            | Self::PackedCmpGeU16x8Reg
            | Self::PackedCmpGtU16x8Reg
            | Self::PackedSubHalvingU16x8Reg
            | Self::PackedSadU8x32Reg
            | Self::PackedAbsI8x32Reg
            | Self::PackedAbsI16x16Reg
            | Self::PackedAbsI32x8Reg
            | Self::PackedMinU16x16Reg
            | Self::PackedMaxU16x16Reg
            | Self::PackedMinU32x8Reg
            | Self::PackedMaxU32x8Reg => Class::VecIntAlu,

            // Vector saturating integer arithmetic.
            Self::PackedSaturatingAddU8x16
            | Self::PackedSaturatingSubU8x16
            | Self::PackedSaturatingAddI8x16
            | Self::PackedSaturatingSubI8x16
            | Self::PackedSaturatingAddI16x8
            | Self::PackedSaturatingSubI16x8
            | Self::PackedSaturatingAddU16x8
            | Self::PackedSaturatingSubU16x8
            | Self::PackedSaturatingAddU8x16Reg
            | Self::PackedSaturatingSubU8x16Reg
            | Self::PackedSaturatingAddI8x16Reg
            | Self::PackedSaturatingSubI8x16Reg
            | Self::PackedSaturatingAddI16x8Reg
            | Self::PackedSaturatingSubI16x8Reg
            | Self::PackedSaturatingAddU16x8Reg
            | Self::PackedSaturatingSubU16x8Reg
            | Self::PackedSaturatingAddU8x32Reg
            | Self::PackedSaturatingSubU8x32Reg
            | Self::PackedSaturatingAddI16x16Reg
            | Self::PackedSaturatingSubI16x16Reg
            | Self::PackedSaturatingAddI8x32Reg
            | Self::PackedSaturatingSubI8x32Reg
            | Self::PackedSaturatingAddU16x16Reg
            | Self::PackedSaturatingSubU16x16Reg => Class::VecSatAlu,

            // Vector shifts.
            Self::PackedShiftRightArithmeticI16x8 { .. }
            | Self::PackedShiftRightArithmeticI32x4 { .. }
            | Self::PackedRoundingShiftRightArithmeticI32x4 { .. }
            | Self::PackedShiftLeftU32x4 { .. }
            | Self::PackedShiftRightLogicalU32x4 { .. }
            | Self::PackedShiftLeftI16x8 { .. }
            | Self::PackedShiftRightLogicalI16x8 { .. }
            | Self::PackedShiftLeftU64x2 { .. }
            | Self::PackedShiftRightLogicalU64x2 { .. }
            | Self::PackedShiftRightArithmeticI16x8Reg { .. }
            | Self::PackedShiftRightArithmeticI32x4Reg { .. }
            | Self::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
            | Self::PackedVexShiftLeftU32x4Reg { .. }
            | Self::PackedVexShiftRightArithmeticI32x4Reg { .. }
            | Self::PackedShiftLeftU32x4Reg { .. }
            | Self::PackedShiftRightLogicalU32x4Reg { .. }
            | Self::PackedShiftLeftI16x8Reg { .. }
            | Self::PackedShiftRightLogicalI16x8Reg { .. }
            | Self::PackedShiftLeftU64x2Reg { .. }
            | Self::PackedShiftRightLogicalU64x2Reg { .. }
            | Self::PackedSraI16x16Reg { .. }
            | Self::PackedSraI32x8Reg { .. }
            | Self::PackedSllI32x8Reg { .. }
            | Self::PackedSrlI32x8Reg { .. }
            | Self::PackedSllI16x16Reg { .. }
            | Self::PackedSrlI16x16Reg { .. }
            | Self::PackedShiftLanesI16x8Reg
            | Self::PackedShiftLanesU16x8Reg
            | Self::PackedShiftLeftUniformI16x8Reg
            | Self::PackedVexShiftLeftUniformI16x8Reg => Class::VecShift,

            // Vector integer multiplies and multiply-accumulates / dot-products.
            Self::PackedMulI16x8
            | Self::PackedMulHighI16x8
            | Self::PackedMulHighRoundScaleI16x8
            | Self::PackedMulHighU16x8
            | Self::PackedMulI16x8Reg
            | Self::PackedMulHighI16x8Reg
            | Self::PackedMulHighRoundScaleI16x8Reg
            | Self::PackedMulHighRoundScaleI16x8RawReg
            | Self::PackedMulHighU16x8Reg
            | Self::PackedMulI16x16Reg
            | Self::PackedMulHighI16x16Reg
            | Self::PackedMulHighRoundScaleI16x16Reg
            | Self::PackedMulHighRoundScaleI16x16RawReg
            | Self::PackedWidenMulU8x8ToU16x8Reg
            | Self::PackedWidenMulHighU8x16ToU16x8Reg
            | Self::PackedWidenMulI16x4ToI32x4Reg
            | Self::PackedWidenMulI32x2ToI64x2Reg
            | Self::PackedWidenMulHighI32x4ToI64x2Reg
            | Self::PackedWidenMulU32x2ToU64x2Reg
            | Self::PackedWidenMulHighU32x4ToU64x2Reg
            | Self::PackedWidenMulHighI16x8ToI32x4Reg => Class::VecMulI16,
            Self::PackedMulI32x4 | Self::PackedMulI32x4Reg | Self::PackedMulI32x8Reg => {
                Class::VecMulI32
            }
            Self::PackedUdotU8x16ToU32x4
            | Self::PackedUsdotAddU8I8x64ToI32x16
            | Self::PackedMulAddWordsToI32x4
            | Self::PackedMulAddBytesU8I8SatToI16x8
            | Self::PackedUdotAddU8x16ToU32x4
            | Self::PackedSdotAddI8x16ToI32x4
            | Self::PackedUsdotAddU8I8x16ToI32x4
            | Self::PackedUdotU8x16ToU32x4Reg
            | Self::PackedMulAddWordsToI32x4Reg
            | Self::PackedMulAddBytesU8I8SatToI16x8Reg
            | Self::PackedMulAddI16x8Reg
            | Self::PackedMulSubI16x8Reg
            | Self::PackedSdotAddI8x32ToI32x8Reg { .. }
            | Self::PackedUsdotAddU8I8x32ToI32x8Reg
            | Self::PackedAvxVnniDotAddU8I8x32Reg { .. }
            | Self::PackedMaddI16x16ToI32x8Reg
            | Self::PackedMulAddBytesU8I8SatToI16x16Reg
            | Self::PackedWidenMulAddU8x8ToU16x8Reg
            | Self::PackedWidenMulAddHighU8x16ToU16x8Reg
            | Self::PackedWidenMulAddI16x4ToI32x4Reg
            | Self::PackedWidenMulAddI32x2ToI64x2Reg
            | Self::PackedWidenMulAddHighI32x4ToI64x2Reg
            | Self::PackedWidenMulAddU32x2ToU64x2Reg
            | Self::PackedWidenMulAddHighU32x4ToU64x2Reg
            | Self::PackedWidenMulAddHighI16x8ToI32x4Reg
            | Self::PackedUdotAddU8x16ToU32x4Reg
            | Self::PackedSdotAddI8x16ToI32x4Reg
            | Self::PackedUsdotAddU8I8x16ToI32x4Reg => Class::VecMlaI16,
            Self::PackedMulAddI32x4Reg => Class::VecMlaI32,
            Self::PackedMulSubI32x4Reg => Class::VecMlaI32,

            // Vector floating-point operations.
            Self::PackedAddF32x4
            | Self::PackedAddF32x16
            | Self::PackedSubF32x4
            | Self::PackedMinF32x4
            | Self::PackedMaxF32x4
            | Self::PackedNegF32x4
            | Self::PackedBitSelectF32x4
            | Self::PackedCmpEqF32x4
            | Self::PackedCmpLtF32x4
            | Self::PackedCmpLeF32x4
            | Self::PackedAddF32x4Reg
            | Self::PackedSubF32x4Reg
            | Self::PackedMinF32x4Reg
            | Self::PackedMaxF32x4Reg
            | Self::PackedNegF32x4Reg
            | Self::PackedBitSelectF32x4Reg
            | Self::PackedCmpEqF32x4Reg
            | Self::PackedCmpLtF32x4Reg
            | Self::PackedCmpLeF32x4Reg
            | Self::PackedAddF32x8Reg
            | Self::PackedSubF32x8Reg
            | Self::PackedMinF32x8Reg
            | Self::PackedMaxF32x8Reg
            | Self::PackedCmpF32x8Reg { .. }
            | Self::PackedAbsF32x4Reg => Class::VecF32Alu,
            Self::PackedAddF64x2
            | Self::PackedSubF64x2
            | Self::PackedMinF64x2
            | Self::PackedMaxF64x2
            | Self::PackedCmpEqF64x2
            | Self::PackedCmpLtF64x2
            | Self::PackedCmpLeF64x2
            | Self::PackedAddF64x2Reg
            | Self::PackedSubF64x2Reg
            | Self::PackedMinF64x2Reg
            | Self::PackedMaxF64x2Reg
            | Self::PackedCmpEqF64x2Reg
            | Self::PackedCmpLtF64x2Reg
            | Self::PackedCmpLeF64x2Reg
            | Self::PackedAbsF64x2Reg
            | Self::PackedNegF64x2Reg => Class::VecF64Alu,
            Self::PackedMulF32x4
            | Self::PackedMulF32x16
            | Self::PackedMulF32x4Reg
            | Self::PackedMulF32x8Reg => Class::VecF32Mul,
            Self::PackedMulF64x2 | Self::PackedMulF64x2Reg => Class::VecF64Mul,
            Self::PackedFmaF32x4
            | Self::PackedFmaF32x16
            | Self::PackedFmaF64x2
            | Self::PackedFmaF32x4Reg
            | Self::PackedFmaF64x2Reg
            | Self::PackedFmaF32x8Reg => Class::VecFpFma,
            Self::PackedDivF32x4
            | Self::PackedDivF64x2
            | Self::PackedSqrtF32x4
            | Self::PackedSqrtF64x2
            | Self::PackedDivF32x4Reg
            | Self::PackedDivF64x2Reg
            | Self::PackedSqrtF32x4Reg
            | Self::PackedSqrtF64x2Reg => Class::VecFpDiv,
            Self::PackedConvertI32x4ToF32x4
            | Self::PackedConvertF32x4ToI32x4Saturating
            | Self::PackedConvertI32x4ToF32x4Reg
            | Self::PackedConvertF16x4ToF32x4Reg
            | Self::PackedConvertF32x4ToF16x4Reg
            | Self::PackedConvertF32x4ToI32x4SaturatingReg
            | Self::PackedConvertF16x8ToF32x8Reg
            | Self::PackedConvertF32x8ToF16x8Reg
            | Self::PackedConvertF32x8ToI32x8SaturatingReg
            | Self::PackedConvertI32x8ToF32x8Reg => Class::VecConvert,

            // Vector narrowing and widening.
            Self::PackedNarrowI16x8ToU8x8Saturating
            | Self::PackedNarrowI16x8ToU8x4Saturating
            | Self::PackedNarrowI32x4ToI16x4Saturating
            | Self::PackedPackI32x4PairToI16x8Saturating
            | Self::PackedNarrowPairI16x8ToU8x16Saturating
            | Self::PackedNarrowI16x8ToU8x8SaturatingReg
            | Self::PackedNarrowI32x4ToI16x4SaturatingReg
            | Self::PackedNarrowI32x4ToI16x4WrappingReg
            | Self::PackedPackI32x4PairToI16x8SaturatingReg
            | Self::PackedNarrowPairI16x8ToU8x16SaturatingReg
            | Self::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
            | Self::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. }
            | Self::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg {
                ..
            }
            | Self::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | Self::PackedPackI32x8ToI16x16Reg
            | Self::PackedNarrowI16x16ToU8x32Reg
            | Self::PackedPackInLanesI32x8ToI16x16Reg
            | Self::PackedNarrowPairInLanesI16x16ToU8x32Reg
            | Self::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. }
            | Self::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. } => {
                Class::VecNarrow
            }
            Self::PackedWidenU8x8ToI16x8
            | Self::PackedWidenU8x4ToI16x8
            | Self::PackedWidenU8x32ToI16x32Reg
            | Self::PackedWidenI16x4ToI32x4
            | Self::PackedWidenAddU8x8ToI16x8
            | Self::PackedWidenAddLowU8x16ToI16x8
            | Self::PackedWidenDupU8x4ToI16x8
            | Self::PackedWidenLowI16x8ToI32x4
            | Self::PackedWidenU8x8ToI16x8Reg
            | Self::PackedWidenI16x4ToI32x4Reg
            | Self::PackedWidenDupU8x4ToI16x8Reg
            | Self::PackedWidenLowI16x8ToI32x4Reg
            | Self::PackedWidenU8x16ToI16x16Reg
            | Self::PackedWidenI16x8ToI32x8Reg
            | Self::PackedWidenLowInLanesU8x32Reg
            | Self::PackedWidenU8x8ToI32x8Reg
            | Self::PackedWidenAddU8x8ToI16x8Reg => Class::VecWiden,
            Self::PackedWidenAddHighU8x16ToI16x8
            | Self::PackedWidenHighI16x8ToI32x4
            | Self::PackedWidenHighU8x16ToI16x8Reg
            | Self::PackedWidenHighI16x8ToI32x4Reg
            | Self::PackedWidenHighInLanesU8x32Reg
            | Self::PackedWidenAddHighU8x16ToI16x8Reg => Class::VecWidenHigh,

            // Vector shuffles, permutes, lane inserts/extracts.
            Self::PackedShuffleI16x8 { .. }
            | Self::PackedShuffleGeneralI16x8 { .. }
            | Self::PackedTableLookup2U8x16
            | Self::PackedTblU8x16
            | Self::PackedDeinterleave3U8x16
            | Self::PackedInterleave3U8x16
            | Self::PackedDeinterleave4U8x16
            | Self::PackedInterleave4U8x16
            | Self::PackedInterleave4U8x8
            | Self::PackedConcatU8x8
            | Self::PackedShiftLeftBytesU8x16 { .. }
            | Self::PackedShiftRightBytesU8x16 { .. }
            | Self::PackedAlignRightBytesU8x16 { .. }
            | Self::PackedShuffleU32x4 { .. }
            | Self::PackedShuffleI16x8Reg { .. }
            | Self::PackedTableLookup2U8x16Reg
            | Self::PackedTblU8x16Reg
            | Self::PackedSanitizeTblIndicesU8x16Reg
            | Self::PackedTblU8x16RawReg
            | Self::PackedShiftLeftBytesU8x16Reg { .. }
            | Self::PackedShiftRightBytesU8x16Reg { .. }
            | Self::PackedAlignRightBytesU8x16Reg { .. }
            | Self::PackedShuffleU32x4Reg { .. }
            | Self::PackedSplatF32x8Reg
            | Self::PackedShuffleBytesU8x32Reg
            | Self::PackedUnpackLowWordsI16x16Reg
            | Self::PackedUnpackHighWordsI16x16Reg
            | Self::PackedUnpackLowDoublewordsI16x16Reg
            | Self::PackedUnpackHighDoublewordsI16x16Reg
            | Self::PackedUnpackLowQuadwordsI16x16Reg
            | Self::PackedUnpackHighQuadwordsI16x16Reg
            | Self::PackedBlendHalvesI256Reg
            | Self::PackedAlignRightBytesU8x32Reg { .. }
            | Self::PackedUnpackLowBytesU8x32Reg
            | Self::PackedUnpackHighBytesU8x32Reg
            | Self::PackedUnpackLowBytesU8x16Reg
            | Self::PackedUnpackHighBytesU8x16Reg
            | Self::PackedConcatU8x8Reg
            | Self::PackedShuffleGeneralI16x8Reg { .. } => Class::VecShuffleInLane,
            Self::PackedPermuteVarI32x8Reg | Self::PackedPermute2x128I16x16Reg { .. } => {
                Class::VecPermuteCrossLane
            }
            Self::PackedInsertHigh256Of512Reg | Self::PackedInsertHigh128Of256Reg => {
                Class::VecLaneInsertReg
            }
            Self::PackedExtract256Of512Reg { .. }
            | Self::PackedExtractLow128Of256Reg
            | Self::PackedExtractHigh128Of256Reg => Class::VecLaneExtractReg,

            // Ternlog, crypto, GPR transfers, reductions.
            Self::Vpternlogd128 { .. }
            | Self::Vpternlogd256 { .. }
            | Self::Vpternlogd512 { .. } => Class::VecTernlog,
            Self::PackedClmulStepU64x2
            | Self::PackedAesEncryptRound
            | Self::PackedAesEncryptLastRound
            | Self::PackedAesDecryptRound
            | Self::PackedAesDecryptLastRound
            | Self::PackedSha256Message1
            | Self::PackedSha256Message2
            | Self::PackedSha256Rounds2
            | Self::PackedClmulStepU64x2Reg
            | Self::PackedClmulXorU64x2Reg => Class::VecCrypto,
            Self::PackedBroadcastGpr512 { .. }
            | Self::PackedMovemaskU8x16
            | Self::PackedMovemaskU32x4
            | Self::PackedMovemaskU64x2
            | Self::PackedFromGpr64ZeroExtend
            | Self::PackedBroadcastGpr { .. }
            | Self::PackedToGpr64
            | Self::PackedHighToGpr64
            | Self::PackedLaneToGpr { .. }
            | Self::PackedMovemaskU8x16Reg
            | Self::PackedMovemaskU8x32Reg
            | Self::PackedMovemaskU32x4Reg
            | Self::PackedMovemaskU64x2Reg
            | Self::PackedFromGpr64Pair
            | Self::PackedBroadcastGpr256 { .. } => Class::VecGprTransfer,
            Self::PackedHsumF32x8ToF32Reg
            | Self::PackedReduceIntReg { .. }
            | Self::PackedReduceFloatReg { .. } => Class::VecReduce,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scheduling_class_all_indices_are_dense_and_unique() {
        assert_eq!(
            InstructionSchedulingClass::ALL.len(),
            InstructionSchedulingClass::COUNT
        );
        for (expected, &class) in InstructionSchedulingClass::ALL.iter().enumerate() {
            assert_eq!(class.index(), expected);
        }
    }
}
