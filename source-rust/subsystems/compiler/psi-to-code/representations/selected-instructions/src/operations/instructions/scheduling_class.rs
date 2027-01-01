#![deny(clippy::wildcard_enum_match_arm)]

// Exhaustive hardware execution/scheduling class for every `SelectedInstructionKind`.
//
// Each selected instruction declares its microarchitectural execution class once here so
// downstream cost models (`selected-instruction-analyses::simd_cost::SimdProfile`),
// AEGraph DP extraction (`01_select`), and post-allocation latency/port scheduling
// (`03_emit`) share one single-source-of-truth classification. Adding a new opcode variant
// to `SelectedInstructionKind` fails to compile until its scheduling class is assigned.

use super::{
    IeeeFloatArithmeticOperation, IeeeFloatBinaryOperation, IntegerBinary512, IntegerUnary512,
    SelectedInstructionKind, SseIntegerOp, SseUnaryOp,
};

/// Hardware execution/scheduling class indexed into a `SimdProfile` schedule table.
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
    /// Folded scalar memory-operand ALU / compare / test (`add/sub/and/or/xor/cmp/test r, [mem]`, `cmp/test [mem], imm`).
    ScalarAluMem,
    /// Folded scalar memory-operand multiply (`imul r, [mem]`, `imul r, [mem], imm`).
    ScalarMulMem,
    /// Scalar read-modify-write memory ALU (`add/sub/and/or/xor [mem], r/imm`).
    ScalarRmwMem,
    /// Folded vector integer ALU / compare / abs / min / max / avg with memory operand.
    VecIntAluMem,
    /// Folded vector saturating integer add / sub with memory operand.
    VecSatAluMem,
    /// Folded vector integer shift with memory operand.
    VecShiftMem,
    /// Folded vector 16-bit integer multiply with memory operand.
    VecMulI16Mem,
    /// Folded vector 32-bit integer multiply with memory operand.
    VecMulI32Mem,
    /// Folded vector 16-bit integer multiply-add with memory operand (`vpmaddwd`, `vpmaddubsw`).
    VecMlaI16Mem,
    /// Folded vector 32-bit floating-point ALU with memory operand.
    VecF32AluMem,
    /// Folded vector 64-bit floating-point ALU with memory operand.
    VecF64AluMem,
    /// Folded vector 32-bit floating-point multiply with memory operand.
    VecF32MulMem,
    /// Folded vector 64-bit floating-point multiply with memory operand.
    VecF64MulMem,
    /// Folded vector floating-point FMA with memory operand.
    VecFpFmaMem,
    /// Folded vector floating-point divide with memory operand.
    VecFpDivMem,
    /// Folded vector floating-point / integer conversion with memory operand.
    VecConvertMem,
    /// Folded vector narrowing / pack with memory operand.
    VecNarrowMem,
    /// Folded vector widening (`vpmovzx*`, `vpmovsx*`) with memory operand.
    VecWidenMem,
    /// Folded vector in-lane shuffle / unpack / align / blend with memory operand.
    VecShuffleInLaneMem,
    /// Folded vector cross-128-bit-lane permute with memory operand.
    VecPermuteCrossLaneMem,
    /// Folded vector broadcast from memory (`vbroadcast*`, `vpbroadcast*`).
    VecBroadcastMem,
}

impl InstructionSchedulingClass {
    pub const COUNT: usize = 71;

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
        Self::ScalarAluMem,
        Self::ScalarMulMem,
        Self::ScalarRmwMem,
        Self::VecIntAluMem,
        Self::VecSatAluMem,
        Self::VecShiftMem,
        Self::VecMulI16Mem,
        Self::VecMulI32Mem,
        Self::VecMlaI16Mem,
        Self::VecF32AluMem,
        Self::VecF64AluMem,
        Self::VecF32MulMem,
        Self::VecF64MulMem,
        Self::VecFpFmaMem,
        Self::VecFpDivMem,
        Self::VecConvertMem,
        Self::VecNarrowMem,
        Self::VecWidenMem,
        Self::VecShuffleInLaneMem,
        Self::VecPermuteCrossLaneMem,
        Self::VecBroadcastMem,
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
        SseIntegerOp::UnpackLowDoublewords | SseIntegerOp::UnpackLowQuadwords => {
            InstructionSchedulingClass::VecShuffleInLane
        }
    }
}

const fn classify_sse_unary_op(operation: SseUnaryOp) -> InstructionSchedulingClass {
    match operation {
        SseUnaryOp::SplatFloat32 | SseUnaryOp::SwapQuadwords => {
            InstructionSchedulingClass::VecShuffleInLane
        }
        SseUnaryOp::AbsWords | SseUnaryOp::AbsDoublewords => InstructionSchedulingClass::VecIntAlu,
        SseUnaryOp::SignExtendWordsToDoublewords
        | SseUnaryOp::ZeroExtendBytesToWords
        | SseUnaryOp::ZeroExtendBytesToDoublewords => InstructionSchedulingClass::VecWiden,
    }
}

macro_rules! match_plain_scheduling_class {
    ($value:expr; $($extra:tt)*) => {
        super::effect_introspection::with_plain_instruction_groups!(
            match_plain_scheduling_class_inner, $value, { $($extra)* }
        )
    };
}
macro_rules! match_plain_scheduling_class_inner {
    ($value:expr; { $($extra:tt)* }; $( ($eff:ident, $sched:ident) => [ $( $variant:ident $({ $($br:tt)* })? $(( $($tp:tt)* ))? ),+ $(,)? ]; )+) => {
        match $value {
            $($extra)*
            $( $( SelectedInstructionKind::$variant $({ $($br)* })? $(( $($tp)* ))? => InstructionSchedulingClass::$sched, )+ )+
        }
    };
}

impl SelectedInstructionKind {
    /// Exhaustive hardware execution/scheduling class for this selected instruction.
    pub const fn scheduling_class(self) -> InstructionSchedulingClass {
        use InstructionSchedulingClass as Class;
        match_plain_scheduling_class! {
            self;
            // Special plain variants with field-dependent effect or scheduling class.
            Self::StreamingCopy => Class::CallOrBarrier,
            Self::ImageAddress { .. } => Class::ScalarMove,
            Self::PackedBroadcastGpr { .. }
            | Self::PackedBroadcastGpr256 { .. }
            | Self::PackedBroadcastGpr512 { .. } => Class::VecGprTransfer,
            Self::NearestIeeeFloatArithmetic { form }
            | Self::ScalarFloatBinaryReg { form }
            | Self::ScalarFloatUnaryReg { form }
            | Self::ScalarFloatCompareReg { form } => classify_ieee_float_operation(form.operation),
            Self::PackedIntegerBinary512 { operation } => classify_integer_binary_512(operation),
            Self::PackedIntegerUnary512 { operation } => classify_integer_unary_512(operation),
            Self::PackedSseBinary128Reg { operation } => classify_sse_integer_op(operation),
            Self::PackedSseUnary128Reg { operation } => classify_sse_unary_op(operation),
            // Slot-bearing variants (22).
            Self::HostedWriteByteI32 { .. }
            | Self::SaveFloatingControl { .. }
            | Self::RestoreFloatingControl { .. } => Class::CallOrBarrier,
            Self::FrameAddress { .. } => Class::ScalarLea,
            Self::Load8Frame { .. }
            | Self::Load16Frame { .. }
            | Self::Load32Frame { .. }
            | Self::Load64Frame { .. }
            | Self::LoadFloat64Frame { .. } => Class::ScalarLoad,
            Self::Store64 { .. }
            | Self::Store8Frame { .. }
            | Self::Store16Frame { .. }
            | Self::Store32Frame { .. }
            | Self::StoreFloat64Frame { .. } => Class::ScalarStore,
            Self::PackedLoad256Frame { .. }
            | Self::PackedLoad512Frame { .. }
            | Self::PackedLoad128Frame { .. }
            | Self::PackedLoad128FramePair { .. } => Class::VecLoad,
            Self::PackedStore256Frame { .. }
            | Self::PackedStore512Frame { .. }
            | Self::PackedStore128Frame { .. }
            | Self::PackedStore128FramePair { .. } => Class::VecStore,
            // Pointer-access variants (24).
            Self::Load64 { .. }
            | Self::Load64Pair { .. }
            | Self::Load8 { .. }
            | Self::Load16 { .. }
            | Self::Load32 { .. } => Class::ScalarLoad,
            Self::Store { .. } | Self::Store64Pair { .. } => Class::ScalarStore,
            Self::PackedLoad128 { .. }
            | Self::PackedLoad64ZeroExtend { .. }
            | Self::PackedLoad32ZeroExtend { .. }
            | Self::PackedLoad128Pair { .. }
            | Self::PackedLoadInteger512 { .. }
            | Self::PackedLoad512 { .. }
            | Self::PackedLoad256 { .. }
            | Self::PackedBroadcastLoad64To256 { .. }
            | Self::PackedBroadcastLoad128To256 { .. } => Class::VecLoad,
            Self::PackedStore128 { .. }
            | Self::PackedStore128Streaming { .. }
            | Self::PackedStore64 { .. }
            | Self::PackedStore32 { .. }
            | Self::PackedStore128Pair { .. }
            | Self::PackedStoreInteger512 { .. }
            | Self::PackedStore512 { .. }
            | Self::PackedStore256 { .. } => Class::VecStore,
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
