use super::*;
use SelectedInstructionKind as Kind;

/// Conservative eligibility hints. A backwards numbered edge is sufficient
/// for a possible loop. The optimizer must still prove each transformation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(transparent)]
pub struct FunctionOptFlags(pub u32);
impl FunctionOptFlags {
    pub const HAS_BACKEDGE: u32 = 1 << 0;
    pub const HAS_PACKED: u32 = 1 << 1;
    pub const HAS_MEMORY_SLOT: u32 = 1 << 2;
    pub const HAS_COND_BRANCH: u32 = 1 << 3;
    pub const HAS_DIV_OR_MUL: u32 = 1 << 4;
    pub const HAS_X86_WIDE: u32 = 1 << 5;
    pub const HAS_MULTI_BLOCK: u32 = 1 << 6;
    pub const HAS_SELECT: u32 = 1 << 7;
    pub const HAS_ROTATE_CANDIDATE: u32 = 1 << 8;
    pub const HAS_BOUNDED_EXACT: u32 = 1 << 9;
    pub fn contains(self, mask: u32) -> bool {
        self.0 & mask == mask
    }
    pub(super) fn observe_block(&mut self, block: &SelectedBlock, multi: bool) {
        if multi {
            self.0 |= Self::HAS_MULTI_BLOCK;
        }
        let edges = control_flow::terminator_successors(&block.terminator);
        if edges.len() == 2 {
            self.0 |= Self::HAS_COND_BRANCH;
        }
        if edges.iter().any(|edge| edge.block.0 <= block.id.0) {
            self.0 |= Self::HAS_BACKEDGE;
        }
    }
    pub(super) fn observe(&mut self, kind: &Kind) {
        if let Some(vector) = kind.vector_metadata() {
            self.0 |= Self::HAS_PACKED;
            if matches!(
                vector.width_bits,
                VectorWidthBits::Bits256 | VectorWidthBits::Bits512
            ) {
                self.0 |= Self::HAS_X86_WIDE;
            }
        }
        if kind.slot_ref().is_some() {
            self.0 |= Self::HAS_MEMORY_SLOT;
        }
        if matches!(
            kind,
            Kind::NearestIeeeFloatArithmetic { .. }
                | Kind::ScalarFloatBinaryReg { .. }
                | Kind::ScalarFloatUnaryReg { .. }
                | Kind::ScalarFloatCompareReg { .. }
                | Kind::PackedMulF32x16
                | Kind::PackedMulF32x4Reg
                | Kind::PackedMulI16x8Reg
                | Kind::PackedMulI32x4Reg
                | Kind::PackedDivF32x4Reg
                | Kind::PackedMulF64x2Reg
                | Kind::PackedDivF64x2Reg
                | Kind::PackedMulHighI16x8Reg
                | Kind::PackedMulHighRoundScaleI16x8Reg
                | Kind::PackedMulHighRoundScaleI16x8RawReg
                | Kind::PackedMulHighU16x8Reg
                | Kind::PackedMulAddWordsToI32x4Reg
                | Kind::PackedMulAddBytesU8I8SatToI16x8Reg
                | Kind::PackedMulAddI32x4Reg
                | Kind::PackedMulSubI32x4Reg
                | Kind::PackedMulAddI16x8Reg
                | Kind::PackedMulSubI16x8Reg
                | Kind::PackedMulF32x8Reg
                | Kind::PackedMulI32x8Reg
                | Kind::PackedMulI16x16Reg
                | Kind::PackedMulHighI16x16Reg
                | Kind::PackedMulHighRoundScaleI16x16Reg
                | Kind::PackedMulHighRoundScaleI16x16RawReg
                | Kind::PackedMulAddBytesU8I8SatToI16x16Reg
                | Kind::PackedReduceFloatReg { .. }
                | Kind::MultiplyAddI64
                | Kind::ExactDivideU64 { .. }
                | Kind::ExactRemainderU64 { .. }
                | Kind::WrappingRemainderI64 { .. }
                | Kind::WrappingDivideI64 { .. }
                | Kind::ExactDivideI64 { .. }
                | Kind::ExactRemainderI64 { .. }
                | Kind::MultiplyHighU64
                | Kind::MultiplyHighI64
                | Kind::SaturatingDivide { .. }
                | Kind::SaturatingRemainder { .. }
                | Kind::SaturatingMultiply { .. }
                | Kind::TrappingInteger { .. }
                | Kind::WrappingMultiplyI64
                | Kind::ExactMultiplyI64 { .. }
                | Kind::ExactMultiplyI64Immediate { .. }
                | Kind::WrappingMultiplyI64Immediate { .. }
        ) {
            self.0 |= Self::HAS_DIV_OR_MUL;
        }
        if matches!(
            kind,
            Kind::SelectTransformedI64 { .. } | Kind::SelectI64 { .. }
        ) {
            self.0 |= Self::HAS_SELECT;
        }
        if matches!(
            kind,
            Kind::AddShiftedLeftI64 { .. }
                | Kind::ShiftedAluI64 { .. }
                | Kind::ShiftedAluI32 { .. }
                | Kind::BitwiseOrI64
                | Kind::WrappingShiftLeftI64
                | Kind::WrappingShiftRightI64
                | Kind::WrappingShiftRightU64
                | Kind::Bmi2WrappingShiftI64 { .. }
                | Kind::Bmi2ExactShiftI64 { .. }
                | Kind::ExactShiftLeftI64 { .. }
                | Kind::ExactShiftRightI64 { .. }
                | Kind::ExactShiftRightU64 { .. }
                | Kind::ShiftLeftI64Immediate { .. }
                | Kind::ShiftRightU64Immediate { .. }
                | Kind::ShiftRightI64Immediate { .. }
                | Kind::RotateRightI64Immediate { .. }
                | Kind::RotateRightI32Immediate { .. }
                | Kind::ExtractBitsU64 { .. }
                | Kind::BitwiseOrI64Immediate { .. }
        ) {
            self.0 |= Self::HAS_ROTATE_CANDIDATE;
        }
        if matches!(
            kind,
            Kind::ExactDivideU64 { .. }
                | Kind::ExactRemainderU64 { .. }
                | Kind::ExactDivideI64 { .. }
                | Kind::ExactRemainderI64 { .. }
                | Kind::Bmi2ExactShiftI64 { .. }
                | Kind::ExactShiftLeftI64 { .. }
                | Kind::ExactShiftRightI64 { .. }
                | Kind::ExactShiftRightU64 { .. }
                | Kind::ExactAddI64 { .. }
                | Kind::ExactSubtractI64 { .. }
                | Kind::ExactMultiplyI64 { .. }
                | Kind::ExactAddI64Immediate { .. }
                | Kind::ExactMultiplyI64Immediate { .. }
                | Kind::ExactSubtractI64Immediate { .. }
        ) {
            self.0 |= Self::HAS_BOUNDED_EXACT;
        }
        if matches!(
            kind,
            Kind::Vector128ToFloat64
                | Kind::VZeroUpper
                | Kind::VectorCopyBytes
                | Kind::VectorZeroBytes
        ) {
            self.0 |= Self::HAS_PACKED;
        }
        if matches!(kind, Kind::VZeroUpper) {
            self.0 |= Self::HAS_X86_WIDE;
        }
    }
    pub(crate) fn include(&mut self, block: &SelectedBlock, multi: bool) {
        self.observe_block(block, multi);
        for instruction in &block.instructions {
            self.observe(&instruction.kind);
        }
        self.observe(&control_flow::terminator_instruction(&block.terminator).kind);
    }
}
impl SelectedFunction {
    pub fn opt_flags(&self) -> FunctionOptFlags {
        self.blocks.opt_flags()
    }
}
