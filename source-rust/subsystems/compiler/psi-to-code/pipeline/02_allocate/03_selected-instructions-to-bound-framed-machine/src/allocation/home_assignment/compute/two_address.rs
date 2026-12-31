// CSR table of loop-depth-weighted two-address coalescing and destructive-alias
// avoidance hints for x86-64 two-address ops and AArch64 NEON destructive
// accumulator instructions.

use crate::register_mask::RegisterMask;
use register_model::RegisterViewId;
use selected_instructions::{SelectedFunction, SelectedInstructionKind, VirtualRegisterId};

use super::placement::ViableViewPool;
use super::prepared_affinities::{NO_DOMAIN, PreparedAffinities};
use super::prepared_conflicts::PreparedConflicts;

#[derive(Clone, Copy)]
struct TwoAddressHint {
    partner: VirtualRegisterId,
    partner_domain: u32,
    /// Positive for two-address coalescing preference (`dst == lhs`, or either
    /// operand for commutative ops); negative for avoiding destructive aliasing
    /// (`dst == rhs` on non-commutative x86-64 ops).
    weight: i16,
}

type RawTwoAddressEdge = (VirtualRegisterId, u32, VirtualRegisterId, u32, i16);

#[derive(Default)]
pub(crate) struct PreparedTwoAddressPreferences {
    offsets: Vec<u32>, // CSR prefix sums indexed by domain (`len == domain_count + 1` when non-empty).
    entries: Vec<TwoAddressHint>, // Signed per-domain hints: positive prefers same view, negative penalizes destructive aliasing.
    raw_edges: Vec<RawTwoAddressEdge>, // Reused scratch buffer cleared and refilled on each `reset_weighted` call.
}

impl PreparedTwoAddressPreferences {
    #[cfg(test)]
    pub(crate) fn empty() -> Self {
        Self::default()
    }

    #[cfg(test)]
    pub(crate) fn new(
        architecture: target::Architecture,
        domain_count: usize,
        domain_of: &[u32],
        selected: Option<&SelectedFunction>,
        conflicts: &PreparedConflicts,
    ) -> Self {
        Self::new_weighted(
            architecture,
            domain_count,
            domain_of,
            selected,
            conflicts,
            &[],
        )
    }

    #[cfg(test)]
    pub(crate) fn new_weighted(
        architecture: target::Architecture,
        domain_count: usize,
        domain_of: &[u32],
        selected: Option<&SelectedFunction>,
        conflicts: &PreparedConflicts,
        block_depths: &[u32],
    ) -> Self {
        let mut prepared = Self::default();
        prepared.reset_weighted(
            architecture,
            domain_count,
            domain_of,
            selected,
            conflicts,
            block_depths,
        );
        prepared
    }

    pub(crate) fn reset_weighted(
        &mut self,
        architecture: target::Architecture,
        domain_count: usize,
        domain_of: &[u32],
        selected: Option<&SelectedFunction>,
        conflicts: &PreparedConflicts,
        block_depths: &[u32],
    ) {
        self.offsets.clear();
        self.entries.clear();
        self.raw_edges.clear();
        if matches!(
            architecture,
            target::Architecture::Alpha
                | target::Architecture::Riscv64
                | target::Architecture::Wasm32
                | target::Architecture::Wasm64
        ) {
            return;
        }
        let Some(function) = selected else {
            return;
        };
        let lookup = |id: VirtualRegisterId| -> u32 {
            domain_of.get(id.0 as usize).copied().unwrap_or(NO_DOMAIN)
        };
        let raw_edges = &mut self.raw_edges;
        let mut push_edge = |first: VirtualRegisterId, second: VirtualRegisterId, weight: i16| {
            if first == second {
                return;
            }
            let first_domain = lookup(first);
            let second_domain = lookup(second);
            if first_domain == NO_DOMAIN && second_domain == NO_DOMAIN {
                return;
            }
            if first_domain != NO_DOMAIN
                && second_domain != NO_DOMAIN
                && (first_domain == second_domain
                    || conflicts.constrained(first_domain as usize, second_domain as usize))
            {
                return;
            }
            raw_edges.push((first, first_domain, second, second_domain, weight));
        };

        for block in &function.blocks {
            let depth = block_depths.get(block.id.0 as usize).copied().unwrap_or(0);
            let scale = 1i16 << depth.min(4);
            for instruction in &block.instructions {
                match architecture {
                    target::Architecture::X86_64 => {
                        match instruction.kind {
                            // `ShiftLeftI64Immediate` with `shift` in `1..=3` lowers to a
                            // 3-operand `lea` when `dst != src` (and compact `shl` when
                            // `dst == src`), so only `shift >= 4` needs a two-address tie.
                            SelectedInstructionKind::BitwiseNotI64
                            | SelectedInstructionKind::SwapBytesU64
                            | SelectedInstructionKind::SwapBytesU32
                            | SelectedInstructionKind::ShiftLeftI64Immediate { shift: 4.. }
                            | SelectedInstructionKind::ShiftRightU64Immediate { .. }
                            | SelectedInstructionKind::ShiftRightI64Immediate { .. }
                            | SelectedInstructionKind::RotateRightI64Immediate { .. }
                            | SelectedInstructionKind::RotateRightI32Immediate { .. }
                            | SelectedInstructionKind::BitwiseAndI64Mask { .. }
                            | SelectedInstructionKind::BitwiseAndI64Immediate { .. }
                            | SelectedInstructionKind::BitwiseOrI64Immediate { .. }
                            | SelectedInstructionKind::BitwiseXorI64Immediate { .. } => {
                                if let [source, destination] = instruction.operands.as_slice() {
                                    push_edge(
                                        source.virtual_register,
                                        destination.virtual_register,
                                        scale,
                                    );
                                }
                            }
                            SelectedInstructionKind::BitwiseAndI64
                            | SelectedInstructionKind::BitwiseOrI64
                            | SelectedInstructionKind::BitwiseXorI64
                            | SelectedInstructionKind::ExactMultiplyI64 { .. }
                            | SelectedInstructionKind::WrappingMultiplyI64 => {
                                if let [lhs, rhs, destination] = instruction.operands.as_slice() {
                                    push_edge(
                                        lhs.virtual_register,
                                        destination.virtual_register,
                                        scale,
                                    );
                                    if rhs.virtual_register != lhs.virtual_register {
                                        push_edge(
                                            rhs.virtual_register,
                                            destination.virtual_register,
                                            scale,
                                        );
                                    }
                                }
                            }
                            SelectedInstructionKind::ExactSubtractI64 { .. }
                            | SelectedInstructionKind::WrappingSubtractI64 => {
                                if let [lhs, rhs, destination] = instruction.operands.as_slice() {
                                    push_edge(
                                        lhs.virtual_register,
                                        destination.virtual_register,
                                        scale,
                                    );
                                    if rhs.virtual_register != lhs.virtual_register {
                                        push_edge(
                                            rhs.virtual_register,
                                            destination.virtual_register,
                                            -scale,
                                        );
                                    }
                                }
                            }
                            SelectedInstructionKind::SelectI64 { .. } => {
                                if let [when_true, when_false, destination] =
                                    instruction.operands.as_slice()
                                {
                                    push_edge(
                                        when_false.virtual_register,
                                        destination.virtual_register,
                                        2 * scale,
                                    );
                                    if when_true.virtual_register != when_false.virtual_register {
                                        push_edge(
                                            when_true.virtual_register,
                                            destination.virtual_register,
                                            2 * scale,
                                        );
                                    }
                                }
                            }
                            SelectedInstructionKind::ScalarFloatBinaryReg { .. } => {
                                if let [lhs, rhs, destination] = instruction.operands.as_slice() {
                                    push_edge(
                                        lhs.virtual_register,
                                        destination.virtual_register,
                                        scale,
                                    );
                                    if rhs.virtual_register != lhs.virtual_register {
                                        // `dst == rhs` emits a 2-`movapd` scratch swap and
                                        // blocks `lhs` from matching `dst`.
                                        push_edge(
                                            rhs.virtual_register,
                                            destination.virtual_register,
                                            -2 * scale,
                                        );
                                    }
                                }
                            }
                            SelectedInstructionKind::NearestIeeeFloatArithmetic { .. }
                            | SelectedInstructionKind::ScalarFloatUnaryReg { .. }
                            | SelectedInstructionKind::ScalarFloatCompareReg { .. }
                            | SelectedInstructionKind::CopyFloat64
                            | SelectedInstructionKind::ScalarFloatCompareFlags { .. }
                            | SelectedInstructionKind::FloatResultPolicy { .. }
                            | SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
                            | SelectedInstructionKind::AddShiftedLeftI64 { .. }
                            | SelectedInstructionKind::MultiplyAddI64
                            | SelectedInstructionKind::ShiftedAluI64 { .. }
                            | SelectedInstructionKind::ShiftedAluI32 { .. }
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
                            | SelectedInstructionKind::MultiplyHighU64
                            | SelectedInstructionKind::MultiplyHighI64
                            | SelectedInstructionKind::SaturatingAdd { .. }
                            | SelectedInstructionKind::SaturatingSubtract { .. }
                            | SelectedInstructionKind::SaturatingMultiply { .. }
                            | SelectedInstructionKind::TrappingInteger { .. }
                            | SelectedInstructionKind::WrappingAddI64
                            | SelectedInstructionKind::CopyI64
                            | SelectedInstructionKind::Bmi1AndnI64
                            | SelectedInstructionKind::Bmi1BlsrI64
                            | SelectedInstructionKind::Bmi2BzhiU64
                            | SelectedInstructionKind::LzcntU64
                            | SelectedInstructionKind::LzcntU32
                            | SelectedInstructionKind::LeadingZerosNonZeroU64
                            | SelectedInstructionKind::LeadingZerosNonZeroU32
                            | SelectedInstructionKind::TrailingZerosNonZeroU64
                            | SelectedInstructionKind::TrailingZerosNonZeroU32
                            | SelectedInstructionKind::Bmi1TrailingZerosU64
                            | SelectedInstructionKind::Bmi1TrailingZerosU32
                            | SelectedInstructionKind::TrailingZerosU64
                            | SelectedInstructionKind::TrailingZerosU32
                            | SelectedInstructionKind::LeadingZerosU64
                            | SelectedInstructionKind::LeadingZerosU32
                            | SelectedInstructionKind::CountOnesU64
                            | SelectedInstructionKind::CountOnesU32
                            | SelectedInstructionKind::Sse42CountOnesU64
                            | SelectedInstructionKind::Sse42CountOnesU32
                            | SelectedInstructionKind::WrappingShiftLeftI64
                            | SelectedInstructionKind::WrappingShiftRightI64
                            | SelectedInstructionKind::WrappingShiftRightU64
                            | SelectedInstructionKind::Bmi2WrappingShiftI64 { .. }
                            | SelectedInstructionKind::Bmi2ExactShiftI64 { .. }
                            | SelectedInstructionKind::ExactShiftLeftI64 { .. }
                            | SelectedInstructionKind::ExactShiftRightI64 { .. }
                            | SelectedInstructionKind::ExactShiftRightU64 { .. }
                            | SelectedInstructionKind::Float32ToBits
                            | SelectedInstructionKind::Float64ToBits
                            | SelectedInstructionKind::BitsToFloat32
                            | SelectedInstructionKind::BitsToFloat64
                            | SelectedInstructionKind::ExactAddI64 { .. }
                            | SelectedInstructionKind::ExactAddI64Immediate { .. }
                            | SelectedInstructionKind::ExactMultiplyI64Immediate { .. }
                            | SelectedInstructionKind::WrappingMultiplyI64Immediate { .. }
                            | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
                            | SelectedInstructionKind::WrappingSubtractI64Immediate { .. }
                            | SelectedInstructionKind::ShiftLeftI64Immediate { .. }
                            | SelectedInstructionKind::ExtractBitsU64 { .. }
                            | SelectedInstructionKind::WrappingAddI64Immediate { .. }
                            | SelectedInstructionKind::MaterializeBooleanEqual
                            | SelectedInstructionKind::MaterializeBooleanNotEqual
                            | SelectedInstructionKind::MaterializeBooleanU64LessThan
                            | SelectedInstructionKind::MaterializeBooleanI64LessThan
                            | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
                            | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
                            | SelectedInstructionKind::SelectTransformedI64 { .. }
                            | SelectedInstructionKind::SaveFloatingControl { .. }
                            | SelectedInstructionKind::RestoreFloatingControl { .. }
                            | selected_instructions::selected_instruction_family!(packed_memory)
                            | selected_instructions::selected_instruction_family!(packed_float)
                            | selected_instructions::selected_instruction_family!(
                                packed_integer_arithmetic
                            )
                            | selected_instructions::selected_instruction_family!(packed_shifts)
                            | selected_instructions::selected_instruction_family!(
                                packed_width_changes
                            )
                            | selected_instructions::selected_instruction_family!(
                                packed_permutation
                            )
                            | selected_instructions::selected_instruction_family!(packed_bitwise)
                            | selected_instructions::selected_instruction_family!(
                                packed_register
                            )
                            | selected_instructions::selected_instruction_family!(system)
                            | selected_instructions::selected_instruction_family!(byte_sequence)
                            | selected_instructions::selected_instruction_family!(frame_access)
                            | selected_instructions::selected_instruction_family!(memory)
                            | selected_instructions::selected_instruction_family!(branch)
                            | selected_instructions::selected_instruction_family!(call_return)
                            | selected_instructions::selected_instruction_family!(extension)
                            | selected_instructions::selected_instruction_family!(division) => {}
                        }
                    }
                    target::Architecture::Aarch64 => {
                        match instruction.kind {
                            // AArch64 NEON destructive-accumulator forms (`mla.8h`, `mls.8h`,
                            // `umlal.8h`, `smlal.4s`, `mla.4s`, `fmla.4s`, `fmla.2d`): matching `dst == acc`
                            // emits a single 4-byte instruction; aliasing `dst` with `a` or `b`
                            // when `dst != acc` forces two `mov.16b` copies via `v31`.
                            SelectedInstructionKind::PackedMulAddI16x8Reg
                            | SelectedInstructionKind::PackedMulSubI16x8Reg
                            | SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg
                            | SelectedInstructionKind::PackedWidenMulAddHighU8x16ToU16x8Reg
                            | SelectedInstructionKind::PackedWidenMulAddI16x4ToI32x4Reg
                            | SelectedInstructionKind::PackedWidenMulAddHighI16x8ToI32x4Reg
                            | SelectedInstructionKind::PackedWidenMulAddI32x2ToI64x2Reg
                            | SelectedInstructionKind::PackedWidenMulAddHighI32x4ToI64x2Reg
                            | SelectedInstructionKind::PackedWidenMulAddU32x2ToU64x2Reg
                            | SelectedInstructionKind::PackedWidenMulAddHighU32x4ToU64x2Reg
                            | SelectedInstructionKind::PackedUdotAddU8x16ToU32x4Reg
                            | SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg
                            | SelectedInstructionKind::PackedMulAddI32x4Reg
                            | SelectedInstructionKind::PackedMulSubI32x4Reg
                            | SelectedInstructionKind::PackedFmaF32x4Reg
                            | SelectedInstructionKind::PackedFmaF64x2Reg => {
                                if let [first, second, accumulator, destination] =
                                    instruction.operands.as_slice()
                                {
                                    push_edge(
                                        accumulator.virtual_register,
                                        destination.virtual_register,
                                        scale,
                                    );
                                    if first.virtual_register != accumulator.virtual_register {
                                        push_edge(
                                            first.virtual_register,
                                            destination.virtual_register,
                                            -2 * scale,
                                        );
                                    }
                                    if second.virtual_register != accumulator.virtual_register
                                        && second.virtual_register != first.virtual_register
                                    {
                                        push_edge(
                                            second.virtual_register,
                                            destination.virtual_register,
                                            -2 * scale,
                                        );
                                    }
                                }
                            }
                            // AArch64 NEON `bsl.16b` overwrites its mask operand in place.
                            SelectedInstructionKind::PackedBitSelectF32x4Reg
                            | SelectedInstructionKind::PackedBitSelectI16x8Reg => {
                                if let [mask, first, second, destination] =
                                    instruction.operands.as_slice()
                                {
                                    push_edge(
                                        mask.virtual_register,
                                        destination.virtual_register,
                                        scale,
                                    );
                                    if first.virtual_register != mask.virtual_register {
                                        push_edge(
                                            first.virtual_register,
                                            destination.virtual_register,
                                            -2 * scale,
                                        );
                                    }
                                    if second.virtual_register != mask.virtual_register
                                        && second.virtual_register != first.virtual_register
                                    {
                                        push_edge(
                                            second.virtual_register,
                                            destination.virtual_register,
                                            -2 * scale,
                                        );
                                    }
                                }
                            }
                            SelectedInstructionKind::PackedAesEncryptRound
                            | SelectedInstructionKind::PackedAesEncryptLastRound
                            | SelectedInstructionKind::PackedAesDecryptRound
                            | SelectedInstructionKind::PackedAesDecryptLastRound
                            | SelectedInstructionKind::PackedSha256Message1
                            | SelectedInstructionKind::PackedSha256Message2
                            | SelectedInstructionKind::PackedIntegerBinary512 { .. }
                            | SelectedInstructionKind::PackedIntegerUnary512 { .. }
                            | SelectedInstructionKind::PackedWidenU8x32ToI16x32Reg
                            | SelectedInstructionKind::PackedBroadcastGpr512 { .. }
                            | SelectedInstructionKind::PackedAddF32x16
                            | SelectedInstructionKind::PackedMulF32x16
                            | SelectedInstructionKind::PackedUsdotAddU8I8x64ToI32x16
                            | SelectedInstructionKind::Vpternlogd128 { .. }
                            | SelectedInstructionKind::Vpternlogd256 { .. }
                            | SelectedInstructionKind::Vpternlogd512 { .. }
                            | SelectedInstructionKind::PackedFmaF32x16
                            | SelectedInstructionKind::PackedSha256Rounds2
                            | SelectedInstructionKind::PackedCmpEqU8x16
                            | SelectedInstructionKind::PackedMovemaskU8x16
                            | SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4
                            | SelectedInstructionKind::PackedMaterializeZero
                            | SelectedInstructionKind::PackedFromGpr64ZeroExtend
                            | SelectedInstructionKind::PackedBroadcastGpr { .. }
                            | SelectedInstructionKind::PackedToGpr64
                            | SelectedInstructionKind::PackedHighToGpr64
                            | SelectedInstructionKind::PackedLaneToGpr { .. }
                            | SelectedInstructionKind::PackedMovemaskU8x16Reg
                            | SelectedInstructionKind::PackedMovemaskU8x32Reg
                            | SelectedInstructionKind::PackedMovemaskU32x4Reg
                            | SelectedInstructionKind::PackedMovemaskU64x2Reg
                            | SelectedInstructionKind::Float64ToVector128
                            | SelectedInstructionKind::Vector128ToFloat64
                            | SelectedInstructionKind::PackedFromGpr64Pair
                            | SelectedInstructionKind::PackedAddI16x8Reg
                            | SelectedInstructionKind::PackedSubI16x8Reg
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
                            | SelectedInstructionKind::PackedClmulProductU64x2Reg { .. }
                            | SelectedInstructionKind::PackedUnaryRoundReg { .. }
                            | SelectedInstructionKind::PackedBinaryRoundReg { .. }
                            | SelectedInstructionKind::PackedTernaryRoundReg { .. }
                            | SelectedInstructionKind::PackedClmulXorU64x2Reg
                            | SelectedInstructionKind::PackedAddF32x4Reg
                            | SelectedInstructionKind::PackedSubF32x4Reg
                            | SelectedInstructionKind::PackedMulF32x4Reg
                            | SelectedInstructionKind::PackedAbsDiffI16x8Reg
                            | SelectedInstructionKind::PackedDifferenceReg { .. }
                            | SelectedInstructionKind::PackedMulI16x8Reg
                            | SelectedInstructionKind::PackedSanitizeTblIndicesU8x16Reg
                            | SelectedInstructionKind::PackedBitOrU8x16Reg
                            | SelectedInstructionKind::PackedMulI32x4Reg
                            | SelectedInstructionKind::PackedWidenI16x4ToI32x4Reg
                            | SelectedInstructionKind::PackedNarrowI32x4ToI16x4SaturatingReg
                            | SelectedInstructionKind::PackedNarrowI32x4ToI16x4WrappingReg
                            | SelectedInstructionKind::PackedSubI32x4Reg
                            | SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg
                            | SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg
                            | SelectedInstructionKind::PackedWidenDupU8x4ToI16x8Reg
                            | SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg
                            | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg
                            | SelectedInstructionKind::PackedCmpEqU8x16Reg
                            | SelectedInstructionKind::PackedCmpGtI8x16Reg
                            | SelectedInstructionKind::PackedBitAndU8x16Reg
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
                            | SelectedInstructionKind::PackedCopy128Reg
                            | SelectedInstructionKind::VZeroUpper
                            | SelectedInstructionKind::PackedMaterializeZero256
                            | SelectedInstructionKind::PackedMaterializeZero512
                            | SelectedInstructionKind::PackedBroadcastGpr256 { .. }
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
                            | SelectedInstructionKind::PackedMinI32x8Reg
                            | SelectedInstructionKind::PackedMaxI32x8Reg
                            | SelectedInstructionKind::PackedMinI16x16Reg
                            | SelectedInstructionKind::PackedMaxI16x16Reg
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
                            | SelectedInstructionKind::PackedWidenLowInLanesU8x32Reg
                            | SelectedInstructionKind::PackedWidenHighInLanesU8x32Reg
                            | SelectedInstructionKind::PackedMulI16x16Reg
                            | SelectedInstructionKind::PackedMulHighI16x16Reg
                            | SelectedInstructionKind::PackedMulHighRoundScaleI16x16Reg
                            | SelectedInstructionKind::PackedMulHighRoundScaleI16x16RawReg
                            | SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x16Reg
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
                            | SelectedInstructionKind::PackedWidenMulI16x4ToI32x4Reg
                            | SelectedInstructionKind::PackedWidenMulHighI16x8ToI32x4Reg
                            | SelectedInstructionKind::PackedWidenMulI32x2ToI64x2Reg
                            | SelectedInstructionKind::PackedWidenMulHighI32x4ToI64x2Reg
                            | SelectedInstructionKind::PackedWidenMulU32x2ToU64x2Reg
                            | SelectedInstructionKind::PackedWidenMulHighU32x4ToU64x2Reg
                            | SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4Reg
                            | SelectedInstructionKind::PackedCmpGeU16x8Reg
                            | SelectedInstructionKind::PackedCmpGtU16x8Reg
                            | SelectedInstructionKind::PackedSubHalvingU16x8Reg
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
                            | SelectedInstructionKind::PackedAbsF32x4Reg
                            | SelectedInstructionKind::PackedAbsF64x2Reg
                            | SelectedInstructionKind::PackedNegF64x2Reg
                            | SelectedInstructionKind::PackedReduceIntReg { .. }
                            | SelectedInstructionKind::PackedReduceFloatReg { .. }
                            | SelectedInstructionKind::MaterializeI64 { .. }
                            | SelectedInstructionKind::CopyI64
                            | selected_instructions::selected_instruction_family!(packed_memory)
                            | selected_instructions::selected_instruction_family!(packed_shifts)
                            | selected_instructions::selected_instruction_family!(
                                packed_permutation
                            )
                            | selected_instructions::selected_instruction_family!(scalar_float)
                            | selected_instructions::selected_instruction_family!(system)
                            | selected_instructions::selected_instruction_family!(byte_sequence)
                            | selected_instructions::selected_instruction_family!(frame_access)
                            | selected_instructions::selected_instruction_family!(memory)
                            | selected_instructions::selected_instruction_family!(branch)
                            | selected_instructions::selected_instruction_family!(call_return)
                            | selected_instructions::selected_instruction_family!(comparison)
                            | selected_instructions::selected_instruction_family!(bit_count)
                            | selected_instructions::selected_instruction_family!(shift)
                            | selected_instructions::selected_instruction_family!(extension)
                            | selected_instructions::selected_instruction_family!(bitwise)
                            | selected_instructions::selected_instruction_family!(division)
                            | selected_instructions::selected_instruction_family!(
                                integer_arithmetic
                            ) => {}
                        }
                    }
                    target::Architecture::Alpha
                    | target::Architecture::Riscv64
                    | target::Architecture::Wasm32
                    | target::Architecture::Wasm64 => {}
                }
            }
        }

        if self.raw_edges.is_empty() {
            return;
        }

        self.offsets.resize(domain_count + 1, 0);
        for &(_, da, _, db, _) in &self.raw_edges {
            if da != NO_DOMAIN {
                self.offsets[da as usize + 1] += 1;
            }
            if db != NO_DOMAIN {
                self.offsets[db as usize + 1] += 1;
            }
        }
        for domain_index in 0..domain_count {
            self.offsets[domain_index + 1] += self.offsets[domain_index];
        }
        self.entries.resize(
            self.offsets[domain_count] as usize,
            TwoAddressHint {
                partner: VirtualRegisterId(0),
                partner_domain: NO_DOMAIN,
                weight: 0,
            },
        );
        for &(first, first_domain, second, second_domain, weight) in &self.raw_edges {
            if first_domain != NO_DOMAIN {
                let cursor = &mut self.offsets[first_domain as usize];
                self.entries[*cursor as usize] = TwoAddressHint {
                    partner: second,
                    partner_domain: second_domain,
                    weight,
                };
                *cursor += 1;
            }
            if second_domain != NO_DOMAIN {
                let cursor = &mut self.offsets[second_domain as usize];
                self.entries[*cursor as usize] = TwoAddressHint {
                    partner: first,
                    partner_domain: first_domain,
                    weight,
                };
                *cursor += 1;
            }
        }
        self.offsets.copy_within(0..domain_count, 1);
        self.offsets[0] = 0;
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    fn hints(&self, domain: usize) -> &[TwoAddressHint] {
        if self.entries.is_empty() {
            return &[];
        }
        let start = self.offsets[domain] as usize;
        let end = self.offsets[domain + 1] as usize;
        &self.entries[start..end]
    }

    fn partner_targets_view_slice(
        partner: VirtualRegisterId,
        partner_domain: u32,
        view: RegisterViewId,
        viable: &ViableViewPool,
        active: &[bool],
        homes: &[Option<RegisterViewId>],
        affinities: &PreparedAffinities,
    ) -> bool {
        if let Some(partner_view) = homes.get(partner.0 as usize).copied().flatten() {
            return partner_view == view;
        }
        if partner_domain == NO_DOMAIN {
            return false;
        }
        let pd = partner_domain as usize;
        active[pd]
            && viable.views(pd).binary_search(&view).is_ok()
            && affinities
                .get_domain_affinities(pd)
                .iter()
                .any(|aff| homes.get(aff.partner.0 as usize).copied().flatten() == Some(view))
    }

    #[inline]
    fn partner_target_mask(
        partner: VirtualRegisterId,
        partner_domain: u32,
        viable_masks: &[RegisterMask],
        active: &[bool],
        homes: &[Option<RegisterViewId>],
        assigned_partner_mask: &[RegisterMask],
    ) -> RegisterMask {
        if let Some(partner_view) = homes.get(partner.0 as usize).copied().flatten() {
            return if usize::from(partner_view.0) < RegisterMask::CAPACITY {
                RegisterMask::bit(usize::from(partner_view.0))
            } else {
                RegisterMask::EMPTY
            };
        }
        if partner_domain == NO_DOMAIN {
            return RegisterMask::EMPTY;
        }
        let pd = partner_domain as usize;
        if active[pd] && !assigned_partner_mask.is_empty() {
            assigned_partner_mask[pd] & viable_masks[pd]
        } else {
            RegisterMask::EMPTY
        }
    }

    fn domain_avoids_view_slice(
        &self,
        domain: usize,
        view: RegisterViewId,
        viable: &ViableViewPool,
        active: &[bool],
        homes: &[Option<RegisterViewId>],
        affinities: &PreparedAffinities,
    ) -> bool {
        self.hints(domain).iter().any(|hint| {
            hint.weight < 0
                && Self::partner_targets_view_slice(
                    hint.partner,
                    hint.partner_domain,
                    view,
                    viable,
                    active,
                    homes,
                    affinities,
                )
        })
    }

    fn domain_avoid_mask(
        &self,
        domain: usize,
        viable_masks: &[RegisterMask],
        active: &[bool],
        homes: &[Option<RegisterViewId>],
        assigned_partner_mask: &[RegisterMask],
    ) -> RegisterMask {
        let mut avoided = RegisterMask::EMPTY;
        for hint in self.hints(domain) {
            if hint.weight < 0 {
                avoided |= Self::partner_target_mask(
                    hint.partner,
                    hint.partner_domain,
                    viable_masks,
                    active,
                    homes,
                    assigned_partner_mask,
                );
            }
        }
        avoided
    }

    pub(crate) fn score_view_slice(
        &self,
        domain_index: usize,
        view: RegisterViewId,
        viable: &ViableViewPool,
        active: &[bool],
        homes: &[Option<RegisterViewId>],
        affinities: &PreparedAffinities,
    ) -> (i32, u32) {
        let hints = self.hints(domain_index);
        if hints.is_empty() {
            return (0, 0);
        }
        let mut direct_score = 0i32;
        let mut active_compat = 0u32;
        for hint in hints {
            if Self::partner_targets_view_slice(
                hint.partner,
                hint.partner_domain,
                view,
                viable,
                active,
                homes,
                affinities,
            ) {
                direct_score += i32::from(hint.weight);
            } else if hint.weight > 0
                && homes
                    .get(hint.partner.0 as usize)
                    .copied()
                    .flatten()
                    .is_none()
                && hint.partner_domain != NO_DOMAIN
            {
                let partner_domain = hint.partner_domain as usize;
                if active[partner_domain]
                    && viable.views(partner_domain).binary_search(&view).is_ok()
                    && !self.domain_avoids_view_slice(
                        partner_domain,
                        view,
                        viable,
                        active,
                        homes,
                        affinities,
                    )
                {
                    active_compat += 1;
                }
            }
        }
        (direct_score, active_compat)
    }

    pub(crate) fn narrow_mask(
        &self,
        domain_index: usize,
        search_mask: RegisterMask,
        viable_masks: &[RegisterMask],
        active: &[bool],
        homes: &[Option<RegisterViewId>],
        assigned_partner_mask: &[RegisterMask],
    ) -> RegisterMask {
        if search_mask.is_power_of_two() {
            return search_mask;
        }
        let hints = self.hints(domain_index);
        if hints.is_empty() {
            return search_mask;
        }
        // Precompute `(target_mask, compat_mask, weight)` once per hint instead
        // of recomputing `domain_avoid_mask` for every candidate view bit.
        const INLINE_HINTS: usize = 16;
        let mut inline_buf = [(RegisterMask::EMPTY, RegisterMask::EMPTY, 0i16); INLINE_HINTS];
        let mut inline_len = 0usize;
        let mut overflow_buf: Vec<(RegisterMask, RegisterMask, i16)> = Vec::new();
        let mut affected = RegisterMask::EMPTY;

        for hint in hints {
            let target_mask = Self::partner_target_mask(
                hint.partner,
                hint.partner_domain,
                viable_masks,
                active,
                homes,
                assigned_partner_mask,
            ) & search_mask;
            let compat_mask = if hint.weight > 0
                && homes
                    .get(hint.partner.0 as usize)
                    .copied()
                    .flatten()
                    .is_none()
                && hint.partner_domain != NO_DOMAIN
                && active[hint.partner_domain as usize]
            {
                let partner_domain = hint.partner_domain as usize;
                let candidate = viable_masks[partner_domain] & search_mask & !target_mask;
                if candidate != RegisterMask::EMPTY {
                    candidate
                        & !self.domain_avoid_mask(
                            partner_domain,
                            viable_masks,
                            active,
                            homes,
                            assigned_partner_mask,
                        )
                } else {
                    RegisterMask::EMPTY
                }
            } else {
                RegisterMask::EMPTY
            };
            if target_mask != RegisterMask::EMPTY || compat_mask != RegisterMask::EMPTY {
                affected |= target_mask | compat_mask;
                let entry = (target_mask, compat_mask, hint.weight);
                if overflow_buf.is_empty() && inline_len < INLINE_HINTS {
                    inline_buf[inline_len] = entry;
                    inline_len += 1;
                } else {
                    if overflow_buf.is_empty() {
                        overflow_buf.reserve(hints.len());
                        overflow_buf.extend_from_slice(&inline_buf[..inline_len]);
                    }
                    overflow_buf.push(entry);
                }
            }
        }

        if affected == RegisterMask::EMPTY {
            return search_mask;
        }
        let prepared: &[(RegisterMask, RegisterMask, i16)] = if overflow_buf.is_empty() {
            &inline_buf[..inline_len]
        } else {
            &overflow_buf
        };
        let unaffected = search_mask & !affected;
        if prepared.len() == 1 {
            let (target_mask, compat_mask, weight) = prepared[0];
            if weight > 0 {
                return if target_mask != RegisterMask::EMPTY {
                    target_mask
                } else {
                    compat_mask
                };
            }
            if weight < 0 {
                return if unaffected != RegisterMask::EMPTY {
                    unaffected
                } else {
                    target_mask
                };
            }
            return search_mask;
        }
        let (mut best_score, mut best_mask) = if unaffected != RegisterMask::EMPTY {
            ((0i32, 0u32), unaffected)
        } else {
            ((i32::MIN, 0u32), RegisterMask::EMPTY)
        };
        for index in affected.iter_ones() {
            let bit = RegisterMask::bit(usize::from(index));
            let mut direct_score = 0i32;
            let mut active_compat = 0u32;
            for &(target_mask, compat_mask, weight) in prepared {
                if target_mask.intersects(bit) {
                    direct_score += i32::from(weight);
                } else if compat_mask.intersects(bit) {
                    active_compat += 1;
                }
            }
            let score = (direct_score, active_compat);
            if score > best_score {
                best_score = score;
                best_mask = bit;
            } else if score == best_score {
                best_mask |= bit;
            }
        }
        if best_mask == RegisterMask::EMPTY {
            search_mask
        } else {
            best_mask
        }
    }
}

#[cfg(test)]
mod narrow_mask_tests {
    use super::{NO_DOMAIN, PreparedTwoAddressPreferences, TwoAddressHint};
    use crate::register_mask::RegisterMask;
    use register_model::RegisterViewId;
    use selected_instructions::VirtualRegisterId;

    #[test]
    fn narrow_mask_prefers_coalescing_avoids_destructive_alias_and_respects_partner_avoids() {
        // Domain 0 has:
        //   +1 hint to unassigned domain 1 (vreg 1)
        //   -2 hint to assigned vreg 2 at view 0
        // Domain 1 has:
        //   -2 hint to assigned vreg 3 at view 1 (so domain 1 avoids view 1)
        let prefs = PreparedTwoAddressPreferences {
            offsets: vec![0, 2, 3],
            entries: vec![
                TwoAddressHint {
                    partner: VirtualRegisterId(1),
                    partner_domain: 1,
                    weight: 1,
                },
                TwoAddressHint {
                    partner: VirtualRegisterId(2),
                    partner_domain: NO_DOMAIN,
                    weight: -2,
                },
                TwoAddressHint {
                    partner: VirtualRegisterId(3),
                    partner_domain: NO_DOMAIN,
                    weight: -2,
                },
            ],
            raw_edges: Vec::new(),
        };
        let viable_masks = [
            RegisterMask::from_low(0b1111),
            RegisterMask::from_low(0b0111),
        ];
        let active = [true, true];
        let homes = [None, None, Some(RegisterViewId(0)), Some(RegisterViewId(1))];
        // Views 0..=3:
        // - view 0: direct -2 (destructive alias with vreg 2), compat +1 => (-2, 1)
        // - view 1: direct 0, compat 0 (domain 1 avoids view 1) => (0, 0)
        // - view 2: direct 0, compat +1 (domain 1 accepts view 2) => (0, 1)  <-- WINNER
        // - view 3: unaffected => (0, 0)
        let chosen = prefs.narrow_mask(
            0,
            RegisterMask::from_low(0b1111),
            &viable_masks,
            &active,
            &homes,
            &[],
        );
        assert_eq!(chosen, RegisterMask::bit(2));

        // When domain 1 is inactive, view 0 is penalized (-2) while views 1,2,3 tie at (0,0).
        let chosen_inactive = prefs.narrow_mask(
            0,
            RegisterMask::from_low(0b1111),
            &viable_masks,
            &[true, false],
            &homes,
            &[],
        );
        assert_eq!(chosen_inactive, RegisterMask::from_low(0b1110));
    }

    #[test]
    fn narrow_mask_single_hint_fast_path_matches_scoring_rules() {
        // Positive hint to assigned vreg 1 at view 1 -> picks view 1.
        let pos_target = PreparedTwoAddressPreferences {
            offsets: vec![0, 1],
            entries: vec![TwoAddressHint {
                partner: VirtualRegisterId(1),
                partner_domain: NO_DOMAIN,
                weight: 1,
            }],
            raw_edges: Vec::new(),
        };
        let homes = [None, Some(RegisterViewId(1))];
        assert_eq!(
            pos_target.narrow_mask(
                0,
                RegisterMask::from_low(0b1111),
                &[RegisterMask::from_low(0b1111)],
                &[true],
                &homes,
                &[]
            ),
            RegisterMask::bit(1)
        );

        // Positive hint to unassigned active domain 1 with viable views {1, 2} -> picks {1, 2}.
        let pos_compat = PreparedTwoAddressPreferences {
            offsets: vec![0, 1, 1],
            entries: vec![TwoAddressHint {
                partner: VirtualRegisterId(1),
                partner_domain: 1,
                weight: 1,
            }],
            raw_edges: Vec::new(),
        };
        assert_eq!(
            pos_compat.narrow_mask(
                0,
                RegisterMask::from_low(0b1111),
                &[
                    RegisterMask::from_low(0b1111),
                    RegisterMask::from_low(0b0110)
                ],
                &[true, true],
                &[None, None],
                &[]
            ),
            RegisterMask::from_low(0b0110)
        );

        // Negative hint where all candidate views are affected (no unaffected views) -> keeps target_mask.
        let neg_all_affected = PreparedTwoAddressPreferences {
            offsets: vec![0, 1, 1],
            entries: vec![TwoAddressHint {
                partner: VirtualRegisterId(1),
                partner_domain: 1,
                weight: -2,
            }],
            raw_edges: Vec::new(),
        };
        assert_eq!(
            neg_all_affected.narrow_mask(
                0,
                RegisterMask::from_low(0b0011),
                &[
                    RegisterMask::from_low(0b0011),
                    RegisterMask::from_low(0b0011)
                ],
                &[true, true],
                &[None, None],
                &[RegisterMask::EMPTY, RegisterMask::from_low(0b0011)]
            ),
            RegisterMask::from_low(0b0011)
        );
    }
}
