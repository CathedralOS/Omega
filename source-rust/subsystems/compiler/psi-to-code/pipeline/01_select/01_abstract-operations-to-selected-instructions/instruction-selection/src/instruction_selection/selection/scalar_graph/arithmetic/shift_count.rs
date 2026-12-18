// Modulo reduction of wrapping shift counts to the semantic bit width of the shifted operand.

use super::super::{SelectedInstructionError, ValueSequence, VirtualRegisterId};
use super::integer_arithmetic::bitwise_and_mask_width;
use selected_instructions::SelectedInstructionKind as Kind;
use semantic_vocabulary::IntegerSign;

impl ValueSequence<'_, '_> {
    pub(in crate::instruction_selection::selection::scalar_graph) fn wrapping_shift_count(
        &mut self,
        mut count: VirtualRegisterId,
        sign: IntegerSign,
        width: u16,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let divisor = u64::from(width);
        if divisor.is_power_of_two() {
            let mask = divisor - 1;
            if let Some(mask_width) =
                bitwise_and_mask_width(mask, self.state.environment.target().architecture)
            {
                return self.word_unary(Kind::BitwiseAndI64Mask { width: mask_width }, count);
            }
            return self.with_constant(Kind::BitwiseAndI64, count, mask);
        }

        // Bias a signed input into [0, 2^64). Remove the bias in the residue
        // after folding, where adding its modular complement cannot overflow.
        if sign == IntegerSign::Signed {
            count = self.with_constant(Kind::BitwiseXorI64, count, 1 << 63)?;
        }
        let folded = self.fold(count, 32, divisor)?;
        let mut folded = self.fold(folded, 16, divisor)?;
        if sign == IntegerSign::Signed {
            let correction = (divisor - ((1u64 << 63) % divisor)) % divisor;
            folded = self.with_constant(Kind::WrappingAddI64, folded, correction)?;
        }

        // Each fold replaces high * 2^k + low by high * (2^k mod d) + low.
        // For d < 64 the first result is below 2^38 and the corrected second
        // below 2^29. Rounding 2^36/d up changes the scaled quotient by less
        // than 1/64, smaller than the distance to the next integer for any
        // nonintegral quotient. Both the product and q*d fit in a word.
        let scaled = self.with_constant(
            Kind::WrappingMultiplyI64,
            folded,
            (1u64 << 36).div_ceil(divisor),
        )?;
        let quotient = self.word_unary(Kind::ShiftRightU64Immediate { shift: 36 }, scaled)?;
        let multiple = self.with_constant(Kind::WrappingMultiplyI64, quotient, divisor)?;
        self.word_binary(Kind::WrappingSubtractI64, folded, multiple)
    }

    fn fold(
        &mut self,
        input: VirtualRegisterId,
        shift: u32,
        divisor: u64,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let radix = 1u64 << shift;
        let low = if let Some(mask_width) =
            bitwise_and_mask_width(radix - 1, self.state.environment.target().architecture)
        {
            self.word_unary(Kind::BitwiseAndI64Mask { width: mask_width }, input)?
        } else {
            self.with_constant(Kind::BitwiseAndI64, input, radix - 1)?
        };
        let high = self.word_unary(Kind::ShiftRightU64Immediate { shift: shift as u8 }, input)?;
        let weighted = self.with_constant(Kind::WrappingMultiplyI64, high, radix % divisor)?;
        self.word_binary(Kind::WrappingAddI64, weighted, low)
    }

    fn with_constant(
        &mut self,
        kind: Kind,
        input: VirtualRegisterId,
        constant: u64,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let right = self.constant(constant)?;
        self.word_binary(kind, input, right)
    }
}
