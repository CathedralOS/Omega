//! Reduce a wrapping shift count by the semantic width of its left operand.

use super::super::{SelectedInstructionError, ValueSequence, VirtualRegisterId};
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
            return self.with_constant(Kind::BitwiseAndI64, count, divisor - 1);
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
        let quotient = self.with_constant(Kind::WrappingShiftRightU64, scaled, 36)?;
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
        let low = self.with_constant(Kind::BitwiseAndI64, input, radix - 1)?;
        let high = self.with_constant(Kind::WrappingShiftRightU64, input, shift.into())?;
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
