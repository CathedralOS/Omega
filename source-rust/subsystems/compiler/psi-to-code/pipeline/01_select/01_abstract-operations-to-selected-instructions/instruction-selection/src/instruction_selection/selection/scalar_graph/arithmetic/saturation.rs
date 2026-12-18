// Branchless clamping of a saturated 64-bit machine word to a narrower source integer interval.

use super::super::{SelectedInstructionError, ValueSequence, VirtualRegisterId};
use selected_instructions::SelectedInstructionKind as Kind;
use semantic_vocabulary::{ClosedIntegerType, IntegerSign};

impl ValueSequence<'_, '_> {
    pub(in crate::instruction_selection::selection::scalar_graph) fn clamp_saturating_word(
        &mut self,
        mut raw: VirtualRegisterId,
        integer: ClosedIntegerType,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        // The physical operation already saturated at the word boundary, so its result lies
        // on the same side of every narrower bound as the exact mathematical result.
        let signed = integer.sign() == IntegerSign::Signed;
        let magnitude_bits = integer.bits() - u16::from(signed);
        let maximum = (1u64 << magnitude_bits) - 1;
        let zero = self.constant(0)?;
        let comparison = if signed {
            let minimum = self.constant(!maximum)?;
            let below = self.compare(raw, minimum, Kind::MaterializeBooleanI64LessThan)?;
            raw = self.choose_bound(raw, minimum, below, zero)?;
            Kind::MaterializeBooleanI64LessThan
        } else {
            Kind::MaterializeBooleanU64LessThan
        };
        let maximum = self.constant(maximum)?;
        let above = self.compare(maximum, raw, comparison)?;
        self.choose_bound(raw, maximum, above, zero)
    }

    // Turn the 0/1 `predicate` into an all-zeros or all-ones mask via `0 - predicate`,
    // then blend `raw` and `bound` without introducing a control-flow split.
    fn choose_bound(
        &mut self,
        raw: VirtualRegisterId,
        bound: VirtualRegisterId,
        predicate: VirtualRegisterId,
        zero: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let mask = self.word_binary(Kind::WrappingSubtractI64, zero, predicate)?;
        let difference = self.word_binary(Kind::BitwiseXorI64, raw, bound)?;
        let selected = self.word_binary(Kind::BitwiseAndI64, mask, difference)?;
        self.word_binary(Kind::BitwiseXorI64, raw, selected)
    }
}
