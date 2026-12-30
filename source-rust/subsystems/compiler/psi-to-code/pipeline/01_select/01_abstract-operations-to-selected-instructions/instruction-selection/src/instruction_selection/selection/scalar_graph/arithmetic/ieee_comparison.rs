// Software IEEE-754 float comparisons lowered to 64-bit integer bit-pattern operations.

use super::super::{
    Builder, IntegerSign, LegalizedScalarInstructionKind, SelectedInstructionKind,
    VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use semantic_vocabulary::{IeeeFloatComparisonOperation as Relation, IeeeFloatFormat};

pub(crate) fn emit(
    operation: &EmissionRow<'_>,
    state: &mut Builder<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let result = operation
        .result
        .ok_or_else(|| SelectedInstructionError::custody())?;
    let LegalizedScalarInstructionKind::IeeeFloatCompare {
        comparison,
        format,
        left,
        right,
    } = *operation.payload()
    else {
        return Err(SelectedInstructionError::custody());
    };
    let (_, mut left_register, _, left_type) = state
        .resolve(left)
        .ok_or_else(|| SelectedInstructionError::custody())?;
    let (_, mut right_register, _, right_type) = state
        .resolve(right)
        .ok_or_else(|| SelectedInstructionError::custody())?;
    if result.scalar_type
        != semantic_vocabulary::ClosedScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )
        || left_type != semantic_vocabulary::ClosedScalarType::IeeeFloat(format)
        || right_type != left_type
    {
        return Err(SelectedInstructionError::custody());
    }
    if matches!(comparison, Relation::Greater | Relation::GreaterOrEqual) {
        std::mem::swap(&mut left_register, &mut right_register);
    }
    let (sign, infinity) = match format {
        IeeeFloatFormat::Binary32 => (0x8000_0000, 0x7f80_0000),
        IeeeFloatFormat::Binary64 => (0x8000_0000_0000_0000, 0x7ff0_0000_0000_0000),
    };
    let mut emitter = super::super::ValueSequence {
        state,
        value: result.value,
        site: result.definition_site,
        provenance: operation_provenance(operation, [left, right, result.value]),
    };
    let zero = emitter.constant(0)?;
    let sign_register = emitter.constant(sign)?;
    let positive_infinity = emitter.constant(infinity)?;
    let negative_infinity = emitter.constant(sign | infinity)?;
    let left_signed = emitter.signed_bits(left_register, format)?;
    let right_signed = emitter.signed_bits(right_register, format)?;
    let left_ordered = emitter.ordered(
        left_register,
        left_signed,
        positive_infinity,
        negative_infinity,
    )?;
    let right_ordered = emitter.ordered(
        right_register,
        right_signed,
        positive_infinity,
        negative_infinity,
    )?;
    let ordered = emitter.and(left_ordered, right_ordered)?;
    let left_zero = emitter.zero(left_register, zero, sign_register)?;
    let right_zero = emitter.zero(right_register, zero, sign_register)?;
    let both_zero = emitter.and(left_zero, right_zero)?;
    let same_bits = emitter.equal(left_register, right_register)?;
    let equal = emitter.or(same_bits, both_zero)?;
    let equal = emitter.and(ordered, equal)?;
    if comparison == Relation::Equal {
        return Ok(equal);
    }
    if comparison == Relation::NotEqual {
        return emitter.not(equal);
    }

    // IEEE-754 sign-magnitude ordering matches two's-complement signed integer
    // ordering except when both operands are negative (where larger magnitude
    // means smaller value, flipping the order). `signed_less != both_negative`
    // gives strict `<` on non-equal, ordered inputs.
    let left_negative = emitter.signed_less(left_signed, zero)?;
    let right_negative = emitter.signed_less(right_signed, zero)?;
    let both_negative = emitter.and(left_negative, right_negative)?;
    let signed_less = emitter.signed_less(left_signed, right_signed)?;
    let same_order = emitter.equal(signed_less, both_negative)?;
    let raw_less = emitter.not(same_order)?;
    let unequal = emitter.not(equal)?;
    let less = emitter.and(raw_less, unequal)?;
    let less = emitter.and(ordered, less)?;
    if matches!(comparison, Relation::LessOrEqual | Relation::GreaterOrEqual) {
        emitter.or(less, equal)
    } else {
        Ok(less)
    }
}

impl super::super::ValueSequence<'_, '_> {
    fn equal(
        &mut self,
        left: VirtualRegisterId,
        right: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        self.compare(
            left,
            right,
            SelectedInstructionKind::MaterializeBooleanEqual,
        )
    }
    fn less(
        &mut self,
        left: VirtualRegisterId,
        right: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        self.compare(
            left,
            right,
            SelectedInstructionKind::MaterializeBooleanU64LessThan,
        )
    }
    fn less_or_equal(
        &mut self,
        left: VirtualRegisterId,
        right: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        self.compare(
            left,
            right,
            SelectedInstructionKind::MaterializeBooleanU64LessOrEqual,
        )
    }
    fn not(
        &mut self,
        value: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let provenance = self.provenance();
        self.state.emit(
            SelectedInstructionKind::CompareI64Zero,
            self.state.constraints.compare_i64_zero,
            &[value],
            provenance,
        )?;
        let output = self.state.register(
            self.value,
            self.site,
            semantic_vocabulary::ClosedScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            ),
        )?;
        let provenance = self.provenance();
        self.state.emit(
            SelectedInstructionKind::MaterializeBooleanEqual,
            self.state.constraints.materialize_boolean,
            &[output],
            provenance,
        )?;
        Ok(output)
    }
    // On 0/1 Booleans, `!left < right` holds iff `left == 1 && right == 1`, and
    // `!left <= right` holds iff `left == 1 || right == 1`. This avoids needing
    // bitwise-AND/OR constraints in the comparison helper sequence.
    fn and(
        &mut self,
        left: VirtualRegisterId,
        right: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let complement = self.not(left)?;
        self.less(complement, right)
    }
    fn or(
        &mut self,
        left: VirtualRegisterId,
        right: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let complement = self.not(left)?;
        self.less_or_equal(complement, right)
    }
    fn zero(
        &mut self,
        value: VirtualRegisterId,
        zero: VirtualRegisterId,
        sign: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let positive = self.equal(value, zero)?;
        let negative = self.equal(value, sign)?;
        self.or(positive, negative)
    }
    fn signed_less(
        &mut self,
        left: VirtualRegisterId,
        right: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        self.compare(
            left,
            right,
            SelectedInstructionKind::MaterializeBooleanI64LessThan,
        )
    }
    fn signed_bits(
        &mut self,
        value: VirtualRegisterId,
        format: IeeeFloatFormat,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        if format == IeeeFloatFormat::Binary64 {
            return Ok(value);
        }
        let output = self.state.register(
            self.value,
            self.site,
            semantic_vocabulary::ClosedScalarType::Integer(
                semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Signed, 64)
                    .map_err(|_| SelectedInstructionError::custody())?,
            ),
        )?;
        let provenance = self.provenance();
        self.state.emit(
            SelectedInstructionKind::SignExtendI32,
            self.state.constraints.copy_i64,
            &[value, output],
            provenance,
        )?;
        Ok(output)
    }
    fn ordered(
        &mut self,
        raw: VirtualRegisterId,
        signed: VirtualRegisterId,
        positive_infinity: VirtualRegisterId,
        negative_infinity: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let positive = self.compare(
            signed,
            positive_infinity,
            SelectedInstructionKind::MaterializeBooleanI64LessOrEqual,
        )?;
        let negative = self.less_or_equal(raw, negative_infinity)?;
        self.and(positive, negative)
    }
}
