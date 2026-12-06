use legalized_operations::{
    LegalizedScalarBlock, LegalizedScalarComparison, LegalizedScalarInstruction,
    LegalizedScalarInstructionKind,
};
use semantic_vocabulary::{IntegerSign, IntegerValue};

pub(crate) struct FoldedLiteral<'a> {
    pub row: &'a LegalizedScalarInstruction,
    pub operand: semantic_vocabulary::ValueId,
    pub literal_value: semantic_vocabulary::ValueId,
    pub immediate: u64,
}

pub(crate) fn folded_literal<'a>(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    block: &'a LegalizedScalarBlock,
    comparison_index: usize,
) -> Option<FoldedLiteral<'a>> {
    let comparison = block.instructions.get(comparison_index)?;
    let literal = block.instructions.get(comparison_index.checked_sub(1)?)?;
    let definition = literal.result?;
    let LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(value)) = literal.kind
    else {
        return None;
    };
    let value = u64::try_from(value).ok()?;
    if !matches!(definition.scalar_type, semantic_vocabulary::ClosedScalarType::Integer(integer)
            if integer.sign() == IntegerSign::Unsigned && integer.bits() == 64
    ) || value > 4095
    {
        return None;
    }
    let LegalizedScalarInstructionKind::Compare {
        predicate: LegalizedScalarComparison::Equal,
        operand_type,
        right_operand_type,
        left,
        right,
        ..
    } = comparison.kind
    else {
        return None;
    };
    if operand_type != right_operand_type {
        return None;
    }
    if (left == definition.value) == (right == definition.value) {
        return None;
    }
    for source_block in &function.blocks {
        if source_block.terminator.references_value(definition.value) {
            return None;
        }
        for instruction in &source_block.instructions {
            if instruction.operation == comparison.operation {
                continue;
            }
            if instruction.references_value(definition.value) {
                return None;
            }
        }
    }
    Some(FoldedLiteral {
        row: literal,
        operand: if left == definition.value {
            right
        } else {
            left
        },
        literal_value: definition.value,
        immediate: value,
    })
}
