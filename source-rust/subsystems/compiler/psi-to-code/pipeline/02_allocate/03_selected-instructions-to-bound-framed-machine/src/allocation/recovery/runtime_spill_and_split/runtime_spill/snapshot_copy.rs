// Matches a bulk byte-copy instruction's source pointer (direct or via `AddressOffset`) and materialized byte count for spilled structural arguments.

use super::RuntimeSpillError;
use register_model::RegisterOperandAccess;
use selected_instructions::{SelectedBlock, SelectedInstructionKind, VirtualRegisterId};
use semantic_vocabulary::IntegerValue;

fn definition(
    block: &SelectedBlock,
    before: usize,
    register: VirtualRegisterId,
    steps: &mut usize,
    ceiling: u64,
) -> Result<Option<usize>, RuntimeSpillError> {
    for index in (0..before).rev() {
        *steps = steps
            .checked_add(1)
            .ok_or(RuntimeSpillError::IdentityOverflow)?;
        if u64::try_from(*steps).map_err(|_| RuntimeSpillError::IdentityOverflow)? > ceiling {
            return Err(RuntimeSpillError::WorkBudgetExceeded);
        }
        if block.instructions[index].operands.iter().any(|operand| {
            operand.virtual_register == register
                && matches!(
                    operand.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                )
        }) {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

pub(crate) fn source_use(
    block: &SelectedBlock,
    copy: usize,
    register: VirtualRegisterId,
    source_offset: u32,
    byte_size: u32,
    steps: &mut usize,
    ceiling: u64,
) -> Result<Option<usize>, RuntimeSpillError> {
    let instruction = &block.instructions[copy];
    // A bulk copy has operands `[source, dest, count, scratch0, scratch1]`;
    // `source` is either `register` directly (when `source_offset == 0`) or the
    // result of an `AddressOffset { byte_offset: source_offset }` on `register`.
    let [source, _, count, _, _] = instruction.operands.as_slice() else {
        return Err(RuntimeSpillError::UnsupportedUse);
    };
    if source.access != RegisterOperandAccess::Use || count.access != RegisterOperandAccess::Use {
        return Err(RuntimeSpillError::UnsupportedUse);
    }
    let use_index = if source.virtual_register == register {
        if source_offset != 0 {
            return Err(RuntimeSpillError::UnsupportedUse);
        }
        copy
    } else {
        let Some(index) = definition(block, copy, source.virtual_register, steps, ceiling)? else {
            return Ok(None);
        };
        let address = &block.instructions[index];
        let [input, output] = address.operands.as_slice() else {
            return Ok(None);
        };
        if input.virtual_register != register {
            return Ok(None);
        }
        if address.kind
            != (SelectedInstructionKind::AddressOffset {
                byte_offset: source_offset,
            })
            || source_offset == 0
            || input.access != RegisterOperandAccess::Use
            || output.virtual_register != source.virtual_register
            || output.access != RegisterOperandAccess::Def
        {
            return Err(RuntimeSpillError::UnsupportedUse);
        }
        index
    };
    let Some(index) = definition(block, copy, count.virtual_register, steps, ceiling)? else {
        return Err(RuntimeSpillError::UnsupportedUse);
    };
    let materialize = &block.instructions[index];
    if materialize.kind
        != (SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(u128::from(byte_size)),
        })
        || !matches!(materialize.operands.as_slice(), [output]
        if output.virtual_register == count.virtual_register && output.access == RegisterOperandAccess::Def)
    {
        return Err(RuntimeSpillError::UnsupportedUse);
    }
    Ok(Some(use_index))
}

#[cfg(test)]
pub(crate) mod tests;
