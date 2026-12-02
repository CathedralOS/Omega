use crate::instruction_selection::SelectedInstructionError;
use register_model::{
    PreparedRegisterConstraintCatalog, RegisterConstraintKey, RegisterOperandAccess,
};
use selected_instructions::{SelectedInstructionId, VirtualRegister, VirtualRegisterId};
use semantic_vocabulary::IntegerSign;

pub(crate) const INLINE_MAX_BYTES: u32 = 4096;

pub(crate) fn chunks(byte_size: u32) -> impl Iterator<Item = (u32, u8)> {
    let mut offset = 0;
    std::iter::from_fn(move || {
        let width = [8u32, 4, 2, 1]
            .into_iter()
            .find(|width| *width <= byte_size - offset)?;
        let chunk = (offset, width as u8);
        offset += width;
        Some(chunk)
    })
}

pub(crate) fn packed_chunks(byte_size: u32) -> impl Iterator<Item = (u32, u8)> {
    let tail = byte_size - byte_size % 16;
    (0..tail)
        .step_by(16)
        .map(|offset| (offset, 16))
        .chain(chunks(byte_size - tail).map(move |(offset, width)| (tail + offset, width)))
}

pub(crate) fn vector_result(
    builder: &mut crate::instruction_selection::selection::construction::scalar_graph::Builder<'_>,
    key: RegisterConstraintKey,
    operand: u16,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let reject = || SelectedInstructionError::MissingConstraint(key);
    let row = super::super::constraints::row(builder.catalog, key)?;
    let result = row
        .operands
        .get(usize::from(operand))
        .filter(|result| result.operand == operand && result.access == RegisterOperandAccess::Def)
        .ok_or_else(reject)?;
    let instruction = SelectedInstructionId(
        builder
            .instructions
            .len()
            .try_into()
            .map_err(|_| reject())?,
    );
    let id = VirtualRegisterId(builder.registers.len().try_into().map_err(|_| reject())?);
    builder.registers.push(VirtualRegister {
        id,
        scalar_type: semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 128)
                .map_err(|_| reject())?,
        ),
        class: result.class,
        origin: selected_instructions::VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    Ok(id)
}

pub(crate) fn bulk_operands(
    instruction: SelectedInstructionId,
    inputs: [VirtualRegisterId; 3],
    key: RegisterConstraintKey,
    catalog: &PreparedRegisterConstraintCatalog,
    registers: &mut Vec<VirtualRegister>,
) -> Result<[VirtualRegisterId; 5], SelectedInstructionError> {
    let row = super::super::constraints::row(catalog, key)?;
    let reject = || SelectedInstructionError::MissingConstraint(key);
    if row.operands.len() != 5
        || row.operands.iter().enumerate().any(|(index, operand)| {
            operand.operand as usize != index
                || operand.access
                    != if index < 3 {
                        RegisterOperandAccess::Use
                    } else {
                        RegisterOperandAccess::Def
                    }
                || operand.tied_to.is_some()
                || (index >= 3 && (!operand.early_clobber || operand.fixed_view.is_some()))
        })
    {
        return Err(reject());
    }
    let mut operands = [inputs[0], inputs[1], inputs[2], inputs[0], inputs[0]];
    for index in 3..5 {
        operands[index] =
            crate::instruction_selection::selection::construction::scalar_graph::push_scratch(
                registers,
                row.operands[index].class,
                IntegerSign::Unsigned,
                instruction,
                index as u16,
            )
            .ok_or_else(reject)?;
    }
    Ok(operands)
}
