//! Fold local selects whose entire flag input comes from one proved comparison.
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterInstructionConstraint, RegisterOperandAccess};
use selected_instructions::{
    SelectedBlock, SelectedFunction, SelectedInstructionKind, SelectedOperands,
    SelectedValueRanges, VirtualRegisterId, VirtualRegisterOrigin,
};

use super::super::constant_branch::Comparison;

pub(super) struct SelectCopy<'source> {
    pub index: usize,
    row: &'source RegisterInstructionConstraint,
    source: VirtualRegisterId,
    destination: VirtualRegisterId,
}

impl SelectCopy<'_> {
    pub(super) fn apply(
        &self,
        block: &mut SelectedBlock,
        registers: &mut [selected_instructions::VirtualRegister],
    ) {
        let select = &mut block.instructions[self.index];
        select.kind = SelectedInstructionKind::CopyI64;
        select.constraint = self.row.key;
        select.operands = SelectedOperands::from_row_and_registers(
            &self.row.operands,
            &[self.source, self.destination],
        );
        select.implicit_uses.clear();
        if let VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        } = &mut registers[self.destination.0 as usize].origin
            && *instruction == select.id
        {
            *operand = 1;
        }
    }
}

pub(super) fn proved_selects<'source>(
    function: &SelectedFunction,
    block: &SelectedBlock,
    compare_index: usize,
    ranges: &SelectedValueRanges,
    environment: &'source ValidatedTargetRegisterEnvironment,
) -> Option<Vec<SelectCopy<'source>>> {
    let compare = &block.instructions[compare_index];
    let comparison = Comparison::at_block(function, block.id, compare, ranges)?;
    let keys = environment.selected_keys();
    let select_row = environment.constraint(keys.select_i64?)?;
    let copy = environment.constraint(keys.copy_i64)?;
    if compare.implicit_defs.is_empty()
        || compare.implicit_defs != select_row.implicit_uses
        || !copy.implicit_uses.is_empty()
        || !copy.implicit_defs.is_empty()
        || !copy.clobbers.is_empty()
        || copy.operands.len() != 2
        || copy.operands[0].access != RegisterOperandAccess::Use
        || copy.operands[1].access != RegisterOperandAccess::Def
    {
        return None;
    }
    let mut copies = Vec::new();
    for (index, reader) in block
        .instructions
        .iter()
        .enumerate()
        .skip(compare_index + 1)
    {
        // Stop even on partial flag kills. The dead-unit audit below checks
        // remaining readers on every path, including any surviving flag bits.
        if reader
            .implicit_defs
            .iter()
            .chain(reader.clobbers.iter())
            .any(|unit| compare.implicit_defs.contains(unit))
        {
            break;
        }
        let SelectedInstructionKind::SelectI64 { condition } = reader.kind else {
            continue;
        };
        let [when_true, when_false, destination] = reader.operands.as_slice() else {
            return None;
        };
        if reader.constraint != select_row.key
            || reader.implicit_uses != select_row.implicit_uses
            || !reader.implicit_defs.is_empty()
            || !reader.clobbers.is_empty()
            || reader
                .operands
                .iter()
                .enumerate()
                .any(|(position, operand)| {
                    operand.operand != position as u16
                        || operand.fixed_view.is_some()
                        || operand.tied_to.is_some()
                        || operand.early_clobber
                })
            || when_true.access != RegisterOperandAccess::Use
            || when_false.access != RegisterOperandAccess::Use
            || destination.access != RegisterOperandAccess::Def
            || destination.class != copy.operands[1].class
        {
            return None;
        }
        let chosen = if comparison.decides(condition)? {
            when_true
        } else {
            when_false
        };
        if chosen.class != copy.operands[0].class
            || function
                .virtual_register(destination.virtual_register)?
                .class
                != destination.class
            || function.virtual_register(chosen.virtual_register)?.class != chosen.class
        {
            return None;
        }
        copies.push(SelectCopy {
            index,
            row: copy,
            source: chosen.virtual_register,
            destination: destination.virtual_register,
        });
    }
    Some(copies)
}
