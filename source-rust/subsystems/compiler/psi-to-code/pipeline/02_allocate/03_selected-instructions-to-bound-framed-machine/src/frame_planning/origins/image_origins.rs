// Captures source coordinates and result carrier types for indexed `ImageAddress` instructions before encoding drops physical instruction columns.

use machine_code::image_origins::{ImageAddressOrigin, ImageAddressOrigins};
use post_allocation_machine::PhysicalFunction;
use register_model::RegisterOperandAccess;
use selected_instructions::SelectedInstructionKind;

pub fn capture<'input>(
    functions: impl IntoIterator<Item = &'input PhysicalFunction>,
) -> Result<ImageAddressOrigins, &'static str> {
    let mut rows = Vec::new();
    for function in functions {
        capture_function(function, &mut rows)?;
    }
    finalize_image_origins(rows)
}

#[inline]
pub(crate) fn record_instruction(
    function: &PhysicalFunction,
    block: selected_instructions::SelectedBlockId,
    instruction: &selected_instructions::SelectedInstruction,
    rows: &mut Vec<ImageAddressOrigin>,
) -> Result<(), &'static str> {
    let SelectedInstructionKind::ImageAddress { reference } = instruction.kind else {
        return Ok(());
    };
    let reference = function
        .payloads
        .image(reference)
        .ok_or("invalid selected image handle")?;
    if !ImageAddressOrigins::indexes(reference) {
        return Ok(());
    }
    // Selection and rewrites prepend absorbed operations before the owner.
    let [.., operation] = instruction.provenance.operations_slice() else {
        return Err("current image address has no exact source occurrence");
    };
    let output = instruction
        .operand(0)
        .filter(|operand| {
            matches!(
                operand.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            )
        })
        .ok_or("current image address has no result operand")?;
    let register = function
        .virtual_registers
        .get(output.virtual_register.0 as usize)
        .filter(|register| register.id == output.virtual_register)
        .ok_or("current image address has an unreadable result register")?;
    rows.push(ImageAddressOrigin {
        machine: function.machine,
        block,
        instruction: instruction.id,
        operation: *operation,
        reference,
        result: register.scalar_type,
    });
    Ok(())
}

pub(crate) fn capture_function(
    function: &PhysicalFunction,
    rows: &mut Vec<ImageAddressOrigin>,
) -> Result<(), &'static str> {
    for block in &function.blocks {
        for instruction in &block.instructions {
            record_instruction(function, block.id, instruction, rows)?;
        }
    }
    Ok(())
}

pub(crate) fn finalize_image_origins(
    mut rows: Vec<ImageAddressOrigin>,
) -> Result<ImageAddressOrigins, &'static str> {
    // Sort by `(machine, block, instruction)` key and reject duplicates so every
    // indexed image address has a unique instruction owner.
    if rows.len() > 1 {
        if !rows.is_sorted_by_key(|row| row.key()) {
            rows.sort_unstable_by_key(|row| row.key());
        }
        if rows.windows(2).any(|pair| pair[0].key() == pair[1].key()) {
            return Err("current image address repeats its instruction owner");
        }
    }
    Ok(ImageAddressOrigins { rows })
}
