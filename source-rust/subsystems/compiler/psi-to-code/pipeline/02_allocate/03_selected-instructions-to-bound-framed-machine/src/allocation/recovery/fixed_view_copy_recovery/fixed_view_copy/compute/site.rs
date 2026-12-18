// Validates copy sources and materializes one `FixedViewCopy` per fixed-use boundary site for `LeafLocalBeforeFixedUseV1` and `ImmediateBeforeFixedUseV1`.

use super::apply::{apply_copy, is_i64};
use super::preflight::{find_leaf_block, find_site_block};
use super::{
    FixedViewCopy, FixedViewCopyDestination, FixedViewCopyError, RegisterInstructionConstraint,
    RegisterOperandAccess, SelectedInstructionId, VirtualFixedConstraintSite, VirtualRegisterId,
    VirtualRegisterOrigin, insert_unique_sorted,
};
use register_model::RegisterConstraintKey;

pub(crate) fn admitted_source<'a>(
    function_index: usize,
    function: &'a selected_instructions::SelectedFunction,
    boundary: &super::super::evidence::AuthenticatedFixedViewBoundary,
    leaf_local: bool,
) -> Result<
    (
        &'a selected_instructions::VirtualRegister,
        semantic_vocabulary::ValueId,
    ),
    FixedViewCopyError,
> {
    let source_register = function
        .virtual_registers
        .get(usize::try_from(boundary.virtual_register.0).map_err(|_| {
            FixedViewCopyError::UnsupportedSourceRegister {
                function: function_index,
                register: boundary.virtual_register.0,
            }
        })?)
        .filter(|register| {
            register.id == boundary.virtual_register
                && register.class == boundary.class
                && (!leaf_local || register.entry_fixed_view == Some(boundary.from_view))
        })
        .ok_or(FixedViewCopyError::UnsupportedSourceRegister {
            function: function_index,
            register: boundary.virtual_register.0,
        })?;
    // Leaf-local copies only accept entry parameters pinned to `from_view`;
    // general site copies also admit instruction results, block parameters, and
    // scalar ABI addresses, all restricted to 64-bit integers (`CopyI64`).
    let source_value = match (leaf_local, source_register.origin) {
        (_, VirtualRegisterOrigin::EntryParameter { source_value, .. })
        | (
            false,
            VirtualRegisterOrigin::InstructionResult { source_value, .. }
            | VirtualRegisterOrigin::BlockParameter { source_value, .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { source_value, .. },
        ) => source_value,
        _ => {
            return Err(FixedViewCopyError::UnsupportedSourceRegister {
                function: function_index,
                register: boundary.virtual_register.0,
            });
        }
    };
    if !is_i64(source_register.scalar_type) {
        return Err(FixedViewCopyError::UnsupportedSourceRegister {
            function: function_index,
            register: boundary.virtual_register.0,
        });
    }
    Ok((source_register, source_value))
}

pub(crate) fn destination_block(
    function_index: usize,
    function: &selected_instructions::SelectedFunction,
    boundary: &super::super::evidence::AuthenticatedFixedViewBoundary,
    instruction: SelectedInstructionId,
    operand: u16,
    source: VirtualRegisterId,
    leaf_local: bool,
) -> Result<selected_instructions::SelectedBlockId, FixedViewCopyError> {
    let block = if leaf_local {
        find_leaf_block(
            function_index,
            function,
            instruction,
            operand,
            source,
            boundary.to_view,
        )?
    } else {
        find_site_block(
            function_index,
            function,
            instruction,
            operand,
            source,
            boundary.to_view,
        )?
    };
    if block != boundary.block {
        return Err(FixedViewCopyError::SegmentEvidenceMismatch);
    }
    Ok(block)
}

pub(crate) fn build_site_copies(
    function_index: usize,
    source_function: &selected_instructions::SelectedFunction,
    boundaries: &[&super::super::evidence::AuthenticatedFixedViewBoundary],
    transformed: &mut selected_instructions::SelectedFunction,
    copy_row: &RegisterInstructionConstraint,
    copy_key: RegisterConstraintKey,
    leaf_local: bool,
    mut next_instruction: u32,
    mut next_register: u32,
) -> Result<Vec<FixedViewCopy>, FixedViewCopyError> {
    let mut copies = Vec::with_capacity(boundaries.len());
    let mut destinations = Vec::with_capacity(boundaries.len());
    for boundary in boundaries {
        let VirtualFixedConstraintSite::Operand {
            instruction,
            operand,
            access: RegisterOperandAccess::Use,
            ..
        } = boundary.site
        else {
            return Err(FixedViewCopyError::UnsupportedTransitionSite {
                function: function_index,
                register: boundary.virtual_register.0,
            });
        };
        if !insert_unique_sorted(&mut destinations, (instruction, operand)) {
            return Err(FixedViewCopyError::NonCanonicalCopies);
        }
        let (source_register, source_value) =
            admitted_source(function_index, source_function, boundary, leaf_local)?;
        if copy_row.operands[0].class != source_register.class
            || copy_row.operands[1].class != source_register.class
        {
            return Err(FixedViewCopyError::UnsupportedSourceRegister {
                function: function_index,
                register: boundary.virtual_register.0,
            });
        }
        let function_u32 =
            u32::try_from(function_index).map_err(|_| FixedViewCopyError::IdentifierOverflow {
                function: function_index,
            })?;
        let copy = FixedViewCopy {
            function: function_u32,
            machine: source_function.machine,
            source_virtual_register: source_register.id,
            source_value,
            source_definition_site: source_register.definition_site.ok_or(
                FixedViewCopyError::UnsupportedSourceRegister {
                    function: function_index,
                    register: source_register.id.0,
                },
            )?,
            from_view: boundary.from_view,
            to_view: boundary.to_view,
            insertion_block: destination_block(
                function_index,
                source_function,
                boundary,
                instruction,
                operand,
                source_register.id,
                leaf_local,
            )?,
            before_instruction: instruction,
            destinations: vec![FixedViewCopyDestination {
                site: boundary.site,
                block: boundary.block,
                view: boundary.to_view,
            }],
            copy_instruction: SelectedInstructionId(next_instruction),
            result_virtual_register: VirtualRegisterId(next_register),
            copy_constraint: copy_key,
        };
        apply_copy(function_index, transformed, &copy, copy_row)?;
        copies.push(copy);
        super::super::bump_identifier(&mut next_instruction, function_index)?;
        super::super::bump_identifier(&mut next_register, function_index)?;
    }
    Ok(copies)
}
