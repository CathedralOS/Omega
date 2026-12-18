// Preflight validation, work estimation, fresh-ID allocation, and destination-block lookup for `fixed_view_copy::compute`.

use super::{
    OptimizationWorkUsage, PreparedRegisterConstraintCatalog, RegisterInstructionConstraint,
    RegisterOperandAccess, SelectedInstructionId, SelectedProgram, SelectedTerminator,
    TargetRegisterEnvironmentConstraintKeys, TargetRegisterEnvironmentIdentity,
    ValidatedPhysicalRegisterModel, ValidatedRegisterReservationProfile, VirtualRegisterId,
    target_register_environment_identity,
};
use crate::allocation::rewrites::block_edges::block_instruction_ids;
use crate::allocation::{
    FixedViewCopyError, FixedViewCopyPolicy, ValidatedAllocationLegality, ValidatedLiveRanges,
};
use selected_instructions::terminator_instruction;

pub(crate) fn validate_roots(
    selected: &SelectedProgram,
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    register_environment: TargetRegisterEnvironmentIdentity,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
) -> Result<(), FixedViewCopyError> {
    if *ranges.plan().selected != *selected.plan()
        || ranges.plan().optimization_unit != selected.optimization_unit()
        || ranges.plan().work_schedule != selected.work_schedule()
        || ranges.plan().target != selected.plan().target
        || legality.plan().selected != ranges.plan().selected
        || legality.receipt().register_environment() != register_environment
        || constraints.physical_identity() != physical.identity()
        || reservations.physical_identity() != physical.identity()
        || reservations.target() != selected.plan().target
        || target_register_environment_identity(
            selected.plan().target,
            physical,
            constraints,
            reservations,
            selected_keys,
        ) != register_environment
        || selected.plan().functions.len() != legality.plan().functions.len()
    {
        return Err(FixedViewCopyError::RootMismatch);
    }
    Ok(())
}

// Require a pure same-class `Use -> Def` copy constraint with no fixed views,
// tied operands, early clobbers, or implicit register effects so inserting a
// copy cannot introduce new allocation constraints.
pub(crate) fn copy_row<'a>(
    constraints: &'a PreparedRegisterConstraintCatalog,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
) -> Result<&'a RegisterInstructionConstraint, FixedViewCopyError> {
    let row = register_model::find_register_constraint(
        &constraints.catalog().constraints,
        selected_keys.copy_i64,
    )
    .ok_or(FixedViewCopyError::CopyConstraintMismatch)?;
    if !crate::allocation::rewrites::declares_pair(
        row,
        RegisterOperandAccess::Use,
        RegisterOperandAccess::Def,
    ) || row.operands[0].class != row.operands[1].class
        || row.operands.iter().any(|operand| {
            operand.fixed_view.is_some() || operand.tied_to.is_some() || operand.early_clobber
        })
        || !row.implicit_uses.is_empty()
        || !row.implicit_defs.is_empty()
        || !row.clobbers.is_empty()
    {
        return Err(FixedViewCopyError::CopyConstraintMismatch);
    }
    Ok(row)
}

pub(crate) fn work_usage(
    selected: &SelectedProgram,
    boundaries: &[crate::allocation::rewrites::allocation_recovery::fixed_view_copy::evidence::AuthenticatedFixedViewBoundary],
    policy: FixedViewCopyPolicy,
) -> Result<OptimizationWorkUsage, FixedViewCopyError> {
    let functions = u64::try_from(selected.plan().functions.len())
        .map_err(|_| FixedViewCopyError::WorkOverflow)?;
    let requirements =
        u64::try_from(boundaries.len()).map_err(|_| FixedViewCopyError::WorkOverflow)?;
    let commits = match policy {
        FixedViewCopyPolicy::LeafLocalBeforeFixedUseV1
        | FixedViewCopyPolicy::ImmediateBeforeFixedUseV1 => requirements,
        FixedViewCopyPolicy::SharedEntryAfterCompareBeforeBranchV1
        | FixedViewCopyPolicy::SharedSourceExitBeforeFixedUseV1 => {
            let references = boundaries.iter().collect::<Vec<_>>();
            u64::try_from(super::super::emission::copy_emissions(&references).len())
                .map_err(|_| FixedViewCopyError::WorkOverflow)?
        }
    };
    Ok(OptimizationWorkUsage {
        rule_evaluations: functions,
        candidates: requirements,
        validation_steps: requirements,
        commits,
        iterations: 1,
    })
}

// Verify that every existing instruction ID (including block terminators) is
// unique and densely packed in `[0, total)`, so `total` is safe as the first
// fresh instruction ID for inserted copies.
pub(crate) fn next_instruction_id(
    function_index: usize,
    function: &selected_instructions::SelectedFunction,
) -> Result<u32, FixedViewCopyError> {
    let total: usize = function
        .blocks
        .iter()
        .map(|block| block.instructions.len() + 1)
        .sum();
    let total_u32 = u32::try_from(total).map_err(|_| FixedViewCopyError::IdentifierOverflow {
        function: function_index,
    })?;
    let mut seen = vec![0u64; total.div_ceil(64)];
    for block in &function.blocks {
        for id in block_instruction_ids(block) {
            if id >= total_u32 {
                return Err(FixedViewCopyError::FunctionMismatch {
                    function: function_index,
                });
            }
            let idx = id as usize;
            let word = idx >> 6;
            let bit = 1u64 << (idx & 63);
            if (seen[word] & bit) != 0 {
                return Err(FixedViewCopyError::FunctionMismatch {
                    function: function_index,
                });
            }
            seen[word] |= bit;
        }
    }
    Ok(total_u32)
}

pub(crate) fn next_register_id(
    function_index: usize,
    function: &selected_instructions::SelectedFunction,
) -> Result<u32, FixedViewCopyError> {
    if !function.ids_are_positions() {
        return Err(FixedViewCopyError::FunctionMismatch {
            function: function_index,
        });
    }
    u32::try_from(function.virtual_registers.len()).map_err(|_| {
        FixedViewCopyError::IdentifierOverflow {
            function: function_index,
        }
    })
}

pub(crate) fn find_leaf_block(
    function_index: usize,
    function: &selected_instructions::SelectedFunction,
    instruction: SelectedInstructionId,
    operand: u16,
    source: VirtualRegisterId,
    to_view: register_model::RegisterViewId,
) -> Result<selected_instructions::SelectedBlockId, FixedViewCopyError> {
    for block in &function.blocks {
        let SelectedTerminator::Return {
            instruction: destination,
            ..
        } = &block.terminator
        else {
            continue;
        };
        if destination.id != instruction {
            continue;
        }
        // Leaf-local policy only rewrites return terminators in non-entry blocks.
        if block.id == function.entry_block {
            return Err(FixedViewCopyError::NonLeafDestination {
                function: function_index,
                instruction: instruction.0,
            });
        }
        let Some(destination_operand) = destination.operand(operand) else {
            return Err(FixedViewCopyError::MissingDestination {
                function: function_index,
                instruction: instruction.0,
            });
        };
        if destination_operand.virtual_register != source
            || destination_operand.access != RegisterOperandAccess::Use
            || destination_operand.fixed_view != Some(to_view)
        {
            return Err(FixedViewCopyError::MissingDestination {
                function: function_index,
                instruction: instruction.0,
            });
        }
        return Ok(block.id);
    }
    Err(FixedViewCopyError::MissingDestination {
        function: function_index,
        instruction: instruction.0,
    })
}

pub(crate) fn find_site_block(
    function_index: usize,
    function: &selected_instructions::SelectedFunction,
    instruction: SelectedInstructionId,
    operand: u16,
    source: VirtualRegisterId,
    to_view: register_model::RegisterViewId,
) -> Result<selected_instructions::SelectedBlockId, FixedViewCopyError> {
    let check_site = |block_id: selected_instructions::SelectedBlockId,
                      site: &selected_instructions::SelectedInstruction|
     -> Result<selected_instructions::SelectedBlockId, FixedViewCopyError> {
        let Some(site_operand) = site.operand(operand) else {
            return Err(FixedViewCopyError::MissingDestination {
                function: function_index,
                instruction: instruction.0,
            });
        };
        if site_operand.virtual_register != source
            || site_operand.access != RegisterOperandAccess::Use
            || site_operand.fixed_view != Some(to_view)
        {
            return Err(FixedViewCopyError::MissingDestination {
                function: function_index,
                instruction: instruction.0,
            });
        }
        Ok(block_id)
    };
    if let Some(block_index) = function.blocks.instruction_block(instruction)
        && let Some(pos) = function
            .blocks
            .instruction_index_in_block(block_index, instruction)
    {
        let block = &function.blocks[block_index];
        return check_site(block.id, &block.instructions[pos]);
    }
    for block in &function.blocks {
        let destination = terminator_instruction(&block.terminator);
        if destination.id == instruction {
            return check_site(block.id, destination);
        }
    }
    Err(FixedViewCopyError::MissingDestination {
        function: function_index,
        instruction: instruction.0,
    })
}
