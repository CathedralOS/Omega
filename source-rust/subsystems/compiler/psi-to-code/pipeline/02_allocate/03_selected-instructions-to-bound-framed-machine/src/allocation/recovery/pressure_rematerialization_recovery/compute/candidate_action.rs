// Validates a single recovery candidate and derives its `PressureRematerializationAction` if eligible.

use register_model::{RegisterInstructionConstraint, RegisterOperandAccess};
use selected_instructions::{SelectedFunction, SelectedInstructionId, VirtualRegisterId};

use crate::allocation::{
    PressureRematerializationAction, PressureRematerializationError,
    PressureRematerializationPolicy, PressureRematerializationRewrite,
};
use register_homes::{PressureRecoveryClassification, RecoveryClassification, RecoveryVictimRole};
use selected_instructions::FunctionLiveRanges;

use super::selected_structure;

pub(crate) fn derive(
    function_index: usize,
    function: &SelectedFunction,
    ranges: &FunctionLiveRanges,
    candidate: &PressureRecoveryClassification,
    row: &RegisterInstructionConstraint,
    policy: PressureRematerializationPolicy,
) -> Result<Option<PressureRematerializationAction>, PressureRematerializationError> {
    // A victim that is not an active-resident immediate, or whose future
    // uses are not the count the policy rewrites, is not eligible: the
    // function keeps its program and the rule records no action for it.
    let RecoveryVictimRole::ActiveResident {
        current_view,
        reclaimed_view,
    } = candidate.role
    else {
        return Ok(None);
    };
    let RecoveryClassification::ImmediateU64RematerializationCandidate {
        defining_instruction,
        source_value,
        value,
        provenance,
        future_uses,
    } = &candidate.classification
    else {
        return Ok(None);
    };
    let eligible_arity = match policy {
        PressureRematerializationPolicy::SelectedActiveResidentImmediateU64BeforeSingleFutureFlexibleUseV1 => future_uses.len() == 1,
        PressureRematerializationPolicy::SelectedActiveResidentImmediateU64BeforeFirstOfMultipleFutureFlexibleUsesV1 => future_uses.len() >= 2,
    };
    if !eligible_arity {
        return Ok(None);
    }
    // Future uses must be strictly ascending within the candidate's block and
    // strictly after the pressure point so inserting one `MaterializeI64` before
    // `future_uses[0]` dominates every rewritten use.
    if future_uses.windows(2).any(|pair| pair[0] >= pair[1])
        || future_uses
            .iter()
            .any(|future| future.block != candidate.block || future.point <= candidate.point)
    {
        return Err(PressureRematerializationError::FutureUseMismatch {
            function: function_index,
        });
    }
    let victim = function.virtual_register(candidate.victim).ok_or(
        PressureRematerializationError::MaterializeMismatch {
            function: function_index,
        },
    )?;
    if victim.scalar_type != candidate.scalar_type
        || victim.class != candidate.class
        || victim.origin != candidate.origin
        || victim.definition_site != candidate.definition_site
        || victim.entry_fixed_view.is_some()
        || row.operands[0].class != victim.class
    {
        return Err(PressureRematerializationError::MaterializeMismatch {
            function: function_index,
        });
    }
    let block = function.block(candidate.block).ok_or(
        PressureRematerializationError::MaterializeMismatch {
            function: function_index,
        },
    )?;
    let original = function
        .instruction_in_block(candidate.block, *defining_instruction)
        .ok_or(PressureRematerializationError::MaterializeMismatch {
            function: function_index,
        })?;
    if original.kind
        != (selected_instructions::SelectedInstructionKind::MaterializeI64 {
            value: selected_instructions::SelectedInt64Immediate::from_integer_value(*value)
                .expect("selected immediate fits 64 bits"),
        })
        || original.constraint != row.key
        || original.provenance != *provenance
        || original.operands.as_slice()
            != [selected_structure::operand(
                &row.operands[0],
                candidate.victim,
            )]
    {
        return Err(PressureRematerializationError::MaterializeMismatch {
            function: function_index,
        });
    }
    let range = ranges
        .virtual_registers
        .get(candidate.victim.0 as usize)
        .filter(|range| range.virtual_register == candidate.victim)
        .or_else(|| {
            ranges
                .virtual_registers
                .iter()
                .find(|range| range.virtual_register == candidate.victim)
        })
        .ok_or(PressureRematerializationError::MaterializeMismatch {
            function: function_index,
        })?;
    if !ranges.occurrences(range).iter().any(|occurrence| {
        occurrence.instruction == *defining_instruction
            && occurrence.access == register_model::RegisterOperandAccess::Def
            && occurrence.point < candidate.point
    }) {
        return Err(PressureRematerializationError::MaterializeMismatch {
            function: function_index,
        });
    }
    for future in future_uses {
        let future_instruction = function
            .instruction_in_block(candidate.block, future.instruction)
            .or_else(|| {
                let terminator = selected_instructions::terminator_instruction(&block.terminator);
                (terminator.id == future.instruction).then_some(terminator)
            })
            .ok_or(PressureRematerializationError::FutureUseMismatch {
                function: function_index,
            })?;
        let mut matching = future_instruction
            .operands
            .iter()
            .filter(|operand| operand.operand == future.operand);
        let (Some(matched), None) = (matching.next(), matching.next()) else {
            return Err(PressureRematerializationError::FutureUseMismatch {
                function: function_index,
            });
        };
        if matched.virtual_register != candidate.victim
            || matched.access != RegisterOperandAccess::Use
            || matched.fixed_view.is_some()
            || matched.class != candidate.class
        {
            return Err(PressureRematerializationError::FutureUseMismatch {
                function: function_index,
            });
        }
    }
    // Dense ID validation in `function_plans` guarantees `0..instruction_count`
    // and `0..virtual_registers.len()` are contiguous, so the next fresh IDs are
    // simply the current counts.
    let fresh_instruction = SelectedInstructionId(selected_structure::instruction_count(
        function_index,
        function,
    )?);
    let fresh_register = VirtualRegisterId(
        u32::try_from(function.virtual_registers.len()).map_err(|_| {
            PressureRematerializationError::IdentifierOverflow {
                function: function_index,
            }
        })?,
    );
    Ok(Some(PressureRematerializationAction {
        block: candidate.block,
        pressure_point: candidate.point,
        victim: candidate.victim,
        current_view,
        reclaimed_view,
        original_materialize: *defining_instruction,
        source_value: *source_value,
        value: *value,
        rewrites: future_uses
            .iter()
            .map(|future| PressureRematerializationRewrite {
                point: future.point,
                instruction: future.instruction,
                operand: future.operand,
            })
            .collect(),
        fresh_materialize: fresh_instruction,
        result_virtual_register: fresh_register,
        materialize_constraint: row.key,
    }))
}
