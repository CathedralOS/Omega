// Support module for `literal_fold::compute`: validates dense instruction/vreg
// IDs across every function in a plan, derives and applies literal folds per
// function, and remaps facts for surviving registers.

use selected_instructions::{SelectedFunction, SelectedInstructionPlan};

use crate::selected_rewrites::{FunctionLiteralFold, LiteralFoldError, ValidatedSelectedAnalysis};

use super::actions::derive_actions;
use super::constraints::AdmittedPairs;
use super::function_rewrite::apply_actions;
use crate::selected_rewrites::rewrites::block_edges::block_instruction_ids;

pub(crate) fn derive_function_folds(
    selected: &impl ValidatedSelectedAnalysis,
    rows: &AdmittedPairs<'_>,
) -> Result<(Vec<FunctionLiteralFold>, SelectedInstructionPlan), LiteralFoldError> {
    let source_plan = selected.selected_plan();
    let mut transformed = source_plan.clone();
    let mut functions = Vec::with_capacity(source_plan.functions.len());
    let mut updates = Vec::new();

    for (function_index, source) in source_plan.functions.iter().enumerate() {
        validate_dense_identifiers(function_index, source)?;

        let actions = if source_plan
            .contracts
            .function_abi(source.machine)
            .is_some_and(|abi| abi.assembly_verbatim || abi.assembly_hardware_entry.is_some())
        {
            Vec::new()
        } else {
            derive_actions(source, rows)
        };
        if !actions.is_empty() {
            apply_actions(
                function_index,
                &mut transformed.functions[function_index],
                &actions,
                rows,
            )?;
            if source_plan
                .contracts
                .selected_value_ranges(source.machine)
                .is_some()
            {
                let mut removed: Vec<_> = actions.iter().map(|action| action.victim).collect();
                updates.extend(crate::selected_rewrites::rewrites::remove_register_ranges(
                    &source_plan.contracts,
                    source.machine,
                    &mut removed,
                ));
            }
        }
        functions.push(FunctionLiteralFold {
            machine: source.machine,
            actions,
        });
    }
    crate::selected_rewrites::rewrites::publish_range_updates(&mut transformed.contracts, updates);

    Ok((functions, transformed))
}

fn validate_dense_identifiers(
    function_index: usize,
    function: &SelectedFunction,
) -> Result<(), LiteralFoldError> {
    if !function.ids_are_positions() {
        return Err(LiteralFoldError::FunctionMismatch {
            function: function_index,
        });
    }
    let mut ids = function
        .blocks
        .iter()
        .flat_map(block_instruction_ids)
        .collect::<Vec<_>>();
    ids.sort_unstable();
    let count = u32::try_from(ids.len()).map_err(|_| LiteralFoldError::WorkOverflow)?;
    if ids != (0..count).collect::<Vec<_>>() {
        return Err(LiteralFoldError::FunctionMismatch {
            function: function_index,
        });
    }
    Ok(())
}
