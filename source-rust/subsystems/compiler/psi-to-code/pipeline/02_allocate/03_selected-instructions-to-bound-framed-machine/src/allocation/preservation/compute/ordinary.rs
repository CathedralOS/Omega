// Walks each selected function and its assigned register homes to collect callee-saved register writes for `preservation::compute`.

use super::{super::AllocatedCalleeSavedRequirementError, DirectTraversal};

pub(crate) fn derive(
    traversal: &mut DirectTraversal<'_>,
    selected: &selected_instructions::SelectedInstructionPlan,
    homes: &[crate::allocation::FunctionRegisterHomes],
) -> Result<(), AllocatedCalleeSavedRequirementError> {
    if selected.functions.len() != homes.len() {
        return Err(AllocatedCalleeSavedRequirementError::FunctionRosterMismatch);
    }
    let count = selected.functions.len();
    traversal.reserve_functions(count);
    if count >= 2 && worker_budget::current_workers() > 1 {
        use worker_budget::prelude::*;
        let physical = traversal.physical();
        let native_saved = traversal.native_saved();
        let walks: Vec<_> = (0..count)
            .into_par_iter()
            .map(|index| {
                let function = &selected.functions[index];
                let function_homes = &homes[index];
                let hardware_entry = selected
                    .contracts
                    .function_abi(function.machine)
                    .is_some_and(|abi| abi.assembly_hardware_entry.is_some());
                let private_windows_x64 = if hardware_entry {
                    false
                } else {
                    selected.uses_private_windows_x64(function.machine)
                };
                DirectTraversal::walk_function_isolated(
                    physical,
                    native_saved,
                    function,
                    function_homes,
                    hardware_entry,
                    private_windows_x64,
                )
            })
            .collect();
        for walk in walks {
            traversal.merge_walk(walk?)?;
        }
        return Ok(());
    }
    for (function, homes) in selected.functions.iter().zip(homes) {
        // Hardware-entry functions carry assembly entry ABI contracts whose
        // preserved register accounting differs from ordinary call-ABI functions.
        if selected
            .contracts
            .function_abi(function.machine)
            .is_some_and(|abi| abi.assembly_hardware_entry.is_some())
        {
            traversal.walk_hardware_entry_function(function, homes)?;
        } else {
            traversal.walk_function(
                function,
                homes,
                selected.uses_private_windows_x64(function.machine),
            )?;
        }
    }
    Ok(())
}
