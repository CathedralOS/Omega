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
