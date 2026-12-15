use super::{super::AllocatedCalleeSavedRequirementError, DirectTraversal};

pub(crate) fn derive(
    traversal: &mut DirectTraversal<'_>,
    selected: &selected_instructions::SelectedFunctions,
    contracts: &selected_instructions::SelectedProgramContracts,
    homes: &[crate::allocation::FunctionRegisterHomes],
) -> Result<(), AllocatedCalleeSavedRequirementError> {
    if selected.len() != homes.len() {
        return Err(AllocatedCalleeSavedRequirementError::FunctionRosterMismatch);
    }
    for (function, homes) in selected.iter().zip(homes) {
        if contracts
            .function_abi(function.machine)
            .is_some_and(|abi| abi.assembly_hardware_entry.is_some())
        {
            traversal.walk_hardware_entry_function(function, homes)?;
        } else {
            traversal.walk_function(function, homes)?;
        }
    }
    Ok(())
}
