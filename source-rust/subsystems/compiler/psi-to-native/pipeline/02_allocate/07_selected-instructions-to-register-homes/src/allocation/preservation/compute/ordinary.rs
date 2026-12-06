use super::{super::AllocatedCalleeSavedRequirementError, DirectTraversal};

pub(crate) fn derive(
    traversal: &mut DirectTraversal<'_>,
    selected: &selected_instructions::SelectedFunctions,
    homes: &[crate::allocation::FunctionRegisterHomes],
) -> Result<(), AllocatedCalleeSavedRequirementError> {
    if selected.len() != homes.len() {
        return Err(AllocatedCalleeSavedRequirementError::FunctionRosterMismatch);
    }
    for (function, homes) in selected.iter().zip(homes) {
        traversal.walk_function(function, homes)?;
    }
    Ok(())
}
