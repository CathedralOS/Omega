mod counts;
mod receipt;
pub(crate) use counts::{FunctionCounts, count_function};
pub use receipt::admit;

use crate::{LiveRangeError, ValidatedLiveness};
pub(super) fn require_liveness_of(
    selected: &impl crate::SelectedProgramView,
    liveness: &ValidatedLiveness,
) -> Result<(), LiveRangeError> {
    if !std::sync::Arc::ptr_eq(&liveness.plan().selected, &selected.shared_selected_plan())
        && *liveness.plan().selected != *selected.selected_plan()
    {
        return Err(LiveRangeError::RootMismatch);
    }
    Ok(())
}
