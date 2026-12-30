// Match installation guards against retained handler measurements during
// streamed binding. Entry recipes are sealed separately in entries.rs.

use installation_admission::BoundInstallationAuthority;
use installation_conditions::InstalledInterruptStackRequirement;
/// Bind planner-issued entry recipes for encoding. Callable entries leave their CPU
/// measurements here once installation binding has used them.
pub mod entries;

pub mod installed_handlers;

use installed_handlers::MeasuredInstalledHandler;
use std::sync::Arc;

type HandlerKey = (
    semantic_vocabulary::MachineId,
    semantic_vocabulary::OperationId,
    usize,
);

#[inline]
fn handler_key(row: &InstalledInterruptStackRequirement) -> HandlerKey {
    (row.installation_machine, row.operation, row.placement_index)
}

/// One canonical measurement per actually demanded handler in the final body roster.
#[derive(Debug, Default)]
pub struct RetainedHandlerMeasurements {
    rows: Vec<InstalledInterruptStackRequirement>, // Sorted and deduplicated by `handler_key`; every row has `arrival == None`, finite `own_bytes`, and power-of-two `alignment`.
}
impl RetainedHandlerMeasurements {
    pub fn new(
        rows: impl IntoIterator<Item = MeasuredInstalledHandler>,
    ) -> Result<Self, &'static str> {
        Self::from_rows(
            rows.into_iter()
                .map(MeasuredInstalledHandler::into_requirement),
        )
    }
    fn from_rows(
        rows: impl IntoIterator<Item = InstalledInterruptStackRequirement>,
    ) -> Result<Self, &'static str> {
        let iter = rows.into_iter();
        let mut collected = Vec::with_capacity(iter.size_hint().0);
        for row in iter {
            if row.arrival.is_some()
                || row.own_bytes().is_none()
                || !row.alignment.is_power_of_two()
            {
                return Err("retained handler measurement is not a finite uncomposed stack demand");
            }
            collected.push(row);
        }
        if collected.len() > 1 && !collected.is_sorted_by_key(handler_key) {
            collected.sort_unstable_by_key(handler_key);
        }
        if collected
            .windows(2)
            .any(|pair| handler_key(&pair[0]) == handler_key(&pair[1]))
        {
            return Err("retained installed handler measurement is duplicated");
        }
        Ok(Self { rows: collected })
    }
    pub(crate) fn measure_guard(
        &self,
        guard: &InstalledInterruptStackRequirement,
    ) -> Result<InstalledInterruptStackRequirement, &'static str> {
        let key = handler_key(guard);
        let row_index = self
            .rows
            .binary_search_by_key(&key, handler_key)
            .map_err(|_| "installed stack guard has no retained physical handler")?;
        let retained = &self.rows[row_index];
        // Composition is checked below against the complete admitted scope.
        // Exhaustively destructure every non-arrival field so new fields are checked at compile time.
        let InstalledInterruptStackRequirement {
            installation_machine,
            arrival: _,
            fault_exclusion,
            psi,
            target,
            operation,
            placement_index,
            entry,
            entry_plan,
            body_bytes,
            bridge_bytes,
            call_stack_bias,
            alignment,
        } = retained;
        if *installation_machine != guard.installation_machine
            || *fault_exclusion != guard.fault_exclusion
            || *psi != guard.psi
            || *target != guard.target
            || *operation != guard.operation
            || *placement_index != guard.placement_index
            || *entry != guard.entry
            || *entry_plan != guard.entry_plan
            || *body_bytes != guard.body_bytes
            || *bridge_bytes != guard.bridge_bytes
            || *call_stack_bias != guard.call_stack_bias
            || *alignment != guard.alignment
        {
            return Err("installed stack guard differs from the retained handler measurement");
        }
        Ok(retained.clone())
    }
}

use physical_program::BoundBodyContracts;
pub type BoundBodyPublication = Arc<BoundBodyContracts>;

pub type BoundFunctionBody = bound_framed_machine::BoundFunctionBody<
    frame_planning::FrameRecipeOrigin,
    crate::PhysicalRecipeOrigin,
    BoundInstallationAuthority,
    BoundBodyPublication,
>;

#[cfg(test)]
mod tests;
