// Stage 09's second phase binds guarded installations against the complete
// retained physical program and seals each body for Stage 11 encoding.
//
// After every body is framed, the driver measures each retained installed
// handler and collects them into `RetainedHandlerMeasurements` (sorted and
// deduplicated by `(installation_machine, operation, placement_index)`). When
// binding a `PreparedFunctionBody`, we match each installation guard in that
// body against its exact retained measurement — destructuring every non-arrival
// field so any future field addition forces an explicit check — verify the
// resulting `BoundInstallationAuthority`, plan any fixed-activation calls
// referenced by the body, and issue a `BoundFunctionBody` through
// `bound_framed_machine::issuer::BINDER`.
//
// This module only binds already-prepared bodies against already-measured
// handlers. Per-handler stack and fault measurement lives in
// `installed_handlers.rs`; entry-recipe sealing lives in `entries.rs`.
//
// Guard-matching and duplicate-rejection unit tests live in `tests.rs`.

use installation_admission::{BoundInstallationAuthority, PlannedInstallationResources};
use installation_conditions::{InstalledInterruptStackRequirement, InstalledPhysicalStackRoot};
/// Bind planner-issued entry recipes for encoding. Callable entries leave their CPU
/// measurements here once installation binding has used them.
pub mod entries;

pub mod installed_handlers;
use frame_planning::PhysicalFrameProgram;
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

pub fn bind_function_body(
    body: crate::imports::PreparedFunctionBody,
    handlers: &RetainedHandlerMeasurements,
    root: Option<InstalledPhysicalStackRoot>,
) -> Result<BoundFunctionBody, &'static str> {
    let (program, facts, resources) = body.into_parts();
    let installations = Arc::new(bind_frame(&program.frame, resources, handlers, root)?);
    let mut fixed_activations: Vec<
        bound_framed_machine::entries::BoundFixedActivationCall<crate::PhysicalRecipeOrigin>,
    > = Vec::new();
    for call in program
        .frame
        .instructions
        .functions
        .iter()
        .flat_map(|function| &function.normalized_foreign_calls)
    {
        let binding = &call.call.binding;
        if binding.fixed_activation().is_some()
            && !fixed_activations
                .iter()
                .any(|planned| &planned.parts().call().binding == binding)
        {
            fixed_activations.push(crate::fixed_activation::plan_call(
                &program.frame,
                installations.for_entry_planning(),
                binding,
            )?);
        }
    }
    let publication = Arc::new(BoundBodyContracts {
        facts,
        installations: Arc::clone(&installations),
    });
    let subject = publication.encoding_subject(program.frame.frame.shared_plan())?;
    let retain_original = publication.facts.semantic.retains_stage_inputs();
    let check_branches = publication.needs_installed_branch_checks();
    let requirements = machine_code::layout::BoundEncodingRequirements::new(
        subject,
        publication,
        retain_original,
        check_branches,
    );
    Ok(BoundFunctionBody::from_binding(
        bound_framed_machine::issuer::BINDER,
        program,
        installations,
        fixed_activations,
        requirements,
    ))
}

/// Join each installer operand to the measured private body at that exact placement.
fn bind_frame(
    frame: &PhysicalFrameProgram,
    resources: Arc<PlannedInstallationResources>,
    handlers: &RetainedHandlerMeasurements,
    root: Option<InstalledPhysicalStackRoot>,
) -> Result<BoundInstallationAuthority, &'static str> {
    let requirements = resources.installed_stack_requirements();
    let measured = if requirements.is_empty() {
        Vec::new()
    } else {
        requirements
            .iter()
            .map(|guard| handlers.measure_guard(guard))
            .collect::<Result<Vec<_>, _>>()?
    };
    BoundInstallationAuthority::verify(&frame.instructions, &frame.frame, resources, measured, root)
}

#[cfg(test)]
mod tests;
