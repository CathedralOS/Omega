// Support module for `driver::image`: composes the closed physical call graph
// before any body is encoded so we derive finite stack demand across the root
// and only the callbacks actually invoked by retained foreign calls (matching
// the independent object readback route).

use super::callback_thunks::PlannedPrivateBody;
use crate::driver::register::compile_body::PreparedPhysicalBody;
use diagnostics::Diagnostic;
use entry_planning::{CallbackStackEntry, CallbackStackError, derive_callback_stack};
use machine_code::physical_stack::StackDemand;
use provider_admission::realization_error;

pub(super) fn plan(
    body: &PreparedPhysicalBody,
    private: &[PlannedPrivateBody],
    cohort_member: Option<semantic_vocabulary::MachineId>,
) -> Result<StackDemand, Vec<Diagnostic>> {
    derive_callback_stack(
        &body.stage.facts().physical.stack,
        cohort_member,
        private.iter().map(|private| CallbackStackEntry {
            identity: private.identity,
            program: &private.callable.body.stage.facts().physical.stack,
            bridge: private
                .entry
                .bridge()
                .map(|bridge| (bridge.frame_bytes(), bridge.call_stack_bias())),
        }),
    )
    .map_err(|error| {
        let reason = match error {
            CallbackStackError::MissingBody => {
                "callback stack requirement has no retained physical body"
            }
            CallbackStackError::Cycle(_) => {
                "callback stack demand has a cyclic executable dependency"
            }
            CallbackStackError::EntryCostOverflow(_) => "private entry stack demand overflows",
            CallbackStackError::Body(error) => {
                return realization_error("physical program stack", format!("{error:?}"));
            }
        };
        realization_error("physical program stack", reason)
    })
}
