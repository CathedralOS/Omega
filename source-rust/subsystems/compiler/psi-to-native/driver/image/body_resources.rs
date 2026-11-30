// Compose the closed physical call graph before any body is encoded. Only
// callbacks actually invoked by a retained foreign call contribute their entry
// cost, matching the independent object readback route.

use super::callback_thunks::PlannedPrivateBody;
use crate::driver::compile_body::PreparedPhysicalBody;
use diagnostics::Diagnostic;
use image_emission::{CallbackStackBody, CallbackStackError, derive_callback_stack};
use machine_code::physical_stack::StackDemand;
use provider_admission::realization_error;

pub(super) fn plan(
    body: &PreparedPhysicalBody,
    private: &[PlannedPrivateBody],
) -> Result<StackDemand, Vec<Diagnostic>> {
    derive_callback_stack(
        describe(body, 0),
        private,
        |body| body.identity,
        |private| {
            let cost = private.entry.bridge().map_or(0, |bridge| {
                u64::from(bridge.frame_bytes()) + u64::from(bridge.call_stack_bias())
            });
            describe(&private.callable.body, cost)
        },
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

fn describe(body: &PreparedPhysicalBody, entry_cost: u64) -> CallbackStackBody<'_> {
    let program = &body.stage.facts().physical.stack;
    CallbackStackBody {
        program,
        entry: body.stage.program().frame.instructions.entry,
        callbacks: program
            .functions
            .iter()
            .flat_map(|function| &function.foreign_calls)
            .flat_map(|call| call.invoked_callbacks.iter().copied())
            .collect(),
        entry_cost,
    }
}
