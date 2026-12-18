// Support module for `driver::image`: composes the closed physical call graph
// before any body is encoded so we derive finite stack demand across the root
// and only the callbacks actually invoked by retained foreign calls (matching
// the independent object readback route).

use super::callback_thunks::PlannedPrivateBody;
use crate::driver::register::compile_body::PreparedPhysicalBody;
use diagnostics::Diagnostic;
use image_emission::{
    CallbackStackBody, CallbackStackError, derive_callback_stack, derive_cohort_callback_stack,
};
use machine_code::physical_stack::StackDemand;
use provider_admission::realization_error;

pub(super) fn plan(
    body: &PreparedPhysicalBody,
    private: &[PlannedPrivateBody],
) -> Result<StackDemand, Vec<Diagnostic>> {
    plan_internal(
        body,
        private,
        body.stage.program().frame.instructions.entry,
        false,
    )
}

pub(super) fn plan_for_entry(
    body: &PreparedPhysicalBody,
    private: &[PlannedPrivateBody],
    entry: semantic_vocabulary::MachineId,
) -> Result<StackDemand, Vec<Diagnostic>> {
    plan_internal(body, private, entry, true)
}

fn plan_internal(
    body: &PreparedPhysicalBody,
    private: &[PlannedPrivateBody],
    entry: semantic_vocabulary::MachineId,
    allow_cohort_entry: bool,
) -> Result<StackDemand, Vec<Diagnostic>> {
    let root = describe_for_entry(body, entry, 0);
    if allow_cohort_entry {
        derive_cohort_callback_stack(root, private, |body| body.identity, describe_private)
    } else {
        derive_callback_stack(root, private, |body| body.identity, describe_private)
    }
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

fn describe_private(private: &PlannedPrivateBody) -> CallbackStackBody<'_> {
    // Include both the entry bridge's own frame and its call-stack alignment
    // bias so the caller's worst-case stack budget covers the full trampoline.
    let cost = private.entry.bridge().map_or(0, |bridge| {
        u64::from(bridge.frame_bytes()) + u64::from(bridge.call_stack_bias())
    });
    describe(&private.callable.body, cost)
}

fn describe(body: &PreparedPhysicalBody, entry_cost: u64) -> CallbackStackBody<'_> {
    describe_for_entry(
        body,
        body.stage.program().frame.instructions.entry,
        entry_cost,
    )
}

fn describe_for_entry(
    body: &PreparedPhysicalBody,
    entry: semantic_vocabulary::MachineId,
    entry_cost: u64,
) -> CallbackStackBody<'_> {
    let program = &body.stage.facts().physical.stack;
    let callback_count: usize = program
        .functions
        .iter()
        .flat_map(|function| &function.foreign_calls)
        .map(|call| call.invoked_callbacks.len())
        .sum();
    let mut callbacks = Vec::with_capacity(callback_count);
    if callback_count > 0 {
        for function in &program.functions {
            for call in &function.foreign_calls {
                callbacks.extend_from_slice(&call.invoked_callbacks);
            }
        }
    }
    CallbackStackBody {
        program,
        entry,
        callbacks,
        entry_cost,
    }
}
