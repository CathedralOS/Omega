// Placeholder frame and resolved-layout plans for unit tests that need a valid handle to point at without reading its rows.

use std::sync::Arc;

use machine_code::{ResolvedMachineLayout, TargetFrameLayoutPlan};
use target::NativeTarget;

pub(crate) fn frame_plan() -> Arc<TargetFrameLayoutPlan> {
    Arc::new(machine_code::test_support::placeholder_frame_plan(
        Vec::new(),
    ))
}

pub(crate) fn resolved_layout() -> Arc<ResolvedMachineLayout> {
    let machine = machine_code::test_support::placeholder_machine();
    Arc::new(ResolvedMachineLayout {
        machine: post_allocation_machine::PostAllocationMachinePlanHandle::of(machine),
        selected: selected_instructions::SelectedInstructionPlanHandle::of(&machine.selected),
        pre_layout: machine_code::test_support::placeholder_encoding(),
        target: NativeTarget::linux_x64(),
        policy: machine_code::SelectedFunctionLayoutPolicy::PerFunctionCanonicalShapeV1,
        functions: Vec::new(),
    })
}
