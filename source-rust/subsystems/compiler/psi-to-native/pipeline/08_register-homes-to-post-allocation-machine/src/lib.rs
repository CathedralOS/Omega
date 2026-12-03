#![forbid(unsafe_code)]

#[path = "../plan_post_allocation_machine.rs"]
mod machine;

pub use machine::{
    OptimizedPostAllocationMachinePipelineError, PostAllocationMachineOutput,
    RetainedPostAllocationMachine, stage_optimized_post_allocation_machine_plan,
};
