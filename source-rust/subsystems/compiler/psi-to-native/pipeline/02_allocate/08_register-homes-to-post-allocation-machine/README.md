# Lower allocated homes to a machine plan

`stage_optimized_post_allocation_machine_plan` consumes the allocator's sealed
[`AllocatedBody`](../../representations/register-homes/published) and publishes
a [`MachineBody`](../../representations/post-allocation-machine/published) for
frame planning. It reads assigned homes, liveness ranges, legality, preservation
and publication facts from that representation.

This stage does not depend on the allocator implementation and cannot acquire
the capability that issues its input. Frame planning consumes `MachineBody`
without linking this stage. Optional `RetainedPostAllocationMachine` replay
evidence is returned separately only when the body requests verification, and
stays with the native driver and published-object verification.

Start at [`plan_post_allocation_machine.rs`](plan_post_allocation_machine.rs); `plan` constructs the machine
operations and the selected optimization phase transforms that plan.
