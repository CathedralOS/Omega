# Register allocation and post-allocation machine lowering

`stage_register_allocation` consumes the issued
[`SelectedBody`](../../../representations/selected-instructions/published), assigns
physical homes, lowers the admitted allocation onto concrete physical
alternatives, runs post-allocation optimizations, and publishes a sealed
[`MachineBody`](../../../representations/post-allocation-machine/src/lib.rs).
Its constructor requires the machine-body issuer; later stages cannot
manufacture the product from bare plans.

The plans are shared through `Arc`; publishing does not copy their tables.
`AllocationResult` keeps optional allocation and post-allocation replay
evidence separate from that product. The native driver retains replay evidence
only for requested validators (`FixedFrameCorrespondence`). Frame planning
reads `MachineBody` without linking this transformation crate.

Start at [`allocate_registers.rs`](allocate_registers.rs).
Shared liveness, live-range and legality routines live in
[`selected-instructions/analyses`](../../../representations/selected-instructions/analyses),
so register allocation does not link stage 06. The allocation algorithms live
under `src/allocation/`, and post-allocation machine planning and optimization
live under `src/post_allocation/`.
