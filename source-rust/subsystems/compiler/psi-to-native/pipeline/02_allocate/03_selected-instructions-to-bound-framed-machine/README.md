# Register allocation and post-allocation machine lowering

`stage_register_allocation` consumes the issued
[`SelectedBody`](../../../representations/selected-instructions/published), assigns
physical homes, lowers the admitted allocation onto concrete physical
alternatives, runs post-allocation optimizations, and publishes a sealed
[`MachineBody`](../../../representations/post-allocation-machine/published).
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

## Comparing register placement across graph probes

A joint graph probe repeats register placement for many unchanged functions.
Build the Rust native compiler with `graph-probes` and compare
`OMEGA_GRAPH_FRONTIER=local` with `OMEGA_GRAPH_FRONTIER=homes` in separate
fresh build directories. Both modes reuse graph results. Only `homes`
captures up to 4,096 placement attempts during discovery for use in the
candidate pass. This limits records, and memory varies with their inputs.

Machine identity narrows the search. A match requires equal function index,
selected instructions, live ranges, refined allocation legality, physical
register model, avoided mask and views, and pressure collection mode. A
nonempty pressure buffer or a research baseline or exchange override bypasses
reuse. The result includes either register homes or the failure to find a
compatible home, together with any ordered pressure entries. Recovery uses
those entries to choose its own rewrites. Admission, frame planning and layout
run again. Publication starts without either cache.

The `frontier homes` row counts retained attempts, successful assignment
hits, pressure hits and unmatched candidate attempts. A function can
contribute several attempts during recovery. Compare the measured and
verified rows, the published files and, with `allocation-research` and a
fresh `OMEGA_ALLOCATION_DIR`, the sorted traffic and recovery records.
These counts measure placement work only.
