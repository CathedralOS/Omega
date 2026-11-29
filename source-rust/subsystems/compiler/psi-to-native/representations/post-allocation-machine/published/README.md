# Post-allocation machine body ready for frame planning

`MachineBody` is the issued stage 08-to-09 handoff. It pairs the post-allocation
`PostAllocationMachineProgram` with the body's `NativeBodyFacts`. Only stage 08
may issue it; frame planning consumes it without linking stage 08.

Optional replay evidence (`RetainedPostAllocationMachine`) stays outside this
representation, returned separately by stage 08 only when the body retains stage
inputs for explicit object verification.

Start at [`src/lib.rs`](src/lib.rs). Constructing `MachineBody` requires the
capability in [`issuer/`](issuer/src/lib.rs), which dependency rules reserve to
post-allocation machine lowering and this crate.
