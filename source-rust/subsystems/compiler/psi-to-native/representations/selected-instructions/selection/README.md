# Selected instructions ready for optimization

`SelectedInstructionBody` is the issued stage 05-to-06 handoff. It carries the
selected program, body publication metadata, validated target register
environment, optimization settings and custody core produced by instruction
selection. Only stage 05 may issue it; selected optimization consumes it.

Stage 06 remains the owner of liveness, live-range and allocation-legality
preparation, and publishes its completed [`SelectedBody`](../published) for
register allocation. Keeping the two handoffs distinct prevents either stage
from accepting missing analyses or linking the preceding stage implementation.

Start at [`src/lib.rs`](src/lib.rs). Constructing `SelectedInstructionBody`
requires the capability in [`issuer/`](issuer/src/lib.rs), which dependency
rules reserve to instruction selection and this crate.
