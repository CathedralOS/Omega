# Rewrite selected instructions

`optimize_selected_instructions` receives instruction selection's issued
[`SelectedInstructionBody`](../../../representations/selected-instructions/selection),
runs the requested rewrite phase, and publishes a
[`SelectedBody`](../../../representations/selected-instructions/published) for
register allocation. An identity run still publishes completed liveness and
live ranges; a rewrite can also publish its allocation-legality facts.

The stage returns that representation and optional `SelectedOptimizationReplay`
evidence separately. Only the native driver and requested verification use the
evidence. Neither this stage nor allocation links its preceding stage implementation.

Start at [`optimize_selected_instructions.rs`](optimize_selected_instructions.rs).
The shared [`selected-instructions/analyses`](../../../representations/selected-instructions/analyses)
crate computes liveness, ranges and legality for rewrites and register-pressure
recovery without stage 07 linking stage 06. Its private staged views are analysis
scratch; completed inter-stage facts belong to the representation.

[Choosing when to share an intermediate value](src/aegraph/README.md) explains
how instruction selection compares plans and what the measurements support.

## How the selector compares encoded sizes

The extractor compares the bytes of competing legal covers before their latency and register-pressure scores. The target encoders use the [same assumed registers as the measurements](src/aegraph/byte_measurements.md). If an alternative has no price, the entire comparison keeps the latency model. No alternative is discarded for lack of a price. The offline solver still chooses its own cover independently.

A sign-extended x86-64 factor can occupy the immediate field of a multiply. For example, multiplying by 48 costs four bytes in this form. A register multiply costs seven bytes with the assumed distinct low registers, plus five bytes if it alone needs the constant. A shifted add followed by a shift costs eleven bytes. When another output needs 48, the immediate product still costs four bytes, but its plan must also pay for that output. The graph keeps all legal alternatives. It preserves a checked product's obligation and accepted fact only when the result and both original operands match.

The tree estimate can charge a shared expression twice. A second estimate assumes all potentially shared expressions are available. The selector scores both complete schedules and then tries reuse of only the values in the better schedule. For example, reading two multiply inputs again in an Arm64 multiply-add can require saving them across an earlier output. An add using their existing product can avoid those saves. These estimates propose plans and do not guarantee a minimum.

The last comparison prices the original and proposed sequences after placement, with copies and preserved inputs included. Only the winning sequence publishes new registers and instruction IDs. A size tie can still favor a faster or smaller schedule. The model cannot predict the final register assignment, coalescing or spills. A lower byte count does not guarantee faster execution.
