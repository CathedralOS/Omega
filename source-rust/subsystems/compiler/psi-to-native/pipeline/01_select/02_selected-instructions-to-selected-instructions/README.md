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
