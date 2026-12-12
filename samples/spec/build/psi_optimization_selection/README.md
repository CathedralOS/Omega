# Selecting a Psi optimization

Both Builds bind the same empty program. The [accepted Build](positive/build.omg) selects `ControlFlowCleanup`, which can run even when it has nothing to rewrite. The [refused Build](invalid_selection/build.omg) deliberately spells `StateSpecialization` with an **s** in place of the **z**. [Exact selection](../../../../wiki/spec/build/optimizations.md#exact-selection) requires the compiler to reject the unknown name and identify it in the diagnostic.

The Rust compiler implements `StateSpecialization`. The self-hosted compiler still rejects that correctly spelled selection. Its Build policy tests cover that refusal separately.
