// End-to-end integration test binary for compile-time constants and constant-position
// evaluation. We wire together the `constants/` submodules over the shared `program`
// and `support` harnesses so each feature runs through `--check`, Psi interpretation,
// and native build/execution with positive and negative twins: closed const arguments,
// computed array extents, demand-ordered evaluation, constant array indexing, generic
// data constants, imported initializer calls, nested static callbacks, nominal const
// extents, target-common selected providers, and unannotated constant inference.

// We intentionally keep this suite at the CLI/product boundary rather than asserting
// internal compiler tables. Single-stage evaluation, demand ordering, and prepared
// tree handoffs live in `source-rust/subsystems/compiler/source-to-psi/` (for example
// `compile_time_invocations/demand_order.rs` and stage 04/05 preparation tests); here
// we prove that evaluated constant values survive lowering, Psi, and native codegen
// unchanged, and that invalid twins fail at the responsible source location.

// Governs `wiki/spec/language/constants.md`, `wiki/spec/language/generics.md`, and
// `wiki/spec/language/numeric_values.md#literal-landing-and-destinations`. Fixtures
// live under `source-rust/application/tests/fixtures/constants/` and
// `tests/fixtures/generics/`.

#[path = "../../support/program.rs"]
mod program;
#[path = "../../support/mod.rs"]
mod support;

mod closed_const_arguments;
mod computed_array_extent;
mod computed_constant_order;
mod constant_array_index;
mod definition_const_expression;
mod generic_data_constants;
mod initializer_calls;
mod nested_static_callbacks;
mod nominal_const_extent;
mod selected_providers;
mod unannotated_constants;
