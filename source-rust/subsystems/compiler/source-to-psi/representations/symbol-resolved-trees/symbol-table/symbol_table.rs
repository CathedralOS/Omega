#![deny(clippy::wildcard_enum_match_arm)]
// We own the captured source catalogue (`source_inputs`) and source-level
// symbol bindings, builtin inventories, and bundled-core custody gates
// (`source_symbols`) consumed by Stage 02 additive side-table resolution.

// Scope boundary: these source inputs and seeded language choices belong
// strictly to source resolution and never cross into native compilation.
// Completed semantic IDs and portable records live in `semantic-vocabulary`.
#![forbid(unsafe_code)]

#[path = "source_inputs/source_inputs.rs"]
pub mod source_inputs;
pub mod source_symbols;
