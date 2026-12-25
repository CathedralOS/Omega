#![deny(clippy::wildcard_enum_match_arm)]
// We index resolved declarations against the captured source catalogue so every
// symbol retains exact source ownership across lookup, module scoping, and
// generated extensions. `source_inputs` stores the admitted source files,
// `source_symbols` builds and queries the symbol hierarchy, `owner_rows` tracks
// per-owner declaration rows, and `source_tables` holds the mutable interners
// for external bindings, semantic domains, and service reaches.

// Scope boundary: these mutable settlement tables and seeded language choices
// belong strictly to source resolution and never cross into native compilation.
// Completed semantic IDs and portable records live in `semantic-vocabulary`.
#![forbid(unsafe_code)]

pub mod owner_rows;
#[path = "source_inputs/source_inputs.rs"]
pub mod source_inputs;
pub mod source_symbols;
pub mod source_tables;
