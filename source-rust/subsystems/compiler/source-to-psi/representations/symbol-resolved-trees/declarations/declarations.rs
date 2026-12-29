//! Authored declaration selections carried from resolved source through typing and lowering.
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We anchor the `source_declarations` crate here, grouping Build product
// declaration selections (`declaration_selection`) and top-level Build root
// and wire-compatibility selection records (`source_selections`).

// Scope boundary: these types carry Build declaration selection records into
// typing, lowering, and Build evaluation.

pub mod declaration_selection;
pub mod source_selections;
