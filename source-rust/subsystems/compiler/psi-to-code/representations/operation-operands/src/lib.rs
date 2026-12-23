#![deny(clippy::wildcard_enum_match_arm)]
// Shared operation operands carried unchanged from abstract operations into
// target, legalized, and selected machine records.
//
// Each submodule defines one closed operand family so downstream stages do not
// duplicate or drift on operand custody: placement lifecycle roles
// (`access_lifecycles`), native placed-descriptor backing (`access_references`),
// structural call formals and abstract call targets (`calls`), factored
// fixed-width integer arithmetic and shifts (`integer_arithmetic`), structural
// store destinations and witness-instantiated field types (`structural_stores`),
// and value operands (`values`).
//
// Scope boundary: this crate defines target-neutral operand structures,
// construction invariants, and canonical encodings only. Target lowering,
// address calculation, and instruction selection live in downstream stages.
#![forbid(unsafe_code)]

pub mod access_lifecycles;
pub mod access_references;
pub mod calls;
pub mod integer_arithmetic;
pub mod structural_stores;
pub mod values;

pub mod place_facts;
