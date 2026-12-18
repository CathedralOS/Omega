// Entry point for scalar semantic judgments in `psi-semantics`: leaf operation
// schemas and denotations (`leaf_operations/`, `proof_bearing_scalar/`),
// IEEE-754 float domain facts and numeric primitive contracts (`float_facts`,
// `float_meaning_sources`, `numeric_primitives`), packed SIMD array shapes
// (`scalar_array`), storage/layout observations (`scalar_observations`),
// acyclic `u64` ordering (`scalar_ordering`), atomic updates (`atomic_update`),
// byte sequences (`bytes`), and target-dependent range/qualification conditions
// (`conditions/`).
//
// Each submodule owns a single target-neutral semantic contract over `TerminalPsi`
// so Stage 06 checking, the Psi interpreter, and native lowering share the same
// definitions rather than duplicating operation rules.

pub(crate) mod atomic_update;
#[path = "proof_bearing_scalar/proof_bearing_scalar.rs"]
pub(crate) mod proof_bearing_scalar;
pub(crate) mod scalar_array;

#[path = "conditions/scalar_field_requirements.rs"]
pub(crate) mod scalar_field_requirements;
#[path = "leaf_operations/schema.rs"]
pub(crate) mod scalar_leaf_schema;
#[path = "leaf_operations/semantics.rs"]
pub(crate) mod scalar_leaf_semantics;
#[path = "scalar_observations/scalar_observations.rs"]
pub(crate) mod scalar_observations;
#[path = "scalar_ordering/scalar_ordering.rs"]
pub mod scalar_ordering;

#[cfg(test)]
mod symbolic_integer_widths;

#[cfg(test)]
#[path = "leaf_operations/trapping_integer_tests.rs"]
mod trapping_integer_tests;

#[path = "bytes/bytes.rs"]
pub(crate) mod bytes;
pub mod float_facts;
pub mod float_meaning_sources;
pub mod numeric_primitives;
#[path = "conditions/scalar_conditions.rs"]
pub mod scalar_conditions;
#[path = "conditions/scalar_qualifications.rs"]
pub mod scalar_qualifications;
#[path = "conditions/scalar_target_ranges/scalar_target_ranges.rs"]
pub(crate) mod scalar_target_ranges;
