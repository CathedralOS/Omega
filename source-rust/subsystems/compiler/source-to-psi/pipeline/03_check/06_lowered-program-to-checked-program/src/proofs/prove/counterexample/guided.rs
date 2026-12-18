//! Disjunction-, bitfield-, and static-read-guided scalar model search.
//!
//! Runs only after the fast extremal and endpoint seed passes fail to find a
//! counterexample. Every proposed assignment is validated strictly against all
//! original assumptions, axioms, and the goal before returning `true`, so this
//! search can only prune provably-false searches and never weakens verification.
//!
//! Layout:
//! - [`hints`]: extracts bitfield, integer equality/order, negated-goal, and
//!   unit-disjunction hints from the prover's facts.
//! - [`constraints`]: represents `BitfieldConstraint`, `TightRange`, join
//!   arithmetic hints, and `GuidedHints` relaxation/solving.
//! - [`structural_reads`]: resolves static/indexed structural read paths and
//!   provides `ReadAwareBindings` for clause evaluation.
//! - [`eval`]: allocation-free fast scalar and proposition evaluation.
//! - [`assignment`]: builds concrete scalar and structural-read models from
//!   collected hints and disjunction arms.
//! - [`search`]: top-level guided counterexample search, endpoint model
//!   filling, and disjunction branch selection.

use super::*;

mod assignment;
mod constraints;
mod eval;
mod hints;
mod search;
mod structural_reads;
#[cfg(test)]
mod tests;

use assignment::GuidedFail;
use constraints::{
    GuidedHints, JoinArithmeticHint, JoinArithmeticKind, TightRange, is_signed_integer,
    mark_arm_join_outputs, narrow_bound_raw, relax_var_orders, scalar_from_raw,
    solve_join_arithmetic, width_mask_u128,
};
use eval::{RowsAnyFallbackLookup, eval_prop_fast};
pub(super) use eval::{RowsFallbackLookup, eval_scalar_fast, eval_scalar_prop_fast};
use search::{
    arm_compatible_with_intervals, for_each_conjunctive_disjunction, scalar_type_extremal,
};
use structural_reads::{
    ReadAwareBindings, StructuralReadKey, find_read_value, proposition_has_structural_read,
    resolve_read_path, term_has_structural_read,
};
