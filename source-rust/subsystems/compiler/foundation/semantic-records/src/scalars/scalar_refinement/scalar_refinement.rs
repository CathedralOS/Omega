// We represent a scalar refinement type as a carrier `ScalarType` paired with
// a closed `Proposition` whose only free value is the canonical placeholder
// `ScalarRefinement::SUBJECT` (`ValueId::FIRST`).
//
// `ScalarRefinement::new` enforces closure in two passes:
// 1. We walk the proposition with a 4096-node visit budget
//    (`visit_value_ids_bounded`). Any foreign `ValueId`, structural-place
//    observation, opaque `Proposition::Atom`, or tree exceeding the budget
//    fails closed with `ScalarRefinementError::NotClosed`.
// 2. We build a single-binding `PropositionContext` mapping `SUBJECT` to
//    `carrier` and validate the predicate against it, rejecting any attempt
//    to reinterpret the subject at a different carrier type.
//
// Because `new` guarantees every `ValueId` inside `predicate` is `SUBJECT`,
// `instantiate` can clone the predicate and unconditionally remap every
// `ValueId` to the caller's concrete value without re-checking closure.

// Unit tests live in the sibling `tests.rs`.

use crate::{Proposition, PropositionContext, PropositionError, ScalarType, ValueId};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct ScalarRefinement {
    carrier: ScalarType, // Carrier type bound to `Self::SUBJECT` during validation.
    predicate: Proposition, // Closed over `Self::SUBJECT`; validated against `carrier`.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScalarRefinementError {
    NotClosed, // Foreign value, non-value observation, opaque atom, or visit budget exceeded.
    InvalidPredicate(PropositionError), // Well-closed, but ill-typed or invalid under `carrier`.
}

impl ScalarRefinement {
    // Canonical placeholder substituted with a concrete `ValueId` on `instantiate`.
    pub const SUBJECT: ValueId = ValueId::FIRST;

    pub fn new(carrier: ScalarType, predicate: Proposition) -> Result<Self, ScalarRefinementError> {
        // Fixed visit budget caps pathological trees; `visit_value_ids_bounded`
        // also returns `None` on structural reads or opaque atoms, which we
        // collapse into `NotClosed`.
        let mut remaining = 4096;
        let mut foreign_value = false;
        if predicate.visit_value_ids_bounded(&mut remaining, |value| {
            foreign_value |= value != Self::SUBJECT;
        }) != Some(true)
            || foreign_value
        {
            return Err(ScalarRefinementError::NotClosed);
        }
        let context = PropositionContext::from_value_types([(Self::SUBJECT, carrier)])
            .map_err(ScalarRefinementError::InvalidPredicate)?;
        context
            .validate(&predicate)
            .map_err(ScalarRefinementError::InvalidPredicate)?;
        Ok(Self { carrier, predicate })
    }

    pub fn carrier(&self) -> ScalarType {
        self.carrier
    }

    pub fn predicate(&self) -> &Proposition {
        &self.predicate
    }

    pub fn instantiate(&self, value: ValueId) -> Proposition {
        // Safe to overwrite every `ValueId` unconditionally: `new` rejected any
        // predicate containing a value other than `Self::SUBJECT`.
        self.predicate
            .clone()
            .remapped_value_ids(|_| value)
            .expect("validated single-subject refinement preserves its carrier under renaming")
    }
}

#[cfg(test)]
mod tests;
