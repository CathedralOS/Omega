// Support module defining field initializers and value states for record and structural-case constructors.

use semantic_vocabulary::{ObligationId, StructuralFieldId, ValueId};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordFieldInitializer {
    pub field: StructuralFieldId,
    pub value: RecordFieldValue,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecordFieldValue {
    /// The slot has storage but owns no value until an establishing store.
    Uninitialized,
    /// A mutable literal stores this unqualified zero before its owner proves
    /// the field predicate. Issuance and prerequisite membership are checked
    /// on the constructor, independently of that predicate.
    PendingScalar {
        value: ValueId,
    },
    Scalar {
        value: ValueId,
        range_obligation: Option<ObligationId>,
    },
    Structural(crate::StructuralArgument),
}

impl RecordFieldValue {
    pub const fn range_obligation(&self) -> Option<ObligationId> {
        match self {
            Self::Scalar {
                range_obligation, ..
            } => *range_obligation,
            Self::Uninitialized | Self::PendingScalar { .. } | Self::Structural(_) => None,
        }
    }

    pub const fn as_structural(&self) -> Option<&crate::StructuralArgument> {
        let RecordFieldValue::Structural(structural) = self else {
            return None;
        };
        Some(structural)
    }
}
