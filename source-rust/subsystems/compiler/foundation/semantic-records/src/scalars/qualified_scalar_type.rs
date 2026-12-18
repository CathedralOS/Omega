// Pairs a `ScalarType` with its `ScalarQualificationSetId`, defaulting
// unqualified conversions to `ScalarQualificationSetId::ZERO`.

use crate::{ScalarQualificationSetId, ScalarType};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct QualifiedScalarType {
    pub scalar_type: ScalarType,
    pub qualifications: ScalarQualificationSetId, // `ScalarQualificationSetId::ZERO` means unqualified.
}

impl From<ScalarType> for QualifiedScalarType {
    fn from(scalar_type: ScalarType) -> Self {
        Self {
            scalar_type,
            qualifications: ScalarQualificationSetId::ZERO,
        }
    }
}
