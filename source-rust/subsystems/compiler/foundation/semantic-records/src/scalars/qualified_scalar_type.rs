// Pairs a `ScalarType` with its `ScalarQualificationSetId` and `ScalarSecrecy`,
// defaulting unqualified public conversions to `ScalarQualificationSetId::ZERO`
// and `ScalarSecrecy::Public`.

use crate::{ScalarQualificationSetId, ScalarType};

/// Sensitivity classification of a scalar value or scalar storage leaf.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, record_storage::Record,
)]
pub enum ScalarSecrecy {
    #[default]
    Public,
    Secret,
}

impl ScalarSecrecy {
    pub const fn is_public(self) -> bool {
        matches!(self, Self::Public)
    }

    pub const fn is_secret(self) -> bool {
        matches!(self, Self::Secret)
    }

    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Public, Self::Public) => Self::Public,
            (Self::Secret, Self::Public)
            | (Self::Public, Self::Secret)
            | (Self::Secret, Self::Secret) => Self::Secret,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct QualifiedScalarType {
    pub scalar_type: ScalarType,
    pub qualifications: ScalarQualificationSetId, // `ScalarQualificationSetId::ZERO` means unqualified.
    pub secrecy: ScalarSecrecy,
}

impl QualifiedScalarType {
    pub const fn plain(scalar_type: ScalarType) -> Self {
        Self {
            scalar_type,
            qualifications: ScalarQualificationSetId::ZERO,
            secrecy: ScalarSecrecy::Public,
        }
    }

    pub const fn secret(scalar_type: ScalarType) -> Self {
        Self {
            scalar_type,
            qualifications: ScalarQualificationSetId::ZERO,
            secrecy: ScalarSecrecy::Secret,
        }
    }
}

impl From<ScalarType> for QualifiedScalarType {
    fn from(scalar_type: ScalarType) -> Self {
        Self::plain(scalar_type)
    }
}
