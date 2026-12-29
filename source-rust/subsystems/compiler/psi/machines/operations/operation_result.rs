// Support module defining `OperationResult` and `StructuralOperationResult` for operation outputs.

use crate::{
    StructuralMultiplicity, StructuralPathQualification, StructuralPathSegment, ValueDeclaration,
};
use semantic_vocabulary::{ClaimId, PlaceId, StructuralDomainId, StructuralTypeId};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OperationResult {
    Unit,
    Scalar(ValueDeclaration),
    Structural(crate::SlabItem<StructuralOperationResult>), // Wave-packed 16-byte slab handle so `OperationResult` stays <= 48 bytes with zero per-result `Arc` allocations.
}

impl OperationResult {
    pub fn as_structural(&self) -> Option<&StructuralOperationResult> {
        let OperationResult::Structural(structural) = self else {
            return None;
        };
        Some(structural)
    }

    pub fn structural_mut(&mut self) -> Option<&mut StructuralOperationResult> {
        let OperationResult::Structural(structural) = self else {
            return None;
        };
        Some(&mut **structural)
    }

    pub const fn as_scalar(&self) -> Option<ValueDeclaration> {
        let OperationResult::Scalar(scalar) = self else {
            return None;
        };
        Some(*scalar)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructuralOperationResult {
    pub place: PlaceId,
    pub structural_type: StructuralTypeId,
    pub multiplicity: StructuralMultiplicity,
    pub qualifications: crate::ThinList<StructuralDomainId>,
    pub projected_qualifications: crate::ThinList<StructuralPathQualification>,
    pub additional_input_qualifications: crate::ThinList<StructuralPathQualification>,
    pub qualification_establishments: crate::ThinList<crate::ResultQualificationEstablishment>,
    pub claims: crate::ThinList<StructuralResultClaimBinding>,
}

impl StructuralOperationResult {
    pub const fn is_unrestricted_plain(&self) -> bool {
        matches!(self.multiplicity, StructuralMultiplicity::Unrestricted)
            && self.qualifications.is_empty()
            && self.projected_qualifications.is_empty()
            && self.claims.is_empty()
    }

    pub const fn is_affine_plain(&self) -> bool {
        matches!(self.multiplicity, StructuralMultiplicity::Affine)
            && self.qualifications.is_empty()
            && self.projected_qualifications.is_empty()
            && self.claims.is_empty()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructuralResultClaimBinding {
    pub claim: ClaimId,
    /// Shared across identical type-catalogue claim paths so large modules do
    /// not allocate hundreds of thousands of duplicate path vectors.
    pub path: std::sync::Arc<[StructuralPathSegment]>,
}

impl OperationResult {
    pub const fn scalar(&self) -> Option<ValueDeclaration> {
        match self {
            Self::Unit | Self::Structural(_) => None,
            Self::Scalar(value) => Some(*value),
        }
    }

    pub const fn scalar_ref(&self) -> Option<&ValueDeclaration> {
        match self {
            Self::Unit | Self::Structural(_) => None,
            Self::Scalar(value) => Some(value),
        }
    }

    pub fn structural(&self) -> Option<&StructuralOperationResult> {
        match self {
            Self::Unit | Self::Scalar(_) => None,
            Self::Structural(value) => Some(value),
        }
    }

    pub const fn expect_scalar(&self) -> ValueDeclaration {
        match self {
            Self::Scalar(value) => *value,
            Self::Unit | Self::Structural(_) => panic!("operation has no scalar result"),
        }
    }
}

#[cfg(test)]
mod size_tests {
    use super::OperationResult;

    #[test]
    fn operation_result_stays_compact() {
        assert!(
            std::mem::size_of::<OperationResult>() <= 48,
            "OperationResult grew unexpectedly to {} bytes",
            std::mem::size_of::<OperationResult>(),
        );
    }
}
