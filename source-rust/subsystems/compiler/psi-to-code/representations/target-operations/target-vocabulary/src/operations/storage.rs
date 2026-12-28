// Durable scalar and structural storage-home requirements, accessor transfers, and ABI scalar parameter locations before physical residence assignment.

use crate::{TargetStructuralArgumentSource, TargetUnitScalarArgumentSource};
use calling_conventions::MachineRegister;
use calling_conventions::{ConventionalSumLayout, ValueShape};
use semantic_vocabulary::{
    BlockId, OperationId, PlaceId, ScalarType, StructuralDomainId, StructuralTypeId, ValueId,
};
use terminal_psi::{
    StructuralAccess, StructuralMultiplicity, StructuralOperationResult,
    StructuralParameterDeclaration, StructuralPathQualification,
};

/// Storage transported by a generated placed accessor. Scalar results travel
/// in the instruction's scalar result channel. Structural values have homes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AccessorTransfer<Scalar, Index, Result> {
    Scalar {
        replacement: Option<Scalar>,
    },
    Structural {
        replacement: Option<(terminal_psi::StructuralArgument, Vec<Index>)>,
        displaced: Option<Result>,
        shape: ValueShape,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetUnitScalarHomeRequirement {
    pub defining_operation: OperationId,
    pub source_value: ValueId,
    pub scalar_type: ScalarType,
    pub shape: ValueShape,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetStructuralHomeLayout {
    Aggregate(ValueShape),
    /// Case and field tables are shared by all homes and instructions of this type.
    Sum(std::sync::Arc<ConventionalSumLayout>),
}

impl TargetStructuralHomeLayout {
    /// A caller using a tagged result must agree with every case's payload location.
    pub fn checked_shape(
        &self,
        type_id: StructuralTypeId,
        geometry: &calling_conventions::terminal_layout::NativeGeometry<'_>,
    ) -> Option<ValueShape> {
        let declaration = geometry.declaration(type_id).ok()?;
        let is_sum = matches!(
            declaration.shape,
            terminal_psi::sum_or_mixed_shape_pattern!()
        );
        // Sum vs. aggregate layout kinds must match the declaration, not just byte size.
        match (self, is_sum) {
            (Self::Sum(layout), true) => {
                let expected = geometry.sum_layout(type_id).ok()?;
                (layout.as_ref() == &expected).then_some(expected.shape)
            }
            (Self::Aggregate(shape), false) => {
                let expected = geometry.shape(type_id).ok()?;
                (*shape == expected).then_some(expected)
            }
            _ => None,
        }
    }

    pub fn shape(&self) -> ValueShape {
        match self {
            Self::Aggregate(shape) => *shape,
            Self::Sum(layout) => layout.shape,
        }
    }

    pub const fn sum(&self) -> Option<&std::sync::Arc<ConventionalSumLayout>> {
        match self {
            Self::Aggregate(_) => None,
            Self::Sum(layout) => Some(layout),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetStructuralHomeOrigin {
    OperationResult {
        operation: OperationId,
        result: StructuralOperationResult,
    },
    BlockParameter {
        block: BlockId,
        declaration: StructuralParameterDeclaration,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetStructuralHomeRequirement {
    pub origin: TargetStructuralHomeOrigin,
    pub layout: TargetStructuralHomeLayout,
}

impl TargetStructuralHomeRequirement {
    pub const fn operation_result(&self) -> Option<(OperationId, &StructuralOperationResult)> {
        match &self.origin {
            TargetStructuralHomeOrigin::OperationResult { operation, result } => {
                Some((*operation, result))
            }
            TargetStructuralHomeOrigin::BlockParameter { .. } => None,
        }
    }

    pub const fn place(&self) -> PlaceId {
        match &self.origin {
            TargetStructuralHomeOrigin::OperationResult { result, .. } => result.place,
            TargetStructuralHomeOrigin::BlockParameter { declaration, .. } => declaration.place,
        }
    }

    pub const fn structural_type(&self) -> StructuralTypeId {
        match &self.origin {
            TargetStructuralHomeOrigin::OperationResult { result, .. } => result.structural_type,
            TargetStructuralHomeOrigin::BlockParameter { declaration, .. } => {
                declaration.structural_type
            }
        }
    }

    pub const fn multiplicity(&self) -> StructuralMultiplicity {
        match &self.origin {
            TargetStructuralHomeOrigin::OperationResult { result, .. } => result.multiplicity,
            TargetStructuralHomeOrigin::BlockParameter { declaration, .. } => {
                declaration.multiplicity
            }
        }
    }

    pub const fn access(&self) -> StructuralAccess {
        match &self.origin {
            TargetStructuralHomeOrigin::OperationResult { .. } => StructuralAccess::Owned,
            TargetStructuralHomeOrigin::BlockParameter { declaration, .. } => declaration.access,
        }
    }

    pub const fn argument_source(&self) -> TargetStructuralArgumentSource {
        match &self.origin {
            TargetStructuralHomeOrigin::OperationResult { operation, .. } => {
                TargetStructuralArgumentSource::StructuralHome {
                    psi_operation: *operation,
                }
            }
            TargetStructuralHomeOrigin::BlockParameter { block, declaration } => {
                TargetStructuralArgumentSource::BlockParameter {
                    block: *block,
                    place: declaration.place,
                }
            }
        }
    }

    pub fn qualifications(&self) -> &[StructuralDomainId] {
        match &self.origin {
            TargetStructuralHomeOrigin::OperationResult { result, .. } => &result.qualifications,
            TargetStructuralHomeOrigin::BlockParameter { declaration, .. } => {
                &declaration.qualifications
            }
        }
    }

    pub fn projected_qualifications(&self) -> &[StructuralPathQualification] {
        match &self.origin {
            TargetStructuralHomeOrigin::OperationResult { result, .. } => {
                &result.projected_qualifications
            }
            TargetStructuralHomeOrigin::BlockParameter { declaration, .. } => {
                &declaration.projected_qualifications
            }
        }
    }

    pub fn additional_input_qualifications(&self) -> &[StructuralPathQualification] {
        match &self.origin {
            TargetStructuralHomeOrigin::OperationResult { result, .. } => {
                &result.additional_input_qualifications
            }
            TargetStructuralHomeOrigin::BlockParameter { declaration, .. } => {
                &declaration.additional_input_qualifications
            }
        }
    }

    pub const fn has_claims(&self) -> bool {
        match &self.origin {
            TargetStructuralHomeOrigin::OperationResult { result, .. } => !result.claims.is_empty(),
            TargetStructuralHomeOrigin::BlockParameter { .. } => false,
        }
    }
}

pub type TargetUnitWriteOnlyPrimitiveStoreSource = TargetUnitScalarArgumentSource;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScalarParameterLocation {
    Register(MachineRegister),
    IncomingStack {
        byte_offset: u32, // Byte offset in the ABI's incoming stack-argument area, excluding return-address bias.
    },
    /// Multiword fixed integer (`65..=4096` bits) placed across multiple
    /// registers, stack words, or an indirect pointer in `CallPlan`.
    Multiword,
}
