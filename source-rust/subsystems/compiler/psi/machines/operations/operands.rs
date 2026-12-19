// Support module defining storage-store dispositions, byte-sequence operands, element-view regions, and reference storage views.

use crate::StructuralArgument;
use semantic_vocabulary::{ObligationId, PlaceId, ScalarType, StructuralFieldId, ValueId};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StructuralStoreDisposition {
    Vacant, // Destination slot has no live value; requires `MutableBorrow` so cleanup is not skipped.
    ReplaceDiscardable, // Destination holds a discardable value being overwritten; requires `WriteOnlyBorrow`.
}

impl StructuralStoreDisposition {
    pub const fn required_access(self) -> crate::StructuralAccess {
        match self {
            Self::Vacant => crate::StructuralAccess::MutableBorrow,
            Self::ReplaceDiscardable => crate::StructuralAccess::WriteOnlyBorrow,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ByteSequenceOperand {
    Whole {
        source: StructuralArgument,
        length: ValueId,
    },
    Field {
        source: StructuralArgument,
        field: StructuralFieldId,
        length: ValueId,
    },
}

impl ByteSequenceOperand {
    pub const fn length(&self) -> ValueId {
        match self {
            Self::Whole { length, .. } | Self::Field { length, .. } => *length,
        }
    }

    pub const fn source(&self) -> PlaceId {
        match self {
            Self::Whole { source, .. } | Self::Field { source, .. } => source.place,
        }
    }

    pub const fn argument(&self) -> &StructuralArgument {
        match self {
            Self::Whole { source, .. } | Self::Field { source, .. } => source,
        }
    }

    /// Field operands keep their final selector outside the common
    /// argument path. All storage consumers need that same complete operand.
    pub fn storage_projection(&self) -> crate::OperationProjection<'_> {
        let source = self.argument();
        crate::OperationProjection {
            root: source.place,
            path: &source.path,
            field: match self {
                Self::Whole { .. } => None,
                Self::Field { field, .. } => Some(*field),
            },
        }
    }

    pub fn argument_mut(&mut self) -> &mut StructuralArgument {
        match self {
            Self::Whole { source, .. } | Self::Field { source, .. } => source,
        }
    }

    pub fn remap_length(&mut self, map: &mut impl FnMut(ValueId) -> ValueId) {
        match self {
            Self::Whole { length, .. } | Self::Field { length, .. } => *length = map(*length),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ElementViewRegion {
    WholeCollection,
    WholeRepresentation {
        source_length: ValueId,
        obligation: ObligationId,
    },
    RepresentationBytes {
        start: ValueId,
        end: ValueId,
        obligation: ObligationId,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReferenceStorageView {
    /// First byte measured from the selected storage.
    pub byte_offset: ValueId,
    /// Exclusive end and the proof of extent, bounds and alignment for a
    /// range in a fixed byte array. Whole-storage views retain offset zero.
    pub window_end: Option<(ValueId, ObligationId)>,
    pub stored_scalar: Option<ScalarType>, // `None` for raw byte windows; `projection_scalar` falls back to the referent's scalar type.
}

impl ReferenceStorageView {
    /// Byte windows have no source scalar. Their scalar reference reads and
    /// writes the selected bytes using the referent's own representation.
    pub const fn projection_scalar(
        self,
        referent: &crate::StructuralTypeShape,
    ) -> Option<ScalarType> {
        match self.stored_scalar {
            Some(scalar) => Some(scalar),
            None => {
                if let crate::StructuralTypeShape::PrimitiveScalar(scalar) = referent {
                    Some(*scalar)
                } else {
                    None
                }
            }
        }
    }
}
