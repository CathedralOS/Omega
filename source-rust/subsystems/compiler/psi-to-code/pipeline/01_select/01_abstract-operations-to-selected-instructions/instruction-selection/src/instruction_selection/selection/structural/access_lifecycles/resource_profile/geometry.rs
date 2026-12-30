// Derives native byte offsets, strides, and capacities for the core `ResourceProfile` type hierarchy from `NativeGeometry`.

use super::{SelectedInstructionError, failure};
use crate::instruction_selection::structural_inputs::structural_reference_input;
use semantic_vocabulary::{IntegerSign, ScalarType, StructuralTypeId};
use terminal_psi::{
    StructuralFieldType, StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
    find_structural_type,
};

#[derive(Clone, Copy)]
pub(crate) struct Scalar {
    pub(crate) offset: u32, // Byte offset relative to the enclosing record/profile root.
    pub(crate) width: u32,  // Byte width (1 for Boolean, 4 for tag, 8 for u64).
}

#[derive(Clone, Copy)]
pub(crate) struct Counted {
    pub(crate) offset: u32,   // Byte offset of the fixed-capacity backing array.
    pub(crate) stride: u32,   // Byte size of one element in the array.
    pub(crate) capacity: u64, // Static maximum element count from the core type declaration.
    pub(crate) count: Scalar, // Offset/width of the runtime element-count u64 field.
}

pub(crate) struct TransferLayout {
    pub(crate) width: Scalar,
    pub(crate) alignment: Scalar,
    pub(crate) operations: Option<[Scalar; 12]>, // Present for atomic rules (12 Boolean permission flags); `None` for external rules.
}

pub(crate) struct ProfileLayout {
    pub(crate) bytes: u32, // Total byte size of the root `ResourceProfile` value.
    pub(crate) regions: Counted,
    pub(crate) start: Scalar,
    pub(crate) length: Scalar,
    pub(crate) peer: Scalar,
    pub(crate) stable: Scalar,
    pub(crate) external: Scalar,
    pub(crate) external_read: Scalar,
    pub(crate) external_write: Scalar,
    pub(crate) external_rules: Counted,
    pub(crate) external_transfer: TransferLayout,
    pub(crate) atomic: Scalar,
    pub(crate) atomic_rules: Counted,
    pub(crate) atomic_transfer: TransferLayout,
    pub(crate) reach: Counted,
    pub(crate) service: Scalar,
}

fn invalid() -> SelectedInstructionError {
    failure("resource profile lost its authenticated complete core carrier geometry")
}

struct Node {
    field_type: StructuralFieldType,
    offset: u32,
    width: u32,
}

impl Node {
    fn root(
        declarations: &crate::instruction_selection::native_geometry::NativeGeometry<'_>,
        root: StructuralTypeId,
    ) -> Result<Self, SelectedInstructionError> {
        let shape = structural_reference_input::shape(root, declarations)
            .ok_or_else(|| failure("resource profile carrier has no complete native shape"))?;
        Ok(Self {
            field_type: StructuralFieldType::Structural(root),
            offset: 0,
            width: shape.byte_size,
        })
    }

    fn declaration<'types>(
        &self,
        declarations: &'types crate::instruction_selection::native_geometry::NativeGeometry<'types>,
    ) -> Result<&'types StructuralTypeDeclaration, SelectedInstructionError> {
        find_structural_type(
            declarations,
            self.field_type.as_structural().ok_or_else(invalid)?,
        )
        .ok_or_else(invalid)
    }

    fn record<const COUNT: usize>(
        &self,
        declarations: &crate::instruction_selection::native_geometry::NativeGeometry<'_>,
    ) -> Result<[Node; COUNT], SelectedInstructionError> {
        let declaration = self.declaration(declarations)?;
        let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
            return Err(failure(
                "resource profile expected a core record declaration",
            ));
        };
        if fields.len() != COUNT || fields.iter().any(|field| field.relevance.is_erased()) {
            return Err(failure(
                "resource profile record changed its complete field roster",
            ));
        }
        fields
            .iter()
            .map(|field| {
                let (byte_offset, byte_length) = if let Some(scalar) =
                    field.field_type.scalar_type()
                {
                    structural_reference_input::field_read(
                        declaration.id,
                        &[],
                        field.id,
                        scalar,
                        declarations,
                    )
                    .ok_or_else(|| {
                        failure("resource profile scalar field has no native storage projection")
                    })?
                } else {
                    let (selected, offset) = structural_reference_input::project(
                        declaration.id,
                        &[StructuralPathSegment::Field(field.identity)],
                        declarations,
                    )
                    .ok_or_else(|| {
                        failure(
                            "resource profile structural field has no native storage projection",
                        )
                    })?;
                    if Some(selected) != field.field_type.as_structural() {
                        return Err(failure(
                            "resource profile field projection changed its carrier identity",
                        ));
                    }
                    let shape = structural_reference_input::field_storage_shape(
                        field,
                        declarations,
                        declaration.id,
                    )
                    .ok_or_else(|| {
                        failure("resource profile structural field has no native storage shape")
                    })?;
                    (offset, shape.byte_size)
                };
                Ok(Node {
                    field_type: field.field_type.clone(),
                    offset: super::super::offset(self.offset, u64::from(byte_offset))?,
                    width: byte_length,
                })
            })
            .collect::<Result<Vec<_>, SelectedInstructionError>>()?
            .try_into()
            .map_err(|_| invalid())
    }

    fn sum<const CASES: usize>(
        &self,
        declarations: &crate::instruction_selection::native_geometry::NativeGeometry<'_>,
    ) -> Result<(Scalar, [Vec<Node>; CASES]), SelectedInstructionError> {
        let declaration = self.declaration(declarations)?;
        let StructuralTypeShape::Sum { cases } = &declaration.shape else {
            return Err(failure("resource profile expected a core sum declaration"));
        };
        if cases.len() != CASES {
            return Err(failure("resource profile sum changed its case roster"));
        }
        let layout = structural_reference_input::case_layout(declaration.id, declarations)
            .ok_or_else(invalid)?;
        let payloads = cases
            .iter()
            .zip(&layout.cases)
            .map(|(case, layout)| {
                if case.fields.len() != layout.fields.len()
                    || case.fields.iter().any(|field| field.relevance.is_erased())
                {
                    return Err(invalid());
                }
                case.fields
                    .iter()
                    .zip(&layout.fields)
                    .map(|(field, layout)| {
                        Ok(Node {
                            field_type: field.field_type.clone(),
                            offset: super::super::offset(
                                self.offset,
                                u64::from(layout.byte_offset),
                            )?,
                            width: layout.shape.byte_size,
                        })
                    })
                    .collect::<Result<Vec<_>, SelectedInstructionError>>()
            })
            .collect::<Result<Vec<_>, SelectedInstructionError>>()?;
        Ok((
            Scalar {
                offset: super::super::offset(self.offset, u64::from(layout.tag_byte_offset))?,
                width: layout.tag_shape.byte_size,
            },
            payloads.try_into().map_err(|_| invalid())?,
        ))
    }

    fn tag<const CASES: usize>(
        &self,
        declarations: &crate::instruction_selection::native_geometry::NativeGeometry<'_>,
    ) -> Result<Scalar, SelectedInstructionError> {
        let (tag, payloads) = self.sum::<CASES>(declarations)?;
        if payloads.iter().any(|payload| !payload.is_empty()) {
            return Err(failure(
                "resource profile enum unexpectedly carries payload fields",
            ));
        }
        Ok(tag)
    }

    fn scalar(
        &self,
        declarations: &crate::instruction_selection::native_geometry::NativeGeometry<'_>,
        boolean: bool,
    ) -> Result<Scalar, SelectedInstructionError> {
        let scalar = match &self.field_type {
            StructuralFieldType::Structural(_) => {
                let StructuralTypeShape::PrimitiveScalar(scalar) =
                    self.declaration(declarations)?.shape
                else {
                    return Err(invalid());
                };
                scalar
            }
            field @ StructuralFieldType::Scalar(_)
            | field @ StructuralFieldType::Atomic(_)
            | field @ StructuralFieldType::AtomicBoundedInteger(_)
            | field @ StructuralFieldType::BoundedInteger(_)
            | field @ StructuralFieldType::RefinedScalar(_)
            | field @ StructuralFieldType::IeeeFloat(_)
            | field @ StructuralFieldType::ByteSequence(_)
            | field @ StructuralFieldType::PredicateByteSequence { .. }
            | field @ StructuralFieldType::Erased { .. } => {
                field.scalar_type().ok_or_else(invalid)?
            }
        };
        let valid = if boolean {
            scalar == ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                && self.width == 1
        } else {
            matches!(scalar, ScalarType::Integer(integer) if integer.sign() == IntegerSign::Unsigned && integer.bits() == Some(64))
                && self.width == 8
        };
        if !valid {
            return Err(failure(
                "resource profile scalar differs from its core Boolean or u64 carrier",
            ));
        }
        Ok(Scalar {
            offset: self.offset,
            width: self.width,
        })
    }

    fn counted(
        &self,
        declarations: &crate::instruction_selection::native_geometry::NativeGeometry<'_>,
        capacity: u64,
    ) -> Result<(Counted, Node), SelectedInstructionError> {
        let [entries, count] = self.record(declarations)?;
        let StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        } = entries.declaration(declarations)?.shape
        else {
            return Err(failure(
                "resource profile counted carrier has no fixed array",
            ));
        };
        if length != capacity {
            return Err(failure(
                "resource profile counted array changed its core capacity",
            ));
        }
        let element = Self::root(declarations, element)?;
        let stride = element.width;
        if u64::from(stride).checked_mul(capacity) != Some(u64::from(entries.width)) {
            return Err(failure(
                "resource profile fixed array size differs from its element stride",
            ));
        }
        Ok((
            Counted {
                offset: entries.offset,
                stride,
                capacity,
                count: count.scalar(declarations, false)?,
            },
            element,
        ))
    }
}

impl ProfileLayout {
    pub(crate) fn derive(
        declarations: &crate::instruction_selection::native_geometry::NativeGeometry<'_>,
        root: StructuralTypeId,
    ) -> Result<Self, SelectedInstructionError> {
        let profile = Node::root(declarations, root)?;
        let (regions, region) = profile.counted(declarations, 32)?;
        let [range, peer, stable, external, atomic, reach] = region.record(declarations)?;
        let [start, length] = range.record(declarations)?;
        let (external_tag, [external_none, external_access]) = external.sum(declarations)?;
        let (atomic_tag, [atomic_none, atomic_access]) = atomic.sum(declarations)?;
        if !external_none.is_empty() || !atomic_none.is_empty() {
            return Err(invalid());
        }
        let [external_read, external_write, external_rules]: [Node; 3] =
            external_access.try_into().map_err(|_| invalid())?;
        let [atomic_rules]: [Node; 1] = atomic_access.try_into().map_err(|_| invalid())?;
        let (external_rules, transfer) = external_rules.counted(declarations, 16)?;
        let [width, alignment] = transfer.record(declarations)?;
        let external_transfer = TransferLayout {
            width: width.scalar(declarations, false)?,
            alignment: alignment.scalar(declarations, false)?,
            operations: None,
        };
        let (atomic_rules, atomic_transfer) = atomic_rules.counted(declarations, 16)?;
        let [transfer, operations] = atomic_transfer.record(declarations)?;
        let [width, alignment] = transfer.record(declarations)?;
        let operations = operations
            .record::<12>(declarations)?
            .iter()
            .map(|operation| operation.scalar(declarations, true))
            .collect::<Result<Vec<_>, _>>()?
            .try_into()
            .map_err(|_| invalid())?;
        let atomic_transfer = TransferLayout {
            width: width.scalar(declarations, false)?,
            alignment: alignment.scalar(declarations, false)?,
            operations: Some(operations),
        };
        let (reach, service) = reach.counted(declarations, 32)?;
        Ok(Self {
            bytes: profile.width,
            regions,
            start: start.scalar(declarations, false)?,
            length: length.scalar(declarations, false)?,
            peer: peer.tag::<2>(declarations)?,
            stable: stable.tag::<4>(declarations)?,
            external: external_tag,
            external_read: external_read.tag::<3>(declarations)?,
            external_write: external_write.scalar(declarations, true)?,
            external_rules,
            external_transfer,
            atomic: atomic_tag,
            atomic_rules,
            atomic_transfer,
            reach,
            service: service.scalar(declarations, false)?,
        })
    }
}
