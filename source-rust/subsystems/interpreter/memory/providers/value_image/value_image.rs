// Value-image geometry and decoding support for provider-backed storage.
//
// `decoding` decodes flat target-ordered byte buffers into staged
// `ConstructorStorage` (used by `CoreResident` and borrowed `AccessView`
// scalar reads), and `geometry` supplies target carrier sizes and offsets.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::storage::ByteSequenceStorage;
use build_model::accounting::EvaluationInvocationAccount;
use layout_plans::{
    AggregateFieldSchema, ByteOrder, LayoutFieldEntryReport, LayoutPlacementReport,
    LayoutPlanReport,
};
use semantic_vocabulary::{AuthoredFieldStorage, StructuralTypeId};
use terminal_psi::{
    StructuralFieldDeclaration, StructuralPathSegment, StructuralRecordStorage, StructuralTypeShape,
};

pub(crate) mod decoding;
pub(crate) mod geometry;

use geometry::ImageGeometry;

pub(super) fn byte_order(
    execution: &TerminalExecution<'_>,
    target: Option<&terminal_psi::TargetLayoutInput>,
) -> ByteOrder {
    let little_endian = target.map(|input| input.little_endian).or_else(|| {
        execution
            .program
            .target_layouts
            .as_ref()
            .map(|layout| layout.target_facts().little_endian)
    });
    match little_endian {
        Some(false) => ByteOrder::BigEndian,
        _ => ByteOrder::LittleEndian,
    }
}

fn field_schema(
    execution: &TerminalExecution<'_>,
    geometry: &ImageGeometry<'_, '_>,
    field: &StructuralFieldDeclaration,
    name: &str,
    member_identity: Option<u64>,
) -> Result<AggregateFieldSchema, TerminalInterpretError> {
    let types = execution.structural_types();
    let size = match field.field_type.scalar_type() {
        Some(scalar) => terminal_semantics::reference_storage_byte_width(scalar).map(u64::from),
        None => Some(
            geometry
                .layout(field.field_type.as_structural().ok_or(malformed())?)?
                .0,
        ),
    }
    .ok_or(malformed())?;
    let repeated =
        field
            .field_type
            .as_structural()
            .and_then(|child| match types.get(&child)?.shape {
                StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(length),
                } => {
                    let (size, alignment) = geometry.layout(element).ok()?;
                    Some((size, alignment, length))
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => None,
            });
    match (repeated, member_identity) {
        (Some((size, alignment, count)), Some(identity)) => {
            AggregateFieldSchema::new_repeated_numbered(name, identity, size, alignment, count)
        }
        (Some((size, alignment, count)), None) => {
            AggregateFieldSchema::new_repeated(name, size, alignment, count)
        }
        (None, Some(identity)) => AggregateFieldSchema::new_numbered(name, identity, size),
        (None, None) => AggregateFieldSchema::new(name, size),
    }
    .map_err(TerminalInterpretError::ValueImage)
}

fn record_layout(
    execution: &TerminalExecution<'_>,
    geometry: &ImageGeometry<'_, '_>,
    root: StructuralTypeId,
    fields: &[StructuralFieldDeclaration],
    storage: &StructuralRecordStorage,
    size: u64,
    alignment: u64,
) -> Result<LayoutPlanReport, TerminalInterpretError> {
    let types = execution.structural_types();
    let mut layout = LayoutPlanReport {
        schema_report_fingerprint: 0,
        entries: Vec::with_capacity(fields.len()),
        offsets: None,
        size: Some(size),
        align: alignment,
    };
    for field in fields {
        let name: std::sync::Arc<str> = format!("field:{:?}", field.id).into();
        match (storage, &field.storage) {
            (StructuralRecordStorage::Packed, _) => {
                let region = geometry
                    .region(root, &[StructuralPathSegment::Field(field.identity)])
                    .ok_or(malformed())?;
                layout.entries.push(LayoutFieldEntryReport {
                    field: name,
                    member_identity: None,
                    placement: LayoutPlacementReport::At {
                        offset: region.byte_offset,
                    },
                });
            }
            (
                StructuralRecordStorage::Authored(_),
                Some(AuthoredFieldStorage::Fragmented(fragments)),
            ) => {
                for fragment in fragments.fragments() {
                    layout.entries.push(LayoutFieldEntryReport {
                        field: std::sync::Arc::clone(&name),
                        member_identity: None,
                        placement: LayoutPlacementReport::Bits {
                            container: fragment.container_byte_offset,
                            container_width: fragment.container_width_bits,
                            destination_lsb: fragment.destination_lsb,
                            source_lsb: fragment.source_lsb,
                            width: fragment.width,
                        },
                    });
                }
            }
            (
                StructuralRecordStorage::Authored(_),
                Some(AuthoredFieldStorage::Repeated {
                    byte_offset,
                    element_stride,
                }),
            ) => {
                let child = field
                    .field_type
                    .as_structural()
                    .and_then(|child| types.get(&child))
                    .ok_or(malformed())?;
                let StructuralTypeShape::FixedArray {
                    length: terminal_psi::ArrayExtent::Literal(length),
                    ..
                } = child.shape
                else {
                    return Err(malformed());
                };
                for index in 0..length {
                    let offset = byte_offset
                        .checked_add(index.checked_mul(*element_stride).ok_or(malformed())?)
                        .ok_or(malformed())?;
                    layout.entries.push(LayoutFieldEntryReport {
                        field: std::sync::Arc::clone(&name),
                        member_identity: None,
                        placement: LayoutPlacementReport::At { offset },
                    });
                }
            }
            (StructuralRecordStorage::Authored(_), Some(placement)) => {
                layout.entries.push(LayoutFieldEntryReport {
                    field: name,
                    member_identity: None,
                    placement: LayoutPlacementReport::At {
                        offset: placement.byte_offset().ok_or(malformed())?,
                    },
                });
            }
            _ => {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "owned image record has no resolved storage recipe",
                ));
            }
        }
    }
    Ok(layout)
}

fn require_runtime_fields(
    geometry: &ImageGeometry<'_, '_>,
    fields: &[StructuralFieldDeclaration],
) -> Result<(), TerminalInterpretError> {
    for field in fields {
        if field.relevance.is_erased()
            || field
                .field_type
                .as_structural()
                .map(|child| geometry.layout(child))
                .transpose()?
                .is_some_and(|(size, _)| size == 0)
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "placement with non-runtime fields requires an authored custody agreement",
            ));
        }
    }
    Ok(())
}

fn zeroed(
    size: u64,
    account: Option<&EvaluationInvocationAccount>,
) -> Result<ByteSequenceStorage, TerminalInterpretError> {
    let length = usize::try_from(size).map_err(|_| malformed())?;
    ByteSequenceStorage::zeroed(length, account)
}
