// We derive native storage layouts for closed, mixed, and zero-sentinel sums, delegating offset arithmetic to `layout_plans` while preserving per-field ABI shapes.

use crate::ValueShape;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PackedFieldLayout {
    pub shape: ValueShape, // Preserves float vs. integer ABI class alongside size and alignment.
    pub byte_offset: u32,  // Byte offset from the enclosing sum's base address.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConventionalSumCaseLayout {
    pub fields: Vec<PackedFieldLayout>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConventionalSumLayout {
    pub shape: ValueShape,     // Whole-sum storage footprint and alignment.
    pub tag_byte_offset: u32, // Byte offset of the discriminant (0 for conventional and sentinel sums).
    pub tag_shape: ValueShape, // Storage shape of the discriminant; equals the payload shape for zero-sentinel sums.
    pub case_tag_values: Option<Vec<u64>>, // Explicit physical tag per case; `None` means ordinal `0..cases.len()`.
    pub common_fields: Vec<PackedFieldLayout>, // Shared fields laid out before the overlaid case payloads.
    pub payload_byte_offset: u32, // Shared aligned base offset where every case payload begins.
    pub cases: Vec<ConventionalSumCaseLayout>, // Parallel to `case_tag_values` when explicit tags are present.
    pub discriminant: layout_plans::SumDiscriminantEncoding, // Tagged equality vs. zero-sentinel predicate.
}

impl ConventionalSumLayout {
    pub fn has_ordinal_case_tags(&self) -> bool {
        self.case_tag_values.as_ref().is_none_or(|tags| {
            tags.len() == self.cases.len()
                && tags
                    .iter()
                    .enumerate()
                    .all(|(ordinal, &tag)| usize::try_from(tag) == Ok(ordinal))
        })
    }

    /// A tagged case's physical tag, or its zero/nonzero selector for a sentinel sum.
    pub fn case_selector(&self, ordinal: usize) -> Option<u64> {
        self.cases.get(ordinal)?;
        match &self.case_tag_values {
            Some(tags) => tags.get(ordinal).copied(),
            None => u64::try_from(ordinal).ok(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AggregateLayoutError {
    EmptyCaseSet,
    InconsistentGeometry,
    ZeroAlignment,
    SizeOverflow,
}

pub fn evaluate_conventional_sum_layout(
    common_field_shapes: &[ValueShape],
    case_field_shapes: &[Vec<ValueShape>],
) -> Result<ConventionalSumLayout, AggregateLayoutError> {
    let tag = layout_plans::StorageGeometry {
        byte_size: runtime_abi::CASE_TAG_BYTE_SIZE,
        byte_alignment: runtime_abi::CASE_TAG_BYTE_ALIGNMENT,
    };
    let geometry = layout_plans::packing::conventional_sum_geometry(
        tag,
        common_field_shapes.iter().map(storage_geometry),
        case_field_shapes
            .iter()
            .map(|fields| fields.iter().map(storage_geometry)),
    )
    .map_err(|error| match error {
        layout_plans::AggregateGeometryError::EmptyCaseSet => AggregateLayoutError::EmptyCaseSet,
        layout_plans::AggregateGeometryError::ZeroAlignment => AggregateLayoutError::ZeroAlignment,
        layout_plans::AggregateGeometryError::SizeOverflow => AggregateLayoutError::SizeOverflow,
    })?;
    native_sum_layout(&geometry, common_field_shapes, case_field_shapes)
}

pub(super) fn native_sum_layout(
    geometry: &layout_plans::ConventionalSumGeometry,
    common_field_shapes: &[ValueShape],
    case_field_shapes: &[Vec<ValueShape>],
) -> Result<ConventionalSumLayout, AggregateLayoutError> {
    if case_field_shapes.len() != geometry.case_field_offsets.len()
        || geometry
            .case_tag_values
            .as_ref()
            .is_some_and(|tags| tags.len() != case_field_shapes.len())
    {
        return Err(AggregateLayoutError::InconsistentGeometry);
    }
    let common_fields = native_fields(common_field_shapes, &geometry.common_field_offsets)?;
    let mut cases = Vec::with_capacity(case_field_shapes.len());
    for (shapes, offsets) in case_field_shapes.iter().zip(&geometry.case_field_offsets) {
        cases.push(ConventionalSumCaseLayout {
            fields: native_fields(shapes, offsets)?,
        });
    }
    Ok(ConventionalSumLayout {
        shape: native_geometry(geometry.storage)?,
        tag_byte_offset: u32::try_from(geometry.tag_byte_offset)
            .map_err(|_| AggregateLayoutError::SizeOverflow)?,
        tag_shape: native_geometry(geometry.tag)?,
        case_tag_values: geometry.case_tag_values.clone(),
        common_fields,
        payload_byte_offset: u32::try_from(geometry.payload_byte_offset)
            .map_err(|_| AggregateLayoutError::SizeOverflow)?,
        cases,
        discriminant: geometry.discriminant,
    })
}

pub fn evaluate_zero_sentinel_sum_layout(
    payload_shape: ValueShape,
) -> Result<ConventionalSumLayout, AggregateLayoutError> {
    let geometry =
        layout_plans::packing::zero_sentinel_sum_geometry(storage_geometry(&payload_shape))
            .map_err(|error| match error {
                layout_plans::AggregateGeometryError::EmptyCaseSet => {
                    AggregateLayoutError::EmptyCaseSet
                }
                layout_plans::AggregateGeometryError::ZeroAlignment => {
                    AggregateLayoutError::ZeroAlignment
                }
                layout_plans::AggregateGeometryError::SizeOverflow => {
                    AggregateLayoutError::SizeOverflow
                }
            })?;
    Ok(ConventionalSumLayout {
        shape: native_geometry(geometry.storage)?,
        tag_byte_offset: 0,
        tag_shape: payload_shape,
        case_tag_values: None,
        common_fields: Vec::new(),
        payload_byte_offset: 0,
        cases: vec![
            ConventionalSumCaseLayout { fields: Vec::new() },
            ConventionalSumCaseLayout {
                fields: vec![PackedFieldLayout {
                    shape: payload_shape,
                    byte_offset: 0,
                }],
            },
        ],
        discriminant: geometry.discriminant,
    })
}

fn storage_geometry(shape: &ValueShape) -> layout_plans::StorageGeometry {
    layout_plans::StorageGeometry {
        byte_size: u64::from(shape.byte_size),
        byte_alignment: u64::from(shape.alignment),
    }
}

fn native_geometry(
    geometry: layout_plans::StorageGeometry,
) -> Result<ValueShape, AggregateLayoutError> {
    Ok(ValueShape::integer(
        u32::try_from(geometry.byte_size).map_err(|_| AggregateLayoutError::SizeOverflow)?,
        u16::try_from(geometry.byte_alignment).map_err(|_| AggregateLayoutError::SizeOverflow)?,
    ))
}

fn native_fields(
    shapes: &[ValueShape],
    offsets: &[u64],
) -> Result<Vec<PackedFieldLayout>, AggregateLayoutError> {
    if shapes.len() != offsets.len() {
        return Err(AggregateLayoutError::InconsistentGeometry);
    }
    let mut fields = Vec::with_capacity(shapes.len());
    for (shape, &offset) in shapes.iter().zip(offsets) {
        fields.push(PackedFieldLayout {
            shape: *shape,
            byte_offset: u32::try_from(offset).map_err(|_| AggregateLayoutError::SizeOverflow)?,
        });
    }
    Ok(fields)
}

#[cfg(test)]
mod tests {
    use super::{
        AggregateLayoutError, PackedFieldLayout, ValueShape, evaluate_conventional_sum_layout,
    };

    #[test]
    fn payloadless_sum_is_one_i32_tag() {
        let layout = evaluate_conventional_sum_layout(&[], &[vec![], vec![]])
            .expect("payloadless sum layout");

        assert_eq!(layout.shape, ValueShape::integer(4, 4));
        assert_eq!(layout.tag_byte_offset, 0);
        assert_eq!(layout.payload_byte_offset, 4);
        assert_eq!(layout.cases.len(), 2);
    }

    #[test]
    fn byte_read_overlays_its_optional_i32_payload_after_the_tag() {
        let layout =
            evaluate_conventional_sum_layout(&[], &[vec![], vec![ValueShape::integer(4, 4)]])
                .expect("ByteRead layout");

        assert_eq!(layout.shape, ValueShape::integer(8, 4));
        assert_eq!(layout.payload_byte_offset, 4);
        assert!(layout.cases[0].fields.is_empty());
        assert_eq!(
            layout.cases[1].fields,
            vec![PackedFieldLayout {
                shape: ValueShape::integer(4, 4),
                byte_offset: 4,
            }]
        );
    }

    #[test]
    fn mixed_layout_aligns_one_shared_payload_base() {
        let layout = evaluate_conventional_sum_layout(
            &[ValueShape::integer(1, 1)],
            &[
                vec![ValueShape::integer(2, 2)],
                vec![ValueShape::integer(8, 8)],
            ],
        )
        .expect("mixed layout");

        assert_eq!(layout.common_fields[0].byte_offset, 4);
        assert_eq!(layout.payload_byte_offset, 8);
        assert_eq!(layout.cases[0].fields[0].byte_offset, 8);
        assert_eq!(layout.cases[1].fields[0].byte_offset, 8);
        assert_eq!(layout.shape, ValueShape::integer(16, 8));
    }

    #[test]
    fn large_common_fields_keep_full_payload_offsets() {
        let layout = evaluate_conventional_sum_layout(
            &[
                ValueShape::integer(32_768, 8),
                ValueShape::integer(32_768, 8),
            ],
            &[vec![ValueShape::integer(8, 8)]],
        )
        .expect("large fields are ordinary storage, not register fragments");
        assert_eq!(layout.common_fields[1].byte_offset, 32_776);
        assert_eq!(layout.payload_byte_offset, 65_544);
        assert_eq!(layout.cases[0].fields[0].byte_offset, 65_544);
        assert_eq!(layout.shape.byte_size, 65_552);
    }

    #[test]
    fn empty_case_set_and_oversized_payload_fail_closed() {
        assert_eq!(
            evaluate_conventional_sum_layout(&[], &[]),
            Err(AggregateLayoutError::EmptyCaseSet)
        );
        assert_eq!(
            evaluate_conventional_sum_layout(
                &[],
                &[vec![
                    ValueShape::integer(u32::MAX, 1),
                    ValueShape::integer(1, 1)
                ]],
            ),
            Err(AggregateLayoutError::SizeOverflow)
        );
    }
}
