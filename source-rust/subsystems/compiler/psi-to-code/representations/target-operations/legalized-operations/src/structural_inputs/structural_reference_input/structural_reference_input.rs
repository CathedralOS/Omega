// Structural storage geometry, path projection, and access-envelope queries over `NativeGeometry`.
//
// Given a prepared `NativeGeometry` and a `StructuralPathSegment` path, this
// module resolves the concrete byte offsets, pointer-dereference slots,
// runtime index strides, and storage codecs needed by both target legalization
// and instruction selection:
// - `reference_geometry`: splits paths at `Referent` and borrowed-view
//   crossings into `PointerSlot`s and final region offsets.
// - `projections`: walks records, sums, arrays, and references to compute
//   static/runtime offsets and `RuntimeElement` strides.
// - `primitive_geometry`: resolves primitive scalar and atomic-cell reads,
//   stores, and storage shapes.
// - `field_access`: resolves record, mixed-common, sum-case, and element-leaf
//   field reads and stores.
// - `collection_views` & `byte_views`: resolve slice/collection views,
//   representation-recast scaling, and bounded/borrowed byte fields.
// - `scalar_codecs`: resolves `ScalarStorageCodec`, authored bit fragments,
//   and conventional sum layouts.
//
// Shared primitives live here: `RuntimeElement` matching, alignment rounding,
// `stack_pointer_offset`, and `runtime_span_within_storage` bounds checks.

// Scope boundary: every query here is a pure lookup over already-admitted
// `NativeGeometry` layouts; it refuses unresolved or out-of-bounds paths by
// returning `None` rather than synthesizing layouts or emitting diagnostics.

use crate::native_geometry::NativeGeometry;
use calling_conventions::{IndirectPointerLocation, ValueLocation, ValuePlacement, ValueShape};
use semantic_vocabulary::{ScalarType, StructuralFieldId, StructuralTypeId};
use terminal_psi::{
    StructuralFieldType, StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
    structural_case_position,
};

mod byte_views;
pub mod collection_views;
mod field_access;
mod primitive_geometry;
mod projections;
mod reference_geometry;
mod scalar_codecs;

pub use byte_views::{
    BoundedByteViewGeometry, ProjectedByteField, borrowed_byte_view_presentation,
    bounded_byte_field_owner, bounded_byte_view, byte_field_length, byte_field_storage,
    fixed_byte_array_view, fixed_element_array_view, projected_byte_field, projected_view_slot,
    typed_collection_layout_matches,
};
pub use collection_views::{
    collection_view_geometry, collection_view_region_geometry,
    collection_view_region_geometry_with_claims, linear_collection_backing_disjoint,
    projected_collection, whole_representation_length_scale,
};
pub use field_access::{
    case_field_read, element_leaf_geometry, element_leaf_projection, field_read,
    field_store_geometry, store,
};
use field_access::{
    inline_scalar_field_geometry, scalar_access_within_storage, scalar_field_geometry,
};
use primitive_geometry::primitive_access_geometry;
pub use primitive_geometry::{
    PrimitiveAccessGeometry, atomic_cell_geometry, internal_borrow_shape, owned_storage_shape,
    parameter_shape, primitive_array_shape, primitive_geometry, primitive_read_geometry,
    primitive_store, shape, stored_value_shape,
};
use projections::{
    Projection, collection_shape, project_storage, runtime_projection_with_leaf_type,
    runtime_storage_projection,
};
pub use projections::{
    ReferenceProjection, borrowed_projection_geometry_at, collection_projection,
    leaf_copy_projection, project, reference_projection, runtime_borrowed_projection,
    runtime_borrowed_projection_at, runtime_projection,
};
pub use reference_geometry::{
    PointerSlot, ReferenceSourceGeometry, descriptor_source_geometry,
    descriptor_source_geometry_at, element_view_length_geometry, leaf_copy_geometry,
    reference_formation_geometry, reference_formation_geometry_at, reference_source_geometry,
    reference_source_geometry_at, storage_address_geometry, storage_address_geometry_at,
};
use reference_geometry::{
    borrowed_slice_element, projection_at, reference_geometry, storage_projection_regions,
};
pub use scalar_codecs::{
    case_layout, case_projection, field_shape, field_storage_shape, projected_scalar_codec,
    projected_scalar_codec_at, projected_scalar_fragments, scalar_field_codec,
    scalar_field_fragments,
};

fn find_structural_type<'a>(
    declarations: &NativeGeometry<'a>,
    root: StructuralTypeId,
) -> Option<&'a StructuralTypeDeclaration> {
    declarations.declaration(root).ok()
}

pub fn scalar_storage_type(
    root: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<ScalarType> {
    declarations.scalar_storage_type(root)
}

pub fn stack_pointer_offset(placement: &ValuePlacement) -> Option<u32> {
    match placement.locations.as_slice() {
        [
            ValueLocation::Stack {
                stack_byte_offset,
                value_byte_offset: 0,
                byte_size: 8,
                alignment: 8,
            },
        ] => Some(*stack_byte_offset),
        [
            ValueLocation::Indirect {
                pointer:
                    IndirectPointerLocation::Stack {
                        stack_byte_offset,
                        alignment: 8,
                    },
                copy_stack_byte_offset: None,
                byte_size,
                alignment,
            },
        ] if *byte_size == placement.shape.byte_size && *alignment == placement.shape.alignment => {
            Some(*stack_byte_offset)
        }
        _ => None,
    }
}

pub const fn align(value: u32, alignment: u16) -> Option<u32> {
    if alignment == 0 {
        return None;
    }
    let alignment = alignment as u32;
    let Some(sum) = value.checked_add(alignment - 1) else {
        return None;
    };
    Some(sum / alignment * alignment)
}

pub fn scalar_shape(scalar: impl Into<ScalarType>) -> Option<ValueShape> {
    calling_conventions::terminal_layout::register_storage_shape(scalar)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RuntimeElement {
    pub index: semantic_vocabulary::ValueId,
    pub obligation: semantic_vocabulary::ObligationId,
    pub stride: u32,         // Byte stride per element.
    pub extent: Option<u64>, // Static upper bound on element count, if known.
}

pub fn runtime_indices_match(
    indices: &[crate::LegalizedRuntimeIndexOperand],
    elements: &[RuntimeElement],
) -> bool {
    indices.len() == elements.len()
        && indices.iter().zip(elements).all(|(index, element)| {
            index.operand.value == element.index
                && index.obligation == element.obligation
                && index.stride == element.stride
                && index.extent == element.extent
        })
}

enum RuntimeReach {
    Empty,
    Last(u64),
}

// Computes the maximum byte offset reachable across all runtime index
// dimensions. A zero-extent dimension makes the access unreachable, so
// `RuntimeReach::Empty` trivially passes storage-bounds checks.
fn runtime_reach(elements: &[RuntimeElement]) -> Option<RuntimeReach> {
    if elements.iter().any(|element| element.extent == Some(0)) {
        return Some(RuntimeReach::Empty);
    }
    elements
        .iter()
        .try_fold(0u64, |reach, element| {
            reach.checked_add(
                u64::from(element.stride).checked_mul(element.extent?.checked_sub(1)?)?,
            )
        })
        .map(RuntimeReach::Last)
}

fn runtime_span_within_storage(
    offset: u64,
    bytes: u64,
    elements: &[RuntimeElement],
    storage_bytes: u64,
) -> bool {
    match runtime_reach(elements) {
        Some(RuntimeReach::Empty) => true,
        Some(RuntimeReach::Last(reach)) => offset
            .checked_add(reach)
            .and_then(|end| end.checked_add(bytes))
            .is_some_and(|end| end <= storage_bytes),
        None => false,
    }
}
