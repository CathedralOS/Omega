// We derive native structural container geometry, field/array/case byte-offset
// projections, and scalar-field layouts from canonical `StructuralTypeDeclaration`
// tables. A projection path walks sequentially from a root `StructuralTypeId`:
// `reference_projection_regions` splits the path at every reference dereference
// (`Referent`) or borrowed view indexing boundary so each contiguous storage
// region resolves its own fixed `byte_offset` and `Vec<RuntimeIndex>` selector
// runs. Every `RuntimeIndex` retains both its static extent (when known) and its
// proof `ObligationId` so later stages never have to recover bounds from earlier
// IR. Contiguous regions delegate to `runtime_storage_projection`, which
// accumulates field offsets (honoring authored offsets and repeated element
// strides) and element strides across records, sums, fixed arrays, and views.

// We deliberately keep layout computation read-only over `StructuralLayouts` and
// refuse fragmented storage, unclosed extents, or mismatched borrow access rather
// than synthesizing partial layouts. Whole-referent forwarding of an opaque
// borrow short-circuits before backing-layout lookup because the callee only
// receives the descriptor address.

// Scalar-field and atomic-cell leaf geometry lives in the sibling `scalar_fields`
// submodule, and placed-container / selector-retention tests live in
// `placed_geometry_tests`.

use crate::target_lowering::LoweringError;
use crate::target_lowering::structural_type_lookup::StructuralLayoutsDeclarations;
use terminal_semantics::canonical_structural_storage_path;
use terminal_semantics::primitive_projection_declaration;
use terminal_semantics::{primitive_projection_type, primitive_read_projection_type};

pub(crate) fn geometry_error(
    error: calling_conventions::terminal_layout::TerminalLayoutError,
) -> LoweringError {
    use calling_conventions::terminal_layout::TerminalLayoutError as Geometry;
    match error {
        Geometry::RecursiveStructuralType(identity) => {
            LoweringError::RecursiveStructuralType(identity)
        }
        Geometry::UnknownStructuralType(identity) => LoweringError::UnknownStructuralType(identity),
        Geometry::UnclosedTargetLayout(identity) => LoweringError::UnclosedTargetLayout(identity),
        Geometry::UnclosedArrayExtent(identity) => LoweringError::UnclosedArrayExtent(identity),
        Geometry::UnclosedOwnedSequence(_) => LoweringError::NativeStructuralLayout(error),
        Geometry::StructuralTypeTooLarge(identity) => {
            LoweringError::StructuralTypeTooLarge(identity)
        }
        Geometry::EmptyStructuralType(identity) => LoweringError::EmptyStructuralType(identity),
        Geometry::UnsupportedStructuralSum(identity) => {
            LoweringError::UnsupportedStructuralSum(identity)
        }
        Geometry::UnclosedScalarType(_)
        | Geometry::UnclosedOpaqueRepresentation(_)
        | Geometry::InvalidStorageGeometry(_)
        | Geometry::ReentrantLayoutQuery(_) => LoweringError::NativeStructuralLayout(error),
    }
}
use calling_conventions::ValueShape;
use calling_conventions::terminal_layout::StructuralLayouts;
use semantic_vocabulary::{ScalarType, StructuralTypeId};
use terminal_psi::{StructuralAccess, StructuralPathSegment};
use terminal_psi::{StructuralFieldDeclaration, StructuralFieldType, StructuralTypeShape};

/// Keep the bound and its proof key when resolving a selector's byte geometry.
/// Later stages must not recover either from an earlier executable body.
pub(crate) use legalized_operations::structural_inputs::structural_reference_input::RuntimeElement as RuntimeIndex;

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct StorageProjection {
    pub(crate) byte_offset: u32, // Fixed byte offset from the start of this contiguous region.
    pub(crate) indices: Vec<RuntimeIndex>, // Runtime index steps in path order; empty for static projections.
    pub(crate) scalar_descriptor: bool, // True when crossing a reference whose referent is a scalar storage type.
}

pub(crate) struct PrimitiveProjection {
    pub(crate) scalar: ScalarType,
    pub(crate) pointer_slots: Vec<StorageProjection>, // Dereference/view boundaries crossed before reaching `leaf`.
    pub(crate) leaf: StorageProjection, // Final offset and selectors inside the innermost backing region.
}

impl PrimitiveProjection {
    pub(crate) fn selector_runs(self) -> Vec<RuntimeIndex> {
        if self.pointer_slots.is_empty() {
            return self.leaf.indices;
        }
        self.pointer_slots
            .into_iter()
            .chain([self.leaf])
            .flat_map(|region| region.indices)
            .collect()
    }
}

pub(crate) enum ReferenceEndpoint {
    Storage(Option<StructuralTypeId>),
    BorrowedArgument(StructuralTypeId),
}

pub(crate) fn reference_referent_projection(
    mut root: StructuralTypeId,
    mut path: &[StructuralPathSegment],
    requested: StructuralAccess,
    endpoint: ReferenceEndpoint,
    declarations: &StructuralLayouts<'_>,
) -> Result<(StructuralTypeId, ValueShape, u32, Vec<RuntimeIndex>), LoweringError> {
    let mut runs = Vec::new();
    while let Some(crossing) = path
        .iter()
        .position(|segment| *segment == StructuralPathSegment::Referent)
    {
        let (carrier, _, _, indices) = runtime_projection(root, &path[..crossing], declarations)?;
        let Some(StructuralTypeShape::Reference { referent, access }) = declarations
            .get(carrier)
            .map(|declaration| &declaration.shape)
        else {
            return Err(LoweringError::UnsupportedStructuralReference(root));
        };
        if !(*access == requested
            || *access == StructuralAccess::MutableBorrow
                && matches!(
                    requested,
                    StructuralAccess::SharedBorrow | StructuralAccess::WriteOnlyBorrow
                ))
        {
            return Err(LoweringError::UnsupportedStructuralReference(root));
        }
        runs.extend(indices);
        root = *referent;
        path = &path[crossing + 1..];
        if *access == StructuralAccess::WriteOnlyBorrow
            && path.contains(&StructuralPathSegment::Referent)
        {
            return Err(LoweringError::UnsupportedStructuralReference(root));
        }
    }
    let expected = match endpoint {
        ReferenceEndpoint::Storage(expected) => expected,
        ReferenceEndpoint::BorrowedArgument(formal) => {
            if path.is_empty()
                && root == formal
                && let Some(pointer) = declarations.get(root).and_then(|ty| {
                    calling_conventions::terminal_layout::opaque_borrow_transport(
                        &ty.shape, requested,
                    )
                })
            {
                // Forwarding the whole referent needs only the address reached above.
                return Ok((root, pointer, 0, runs));
            }
            Some(formal)
        }
    };
    let (selected, shape, offset, indices) =
        runtime_borrowed_projection(root, path, requested, expected, declarations)?;
    let runs = if runs.is_empty() {
        indices
    } else {
        runs.extend(indices);
        runs
    };
    Ok((selected, shape, offset, runs))
}

pub(crate) fn primitive_leaf_projection(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &StructuralLayouts<'_>,
) -> Option<PrimitiveProjection> {
    primitive_access_projection(
        root,
        path,
        declarations,
        contiguous_primitive_store_projection,
    )
}

fn primitive_access_projection(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &StructuralLayouts<'_>,
    endpoint: impl Fn(
        StructuralTypeId,
        &[StructuralPathSegment],
        &StructuralLayouts<'_>,
    ) -> Option<(ScalarType, u32, Vec<RuntimeIndex>)>,
) -> Option<PrimitiveProjection> {
    let regions = reference_projection_regions(root, path, declarations)?;
    let (scalar, byte_offset, indices) = endpoint(regions.root, regions.path, declarations)?;
    Some(PrimitiveProjection {
        scalar,
        pointer_slots: regions.pointer_slots,
        leaf: StorageProjection {
            byte_offset,
            indices,
            scalar_descriptor: false,
        },
    })
}

pub(crate) struct ReferenceProjectionRegions<'path> {
    pub(crate) root: StructuralTypeId, // Innermost backing type reached after the last pointer hop.
    pub(crate) path: &'path [StructuralPathSegment], // Remaining contiguous path segments inside `root`.
    pub(crate) pointer_slots: Vec<StorageProjection>, // Ordered descriptor hops crossed from the original root.
    pub(crate) readable: bool, // False if any crossed reference was write-only, forbidding leaf reads.
}

impl ReferenceProjectionRegions<'_> {
    pub(crate) fn selector_runs(self, leaf: Vec<RuntimeIndex>) -> Vec<RuntimeIndex> {
        if self.pointer_slots.is_empty() {
            return leaf;
        }
        self.pointer_slots
            .into_iter()
            .flat_map(|slot| slot.indices)
            .chain(leaf)
            .collect()
    }
}

pub(crate) fn reference_projection_regions<'path>(
    mut root: StructuralTypeId,
    path: &'path [StructuralPathSegment],
    declarations: &StructuralLayouts<'_>,
) -> Option<ReferenceProjectionRegions<'path>> {
    let mut pointer_slots = Vec::new();
    let mut readable = true;
    let mut segment_start = 0;
    for (position, segment) in path.iter().enumerate() {
        if !matches!(
            segment,
            StructuralPathSegment::Referent
                | StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::RuntimeIndex { .. }
        ) {
            continue;
        }
        let selected =
            runtime_descriptor_projection(root, &path[segment_start..position], declarations).ok();
        let Some((carrier, shape, byte_offset, indices)) = selected else {
            if *segment == StructuralPathSegment::Referent {
                return None;
            }
            continue;
        };
        let (next_root, next_start) = match (segment, &declarations.get(carrier)?.shape) {
            (
                StructuralPathSegment::Referent,
                StructuralTypeShape::Reference { referent, access },
            ) => {
                readable &= matches!(
                    access,
                    StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                );
                if !matches!(shape.byte_size, 8 | 16) || shape.alignment != 8 {
                    return None;
                }
                (*referent, position + 1)
            }
            (
                StructuralPathSegment::FixedIndex(_) | StructuralPathSegment::RuntimeIndex { .. },
                StructuralTypeShape::ElementView {
                    access: Some(_), ..
                },
            ) => {
                if shape.byte_size != 16 || shape.alignment != 8 {
                    return None;
                }
                (carrier, position)
            }
            (
                StructuralPathSegment::FixedIndex(_) | StructuralPathSegment::RuntimeIndex { .. },
                borrowed,
            ) if borrowed.is_borrowed_byte_carrier() => (carrier, position),
            (StructuralPathSegment::Referent, _) => return None,
            (
                StructuralPathSegment::AllElements
                | StructuralPathSegment::Case(..)
                | StructuralPathSegment::Field(..)
                | StructuralPathSegment::FixedIndex(..)
                | StructuralPathSegment::FixedRange { .. }
                | StructuralPathSegment::RuntimeIndex { .. }
                | StructuralPathSegment::RepresentationView { .. },
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(..)
                | StructuralTypeShape::ByteSequence(..)
                | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(..)
                | StructuralTypeShape::TypeParameter,
            ) => continue,
        };
        let scalar_descriptor = matches!(segment, StructuralPathSegment::Referent)
            && scalar_storage_type(next_root, declarations).is_some();
        pointer_slots.push(StorageProjection {
            byte_offset,
            indices,
            scalar_descriptor,
        });
        root = next_root;
        segment_start = next_start;
    }
    Some(ReferenceProjectionRegions {
        root,
        path: &path[segment_start..],
        pointer_slots,
        readable,
    })
}

fn contiguous_primitive_projection(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &StructuralLayouts<'_>,
) -> Option<(ScalarType, u32, Vec<RuntimeIndex>)> {
    if let Some((selector, prefix)) = path.split_last()
        && matches!(
            selector,
            StructuralPathSegment::FixedIndex(_) | StructuralPathSegment::RuntimeIndex { .. }
        )
        && let Ok((selected, _, owner_offset, mut indices)) =
            runtime_projection(root, prefix, declarations)
        && let StructuralTypeShape::ByteSequence(carrier) = declarations.get(selected)?.shape
    {
        let scalar = primitive_projection_type(
            StructuralLayoutsDeclarations::new(declarations),
            root,
            path,
        )?;
        let (payload_offset, extent): (u32, _) = match carrier {
            terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity } => (8, Some(capacity)),
            terminal_psi::ByteSequenceCarrier::BoundedView { capacity, .. } => (0, Some(capacity)),
            terminal_psi::ByteSequenceCarrier::BorrowedView { .. } => (0, None),
        };
        let payload_offset = owner_offset.checked_add(payload_offset)?;
        return match selector {
            StructuralPathSegment::FixedIndex(index) => Some((
                scalar,
                payload_offset.checked_add(u32::try_from(*index).ok()?)?,
                indices,
            )),
            StructuralPathSegment::RuntimeIndex { index, obligation } => {
                indices.push(RuntimeIndex {
                    index: *index,
                    stride: 1,
                    extent,
                    obligation: *obligation,
                });
                Some((scalar, payload_offset, indices))
            }
            StructuralPathSegment::AllElements
            | StructuralPathSegment::Case(_)
            | StructuralPathSegment::Field(_)
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::RepresentationView { .. }
            | StructuralPathSegment::Referent => None,
        };
    }
    if let Some((StructuralPathSegment::Field(identity), carrier_path)) = path.split_last() {
        let (carrier, _, offset, runs) =
            runtime_projection(root, carrier_path, declarations).ok()?;
        if let Some(fields) = declarations.get(carrier)?.shape.direct_fields() {
            let field = terminal_psi::live_field_by_identity(fields, *identity)?;
            let scalar = match field.field_type {
                StructuralFieldType::Scalar(scalar @ ScalarType::IeeeFloat(_)) => Some(scalar),
                StructuralFieldType::IeeeFloat(format) => Some(ScalarType::IeeeFloat(format)),
                StructuralFieldType::Scalar(_)
                | StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
                | StructuralFieldType::ByteSequence(_)
                | StructuralFieldType::PredicateByteSequence { .. }
                | StructuralFieldType::Structural(_)
                | StructuralFieldType::Erased { .. } => None,
            };
            if let Some(scalar) = scalar {
                let field_offset =
                    direct_scalar_field_offset(carrier, field.id, scalar, declarations).ok()?;
                return Some((scalar, offset.checked_add(field_offset)?, runs));
            }
        }
    }
    let (leaf, _, byte_offset, runs) = runtime_projection(root, path, declarations).ok()?;
    match declarations.get(leaf)?.shape {
        StructuralTypeShape::PrimitiveScalar(scalar) => Some((scalar, byte_offset, runs)),
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => None,
    }
}

fn contiguous_primitive_store_projection(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &StructuralLayouts<'_>,
) -> Option<(ScalarType, u32, Vec<RuntimeIndex>)> {
    if let Some(leaf) = contiguous_primitive_projection(root, path, declarations) {
        return Some(leaf);
    }
    let (StructuralPathSegment::Field(_), carrier) = path.split_last()? else {
        return None;
    };
    let field = terminal_semantics::runtime_structural_field(
        StructuralLayoutsDeclarations::new(declarations),
        root,
        path,
    )?;
    if matches!(
        field.storage.as_ref(),
        Some(semantic_vocabulary::AuthoredFieldStorage::Fragmented(_))
    ) {
        return None;
    }
    let scalar = field.field_type.scalar_type()?;
    if field
        .storage
        .as_ref()
        .and_then(|storage| storage.stored_scalar())
        .is_some_and(|stored| stored != scalar)
    {
        return None;
    }
    let expected_bytes = calling_conventions::terminal_layout::scalar_shape(scalar)
        .ok()?
        .byte_size;
    let (prefix, namespace) =
        if let Some((StructuralPathSegment::Case(_), prefix)) = carrier.split_last() {
            (prefix, &carrier[carrier.len() - 1..])
        } else {
            (carrier, &[][..])
        };
    let (carrier_type, _, carrier_offset, runs) =
        runtime_projection(root, prefix, declarations).ok()?;
    let (field_offset, field_bytes) = if namespace.is_empty() {
        direct_scalar_field_geometry(carrier_type, field.id, scalar, declarations).ok()?
    } else {
        static_field_geometry(carrier_type, namespace, field.id, scalar, declarations).ok()?
    };
    (field_bytes == expected_bytes)
        .then(|| carrier_offset.checked_add(field_offset))
        .flatten()
        .map(|offset| (scalar, offset, runs))
}

pub(crate) fn primitive_read_projection(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &StructuralLayouts<'_>,
) -> Option<PrimitiveProjection> {
    let scalar = primitive_read_projection_type(
        StructuralLayoutsDeclarations::new(declarations),
        root,
        path,
    )?;
    let projection = primitive_access_projection(
        root,
        path,
        declarations,
        contiguous_primitive_read_projection,
    )?;
    (projection.scalar == scalar).then_some(projection)
}

fn contiguous_primitive_read_projection(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &StructuralLayouts<'_>,
) -> Option<(ScalarType, u32, Vec<RuntimeIndex>)> {
    if let Some(leaf) = contiguous_primitive_projection(root, path, declarations) {
        return Some(leaf);
    }
    let (StructuralPathSegment::Field(_), carrier) = path.split_last()? else {
        return None;
    };
    let field = terminal_semantics::runtime_structural_field(
        StructuralLayoutsDeclarations::new(declarations),
        root,
        path,
    )?;
    let (prefix, namespace) = match carrier.split_last() {
        Some((StructuralPathSegment::Case(_), prefix)) => (prefix, &carrier[carrier.len() - 1..]),
        _ => (carrier, &[][..]),
    };
    let (carrier_type, _, carrier_offset, runs) =
        runtime_projection(root, prefix, declarations).ok()?;
    let scalar = field.field_type.scalar_type()?;
    let (field_offset, _) = if namespace.is_empty() {
        direct_scalar_field_geometry(carrier_type, field.id, scalar, declarations).ok()?
    } else {
        static_field_geometry(carrier_type, namespace, field.id, scalar, declarations).ok()?
    };
    Some((scalar, carrier_offset.checked_add(field_offset)?, runs))
}

mod scalar_fields;
pub(crate) use scalar_fields::{
    direct_scalar_field_geometry, direct_scalar_field_offset, static_atomic_geometry,
    static_field_geometry,
};

pub(crate) fn structural_shape(
    structural_type: StructuralTypeId,
    declarations: &StructuralLayouts<'_>,
) -> Result<ValueShape, LoweringError> {
    declarations.shape(structural_type).map_err(geometry_error)
}

pub(crate) fn parameter_storage_shape(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    declarations: &StructuralLayouts<'_>,
) -> Result<ValueShape, LoweringError> {
    declarations
        .formal_storage_shape(parameter.structural_type, parameter.access)
        .map_err(geometry_error)
}

pub(crate) fn scalar_storage_type(
    structural_type: StructuralTypeId,
    declarations: &StructuralLayouts<'_>,
) -> Option<ScalarType> {
    declarations.scalar_storage_type(structural_type)
}

pub(crate) fn structural_sum_layout(
    structural_type: StructuralTypeId,
    declarations: &StructuralLayouts<'_>,
) -> Result<calling_conventions::ConventionalSumLayout, LoweringError> {
    declarations
        .sum_layout(structural_type)
        .map_err(geometry_error)
}

fn structural_field_storage_shape(
    field: &terminal_psi::StructuralFieldDeclaration,
    owner: StructuralTypeId,
    declarations: &StructuralLayouts<'_>,
) -> Result<ValueShape, LoweringError> {
    if matches!(
        field.storage.as_ref(),
        Some(semantic_vocabulary::AuthoredFieldStorage::Fragmented(_))
    ) {
        return Err(LoweringError::UnknownStructuralType(owner));
    }
    if let Some(stored) = field
        .storage
        .as_ref()
        .and_then(|storage| storage.stored_scalar())
    {
        let codec = runtime_abi::ScalarStorageCodec::from_scalar(stored)
            .ok_or(LoweringError::UnknownStructuralType(owner))?;
        return Ok(ValueShape::integer(u32::from(codec.byte_size()), 1));
    }
    structural_field_shape(&field.field_type, owner, declarations)
}

fn structural_field_offset(
    field: &terminal_psi::StructuralFieldDeclaration,
    conventional_offset: u32,
    alignment: u16,
    owner: StructuralTypeId,
) -> Result<u32, LoweringError> {
    match field.storage.as_ref() {
        Some(storage) => storage
            .byte_offset()
            .and_then(|offset| u32::try_from(offset).ok())
            .ok_or(LoweringError::UnknownStructuralType(owner)),
        None => checked_align_up_u32(conventional_offset, u32::from(alignment))
            .ok_or(LoweringError::StructuralTypeTooLarge(owner)),
    }
}

fn structural_field_shape(
    field: &StructuralFieldType,
    owner: StructuralTypeId,
    declarations: &StructuralLayouts<'_>,
) -> Result<ValueShape, LoweringError> {
    declarations
        .field_shape(field, owner)
        .map_err(geometry_error)
}

fn field_geometry<'types>(
    structural_type: StructuralTypeId,
    segment: &StructuralPathSegment,
    declarations: &StructuralLayouts<'types>,
) -> Result<
    (
        &'types StructuralFieldDeclaration,
        ValueShape,
        u32,
        Option<u64>,
    ),
    LoweringError,
> {
    let root_type = structural_type;
    let StructuralPathSegment::Field(identity) = segment else {
        return Err(LoweringError::UnknownStructuralType(structural_type));
    };
    let declaration = declarations
        .get(structural_type)
        .copied()
        .ok_or(LoweringError::UnknownStructuralType(structural_type))?;
    let Some(fields) = declaration.shape.direct_fields() else {
        return Err(LoweringError::UnknownStructuralType(structural_type));
    };
    let common_layout = if matches!(
        declaration.shape,
        StructuralTypeShape::Mixed { .. } | StructuralTypeShape::TargetSum { .. }
    ) {
        Some(structural_sum_layout(structural_type, declarations)?)
    } else {
        None
    };
    let mut local_offset = 0_u32;
    for (field_position, field) in fields
        .iter()
        .filter(|field| !field.relevance.is_erased())
        .enumerate()
    {
        if matches!(field.field_type, StructuralFieldType::Erased { .. }) {
            continue;
        }
        if (common_layout.is_some() || field.storage.is_some()) && field.identity != *identity {
            continue;
        }
        let field_shape = structural_field_storage_shape(field, structural_type, declarations)?;
        local_offset = match &common_layout {
            Some(layout) => {
                layout
                    .common_fields
                    .get(field_position)
                    .ok_or(LoweringError::UnknownStructuralType(structural_type))?
                    .byte_offset
            }
            None => structural_field_offset(field, local_offset, field_shape.alignment, root_type)?,
        };
        if field.identity == *identity {
            let repeated_stride = field
                .storage
                .as_ref()
                .and_then(semantic_vocabulary::AuthoredFieldStorage::element_stride);
            return Ok((field, field_shape, local_offset, repeated_stride));
        }
        local_offset = local_offset
            .checked_add(field_shape.byte_size)
            .ok_or(LoweringError::StructuralTypeTooLarge(root_type))?;
    }
    Err(LoweringError::UnknownStructuralType(root_type))
}

fn byte_sequence_field_geometry(
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &StructuralLayouts<'_>,
) -> Result<Option<(u32, terminal_psi::ByteSequenceCarrier)>, LoweringError> {
    if !matches!(path.last(), Some(StructuralPathSegment::Field(_))) {
        return Ok(None);
    }
    let (selected, _, offset, indices) =
        runtime_storage_projection(structural_type, path, declarations)?;
    if !indices.is_empty() {
        return Err(LoweringError::UnsupportedStructuralReference(
            structural_type,
        ));
    }
    Ok(match selected {
        ProjectedStorage::Field(field) => field
            .field_type
            .byte_sequence_carrier()
            .map(|carrier| (offset, carrier)),
        ProjectedStorage::Declaration(_) => None,
    })
}

pub(crate) fn bounded_byte_field_geometry(
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &StructuralLayouts<'_>,
) -> Result<Option<(u32, u64)>, LoweringError> {
    byte_sequence_field_geometry(structural_type, path, declarations).map(|geometry| {
        geometry.and_then(|(offset, carrier)| match carrier {
            terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity } => {
                Some((offset, capacity))
            }
            terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
            | terminal_psi::ByteSequenceCarrier::BoundedView { .. } => None,
        })
    })
}

pub(crate) fn case_projection(
    root: StructuralTypeId,
    path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
    declarations: &StructuralLayouts<'_>,
) -> Result<(StructuralTypeId, ValueShape, u32), LoweringError> {
    let invalid = || LoweringError::UnsupportedStructuralSum(root);
    let endpoint = terminal_semantics::canonical_case_leaf_type(
        StructuralLayoutsDeclarations::new(declarations),
        root,
        path,
    )
    .ok_or_else(invalid)?;
    let storage_path = canonical_structural_storage_path(
        StructuralLayoutsDeclarations::new(declarations),
        root,
        path,
    )
    .ok_or_else(invalid)?;
    let (selected, shape, offset, indices) =
        runtime_leaf_copy_projection(root, &storage_path, endpoint, declarations)?;
    if selected != endpoint || !indices.is_empty() {
        return Err(invalid());
    }
    Ok((endpoint, shape, offset))
}

pub(crate) fn resolve_structural_projection_path(
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &StructuralLayouts<'_>,
) -> Result<(StructuralTypeId, ValueShape, u32), LoweringError> {
    let (selected, shape, offset, indices) = storage_projection_path(
        structural_type,
        path,
        declarations,
        None,
        StructuralFieldType::canonical_leaf_type,
    )?;
    if !indices.is_empty() {
        return Err(LoweringError::UnsupportedStructuralReference(
            structural_type,
        ));
    }
    Ok((selected, shape, offset))
}

fn inline_field_presentation_indexed(
    declarations: &StructuralLayouts<'_>,
    field: &StructuralFieldDeclaration,
    expected: Option<StructuralTypeId>,
    contract: Option<StructuralFieldType>,
) -> Option<StructuralTypeId> {
    if field.relevance.is_erased() {
        return None;
    }
    let declared_id = field.inline_carrier?;
    let declared = declarations.get(declared_id).copied()?;
    let declared =
        terminal_semantics::inline_carrier_declaration(std::iter::once(declared), field)?;
    let Some(expected_id) = expected else {
        return Some(declared.id);
    };
    let expected_declaration = declarations.get(expected_id).copied()?;
    let compatible = match contract {
        Some(contract) => contract.declares_leaf(expected_declaration),
        None if field.field_type.byte_sequence_carrier().is_some() => {
            terminal_semantics::borrowed_referent_presentation(
                crate::target_lowering::structural_type_lookup::StructuralLayoutsDeclarations::new(
                    declarations,
                ),
                declared.id,
                expected_declaration.id,
            )
            .is_some()
        }
        None => false,
    };
    compatible.then_some(expected_declaration.id)
}

fn storage_projection_path(
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &StructuralLayouts<'_>,

    expected: Option<StructuralTypeId>,
    leaf_type: impl Fn(&StructuralFieldType) -> Option<StructuralFieldType>,
) -> Result<RuntimeProjection, LoweringError> {
    let (selected, shape, offset, indices) =
        runtime_storage_projection(structural_type, path, declarations)?;
    Ok((
        selected.declaration(structural_type, expected, declarations, leaf_type)?,
        shape,
        offset,
        indices,
    ))
}

#[derive(Clone, Copy)]
pub(crate) enum ProjectedStorage<'types> {
    Declaration(StructuralTypeId),
    Field(&'types StructuralFieldDeclaration),
}

impl ProjectedStorage<'_> {
    pub(crate) fn declaration(
        self,
        root: StructuralTypeId,
        expected: Option<StructuralTypeId>,
        declarations: &StructuralLayouts<'_>,
        leaf_type: impl Fn(&StructuralFieldType) -> Option<StructuralFieldType>,
    ) -> Result<StructuralTypeId, LoweringError> {
        let leaf = match self {
            Self::Declaration(identity) => return Ok(identity),
            Self::Field(field) => field,
        };
        if let StructuralFieldType::Structural(identity) = leaf.field_type {
            return Ok(identity);
        }
        inline_field_presentation_indexed(declarations, leaf, expected, leaf_type(&leaf.field_type))
            .ok_or(LoweringError::UnknownStructuralType(
                expected.unwrap_or(root),
            ))
    }

    pub(crate) fn shape<'types>(
        self,
        declarations: &StructuralLayouts<'types>,
    ) -> Option<std::borrow::Cow<'types, StructuralTypeShape>> {
        match self {
            Self::Declaration(identity) => declarations
                .get(identity)
                .map(|row| std::borrow::Cow::Borrowed(&row.shape)),
            Self::Field(field) if field.field_type.as_structural().is_some() => declarations
                .get(field.field_type.as_structural()?)
                .map(|row| std::borrow::Cow::Borrowed(&row.shape)),
            Self::Field(field) => field
                .field_type
                .byte_sequence_carrier()
                .map(|carrier| std::borrow::Cow::Owned(StructuralTypeShape::ByteSequence(carrier))),
        }
    }
}

type RuntimeStorageProjection<'types> =
    (ProjectedStorage<'types>, ValueShape, u32, Vec<RuntimeIndex>);

pub(crate) fn runtime_storage_projection<'types>(
    mut structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &StructuralLayouts<'types>,
) -> Result<RuntimeStorageProjection<'types>, LoweringError> {
    let root_type = structural_type;
    let mut selected_storage = ProjectedStorage::Declaration(structural_type);
    let mut total_offset = 0_u32;
    let mut selected_shape = None;
    let mut indices = Vec::new();
    let mut repeated_stride = None;
    let mut segments = path.iter();
    while let Some(segment) = segments.next() {
        structural_type = match selected_storage {
            ProjectedStorage::Declaration(identity) => identity,
            ProjectedStorage::Field(field) => field
                .field_type
                .as_structural()
                .ok_or(LoweringError::UnknownStructuralType(root_type))?,
        };
        let (selected_type, shape, local_offset) = match segment {
            StructuralPathSegment::AllElements => {
                return Err(LoweringError::UnknownStructuralType(structural_type));
            }
            StructuralPathSegment::Case(case) => {
                let invalid = || LoweringError::UnsupportedStructuralSum(structural_type);
                let declaration = declarations.get(structural_type).ok_or_else(invalid)?;
                let Some(cases) = declaration.shape.sum_cases() else {
                    return Err(invalid());
                };
                let case_position = cases
                    .iter()
                    .position(|candidate| candidate.id == *case)
                    .ok_or_else(invalid)?;
                let Some(StructuralPathSegment::Field(identity)) = segments.next() else {
                    return Err(invalid());
                };
                let (field_position, field) =
                    terminal_psi::live_field_entry(&cases[case_position].fields, *identity)
                        .ok_or_else(invalid)?;
                repeated_stride = field
                    .storage
                    .as_ref()
                    .and_then(semantic_vocabulary::AuthoredFieldStorage::element_stride);
                let layout = structural_sum_layout(structural_type, declarations)?;
                (
                    ProjectedStorage::Field(field),
                    structural_field_storage_shape(field, structural_type, declarations)?,
                    layout.cases[case_position].fields[field_position].byte_offset,
                )
            }
            StructuralPathSegment::RepresentationView { .. }
            | StructuralPathSegment::Referent
            | StructuralPathSegment::FixedRange { .. } => {
                return Err(LoweringError::UnsupportedStructuralReference(
                    structural_type,
                ));
            }
            StructuralPathSegment::Field(_) => {
                let (selected, shape, offset, stride) =
                    field_geometry(structural_type, segment, declarations)?;
                repeated_stride = stride;
                (ProjectedStorage::Field(selected), shape, offset)
            }
            StructuralPathSegment::FixedIndex(_) | StructuralPathSegment::RuntimeIndex { .. } => {
                let declaration = declarations
                    .get(structural_type)
                    .copied()
                    .ok_or(LoweringError::UnknownStructuralType(structural_type))?;
                let mut elements_offset = 0;
                let element = match &declaration.shape {
                    StructuralTypeShape::FixedArray {
                        element,
                        length: terminal_psi::ArrayExtent::Literal(length),
                    } => {
                        if matches!(segment, StructuralPathSegment::FixedIndex(index) if index >= length)
                        {
                            return Err(LoweringError::UnknownStructuralType(structural_type));
                        }
                        *element
                    }
                    StructuralTypeShape::ElementView { element, access } => {
                        if access.is_none() {
                            elements_offset = declarations
                                .owned_sequence(structural_type)
                                .map_err(geometry_error)?
                                .elements_offset;
                        }
                        *element
                    }
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => {
                        return Err(LoweringError::UnknownStructuralType(structural_type));
                    }
                };
                let shape = structural_shape(element, declarations)?;
                let stride = match repeated_stride.take() {
                    Some(stride) => u32::try_from(stride)
                        .map_err(|_| LoweringError::StructuralTypeTooLarge(root_type))?,
                    None => checked_align_up_u32(shape.byte_size, u32::from(shape.alignment))
                        .ok_or(LoweringError::StructuralTypeTooLarge(root_type))?,
                };
                let offset = match segment {
                    StructuralPathSegment::FixedIndex(index) => u64::from(stride)
                        .checked_mul(*index)
                        .and_then(|offset| u32::try_from(offset).ok())
                        .ok_or(LoweringError::StructuralTypeTooLarge(root_type))?,
                    StructuralPathSegment::RuntimeIndex { index, obligation } => {
                        indices.push(RuntimeIndex {
                            index: *index,
                            stride,
                            extent: match declaration.shape {
                                StructuralTypeShape::FixedArray {
                                    length: terminal_psi::ArrayExtent::Literal(length),
                                    ..
                                } => Some(length),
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
                            },
                            obligation: *obligation,
                        });
                        0
                    }
                    StructuralPathSegment::AllElements
                    | StructuralPathSegment::Case(_)
                    | StructuralPathSegment::Field(_)
                    | StructuralPathSegment::FixedRange { .. }
                    | StructuralPathSegment::RepresentationView { .. }
                    | StructuralPathSegment::Referent => {
                        return Err(LoweringError::UnknownStructuralType(structural_type));
                    }
                };
                let offset = elements_offset
                    .checked_add(offset)
                    .ok_or(LoweringError::StructuralTypeTooLarge(root_type))?;
                (ProjectedStorage::Declaration(element), shape, offset)
            }
        };
        total_offset = total_offset
            .checked_add(local_offset)
            .ok_or(LoweringError::StructuralTypeTooLarge(root_type))?;
        selected_storage = selected_type;
        selected_shape = Some(shape);
    }
    let shape = match selected_shape {
        Some(shape) => shape,
        None => structural_shape(structural_type, declarations)?,
    };
    Ok((selected_storage, shape, total_offset, indices))
}

type RuntimeProjection = (StructuralTypeId, ValueShape, u32, Vec<RuntimeIndex>);

pub(crate) fn runtime_descriptor_projection(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &StructuralLayouts<'_>,
) -> Result<RuntimeProjection, LoweringError> {
    runtime_projection_with_leaf_type(root, path, declarations, None, |field| {
        field
            .byte_sequence_carrier()
            .map(|carrier| {
                StructuralFieldType::ByteSequence(match carrier {
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. } => {
                        terminal_psi::ByteSequenceCarrier::BorrowedView { access: None }
                    }
                    terminal_psi::ByteSequenceCarrier::BoundedView { capacity, .. } => {
                        terminal_psi::ByteSequenceCarrier::BoundedView {
                            access: None,
                            capacity,
                        }
                    }
                    owned => owned,
                })
            })
            .or_else(|| field.canonical_leaf_type())
    })
}

pub(crate) fn runtime_projection(
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &StructuralLayouts<'_>,
) -> Result<(StructuralTypeId, ValueShape, u32, Vec<RuntimeIndex>), LoweringError> {
    runtime_projection_with_leaf_type(
        structural_type,
        path,
        declarations,
        None,
        StructuralFieldType::canonical_leaf_type,
    )
}

pub(crate) fn runtime_leaf_copy_projection_at(
    root: StructuralTypeId,
    formal: Option<&terminal_psi::StructuralParameterDeclaration>,
    path: &[StructuralPathSegment],
    expected: StructuralTypeId,
    types: &crate::target_lowering::structural_type_lookup::StructuralTypeLookup<'_>,
) -> Result<RuntimeProjection, LoweringError> {
    use legalized_operations::structural_inputs::structural_reference_input::leaf_copy_geometry;

    let invalid = || LoweringError::UnsupportedStructuralReference(root);
    if formal.is_some_and(|formal| {
        formal.structural_type != root || formal.access == StructuralAccess::WriteOnlyBorrow
    }) {
        return Err(invalid());
    }
    let element = formal.and_then(|formal| {
        calling_conventions::terminal_layout::borrowed_slice_element(
            &types.get(root)?.shape,
            formal.access,
        )
    });
    let (Some(element), Some((_, remaining))) = (element, path.split_first()) else {
        return runtime_leaf_copy_projection(root, path, expected, types);
    };

    let geometry = leaf_copy_geometry(root, formal, path, expected, types.projections())
        .filter(|geometry| geometry.readable)
        .ok_or_else(invalid)?;
    // The slice supplies the address. The selected field's storage declaration
    // still determines how many bytes the copy may read.
    let (selected, shape, _, _) =
        runtime_leaf_copy_projection(element, remaining, expected, types)?;
    Ok((selected, shape, geometry.byte_offset, geometry.elements))
}

fn runtime_leaf_copy_projection(
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    expected: StructuralTypeId,
    declarations: &StructuralLayouts<'_>,
) -> Result<RuntimeProjection, LoweringError> {
    let expected = declarations
        .get(expected)
        .copied()
        .ok_or(LoweringError::UnknownStructuralType(expected))?;
    let regions = reference_projection_regions(structural_type, path, declarations)
        .filter(|regions| regions.readable)
        .ok_or(LoweringError::UnsupportedStructuralReference(
            structural_type,
        ))?;
    let (selected, shape, byte_offset, leaf_indices) = runtime_projection_with_leaf_type(
        regions.root,
        regions.path,
        declarations,
        Some(expected.id),
        |field| field.leaf_copy_type(Some(expected)),
    )?;
    let indices = regions.selector_runs(leaf_indices);
    Ok((selected, shape, byte_offset, indices))
}

pub(crate) fn runtime_borrowed_projection_at(
    structural_type: StructuralTypeId,
    root_access: StructuralAccess,
    path: &[StructuralPathSegment],
    access: StructuralAccess,
    expected: Option<StructuralTypeId>,
    declarations: &StructuralLayouts<'_>,
) -> Result<RuntimeProjection, LoweringError> {
    if !path.is_empty()
        && let Some(declaration) = declarations.get(structural_type)
        && let Some(element) = calling_conventions::terminal_layout::borrowed_slice_element(
            &declaration.shape,
            root_access,
        )
    {
        let first = calling_conventions::terminal_layout::borrowed_element_index(
            structural_shape(element, declarations)?,
            path,
        )
        .ok_or(LoweringError::UnsupportedStructuralReference(
            structural_type,
        ))?;
        let (selected, shape, tail_offset, tail_indices) =
            runtime_borrowed_projection(element, first.remaining, access, expected, declarations)?;
        let offset = first
            .fixed_offset
            .checked_add(tail_offset)
            .ok_or(LoweringError::StructuralTypeTooLarge(structural_type))?;
        let indices = if let Some((index, obligation, stride)) = first.selector {
            let mut indices = Vec::with_capacity(tail_indices.len() + 1);
            indices.push(RuntimeIndex {
                index,
                obligation,
                stride,
                extent: None,
            });
            indices.extend(tail_indices);
            indices
        } else {
            tail_indices
        };
        return Ok((selected, shape, offset, indices));
    }
    runtime_borrowed_projection(structural_type, path, access, expected, declarations)
}

pub(crate) fn runtime_borrowed_projection(
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    access: StructuralAccess,
    expected: Option<StructuralTypeId>,
    declarations: &StructuralLayouts<'_>,
) -> Result<RuntimeProjection, LoweringError> {
    let regions = reference_projection_regions(structural_type, path, declarations).ok_or(
        LoweringError::UnsupportedStructuralReference(structural_type),
    )?;
    let expected = expected
        .map(|identity| {
            declarations
                .get(identity)
                .copied()
                .ok_or(LoweringError::UnknownStructuralType(identity))
        })
        .transpose()?;
    let (selected, shape, offset, leaf_indices) = runtime_projection_with_leaf_type(
        regions.root,
        regions.path,
        declarations,
        expected.map(|declaration| declaration.id),
        |field| terminal_semantics::borrowed_field_presentation(field, access, expected),
    )?;
    let indices = regions.selector_runs(leaf_indices);
    Ok((selected, shape, offset, indices))
}

/// Reference formation selects the descriptor before a final dereference and
/// the backing before a fixed slice. Neither suffix adds a runtime selector.
pub(crate) fn reference_formation_indices(
    structural_type: StructuralTypeId,
    formal: Option<&terminal_psi::StructuralParameterDeclaration>,
    path: &[StructuralPathSegment],
    declarations: &StructuralLayouts<'_>,
) -> Result<Vec<RuntimeIndex>, LoweringError> {
    let path = path
        .strip_suffix(&[StructuralPathSegment::Referent])
        .unwrap_or(path);
    let path = match path.split_last() {
        Some((StructuralPathSegment::FixedRange { .. }, prefix)) => prefix,
        _ => path,
    };
    storage_address_indices(structural_type, formal, path, declarations)
}

/// A typed slice formal transports a descriptor. Its first index selects
/// from the borrowed elements even when its type also admits owned storage.
pub(crate) fn storage_address_indices(
    structural_type: StructuralTypeId,
    formal: Option<&terminal_psi::StructuralParameterDeclaration>,
    path: &[StructuralPathSegment],
    declarations: &StructuralLayouts<'_>,
) -> Result<Vec<RuntimeIndex>, LoweringError> {
    if let Some(formal) = formal
        && formal.structural_type == structural_type
        && let Some(declaration) = declarations.get(structural_type)
        && let Some(element) = calling_conventions::terminal_layout::borrowed_slice_element(
            &declaration.shape,
            formal.access,
        )
    {
        if path.is_empty() {
            return Ok(Vec::new());
        }
        let first = calling_conventions::terminal_layout::borrowed_element_index(
            structural_shape(element, declarations)?,
            path,
        )
        .ok_or(LoweringError::UnsupportedStructuralReference(
            structural_type,
        ))?;
        let tail_indices = inline_address_indices(element, first.remaining, declarations)?;
        let indices = if let Some((index, obligation, stride)) = first.selector {
            let mut indices = Vec::with_capacity(tail_indices.len() + 1);
            indices.push(RuntimeIndex {
                index,
                obligation,
                stride,
                extent: None,
            });
            indices.extend(tail_indices);
            indices
        } else {
            tail_indices
        };
        return Ok(indices);
    }
    inline_address_indices(structural_type, path, declarations)
}

fn inline_address_indices(
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &StructuralLayouts<'_>,
) -> Result<Vec<RuntimeIndex>, LoweringError> {
    let invalid = || LoweringError::UnsupportedStructuralReference(structural_type);
    let regions =
        reference_projection_regions(structural_type, path, declarations).ok_or_else(invalid)?;
    let leaf_indices = if !regions.path.is_empty()
        && matches!(
            declarations.get(regions.root).map(|row| &row.shape),
            Some(StructuralTypeShape::ByteSequence(_))
        ) {
        contiguous_primitive_projection(regions.root, regions.path, declarations)
            .ok_or_else(invalid)?
            .2
    } else {
        runtime_storage_projection(regions.root, regions.path, declarations)?.3
    };
    Ok(regions.selector_runs(leaf_indices))
}

fn runtime_projection_with_leaf_type(
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &StructuralLayouts<'_>,

    expected: Option<StructuralTypeId>,
    leaf_type: impl Fn(&StructuralFieldType) -> Option<StructuralFieldType>,
) -> Result<RuntimeProjection, LoweringError> {
    if !path.is_empty()
        && matches!(
            declarations.get(structural_type).map(|row| &row.shape),
            Some(StructuralTypeShape::ByteSequence(_))
        )
    {
        let (scalar, byte_offset, indices) =
            contiguous_primitive_projection(structural_type, path, declarations).ok_or(
                LoweringError::UnsupportedStructuralReference(structural_type),
            )?;
        let endpoint = match expected {
            Some(expected) => {
                let declaration = declarations
                    .get(expected)
                    .ok_or(LoweringError::UnsupportedStructuralReference(expected))?;
                let contract = leaf_type(&StructuralFieldType::Scalar(scalar))
                    .ok_or(LoweringError::UnsupportedStructuralReference(expected))?;
                if !contract.declares_leaf(declaration) {
                    return Err(LoweringError::UnsupportedStructuralReference(expected));
                }
                expected
            }
            None => primitive_projection_declaration(
                StructuralLayoutsDeclarations::new(declarations),
                structural_type,
                path,
            )
            .ok_or(LoweringError::UnsupportedStructuralReference(
                structural_type,
            ))?,
        };
        let shape = structural_shape(endpoint, declarations)?;
        return Ok((endpoint, shape, byte_offset, indices));
    }
    storage_projection_path(structural_type, path, declarations, expected, leaf_type)
}

pub(crate) fn checked_align_up_u32(value: u32, alignment: u32) -> Option<u32> {
    calling_conventions::terminal_layout::checked_align_up_u32(value, alignment)
}

#[cfg(test)]
mod placed_geometry_tests;

#[cfg(test)]
mod write_only_case_field_tests {
    use super::*;
    use semantic_vocabulary::{
        AuthoredFieldStorage, IntegerSign, IntegerType, StructuralCaseId, StructuralFieldId,
    };
    use terminal_psi::{
        BindingRelevance, StructuralCaseDeclaration, StructuralFieldDeclaration,
        StructuralFieldType, StructuralMultiplicity, StructuralTypeDeclaration,
        TerminalIdentityIndex,
    };

    #[test]
    fn primitive_leaf_projection_resolves_sum_case_scalar_and_rejects_narrow_storage() {
        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let u8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let sum_id = StructuralTypeId::new(1).unwrap();
        let case_id = StructuralCaseId::new(1).unwrap();
        let sum_declaration = StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: sum_id,
            identity: TerminalIdentityIndex(1),
            shape: StructuralTypeShape::Sum {
                cases: vec![
                    StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: case_id,
                        identity: TerminalIdentityIndex(2),
                        fields: vec![
                            StructuralFieldDeclaration {
                                declaration_identity: Default::default(),
                                inline_carrier: None,
                                id: StructuralFieldId::new(1).unwrap(),
                                identity: TerminalIdentityIndex(3),
                                relevance: BindingRelevance::Relevant,
                                field_type: StructuralFieldType::Scalar(u64_scalar),
                                storage: None,
                            },
                            StructuralFieldDeclaration {
                                declaration_identity: Default::default(),
                                inline_carrier: None,
                                id: StructuralFieldId::new(2).unwrap(),
                                identity: TerminalIdentityIndex(4),
                                relevance: BindingRelevance::Relevant,
                                field_type: StructuralFieldType::Scalar(u64_scalar),
                                storage: Some(AuthoredFieldStorage::Scalar {
                                    byte_offset: 16,
                                    stored_scalar: Some(u8_scalar),
                                }),
                            },
                        ],
                    },
                    StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(2).unwrap(),
                        identity: TerminalIdentityIndex(5),
                        fields: Vec::new(),
                    },
                ],
            },
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
        };
        let declarations = StructuralLayouts::new([&sum_declaration]).unwrap();
        let layout = structural_sum_layout(sum_id, &declarations).unwrap();
        let direct_path = [
            StructuralPathSegment::Case(case_id),
            StructuralPathSegment::Field(TerminalIdentityIndex(3)),
        ];
        let projection = primitive_leaf_projection(sum_id, &direct_path, &declarations)
            .expect("direct u64 sum case field should project for write-only primitive store");
        assert_eq!(projection.scalar, u64_scalar);
        assert_eq!(
            projection.leaf.byte_offset,
            layout.cases[0].fields[0].byte_offset
        );

        let mismatched_path = [
            StructuralPathSegment::Case(case_id),
            StructuralPathSegment::Field(TerminalIdentityIndex(4)),
        ];
        assert!(
            primitive_leaf_projection(sum_id, &mismatched_path, &declarations).is_none(),
            "custom stored_scalar conversion must not lower via plain WriteOnlyPrimitiveStore"
        );
    }
}
