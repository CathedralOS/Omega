// Walks static and runtime structural paths through records, sums, arrays, and references to compute byte offsets and index strides.

use super::*;

pub struct ReferenceProjection {
    pub selected: StructuralTypeId,
    pub pointer_slots: Vec<PointerSlot>, // Pointer dereferences crossed along the path, in order.
    pub elements: Vec<RuntimeElement>,
    pub referent_offset: u32, // Byte offset inside the final referent region.
    pub scalar_descriptor: bool, // True when the last pointer slot carries a `ScalarReferenceLayout` descriptor.
}

pub fn reference_projection(
    mut root: StructuralTypeId,
    mut path: &[StructuralPathSegment],
    access: terminal_psi::StructuralAccess,
    expected: Option<StructuralTypeId>,
    declarations: &NativeGeometry<'_>,
) -> Option<ReferenceProjection> {
    use terminal_psi::StructuralAccess;
    if access == StructuralAccess::Owned {
        return None;
    }
    let initial_root = root;
    let initial_path = path;
    while let Some(crossing) = path
        .iter()
        .position(|segment| *segment == StructuralPathSegment::Referent)
    {
        let (carrier, _, _) = runtime_projection(root, &path[..crossing], declarations)?;
        let StructuralTypeShape::Reference {
            referent,
            access: granted,
        } = find_structural_type(declarations, carrier)?.shape
        else {
            return None;
        };
        if !(granted == access
            || granted == StructuralAccess::MutableBorrow
                && matches!(
                    access,
                    StructuralAccess::SharedBorrow | StructuralAccess::WriteOnlyBorrow
                ))
        {
            return None;
        }
        // A write-only borrow cannot dereference another pointer past this
        // crossing because loading the inner pointer would read through it.
        if granted == StructuralAccess::WriteOnlyBorrow
            && path[crossing + 1..].contains(&StructuralPathSegment::Referent)
        {
            return None;
        }
        root = referent;
        path = &path[crossing + 1..];
    }
    let expected = expected.and_then(|identity| find_structural_type(declarations, identity));
    let geometry = reference_geometry(initial_root, initial_path, declarations, |root, path| {
        // The address of a whole opaque referent crosses the ABI without
        // assigning any size or field offsets to its hidden representation.
        if path.is_empty()
            && expected.is_some_and(|expected| expected.id == root)
            && matches!(
                find_structural_type(declarations, root)?.shape,
                StructuralTypeShape::Opaque
            )
        {
            return Some((root, 0, Vec::new()));
        }
        runtime_projection_with_leaf_type(
            root,
            path,
            declarations,
            borrowed_leaf_type(access, expected),
        )
    })?;
    let scalar_descriptor = geometry.pointer_slots.last()?.scalar_descriptor;
    Some(ReferenceProjection {
        selected: geometry.selected,
        pointer_slots: geometry.pointer_slots,
        elements: geometry.elements,
        referent_offset: geometry.byte_offset,
        scalar_descriptor,
    })
}

pub fn project(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<(StructuralTypeId, u32)> {
    project_with_leaf_type(
        root,
        path,
        declarations,
        StructuralFieldType::canonical_leaf_type,
    )
}

fn borrowed_leaf_type(
    access: terminal_psi::StructuralAccess,
    expected: Option<&StructuralTypeDeclaration>,
) -> impl Fn(&StructuralFieldType) -> Option<StructuralFieldType> + Copy + '_ {
    move |field| {
        if let Some(expected) = expected
            && let Some(
                carrier @ (terminal_psi::ByteSequenceCarrier::BorrowedView {
                    access: Some(granted),
                }
                | terminal_psi::ByteSequenceCarrier::BoundedView {
                    access: Some(granted),
                    ..
                }),
            ) = field.byte_sequence_carrier()
        {
            return terminal_semantics::descriptor_reborrow_shapes_match(
                &StructuralTypeShape::ByteSequence(carrier),
                granted,
                None,
                &expected.shape,
                access,
            )
            .then_some(StructuralFieldType::Structural(expected.id));
        }
        terminal_semantics::borrowed_field_presentation(field, access, expected)
    }
}

pub fn leaf_copy_projection(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    expected: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<(StructuralTypeId, u32)> {
    let expected = find_structural_type(declarations, expected)?;
    project_with_leaf_type(root, path, declarations, |field| {
        field.leaf_copy_type(Some(expected))
    })
}

fn project_with_leaf_type(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
    leaf_type: impl Fn(&StructuralFieldType) -> Option<StructuralFieldType> + Copy,
) -> Option<(StructuralTypeId, u32)> {
    project_inner(
        root,
        path.iter().map(Projection::from),
        declarations,
        leaf_type,
    )
    .and_then(|(selected, offset, elements)| elements.is_empty().then_some((selected, offset)))
}

#[derive(Clone, Copy)]
pub(super) enum Projection {
    Case(semantic_vocabulary::StructuralCaseId),
    FieldName(terminal_psi::TerminalIdentityIndex),
    FixedIndex(u64),
    RuntimeIndex(
        semantic_vocabulary::ValueId,
        semantic_vocabulary::ObligationId,
    ),
    Unsupported,
}

impl From<&StructuralPathSegment> for Projection {
    fn from(segment: &StructuralPathSegment) -> Self {
        match segment {
            StructuralPathSegment::Field(name) => Self::FieldName(*name),
            StructuralPathSegment::Case(case) => Self::Case(*case),
            StructuralPathSegment::FixedIndex(position) => Self::FixedIndex(*position),
            StructuralPathSegment::RuntimeIndex { index, obligation } => {
                Self::RuntimeIndex(*index, *obligation)
            }
            StructuralPathSegment::AllElements
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::RepresentationView { .. }
            | StructuralPathSegment::Referent => Self::Unsupported,
        }
    }
}

pub fn collection_projection<'types>(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'types>,
) -> Option<(
    std::borrow::Cow<'types, StructuralTypeShape>,
    u32,
    Vec<RuntimeElement>,
)> {
    let (storage, offset, elements) =
        project_storage(root, path.iter().map(Projection::from), declarations)?;
    Some((collection_shape(&storage, declarations)?, offset, elements))
}

pub(super) fn collection_shape<'types>(
    storage: &StructuralFieldType,
    declarations: &NativeGeometry<'types>,
) -> Option<std::borrow::Cow<'types, StructuralTypeShape>> {
    match storage {
        StructuralFieldType::Structural(identity) => Some(std::borrow::Cow::Borrowed(
            &find_structural_type(declarations, *identity)?.shape,
        )),
        field @ StructuralFieldType::Scalar(_)
        | field @ StructuralFieldType::Atomic(_)
        | field @ StructuralFieldType::AtomicBoundedInteger(_)
        | field @ StructuralFieldType::BoundedInteger(_)
        | field @ StructuralFieldType::RefinedScalar(_)
        | field @ StructuralFieldType::IeeeFloat(_)
        | field @ StructuralFieldType::ByteSequence(_)
        | field @ StructuralFieldType::PredicateByteSequence { .. }
        | field @ StructuralFieldType::Erased { .. } => Some(std::borrow::Cow::Owned(
            StructuralTypeShape::ByteSequence(field.byte_sequence_carrier()?),
        )),
    }
}

fn project_inner(
    root: StructuralTypeId,
    path: impl Iterator<Item = Projection>,
    declarations: &NativeGeometry<'_>,
    leaf_type: impl Fn(&StructuralFieldType) -> Option<StructuralFieldType> + Copy,
) -> Option<(StructuralTypeId, u32, Vec<RuntimeElement>)> {
    let (storage, offset, elements) = project_storage(root, path, declarations)?;
    let identity = match &*storage {
        StructuralFieldType::Structural(identity) => *identity,
        field @ StructuralFieldType::Scalar(_)
        | field @ StructuralFieldType::Atomic(_)
        | field @ StructuralFieldType::AtomicBoundedInteger(_)
        | field @ StructuralFieldType::BoundedInteger(_)
        | field @ StructuralFieldType::RefinedScalar(_)
        | field @ StructuralFieldType::IeeeFloat(_)
        | field @ StructuralFieldType::ByteSequence(_)
        | field @ StructuralFieldType::PredicateByteSequence { .. }
        | field @ StructuralFieldType::Erased { .. } => match leaf_type(field)? {
            StructuralFieldType::Structural(identity) => identity,
            field @ StructuralFieldType::Scalar(_)
            | field @ StructuralFieldType::Atomic(_)
            | field @ StructuralFieldType::AtomicBoundedInteger(_)
            | field @ StructuralFieldType::BoundedInteger(_)
            | field @ StructuralFieldType::RefinedScalar(_)
            | field @ StructuralFieldType::IeeeFloat(_)
            | field @ StructuralFieldType::ByteSequence(_)
            | field @ StructuralFieldType::PredicateByteSequence { .. }
            | field @ StructuralFieldType::Erased { .. } => {
                field.leaf_declaration(declarations.iter())?.id
            }
        },
    };
    Some((identity, offset, elements))
}

pub(super) fn project_storage<'types>(
    root: StructuralTypeId,
    path: impl Iterator<Item = Projection>,
    declarations: &NativeGeometry<'types>,
) -> Option<(
    std::borrow::Cow<'types, StructuralFieldType>,
    u32,
    Vec<RuntimeElement>,
)> {
    use std::borrow::Cow;
    let mut storage: Cow<'_, StructuralFieldType> =
        Cow::Owned(StructuralFieldType::Structural(root));
    let mut offset = 0_u32;
    let mut elements = Vec::new();
    // `repeated_stride` carries an authored `Repeated` element stride from a
    // field declaration to the immediately following index segment.
    let mut repeated_stride = None;
    shape(root, declarations)?;
    let mut path = path;
    while let Some(segment) = path.next() {
        let carrier = storage.as_structural()?;
        let declaration = find_structural_type(declarations, carrier)?;
        match (segment, &declaration.shape) {
            (Projection::Case(case), sum) => {
                let cases = sum.sum_cases()?;
                let case_position = structural_case_position(cases, case)?;
                let Projection::FieldName(identity) = path.next()? else {
                    return None;
                };
                let (field_position, field) =
                    terminal_psi::live_field_entry(&cases[case_position].fields, identity)?;
                let layout = case_layout(carrier, declarations)?;
                offset = offset.checked_add(
                    layout
                        .cases
                        .get(case_position)?
                        .fields
                        .get(field_position)?
                        .byte_offset,
                )?;
                storage = Cow::Borrowed(&field.field_type);
                repeated_stride = field
                    .storage
                    .as_ref()
                    .and_then(semantic_vocabulary::AuthoredFieldStorage::element_stride);
            }
            (selection @ (Projection::FixedIndex(_) | Projection::RuntimeIndex(..)), array) => {
                let (element, extent) = match array {
                    StructuralTypeShape::FixedArray {
                        element,
                        length: terminal_psi::ArrayExtent::Literal(length),
                    } => (*element, Some(*length)),
                    StructuralTypeShape::ElementView { element, access } => {
                        if access.is_none() {
                            let layout = declarations.owned_sequence(carrier).ok()?;
                            offset = offset.checked_add(layout.elements_offset)?;
                            (*element, Some(layout.capacity))
                        } else {
                            (*element, None)
                        }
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
                    | StructuralTypeShape::TypeParameter => return None,
                };
                let element_shape = shape(element, declarations)?;
                let stride = match repeated_stride.take() {
                    Some(stride) => u32::try_from(stride).ok()?,
                    None => align(element_shape.byte_size, element_shape.alignment)?,
                };
                match selection {
                    Projection::FixedIndex(position) => {
                        if extent.is_some_and(|length| position >= length) {
                            return None;
                        }
                        offset = offset.checked_add(
                            u32::try_from(u64::from(stride).checked_mul(position)?).ok()?,
                        )?;
                    }
                    Projection::RuntimeIndex(index, obligation) => elements.push(RuntimeElement {
                        index,
                        obligation,
                        stride,
                        extent,
                    }),
                    Projection::Case(_) | Projection::FieldName(_) | Projection::Unsupported => {
                        return None;
                    }
                }
                storage = Cow::Owned(StructuralFieldType::Structural(element));
            }
            (
                Projection::FieldName(name),
                StructuralTypeShape::Mixed { fields, .. }
                | StructuralTypeShape::TargetSum { fields, .. },
            ) => {
                let (position, field) = terminal_psi::live_field_entry(fields, name)?;
                let field_offset = case_layout(carrier, declarations)?
                    .common_fields
                    .get(position)?
                    .byte_offset;
                storage = Cow::Borrowed(&field.field_type);
                offset = offset.checked_add(field_offset)?;
                repeated_stride = field
                    .storage
                    .as_ref()
                    .and_then(semantic_vocabulary::AuthoredFieldStorage::element_stride);
            }
            (Projection::FieldName(name), StructuralTypeShape::Record { fields, .. }) => {
                let mut field_offset = 0;
                let mut found = None;
                for field in fields.iter().filter(|field| {
                    !field.relevance.is_erased()
                        && !matches!(field.field_type, StructuralFieldType::Erased { .. })
                }) {
                    if field.storage.is_some() && field.identity != name {
                        continue;
                    }
                    let placement = declarations
                        .field_placement(field, carrier, field_offset)
                        .ok()?;
                    let layout = placement.shape;
                    field_offset = placement.byte_offset;
                    if field.identity == name {
                        found = Some((
                            &field.field_type,
                            field_offset,
                            field.storage.as_ref().and_then(
                                semantic_vocabulary::AuthoredFieldStorage::element_stride,
                            ),
                        ));
                        break;
                    }
                    field_offset = field_offset.checked_add(layout.byte_size)?;
                }
                let (nested, field_offset, stride) = found?;
                storage = Cow::Borrowed(nested);
                offset = offset.checked_add(field_offset)?;
                repeated_stride = stride;
            }
            _ => return None,
        }
    }
    Some((storage, offset, elements))
}

pub fn runtime_projection(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<(StructuralTypeId, u32, Vec<RuntimeElement>)> {
    runtime_projection_with_leaf_type(
        root,
        path,
        declarations,
        StructuralFieldType::canonical_leaf_type,
    )
}

pub fn runtime_borrowed_projection_at(
    root: StructuralTypeId,
    formal: Option<&terminal_psi::StructuralParameterDeclaration>,
    path: &[StructuralPathSegment],
    access: terminal_psi::StructuralAccess,
    expected: Option<StructuralTypeId>,
    declarations: &NativeGeometry<'_>,
) -> Option<(StructuralTypeId, u32, Vec<RuntimeElement>)> {
    let geometry =
        borrowed_projection_geometry_at(root, formal, path, access, expected, declarations)?;
    Some((geometry.selected, geometry.byte_offset, geometry.elements))
}

/// Retain pointer boundaries for calls. A byte offset only has meaning
/// relative to the last backing reached by this projection.
pub fn borrowed_projection_geometry_at(
    root: StructuralTypeId,
    formal: Option<&terminal_psi::StructuralParameterDeclaration>,
    path: &[StructuralPathSegment],
    access: terminal_psi::StructuralAccess,
    expected: Option<StructuralTypeId>,
    declarations: &NativeGeometry<'_>,
) -> Option<ReferenceSourceGeometry> {
    let expected = expected.and_then(|expected| find_structural_type(declarations, expected));
    let mut geometry = projection_at(root, formal, path, declarations, Some, |root, path| {
        reference_geometry(root, path, declarations, |root, path| {
            if path.is_empty()
                && expected.is_some_and(|expected| {
                    expected.id == root && matches!(expected.shape, StructuralTypeShape::Opaque)
                })
            {
                return Some((root, 0, Vec::new()));
            }
            runtime_projection_with_leaf_type(
                root,
                path,
                declarations,
                borrowed_leaf_type(access, expected),
            )
        })
    })?;
    let selected = expected
        .filter(|expected| {
            terminal_semantics::borrowed_referent_presentation(
                declarations.indexed(),
                geometry.selected,
                expected.id,
            ) == Some(terminal_semantics::BorrowedReferentPresentation::Unchanged)
        })
        .map_or(geometry.selected, |expected| expected.id);
    geometry.selected = selected;
    Some(geometry)
}

pub fn runtime_borrowed_projection(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    access: terminal_psi::StructuralAccess,
    expected: Option<StructuralTypeId>,
    declarations: &NativeGeometry<'_>,
) -> Option<(StructuralTypeId, u32, Vec<RuntimeElement>)> {
    runtime_borrowed_projection_at(root, None, path, access, expected, declarations)
}

pub(super) fn runtime_projection_with_leaf_type(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
    leaf_type: impl Fn(&StructuralFieldType) -> Option<StructuralFieldType>,
) -> Option<(StructuralTypeId, u32, Vec<RuntimeElement>)> {
    let (storage, offset, elements) = runtime_storage_projection(root, path, declarations)?;
    let selected = match &*storage {
        StructuralFieldType::Structural(identity) => *identity,
        field @ StructuralFieldType::Scalar(_)
        | field @ StructuralFieldType::Atomic(_)
        | field @ StructuralFieldType::AtomicBoundedInteger(_)
        | field @ StructuralFieldType::BoundedInteger(_)
        | field @ StructuralFieldType::RefinedScalar(_)
        | field @ StructuralFieldType::IeeeFloat(_)
        | field @ StructuralFieldType::ByteSequence(_)
        | field @ StructuralFieldType::PredicateByteSequence { .. }
        | field @ StructuralFieldType::Erased { .. } => match leaf_type(field)? {
            StructuralFieldType::Structural(identity) => identity,
            field @ StructuralFieldType::Scalar(_)
            | field @ StructuralFieldType::Atomic(_)
            | field @ StructuralFieldType::AtomicBoundedInteger(_)
            | field @ StructuralFieldType::BoundedInteger(_)
            | field @ StructuralFieldType::RefinedScalar(_)
            | field @ StructuralFieldType::IeeeFloat(_)
            | field @ StructuralFieldType::ByteSequence(_)
            | field @ StructuralFieldType::PredicateByteSequence { .. }
            | field @ StructuralFieldType::Erased { .. } => {
                field.leaf_declaration(declarations.iter())?.id
            }
        },
    };
    Some((selected, offset, elements))
}

pub(super) fn runtime_storage_projection<'types>(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'types>,
) -> Option<(
    std::borrow::Cow<'types, StructuralFieldType>,
    u32,
    Vec<RuntimeElement>,
)> {
    if let Some((selector, prefix)) = path.split_last()
        && matches!(
            selector,
            StructuralPathSegment::FixedIndex(_) | StructuralPathSegment::RuntimeIndex { .. }
        )
        && collection_projection(root, prefix, declarations)
            .is_some_and(|(shape, _, _)| matches!(*shape, StructuralTypeShape::ByteSequence(_)))
    {
        let scalar =
            terminal_semantics::primitive_projection_type(declarations.indexed(), root, path)?;
        let (offset, _, elements) = primitive_geometry(root, path, scalar, declarations)?;
        return Some((
            std::borrow::Cow::Owned(StructuralFieldType::Scalar(scalar)),
            offset,
            elements,
        ));
    }
    project_storage(root, path.iter().map(Projection::from), declarations)
}
