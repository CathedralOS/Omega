// Resolves `ScalarStorageCodec`, authored bit fragments, and conventional sum layouts for projected structural fields.

use super::*;

pub fn projected_scalar_codec_at(
    root: StructuralTypeId,
    formal: Option<&terminal_psi::StructuralParameterDeclaration>,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<runtime_abi::ScalarStorageCodec> {
    if let Some(element) = borrowed_slice_element(root, formal, declarations) {
        let selected = calling_conventions::terminal_layout::borrowed_element_index(
            shape(element, declarations)?,
            path,
        )?;
        return projected_scalar_codec(element, selected.remaining, declarations);
    }
    projected_scalar_codec(root, path, declarations)
}

pub fn projected_scalar_codec(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<runtime_abi::ScalarStorageCodec> {
    let (root, path) = referent_projection(root, path, declarations)?;
    if let Some((StructuralPathSegment::Field(_), prefix)) = path.split_last() {
        let field =
            terminal_semantics::runtime_structural_field(declarations.indexed(), root, path)?;
        return scalar_field_codec(root, prefix, field.id, declarations);
    }
    let (storage, _, _) = runtime_storage_projection(root, path, declarations)?;
    let scalar = match &*storage {
        StructuralFieldType::Scalar(scalar) => *scalar,
        StructuralFieldType::Structural(selected) => scalar_storage_type(*selected, declarations)?,
        field @ StructuralFieldType::Atomic(_)
        | field @ StructuralFieldType::AtomicBoundedInteger(_)
        | field @ StructuralFieldType::BoundedInteger(_)
        | field @ StructuralFieldType::RefinedScalar(_)
        | field @ StructuralFieldType::IeeeFloat(_)
        | field @ StructuralFieldType::ByteSequence(_)
        | field @ StructuralFieldType::PredicateByteSequence { .. }
        | field @ StructuralFieldType::Erased { .. } => scalar_storage_type(
            field
                .canonical_leaf_type()?
                .leaf_declaration(declarations.iter())?
                .id,
            declarations,
        )?,
    };
    runtime_abi::ScalarStorageCodec::from_scalar(scalar)
}

pub fn projected_scalar_fragments<'declarations>(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &'declarations NativeGeometry<'_>,
) -> Option<&'declarations semantic_vocabulary::AuthoredBitFragments> {
    let (root, path) = referent_projection(root, path, declarations)?;
    let (StructuralPathSegment::Field(_), prefix) = path.split_last()? else {
        return None;
    };
    let field = terminal_semantics::runtime_structural_field(declarations.indexed(), root, path)?;
    scalar_field_fragments(root, prefix, field.id, declarations)
}

fn referent_projection<'path>(
    root: StructuralTypeId,
    path: &'path [StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<(StructuralTypeId, &'path [StructuralPathSegment])> {
    let regions = storage_projection_regions(root, path, declarations)?;
    Some((regions.root, &path[regions.segment_start..]))
}

pub fn scalar_field_codec(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
    declarations: &NativeGeometry<'_>,
) -> Option<runtime_abi::ScalarStorageCodec> {
    let field = scalar_field_declaration(root, path, field, declarations)?;
    // Bit-fragmented fields do not have a single contiguous storage codec;
    // callers read their fragments via `scalar_field_fragments` instead.
    if matches!(
        field.storage.as_ref(),
        Some(semantic_vocabulary::AuthoredFieldStorage::Fragmented(_))
    ) {
        return None;
    }
    runtime_abi::ScalarStorageCodec::from_scalar(
        field
            .storage
            .as_ref()
            .and_then(|storage| storage.stored_scalar())
            .or_else(|| field.field_type.scalar_type())?,
    )
}

pub fn scalar_field_fragments<'declarations>(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
    declarations: &'declarations NativeGeometry<'_>,
) -> Option<&'declarations semantic_vocabulary::AuthoredBitFragments> {
    let field = scalar_field_declaration(root, path, field, declarations)?;
    // Atomic fields cannot be split across non-contiguous bit fragments.
    if matches!(
        field.field_type,
        StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_)
    ) {
        return None;
    }
    let semantic_vocabulary::AuthoredFieldStorage::Fragmented(fragments) =
        field.storage.as_ref()?
    else {
        return None;
    };
    Some(fragments)
}

fn scalar_field_declaration<'declarations>(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
    declarations: &'declarations NativeGeometry<'_>,
) -> Option<&'declarations terminal_psi::StructuralFieldDeclaration> {
    let (root, path) = referent_projection(root, path, declarations)?;
    terminal_semantics::projected_field_declaration(declarations.indexed(), root, path, field)
}

pub fn field_shape(
    field: &StructuralFieldType,
    declarations: &NativeGeometry<'_>,
    owner: StructuralTypeId,
) -> Option<ValueShape> {
    declarations.field_shape(field, owner).ok()
}

pub fn field_storage_shape(
    field: &terminal_psi::StructuralFieldDeclaration,
    declarations: &NativeGeometry<'_>,
    owner: StructuralTypeId,
) -> Option<ValueShape> {
    declarations.field_storage_shape(field, owner).ok()
}

pub fn case_projection(
    root: StructuralTypeId,
    path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<ReferenceSourceGeometry> {
    let endpoint =
        terminal_semantics::canonical_case_leaf_type(declarations.indexed(), root, path)?;
    let storage_path =
        terminal_semantics::canonical_structural_storage_path(declarations.indexed(), root, path)?;
    let geometry = leaf_copy_geometry(root, None, &storage_path, endpoint, declarations)?;
    (geometry.selected == endpoint
        && geometry.readable
        && geometry.elements.is_empty()
        && geometry
            .pointer_slots
            .iter()
            .all(|slot| !slot.scalar_descriptor))
    .then_some(geometry)
}

pub fn case_layout(
    root: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<calling_conventions::ConventionalSumLayout> {
    declarations.sum_layout(root).ok()
}
