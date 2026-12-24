// Translates logical paths through recast `AggregateViewRegion`s back to backing storage coordinates and bit-level scalar fragments.

use semantic_vocabulary::{
    CanonicalStructuralPathSegment, StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
use terminal_psi::{StructuralFieldType, StructuralPathSegment, StructuralTypeShape};

use crate::boundary::values::TerminalStructuralValue;
use crate::embedding::program::ProgramDeclarations;

use super::AggregateViewTip;
use terminal_semantics::{
    observed_field_declaration, record_field_carrier, reference_storage_byte_width,
    reference_storage_region, reference_storage_size, static_field_projection,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct AggregateViewRegion {
    pub(crate) structural_type: StructuralTypeId, // Logical aggregate type presented by this view.
    pub(crate) byte_offset: u64, // Offset in bytes from the start of the backing type.
    pub(crate) byte_length: u64, // Must equal `reference_storage_size(structural_type)`.
}

#[derive(Clone)]
pub(crate) struct AggregateBacking {
    pub(crate) value: TerminalStructuralValue, // Underlying structural home before any view recast.
    pub(crate) placed: Option<super::AccessReference>,
    pub(crate) region: Option<AggregateViewRegion>,
    pub(crate) byte_region: Option<super::ReferenceByteRegion>,
    pub(crate) collection_home: Option<crate::storage::element_views::ElementViewHome>,
    pub(crate) array_loan: Option<crate::storage::element_views::ElementView>,
}

impl AggregateViewRegion {
    pub(crate) fn whole(
        types: &ProgramDeclarations<'_, terminal_psi::StructuralTypeDeclaration>,
        structural_type: StructuralTypeId,
    ) -> Option<Self> {
        Some(Self {
            structural_type,
            byte_offset: 0,
            byte_length: reference_storage_size(*types, structural_type)?,
        })
    }

    pub(crate) fn fits(
        self,
        types: &ProgramDeclarations<'_, terminal_psi::StructuralTypeDeclaration>,
        backing: StructuralTypeId,
    ) -> bool {
        reference_storage_size(*types, self.structural_type) == Some(self.byte_length)
            && reference_storage_size(*types, backing).is_some_and(|size| {
                self.byte_offset
                    .checked_add(self.byte_length)
                    .is_some_and(|end| end <= size)
            })
    }
}

pub(crate) fn translate_aggregate_view_path(
    types: &ProgramDeclarations<'_, terminal_psi::StructuralTypeDeclaration>,
    view: AggregateViewRegion,
    backing: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<(Vec<StructuralPathSegment>, AggregateViewTip)> {
    if !view.fits(types, backing) {
        return None;
    }
    let selected = reference_storage_region(*types, view.structural_type, path)?;
    if selected.byte_offset.checked_add(selected.byte_length)? > view.byte_length {
        return None;
    }
    let byte_offset = view.byte_offset.checked_add(selected.byte_offset)?;
    if let Some(scalar) = selected.scalar {
        // Resolving a sum's byte contents needs the live case at the original
        // home. Leave that part to the execution that owns the case selection.
        let mut needs_case = false;
        let mut fragments = match scalar_storage_fragments(
            types,
            backing,
            byte_offset,
            selected.byte_length,
            &mut |_, _| {
                needs_case = true;
                None
            },
        ) {
            Some(fragments) => fragments,
            None if needs_case => Vec::new(),
            None => return None,
        };
        if let [fragment] = fragments.as_slice()
            && fragment.addressable_cell
            && fragment.bit_offset == byte_offset.checked_mul(8)?
            && fragment.source_bit_offset == 0
            && fragment.bit_length == selected.byte_length.checked_mul(8)?
            && reference_storage_byte_width(fragment.scalar.stored_scalar)
                .is_some_and(|width| u64::from(width) == selected.byte_length)
        {
            let fragment = fragments.pop().expect("single fragment");
            return Some((
                fragment.path,
                AggregateViewTip::Scalar {
                    view: scalar,
                    backing: fragment.scalar,
                },
            ));
        }
        Some((
            Vec::new(),
            AggregateViewTip::ScalarRegion {
                view: terminal_semantics::ReferenceStorageProjection {
                    byte_offset,
                    ..scalar
                },
                byte_length: selected.byte_length,
            },
        ))
    } else {
        let structural_type =
            crate::engine::custody::resolve_structural_path_type(types, view.structural_type, path)
                .ok()?;
        Some((
            Vec::new(),
            AggregateViewTip::Aggregate {
                view: AggregateViewRegion {
                    structural_type,
                    byte_offset,
                    byte_length: selected.byte_length,
                },
                backing,
            },
        ))
    }
}

pub(crate) struct ScalarStorageFragmentGeometry {
    pub(crate) path: Vec<StructuralPathSegment>, // Backing path that owns this bit slice.
    pub(crate) scalar: terminal_semantics::ReferenceStorageProjection,
    pub(crate) bit_offset: u64, // Absolute bit offset from the root backing type.
    pub(crate) source_bit_offset: u64, // Bit offset inside the owning scalar's value representation.
    pub(crate) bit_length: u64,
    pub(crate) addressable_cell: bool, // True only for whole contiguous scalar cells or tag bytes, not bitfield fragments.
    pub(crate) tag_byte: Option<(StructuralTypeId, u8)>, // Set when this fragment is byte `n` of a resolved sum's discriminant tag.
}

pub(crate) fn scalar_storage_fragments(
    types: &ProgramDeclarations<'_, terminal_psi::StructuralTypeDeclaration>,
    backing: StructuralTypeId,
    byte_offset: u64,
    byte_length: u64,
    selected_case: &mut impl FnMut(
        StructuralTypeId,
        &[StructuralPathSegment],
    ) -> Option<StructuralCaseId>,
) -> Option<Vec<ScalarStorageFragmentGeometry>> {
    if byte_length == 0 {
        return None;
    }
    let start = byte_offset.checked_mul(8)?;
    let end = byte_offset.checked_add(byte_length)?.checked_mul(8)?;
    let mut fragments = Vec::new();
    collect_scalar_fragments(
        types,
        backing,
        backing,
        &mut Vec::new(),
        start,
        end,
        &mut fragments,
        selected_case,
    )?;
    if fragments.len() > 1 && !fragments.is_sorted_by_key(|fragment| fragment.bit_offset) {
        fragments.sort_by_key(|fragment| fragment.bit_offset);
    }
    // Require exact, gap-free, non-overlapping coverage of [start, end) so we never
    // synthesize scalar bytes out of padding or ambiguous overlapping fragments.
    let mut covered = start;
    for (index, fragment) in fragments.iter().enumerate() {
        let first = fragment.bit_offset;
        let next = first.checked_add(fragment.bit_length)?;
        if covered == end || first > covered || (index > 0 && first < covered) || next <= covered {
            return None;
        }
        covered = next.min(end);
    }
    (covered == end).then_some(fragments)
}

/// Scalar fragments for writing a whole record into a storage view. Unlike
/// `scalar_storage_fragments` (used for byte-reinterpretation reads), struct
/// alignment padding between fields or at the tail does not need to be covered;
/// fragments only need to stay within `[byte_offset, byte_offset + byte_length)`
/// and never overlap.
pub(crate) fn record_scalar_write_fragments(
    types: &ProgramDeclarations<'_, terminal_psi::StructuralTypeDeclaration>,
    backing: StructuralTypeId,
    byte_offset: u64,
    byte_length: u64,
    selected_case: &mut impl FnMut(
        StructuralTypeId,
        &[StructuralPathSegment],
    ) -> Option<StructuralCaseId>,
) -> Option<Vec<ScalarStorageFragmentGeometry>> {
    if byte_length == 0 {
        return Some(Vec::new());
    }
    let start = byte_offset.checked_mul(8)?;
    let end = byte_offset.checked_add(byte_length)?.checked_mul(8)?;
    let mut fragments = Vec::new();
    collect_scalar_fragments(
        types,
        backing,
        backing,
        &mut Vec::new(),
        start,
        end,
        &mut fragments,
        selected_case,
    )?;
    if fragments.len() > 1 && !fragments.is_sorted_by_key(|fragment| fragment.bit_offset) {
        fragments.sort_by_key(|fragment| fragment.bit_offset);
    }
    let mut prev_end = start;
    for fragment in &fragments {
        let first = fragment.bit_offset;
        let next = first.checked_add(fragment.bit_length)?;
        if first < prev_end || next > end || next <= first {
            return None;
        }
        prev_end = next;
    }
    Some(fragments)
}

fn collect_scalar_fragments(
    types: &ProgramDeclarations<'_, terminal_psi::StructuralTypeDeclaration>,
    root: StructuralTypeId,
    carrier: StructuralTypeId,
    path: &mut Vec<StructuralPathSegment>,
    start: u64,
    end: u64,
    fragments: &mut Vec<ScalarStorageFragmentGeometry>,
    selected_case: &mut impl FnMut(
        StructuralTypeId,
        &[StructuralPathSegment],
    ) -> Option<StructuralCaseId>,
) -> Option<()> {
    // Bound structural recursion depth so malformed cyclic declarations fail closed.
    if path.len() >= 128 {
        return None;
    }
    if let Some(selected) = terminal_semantics::reference_scalar_storage(*types, root, path) {
        let mut append =
            |scalar, bit_offset: u64, source_bit_offset, bit_length: u64, addressable_cell| {
                let last = bit_offset.checked_add(bit_length)?;
                if start < last && bit_offset < end {
                    fragments.push(ScalarStorageFragmentGeometry {
                        path: path.clone(),
                        scalar,
                        bit_offset,
                        source_bit_offset,
                        bit_length,
                        addressable_cell,
                        tag_byte: None,
                    });
                }
                Some(())
            };
        match selected {
            terminal_semantics::ReferenceScalarStorage::Contiguous(scalar) => {
                append(
                    scalar,
                    scalar.byte_offset.checked_mul(8)?,
                    0,
                    u64::from(reference_storage_byte_width(scalar.stored_scalar)?)
                        .checked_mul(8)?,
                    true,
                )?;
            }
            terminal_semantics::ReferenceScalarStorage::Fragmented {
                byte_offset,
                logical_scalar,
                fragments: recipe,
            } => {
                for fragment in recipe.fragments() {
                    let scalar = terminal_semantics::ReferenceStorageProjection {
                        byte_offset: byte_offset.checked_add(fragment.container_byte_offset)?,
                        logical_scalar,
                        stored_scalar: logical_scalar,
                    };
                    append(
                        scalar,
                        scalar
                            .byte_offset
                            .checked_mul(8)?
                            .checked_add(fragment.destination_lsb)?,
                        fragment.source_lsb,
                        fragment.width,
                        false,
                    )?;
                }
            }
        }
        return Some(());
    }
    let region = reference_storage_region(*types, root, path)?;
    let region_start = region.byte_offset.checked_mul(8)?;
    let region_end = region
        .byte_offset
        .checked_add(region.byte_length)?
        .checked_mul(8)?;
    if end <= region_start || start >= region_end {
        return Some(());
    }
    match &types.get(&carrier)?.shape {
        shape @ (StructuralTypeShape::Record { .. } | StructuralTypeShape::TargetSum { .. }) => {
            let case = match shape {
                StructuralTypeShape::TargetSum {
                    storage: terminal_psi::StructuralSumStorage::Resolved(geometry),
                    cases,
                    ..
                } => {
                    let selected =
                        terminal_psi::find_structural_case(cases, selected_case(carrier, path)?)?;
                    if geometry.tag.byte_size == 0 {
                        return None;
                    }
                    let tag_start = region.byte_offset.checked_add(geometry.tag_byte_offset)?;
                    for byte in 0..u8::try_from(geometry.tag.byte_size).ok()? {
                        let byte_offset = tag_start.checked_add(u64::from(byte))?;
                        let bit_offset = byte_offset.checked_mul(8)?;
                        if bit_offset < end && bit_offset.checked_add(8)? > start {
                            let scalar = semantic_vocabulary::ScalarType::Integer(
                                semantic_vocabulary::IntegerType::new(
                                    semantic_vocabulary::IntegerSign::Unsigned,
                                    8,
                                )
                                .ok()?,
                            );
                            fragments.push(ScalarStorageFragmentGeometry {
                                path: path.clone(),
                                scalar: terminal_semantics::ReferenceStorageProjection {
                                    byte_offset,
                                    logical_scalar: scalar,
                                    stored_scalar: scalar,
                                },
                                bit_offset,
                                source_bit_offset: 0,
                                bit_length: 8,
                                addressable_cell: true,
                                tag_byte: Some((carrier, byte)),
                            });
                        }
                    }
                    Some(selected)
                }
                StructuralTypeShape::TargetSum { .. } => return None,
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
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => None,
            };
            for (owner, field) in
                shape
                    .direct_fields()?
                    .iter()
                    .map(|field| (None, field))
                    .chain(case.into_iter().flat_map(|case| {
                        case.fields.iter().map(move |field| (Some(case.id), field))
                    }))
                    .filter(|(_, field)| !field.relevance.is_erased())
            {
                path.extend(owner.map(StructuralPathSegment::Case));
                path.push(StructuralPathSegment::Field(field.identity));
                let child = field.field_type.as_structural().unwrap_or(carrier);
                collect_scalar_fragments(
                    types,
                    root,
                    child,
                    path,
                    start,
                    end,
                    fragments,
                    selected_case,
                )?;
                path.pop();
                if owner.is_some() {
                    path.pop();
                }
            }
        }
        StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        } if *length != 0 => {
            path.push(StructuralPathSegment::FixedIndex(0));
            let first = reference_storage_region(*types, root, path)?;
            let stride = if *length == 1 {
                first.byte_length
            } else {
                *path.last_mut()? = StructuralPathSegment::FixedIndex(1);
                reference_storage_region(*types, root, path)?
                    .byte_offset
                    .checked_sub(first.byte_offset)?
            };
            if stride == 0 || stride < first.byte_length {
                return None;
            }
            let first_index = (start / 8).saturating_sub(first.byte_offset) / stride;
            let final_index = ((end.checked_sub(1)? / 8).saturating_sub(first.byte_offset)
                / stride)
                .min(length - 1);
            for index in first_index..=final_index {
                *path.last_mut()? = StructuralPathSegment::FixedIndex(index);
                collect_scalar_fragments(
                    types,
                    root,
                    *element,
                    path,
                    start,
                    end,
                    fragments,
                    selected_case,
                )?;
            }
            path.pop();
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => return None,
    }
    Some(())
}

pub(crate) fn translate_aggregate_view_field(
    types: &ProgramDeclarations<'_, terminal_psi::StructuralTypeDeclaration>,
    view: AggregateViewRegion,
    backing: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
    field: StructuralFieldId,
) -> Option<(Vec<CanonicalStructuralPathSegment>, StructuralFieldId)> {
    let carrier = record_field_carrier(*types, view.structural_type, path)?;
    let declaration = observed_field_declaration(*types, view.structural_type, path, field)?;
    let mut logical = carrier.path;
    logical.push(StructuralPathSegment::Field(declaration.identity));
    let (translated, _) = translate_aggregate_view_path(types, view, backing, &logical)?;
    let mut canonical = backing_scalar_path(types, backing, &translated)?;
    let CanonicalStructuralPathSegment::Field(field) = canonical.pop()? else {
        return None;
    };
    Some((canonical, field))
}

pub(crate) fn backing_scalar_path(
    types: &ProgramDeclarations<'_, terminal_psi::StructuralTypeDeclaration>,
    backing: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<Vec<CanonicalStructuralPathSegment>> {
    if let Some((StructuralPathSegment::Field(_), prefix)) = path.split_last() {
        let field = crate::engine::custody::inline_structural_field(types, backing, path)?;
        // Atomic fields cannot be aliased through a plain non-atomic scalar projection.
        if matches!(
            field.field_type,
            StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_)
        ) {
            return None;
        }
        if field.field_type.scalar_type().is_some() {
            let (mut canonical, field) =
                static_field_projection(*types, backing, prefix, field.id)?;
            canonical.push(CanonicalStructuralPathSegment::Field(field.id));
            return Some(canonical);
        }
    }
    terminal_semantics::canonical_primitive_path(*types, backing, path)
}

#[cfg(test)]
mod tests {
    use super::scalar_storage_fragments;
    use crate::embedding::program::ProgramDeclarations;
    use semantic_vocabulary::{
        AuthoredBitFragment, AuthoredBitFragments, AuthoredFieldStorage, AuthoredRecordStorage,
        IntegerSign, IntegerType, ScalarType, StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex,
    };

    fn scalar_field(
        id: u64,
        scalar: ScalarType,
        storage: AuthoredFieldStorage,
    ) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Scalar(scalar),
            storage: Some(storage),
        }
    }

    fn record_decl(
        id: u64,
        byte_size: u64,
        fields: Vec<StructuralFieldDeclaration>,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields,
                storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                    byte_size,
                    byte_alignment: 1,
                }),
            },
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    #[test]
    fn scalar_storage_fragments_accepts_disjoint_coverage_and_rejects_overlapping_fragments() {
        let u8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let u16_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 16).unwrap());
        let fragment = |dst_lsb, width| {
            AuthoredFieldStorage::Fragmented(AuthoredBitFragments::new([AuthoredBitFragment {
                container_byte_offset: 0,
                container_width_bits: 16,
                destination_lsb: dst_lsb,
                source_lsb: 0,
                width,
            }]))
        };

        // Positive 1: exact disjoint fragmented fields [0, 8) and [8, 16) covering [0, 16).
        let disjoint = [record_decl(
            1,
            2,
            vec![
                scalar_field(1, u8_scalar, fragment(0, 8)),
                scalar_field(2, u8_scalar, fragment(8, 8)),
            ],
        )];
        let types = ProgramDeclarations::new(&disjoint);
        let found = scalar_storage_fragments(&types, disjoint[0].id, 0, 2, &mut |_, _| None)
            .expect("disjoint fragments cover [0, 16)");
        assert_eq!(found.len(), 2);

        // Positive 2: sub-slice starting inside a wider backing scalar ([0, 16) + [16, 32) read at [8, 24)).
        let wider = [record_decl(
            2,
            4,
            vec![
                scalar_field(
                    1,
                    u16_scalar,
                    AuthoredFieldStorage::Direct { byte_offset: 0 },
                ),
                scalar_field(
                    2,
                    u16_scalar,
                    AuthoredFieldStorage::Direct { byte_offset: 2 },
                ),
            ],
        )];
        let types = ProgramDeclarations::new(&wider);
        let found = scalar_storage_fragments(&types, wider[0].id, 1, 2, &mut |_, _| None)
            .expect("sub-slice spanning two contiguous scalars is valid");
        assert_eq!(found.len(), 2);

        // Negative 1: overlapping fragments [0, 8) and [4, 16) must be rejected.
        let overlapping = [record_decl(
            3,
            2,
            vec![
                scalar_field(1, u8_scalar, fragment(0, 8)),
                scalar_field(2, u16_scalar, fragment(4, 12)),
            ],
        )];
        let types = ProgramDeclarations::new(&overlapping);
        assert!(
            scalar_storage_fragments(&types, overlapping[0].id, 0, 2, &mut |_, _| None).is_none()
        );

        // Negative 2: gapped fragments [0, 4) and [8, 16) must be rejected.
        let gapped = [record_decl(
            4,
            2,
            vec![
                scalar_field(1, u8_scalar, fragment(0, 4)),
                scalar_field(2, u8_scalar, fragment(8, 8)),
            ],
        )];
        let types = ProgramDeclarations::new(&gapped);
        assert!(scalar_storage_fragments(&types, gapped[0].id, 0, 2, &mut |_, _| None).is_none());

        // Negative 3: zero-length requests must fail closed rather than returning an empty fragment list.
        let types = ProgramDeclarations::new(&disjoint);
        assert!(scalar_storage_fragments(&types, disjoint[0].id, 0, 0, &mut |_, _| None).is_none());
    }
}
