// Sorted single-slice declaration table views with admission-time overlay merging.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use terminal_psi::{BoundaryMachineDeclaration, StructuralTypeDeclaration, TerminalMachine};

pub(crate) trait ProgramDeclaration {
    type Identity: Ord;
    fn identity(&self) -> &Self::Identity;
    #[inline]
    fn dense_index(_identity: &Self::Identity) -> Option<usize> {
        None
    }
}

/// Materializes ONE frozen merged declaration slice when `replacements` overrides
/// at least one identity in `base`. Both slices must be sorted by unique `Identity`.
/// Unmatched replacement identities are excluded, preserving the exact base identity
/// set and sort order. Returns `None` without retaining an allocation when
/// `replacements` is empty or matches no base row.
pub(crate) fn merge_declarations<Declaration: ProgramDeclaration + Clone>(
    base: &[Declaration],
    replacements: &[Declaration],
) -> Option<std::sync::Arc<[Declaration]>> {
    if base.is_empty() || replacements.is_empty() {
        return None;
    }
    let mut remaining = replacements;
    let mut replaced_any = false;
    let mut merged = Vec::with_capacity(base.len());
    for row in base {
        let target = row.identity();
        let mut chosen = row;
        while let Some((candidate, tail)) = remaining.split_first() {
            match candidate.identity().cmp(target) {
                std::cmp::Ordering::Less => remaining = tail,
                std::cmp::Ordering::Equal => {
                    remaining = tail;
                    chosen = candidate;
                    replaced_any = true;
                    break;
                }
                std::cmp::Ordering::Greater => break,
            }
        }
        merged.push(chosen.clone());
    }
    replaced_any.then(|| merged.into())
}

// Bounds-check endpoints and try the 1-based `dense_index` slot before binary
// search on the interior slice.
#[inline]
fn lookup_sorted_declaration<'storage, Declaration: ProgramDeclaration>(
    slice: &'storage [Declaration],
    identity: &Declaration::Identity,
) -> Option<&'storage Declaration> {
    let first = slice.first()?;
    if identity < first.identity() {
        return None;
    }
    if identity == first.identity() {
        return Some(first);
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    let last = &slice[last_index];
    if identity > last.identity() {
        return None;
    }
    if identity == last.identity() {
        return Some(last);
    }
    if last_index <= 1 {
        return None;
    }
    if let Some(slot) = Declaration::dense_index(identity)
        && let Some(row) = slice.get(slot)
        && row.identity() == identity
    {
        return Some(row);
    }
    let offset = slice[1..last_index]
        .binary_search_by(|row| row.identity().cmp(identity))
        .ok()?;
    slice.get(offset + 1)
}

pub(crate) struct ProgramDeclarations<'storage, Declaration> {
    declarations: &'storage [Declaration], // Frozen canonical or pre-merged slice, sorted by unique `Identity`.
}

impl<Declaration> Clone for ProgramDeclarations<'_, Declaration> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<Declaration> Copy for ProgramDeclarations<'_, Declaration> {}

// Each answer is the one a scan of `values()` gives: a canonical
// module declares each identity once, in order, with any target-layout
// or scalar-geometry replacements already merged at admission.
impl<'storage> terminal_semantics::StructuralDeclarations<'storage>
    for ProgramDeclarations<'storage, StructuralTypeDeclaration>
{
    fn unique(
        &self,
        id: semantic_vocabulary::StructuralTypeId,
    ) -> Option<&'storage StructuralTypeDeclaration> {
        self.get(&id)
    }

    fn representation_view(
        &self,
        view: semantic_vocabulary::StructuralTypeId,
        stored: Option<semantic_vocabulary::ScalarType>,
    ) -> Option<&'storage StructuralTypeDeclaration> {
        terminal_semantics::representation_view_declaration(
            std::iter::once(self.get(&view)?),
            view,
            stored,
        )
    }

    fn inline_carrier(
        &self,
        field: &terminal_psi::StructuralFieldDeclaration,
    ) -> Option<&'storage StructuralTypeDeclaration> {
        if field.relevance.is_erased() {
            return None;
        }
        terminal_semantics::inline_carrier_declaration(
            std::iter::once(self.get(&field.inline_carrier?)?),
            field,
        )
    }

    fn leaf_declaration(
        &self,
        field_type: &terminal_psi::StructuralFieldType,
    ) -> Option<&'storage StructuralTypeDeclaration> {
        if let terminal_psi::StructuralFieldType::Structural(id) = field_type {
            return self.get(id);
        }
        field_type.leaf_declaration(self.values())
    }
}

impl<'storage, Declaration: ProgramDeclaration> ProgramDeclarations<'storage, Declaration> {
    pub(crate) const fn new(declarations: &'storage [Declaration]) -> Self {
        Self { declarations }
    }

    #[inline]
    pub(crate) fn get(&self, identity: &Declaration::Identity) -> Option<&'storage Declaration> {
        lookup_sorted_declaration(self.declarations, identity)
    }

    pub(crate) fn declaration(
        &self,
        identity: &Declaration::Identity,
    ) -> Result<&'storage Declaration, TerminalInterpretError> {
        self.get(identity).ok_or(malformed())
    }

    #[inline]
    pub(crate) fn values(&self) -> std::slice::Iter<'storage, Declaration> {
        self.declarations.iter()
    }

    pub(crate) fn contains_key(&self, identity: &Declaration::Identity) -> bool {
        self.get(identity).is_some()
    }
}

impl<'storage> ProgramDeclarations<'storage, StructuralTypeDeclaration> {
    /// Indexed O(depth * log T) equivalent of
    /// `terminal_semantics::scalar_array_leaf_shape(self.values(), root)`.
    pub(crate) fn scalar_array_leaf_shape(
        &self,
        root: semantic_vocabulary::StructuralTypeId,
    ) -> Option<(semantic_vocabulary::ScalarType, u64)> {
        let first = self.get(&root)?;
        let terminal_psi::StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(first_length),
        } = first.shape
        else {
            return None;
        };
        // Bound traversal by the declaration table size so a cyclic array
        // declaration terminates and returns `None`.
        let limit = self.declarations.len();
        let mut current = element;
        let mut leaf_count = Some(first_length);
        let mut empty = first_length == 0;
        for _ in 1..limit {
            let declaration = self.get(&current)?;
            match declaration.shape {
                terminal_psi::StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(length),
                } => {
                    empty |= length == 0;
                    leaf_count = leaf_count.and_then(|count| count.checked_mul(length));
                    current = element;
                }
                terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar) => {
                    return Some((scalar, if empty { 0 } else { leaf_count? }));
                }
                terminal_psi::StructuralTypeShape::Opaque
                | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                | terminal_psi::StructuralTypeShape::Reference { .. }
                | terminal_psi::StructuralTypeShape::ByteSequence(_)
                | terminal_psi::StructuralTypeShape::ElementView { .. }
                | terminal_psi::StructuralTypeShape::Record { .. }
                | terminal_psi::StructuralTypeShape::FixedArray { .. }
                | terminal_psi::StructuralTypeShape::Sum { .. }
                | terminal_psi::StructuralTypeShape::Mixed { .. }
                | terminal_psi::StructuralTypeShape::TargetSum { .. }
                | terminal_psi::StructuralTypeShape::AtomicCell(_)
                | terminal_psi::StructuralTypeShape::TypeParameter => return None,
            }
        }
        None
    }

    /// Indexed O(depth * log T) equivalent of
    /// `terminal_semantics::scalar_array_leaf_path(self.values(), root, ordinal)`.
    pub(crate) fn scalar_array_leaf_path(
        &self,
        root: semantic_vocabulary::StructuralTypeId,
        ordinal: u64,
    ) -> Option<Vec<terminal_psi::StructuralPathSegment>> {
        terminal_semantics::scalar_array_leaf_path_with(
            *self,
            self.declarations.len(),
            root,
            ordinal,
        )
    }
}

impl<'storage> terminal_semantics::StructuralDeclarations<'storage>
    for &ProgramDeclarations<'storage, StructuralTypeDeclaration>
{
    fn unique(
        &self,
        id: semantic_vocabulary::StructuralTypeId,
    ) -> Option<&'storage StructuralTypeDeclaration> {
        (**self).unique(id)
    }

    fn representation_view(
        &self,
        view: semantic_vocabulary::StructuralTypeId,
        stored: Option<semantic_vocabulary::ScalarType>,
    ) -> Option<&'storage StructuralTypeDeclaration> {
        (**self).representation_view(view, stored)
    }

    fn inline_carrier(
        &self,
        field: &terminal_psi::StructuralFieldDeclaration,
    ) -> Option<&'storage StructuralTypeDeclaration> {
        (**self).inline_carrier(field)
    }

    fn leaf_declaration(
        &self,
        field_type: &terminal_psi::StructuralFieldType,
    ) -> Option<&'storage StructuralTypeDeclaration> {
        (**self).leaf_declaration(field_type)
    }
}

impl ProgramDeclaration for TerminalMachine {
    type Identity = semantic_vocabulary::MachineId;
    fn identity(&self) -> &Self::Identity {
        &self.id
    }
    #[inline]
    fn dense_index(identity: &Self::Identity) -> Option<usize> {
        usize::try_from(identity.get())
            .ok()
            .and_then(|raw| raw.checked_sub(1))
    }
}

impl ProgramDeclaration for StructuralTypeDeclaration {
    type Identity = semantic_vocabulary::StructuralTypeId;
    fn identity(&self) -> &Self::Identity {
        &self.id
    }
    #[inline]
    fn dense_index(identity: &Self::Identity) -> Option<usize> {
        usize::try_from(identity.get())
            .ok()
            .and_then(|raw| raw.checked_sub(1))
    }
}

impl ProgramDeclaration for BoundaryMachineDeclaration {
    type Identity = semantic_vocabulary::BoundaryMachineId;
    fn identity(&self) -> &Self::Identity {
        &self.id
    }
    #[inline]
    fn dense_index(identity: &Self::Identity) -> Option<usize> {
        usize::try_from(identity.get())
            .ok()
            .and_then(|raw| raw.checked_sub(1))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralTypeId};
    use terminal_psi::{
        ArrayExtent, StructuralMultiplicity, StructuralTypeShape, TerminalIdentityIndex,
    };

    fn make_type(id: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
        }
    }

    #[test]
    fn indexed_scalar_array_leaf_shape_matches_semantic_scan_and_merged_overlays() {
        let byte_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let base = vec![
            make_type(1, StructuralTypeShape::PrimitiveScalar(byte_scalar)),
            make_type(
                2,
                StructuralTypeShape::FixedArray {
                    element: StructuralTypeId::new(1).unwrap(),
                    length: ArrayExtent::Literal(4),
                },
            ),
            make_type(
                3,
                StructuralTypeShape::FixedArray {
                    element: StructuralTypeId::new(2).unwrap(),
                    length: ArrayExtent::Literal(3),
                },
            ),
            make_type(
                4,
                StructuralTypeShape::FixedArray {
                    element: StructuralTypeId::new(3).unwrap(),
                    length: ArrayExtent::Literal(0),
                },
            ),
            make_type(5, StructuralTypeShape::Opaque),
        ];
        let replacements = vec![make_type(
            2,
            StructuralTypeShape::FixedArray {
                element: StructuralTypeId::new(1).unwrap(),
                length: ArrayExtent::Literal(5),
            },
        )];
        let merged = merge_declarations(&base, &replacements).expect("replacement matches base id");
        let plain = ProgramDeclarations::new(&base);
        let overlaid = ProgramDeclarations::new(&merged);
        for table in [plain, overlaid] {
            for raw_id in 1..=6 {
                let id = StructuralTypeId::new(raw_id).unwrap();
                assert_eq!(
                    table.scalar_array_leaf_shape(id),
                    terminal_semantics::scalar_array_leaf_shape(table.values(), id),
                    "mismatch for id {raw_id}"
                );
            }
        }
        assert_eq!(
            plain.scalar_array_leaf_shape(StructuralTypeId::new(3).unwrap()),
            Some((byte_scalar, 12))
        );
        assert_eq!(
            overlaid.scalar_array_leaf_shape(StructuralTypeId::new(3).unwrap()),
            Some((byte_scalar, 15))
        );
        assert_eq!(
            plain.scalar_array_leaf_shape(StructuralTypeId::new(4).unwrap()),
            Some((byte_scalar, 0))
        );
    }

    #[test]
    fn merged_declarations_exclude_unmatched_replacements_and_skip_disjoint_allocations() {
        let byte_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let base = vec![
            make_type(2, StructuralTypeShape::Opaque),
            make_type(4, StructuralTypeShape::Opaque),
            make_type(6, StructuralTypeShape::Opaque),
            make_type(8, StructuralTypeShape::Opaque),
        ];
        // Unmatched replacements before, between, and after base IDs never leak into the merged slice.
        let disjoint = vec![
            make_type(1, StructuralTypeShape::PrimitiveScalar(byte_scalar)),
            make_type(5, StructuralTypeShape::PrimitiveScalar(byte_scalar)),
            make_type(10, StructuralTypeShape::PrimitiveScalar(byte_scalar)),
        ];
        assert!(merge_declarations(&base, &[]).is_none());
        assert!(merge_declarations(&base, &disjoint).is_none());

        let replacements = vec![
            make_type(1, StructuralTypeShape::PrimitiveScalar(byte_scalar)),
            make_type(4, StructuralTypeShape::PrimitiveScalar(byte_scalar)),
            make_type(5, StructuralTypeShape::PrimitiveScalar(byte_scalar)),
            make_type(8, StructuralTypeShape::PrimitiveScalar(byte_scalar)),
            make_type(10, StructuralTypeShape::PrimitiveScalar(byte_scalar)),
        ];
        let merged = merge_declarations(&base, &replacements).expect("matching ids merge");
        let overlaid = ProgramDeclarations::new(&merged);
        assert_eq!(overlaid.values().len(), 4);
        assert!(overlaid.get(&StructuralTypeId::new(1).unwrap()).is_none());
        assert!(overlaid.get(&StructuralTypeId::new(5).unwrap()).is_none());
        assert!(overlaid.get(&StructuralTypeId::new(10).unwrap()).is_none());
        assert_eq!(
            overlaid
                .get(&StructuralTypeId::new(2).unwrap())
                .unwrap()
                .shape,
            StructuralTypeShape::Opaque
        );
        assert_eq!(
            overlaid
                .get(&StructuralTypeId::new(4).unwrap())
                .unwrap()
                .shape,
            StructuralTypeShape::PrimitiveScalar(byte_scalar)
        );
        assert_eq!(
            overlaid
                .get(&StructuralTypeId::new(6).unwrap())
                .unwrap()
                .shape,
            StructuralTypeShape::Opaque
        );
        assert_eq!(
            overlaid
                .get(&StructuralTypeId::new(8).unwrap())
                .unwrap()
                .shape,
            StructuralTypeShape::PrimitiveScalar(byte_scalar)
        );

        let expected: Vec<_> = base
            .iter()
            .map(|row| overlaid.get(&row.id).unwrap())
            .collect();
        let forward: Vec<_> = overlaid.values().collect();
        assert_eq!(forward, expected);
        let mut backward: Vec<_> = overlaid.values().rev().collect();
        backward.reverse();
        assert_eq!(backward, expected);
    }
}
