// Sorted declaration table views with optional target-layout or scalar-geometry replacement overlays.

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
    declarations: &'storage [Declaration], // Canonical module slice, sorted by unique `Identity`.
    replacements: &'storage [Declaration], // Sorted overlay slice; entries matching a base ID shadow it.
}

impl<Declaration> Clone for ProgramDeclarations<'_, Declaration> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<Declaration> Copy for ProgramDeclarations<'_, Declaration> {}

// Each answer is the one a scan of `values()` gives: a canonical
// module declares each identity once, in order, and a replacement
// stands for the row with its identity.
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
        Self {
            declarations,
            replacements: &[],
        }
    }

    pub(crate) const fn with_replacements(
        declarations: &'storage [Declaration],
        replacements: &'storage [Declaration],
    ) -> Self {
        Self {
            declarations,
            replacements,
        }
    }

    pub(crate) fn get(&self, identity: &Declaration::Identity) -> Option<&'storage Declaration> {
        if !self.replacements.is_empty()
            && let Some(replacement) = lookup_sorted_declaration(self.replacements, identity)
        {
            return Some(replacement);
        }
        lookup_sorted_declaration(self.declarations, identity)
    }

    pub(crate) fn declaration(
        &self,
        identity: &Declaration::Identity,
    ) -> Result<&'storage Declaration, TerminalInterpretError> {
        self.get(identity).ok_or(malformed())
    }

    pub(crate) fn values(&self) -> ProgramDeclarationValues<'storage, Declaration> {
        ProgramDeclarationValues {
            declarations: self.declarations,
            replacements: self.replacements,
        }
    }

    pub(crate) fn contains_key(&self, identity: &Declaration::Identity) -> bool {
        self.get(identity).is_some()
    }
}

pub(crate) struct ProgramDeclarationValues<'storage, Declaration> {
    declarations: &'storage [Declaration],
    replacements: &'storage [Declaration],
}

impl<Declaration> Clone for ProgramDeclarationValues<'_, Declaration> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<Declaration> Copy for ProgramDeclarationValues<'_, Declaration> {}

impl<'storage, Declaration: ProgramDeclaration> Iterator
    for ProgramDeclarationValues<'storage, Declaration>
{
    type Item = &'storage Declaration;

    fn next(&mut self) -> Option<Self::Item> {
        let (row, rest) = self.declarations.split_first()?;
        self.declarations = rest;
        if self.replacements.is_empty() {
            return Some(row);
        }
        // Lockstep merge over sorted base and replacement slices: skip any
        // replacement whose ID precedes `target` so unmatched overlay rows
        // never appear in iteration.
        let target = row.identity();
        while let Some((replacement, remaining)) = self.replacements.split_first() {
            match replacement.identity().cmp(target) {
                std::cmp::Ordering::Less => self.replacements = remaining,
                std::cmp::Ordering::Equal => {
                    self.replacements = remaining;
                    return Some(replacement);
                }
                std::cmp::Ordering::Greater => break,
            }
        }
        Some(row)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.declarations.len();
        (remaining, Some(remaining))
    }
}

impl<'storage, Declaration: ProgramDeclaration> DoubleEndedIterator
    for ProgramDeclarationValues<'storage, Declaration>
{
    fn next_back(&mut self) -> Option<Self::Item> {
        let (row, rest) = self.declarations.split_last()?;
        self.declarations = rest;
        if self.replacements.is_empty() {
            return Some(row);
        }
        // Reverse lockstep merge: skip any replacement whose ID follows `target`.
        let target = row.identity();
        while let Some((replacement, remaining)) = self.replacements.split_last() {
            match replacement.identity().cmp(target) {
                std::cmp::Ordering::Greater => self.replacements = remaining,
                std::cmp::Ordering::Equal => {
                    self.replacements = remaining;
                    return Some(replacement);
                }
                std::cmp::Ordering::Less => break,
            }
        }
        Some(row)
    }
}

impl<Declaration: ProgramDeclaration> ExactSizeIterator
    for ProgramDeclarationValues<'_, Declaration>
{
    fn len(&self) -> usize {
        self.declarations.len()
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
    fn indexed_scalar_array_leaf_shape_matches_semantic_scan_and_overlays() {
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
        let plain = ProgramDeclarations::new(&base);
        let overlaid = ProgramDeclarations::with_replacements(&base, &replacements);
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
    fn lockstep_declaration_values_iterator_matches_lookup_both_ends() {
        let byte_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let base = vec![
            make_type(2, StructuralTypeShape::Opaque),
            make_type(4, StructuralTypeShape::Opaque),
            make_type(6, StructuralTypeShape::Opaque),
            make_type(8, StructuralTypeShape::Opaque),
        ];
        // Includes unmatched replacements before, between, and after base IDs.
        let replacements = vec![
            make_type(1, StructuralTypeShape::PrimitiveScalar(byte_scalar)),
            make_type(4, StructuralTypeShape::PrimitiveScalar(byte_scalar)),
            make_type(5, StructuralTypeShape::PrimitiveScalar(byte_scalar)),
            make_type(8, StructuralTypeShape::PrimitiveScalar(byte_scalar)),
            make_type(10, StructuralTypeShape::PrimitiveScalar(byte_scalar)),
        ];
        let overlaid = ProgramDeclarations::with_replacements(&base, &replacements);
        let expected: Vec<_> = base
            .iter()
            .map(|row| overlaid.get(&row.id).unwrap())
            .collect();

        let forward: Vec<_> = overlaid.values().collect();
        assert_eq!(forward, expected);

        let mut backward: Vec<_> = overlaid.values().rev().collect();
        backward.reverse();
        assert_eq!(backward, expected);

        let mut interleaved = overlaid.values();
        assert_eq!(interleaved.len(), 4);
        assert_eq!(interleaved.next(), Some(expected[0]));
        assert_eq!(interleaved.next_back(), Some(expected[3]));
        assert_eq!(interleaved.len(), 2);
        assert_eq!(interleaved.next_back(), Some(expected[2]));
        assert_eq!(interleaved.next(), Some(expected[1]));
        assert_eq!(interleaved.next(), None);
        assert_eq!(interleaved.next_back(), None);
    }
}
