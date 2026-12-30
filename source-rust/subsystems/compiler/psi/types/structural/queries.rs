// Structural catalog lookups, transitive reference/borrow graph walks, and constructor initializer path queries.

use super::{
    ByteSequenceCarrier, StructuralCaseDeclaration, StructuralFieldDeclaration,
    StructuralFieldType, StructuralTypeDeclaration, StructuralTypeShape,
};
use crate::TerminalIdentityIndex;
use semantic_vocabulary::{StructuralCaseId, StructuralFieldId, StructuralTypeId};

pub fn field_by_identity(
    fields: &[StructuralFieldDeclaration],
    identity: TerminalIdentityIndex,
) -> Option<&StructuralFieldDeclaration> {
    fields.iter().find(|field| field.identity == identity)
}

pub fn live_field_by_identity(
    fields: &[StructuralFieldDeclaration],
    identity: TerminalIdentityIndex,
) -> Option<&StructuralFieldDeclaration> {
    fields
        .iter()
        .find(|field| field.identity == identity && !field.relevance.is_erased())
}

pub fn unique_structural_declaration<'d>(
    declarations: &'d [StructuralTypeDeclaration],
    id: StructuralTypeId,
    visiting: &[StructuralTypeId],
) -> Option<&'d StructuralTypeDeclaration> {
    if visiting.contains(&id) {
        return None;
    }
    let mut matches = declarations
        .iter()
        .filter(|declaration| declaration.id == id);
    let declaration = matches.next()?;
    matches.next().is_none().then_some(declaration)
}

pub fn structural_children(
    fields: &[StructuralFieldDeclaration],
) -> impl Iterator<Item = StructuralTypeId> + '_ {
    fields.iter().filter_map(|field| {
        if let StructuralFieldType::Structural(child) = field.field_type {
            Some(child)
        } else {
            None
        }
    })
}

pub fn live_field(
    fields: &[StructuralFieldDeclaration],
    identity: TerminalIdentityIndex,
) -> Option<&StructuralFieldDeclaration> {
    let mut matching = fields.iter().filter(|field| field.identity == identity);
    let field = matching.next()?;
    if matching.next().is_some()
        || field.relevance.is_erased()
        || fields
            .iter()
            .filter(|candidate| candidate.id == field.id)
            .take(2)
            .count()
            != 1
    {
        return None;
    }
    Some(field)
}

pub fn find_structural_type(
    types: &[StructuralTypeDeclaration],
    id: StructuralTypeId,
) -> Option<&StructuralTypeDeclaration> {
    structural_type_position(types, id).map(|position| &types[position])
}

/// The catalog row for a structural type, including sparse identities in
/// declarations under construction. Use this for tables parallel to `types`.
pub fn structural_type_position(
    types: &[StructuralTypeDeclaration],
    id: StructuralTypeId,
) -> Option<usize> {
    // Dense 1-based catalogs hit the O(1) direct slot after confirming the slot is
    // strictly ordered; sparse or under-construction tables fall back to `position_by_identity`.
    if let Some(slot) = usize::try_from(id.get())
        .ok()
        .and_then(|value| value.checked_sub(1))
        && let Some(declaration) = types.get(slot)
        && declaration.id == id
        && (slot == 0 || types[slot - 1].id < id)
    {
        return Some(slot);
    }
    crate::position_by_identity(types, id, |declaration| declaration.id)
}

#[cfg(test)]
pub(super) fn structural_type_contains_reference(
    types: &[StructuralTypeDeclaration],
    root: StructuralTypeId,
) -> bool {
    structural_type_contains_reference_by(|id| find_structural_type(types, id), root)
}

pub fn structural_type_contains_reference_by<'types>(
    lookup: impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
    root: StructuralTypeId,
) -> bool {
    structural_type_contains_by(
        lookup,
        root,
        |declaration| matches!(declaration.shape, StructuralTypeShape::Reference { .. }),
        |_| false,
    )
}

const INLINE_TYPE_WALK_CAP: usize = 16;

// Stack-backed worklist that avoids heap allocation for shallow structural graphs
// (up to 16 pending nodes) and spills into `overflow` only on wider fanouts.
struct SmallTypeStack {
    inline: [StructuralTypeId; INLINE_TYPE_WALK_CAP],
    inline_len: usize,
    overflow: Vec<StructuralTypeId>,
}

impl SmallTypeStack {
    fn new(placeholder: StructuralTypeId) -> Self {
        Self {
            inline: [placeholder; INLINE_TYPE_WALK_CAP],
            inline_len: 0,
            overflow: Vec::new(),
        }
    }

    fn push(&mut self, id: StructuralTypeId) {
        if self.inline_len < INLINE_TYPE_WALK_CAP && self.overflow.is_empty() {
            self.inline[self.inline_len] = id;
            self.inline_len += 1;
        } else {
            self.overflow.push(id);
        }
    }

    fn extend(&mut self, ids: impl IntoIterator<Item = StructuralTypeId>) {
        for id in ids {
            self.push(id);
        }
    }

    fn pop(&mut self) -> Option<StructuralTypeId> {
        if let Some(id) = self.overflow.pop() {
            return Some(id);
        }
        if self.inline_len > 0 {
            self.inline_len -= 1;
            return Some(self.inline[self.inline_len]);
        }
        None
    }
}

// Visited-ID set optimized for dense low IDs: IDs < 256 set a bit in `inline_words`
// with zero allocation; IDs >= 256 spill into an open-addressed power-of-two table
// where `0` is the empty sentinel (valid `StructuralTypeId` values are non-zero).
struct SmallTypeSet {
    inline_words: [u64; 4], // 256-bit inline bitset for raw IDs in 1..256.
    overflow_slots: Option<std::sync::Arc<[u64]>>, // Power-of-two open-addressed table for raw IDs >= 256; 0 = empty.
    overflow_count: usize,
}

impl SmallTypeSet {
    fn with_first(first: StructuralTypeId) -> Self {
        let mut set = Self {
            inline_words: [0; 4],
            overflow_slots: None,
            overflow_count: 0,
        };
        set.insert(first);
        set
    }

    #[inline]
    fn insert(&mut self, id: StructuralTypeId) -> bool {
        let raw = id.get();
        if raw < 256 {
            let word_index = (raw >> 6) as usize;
            let bit_mask = 1u64 << (raw & 63);
            let word = &mut self.inline_words[word_index];
            if (*word & bit_mask) != 0 {
                return false;
            }
            *word |= bit_mask;
            return true;
        }
        self.insert_overflow(raw)
    }

    fn insert_overflow(&mut self, raw: u64) -> bool {
        debug_assert!(raw >= 256);
        let capacity = self.overflow_slots.as_ref().map_or(0, |slots| slots.len());
        if capacity == 0 {
            self.grow_overflow(32);
        } else if (self.overflow_count + 1) * 4 >= capacity * 3 {
            // Rehash at 75% load using integer multiplication to avoid division.
            self.grow_overflow(capacity * 2);
        }
        let slots = self
            .overflow_slots
            .as_mut()
            .and_then(std::sync::Arc::get_mut)
            .expect("overflow structural type set initialized");
        let slot_mask = slots.len() - 1;
        let mut slot_position = (mix_structural_type_raw(raw) as usize) & slot_mask;
        loop {
            let existing = slots[slot_position];
            if existing == 0 {
                slots[slot_position] = raw;
                self.overflow_count += 1;
                return true;
            }
            if existing == raw {
                return false;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn grow_overflow(&mut self, next_capacity: usize) {
        let mut next_slots = vec![0u64; next_capacity];
        let slot_mask = next_capacity - 1;
        if let Some(previous_slots) = self.overflow_slots.take() {
            for existing in previous_slots.iter().copied().filter(|&raw| raw != 0) {
                let mut slot_position = (mix_structural_type_raw(existing) as usize) & slot_mask;
                while next_slots[slot_position] != 0 {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                next_slots[slot_position] = existing;
            }
        }
        self.overflow_slots = Some(std::sync::Arc::from(next_slots));
    }
}

// SplitMix64 finalizer to spread sequential or stride-patterned structural IDs across power-of-two buckets.
#[inline]
fn mix_structural_type_raw(mut value: u64) -> u64 {
    value ^= value >> 30;
    value = value.wrapping_mul(0xbf58476d1ce4e5b9);
    value ^= value >> 27;
    value = value.wrapping_mul(0x94d049bb133111eb);
    value ^ (value >> 31)
}

fn push_concrete_reference_children(shape: &StructuralTypeShape, pending: &mut SmallTypeStack) {
    match shape {
        StructuralTypeShape::Record { fields, .. } => {
            pending.extend(structural_children(fields));
        }
        StructuralTypeShape::Sum { cases } => {
            for case in cases {
                pending.extend(structural_children(&case.fields));
            }
        }
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => {
            pending.extend(structural_children(fields));
            for case in cases {
                pending.extend(structural_children(&case.fields));
            }
        }
        StructuralTypeShape::FixedArray { element, length } => {
            if *length != crate::ArrayExtent::Literal(0) {
                pending.push(*element);
            }
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => {}
    }
}

/// Like `structural_type_contains_reference_by`, but ignores uninstantiated
/// `TypeParameter` leaves (which carry no concrete borrowed storage until a
/// closed specialization supplies a concrete reference type).
pub fn structural_type_contains_concrete_reference_by<'types>(
    lookup: impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
    root: StructuralTypeId,
) -> bool {
    let Some(root_declaration) = lookup(root) else {
        return false;
    };
    if matches!(
        root_declaration.shape,
        StructuralTypeShape::Reference { .. }
    ) {
        return true;
    }
    let mut pending = SmallTypeStack::new(root);
    push_concrete_reference_children(&root_declaration.shape, &mut pending);
    if pending.inline_len == 0 && pending.overflow.is_empty() {
        return false;
    }
    let mut visited = SmallTypeSet::with_first(root);
    while let Some(current) = pending.pop() {
        if !visited.insert(current) {
            continue;
        }
        let Some(declaration) = lookup(current) else {
            continue;
        };
        if matches!(declaration.shape, StructuralTypeShape::Reference { .. }) {
            return true;
        }
        push_concrete_reference_children(&declaration.shape, &mut pending);
    }
    false
}

pub fn structural_type_has_borrowed_storage_by<'types>(
    lookup: impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
    root: StructuralTypeId,
) -> bool {
    structural_type_contains_by(
        lookup,
        root,
        |declaration| {
            declaration.shape.is_borrowed_descriptor() || declaration.has_erased_lifetimes
        },
        |field| {
            matches!(
                field.byte_sequence_carrier(),
                Some(
                    ByteSequenceCarrier::BorrowedView { .. }
                        | ByteSequenceCarrier::BoundedView { .. }
                )
            )
        },
    )
}

fn step_contains_children(
    shape: &StructuralTypeShape,
    contains_field: &impl Fn(&StructuralFieldType) -> bool,
    pending: &mut SmallTypeStack,
) -> bool {
    let mut push_fields = |fields: &[StructuralFieldDeclaration]| {
        for field in fields {
            if !field.relevance.is_erased() && contains_field(&field.field_type) {
                return true;
            }
            if let StructuralFieldType::Structural(child) = field.field_type {
                pending.push(child);
            }
        }
        false
    };
    match shape {
        // Generic values and borrowing opaque owners can retain references
        // and views in their hidden contents.
        StructuralTypeShape::TypeParameter | StructuralTypeShape::BorrowingOpaque { .. } => true,
        StructuralTypeShape::Record { fields, .. } => push_fields(fields),
        StructuralTypeShape::Sum { cases } => cases.iter().any(|case| push_fields(&case.fields)),
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => {
            push_fields(fields) || cases.iter().any(|case| push_fields(&case.fields))
        }
        StructuralTypeShape::FixedArray { element, length } => {
            if *length != crate::ArrayExtent::Literal(0) {
                pending.push(*element);
            }
            false
        }
        StructuralTypeShape::ElementView { element, .. } => {
            pending.push(*element);
            false
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::ByteSequence(_) => false,
    }
}

fn structural_type_contains_by<'types>(
    lookup: impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
    root: StructuralTypeId,
    contains_declaration: impl Fn(&StructuralTypeDeclaration) -> bool,
    contains_field: impl Fn(&StructuralFieldType) -> bool,
) -> bool {
    let Some(root_declaration) = lookup(root) else {
        return false;
    };
    if contains_declaration(root_declaration) {
        return true;
    }
    let mut pending = SmallTypeStack::new(root);
    if step_contains_children(&root_declaration.shape, &contains_field, &mut pending) {
        return true;
    }
    if pending.inline_len == 0 && pending.overflow.is_empty() {
        return false;
    }
    let mut visited = SmallTypeSet::with_first(root);
    while let Some(current) = pending.pop() {
        if !visited.insert(current) {
            continue;
        }
        let Some(declaration) = lookup(current) else {
            continue;
        };
        if contains_declaration(declaration) {
            return true;
        }
        if step_contains_children(&declaration.shape, &contains_field, &mut pending) {
            return true;
        }
    }
    false
}

pub fn structural_case_by_identity(
    cases: &[StructuralCaseDeclaration],
    identity: TerminalIdentityIndex,
) -> Option<&StructuralCaseDeclaration> {
    cases.iter().find(|case| case.identity == identity)
}

pub fn live_field_by_id(
    fields: &[StructuralFieldDeclaration],
    id: StructuralFieldId,
) -> Option<&StructuralFieldDeclaration> {
    if let Some(first) = fields.first()
        && let Some(slot) = id
            .get()
            .checked_sub(first.id.get())
            .and_then(|delta| usize::try_from(delta).ok())
        && let Some(field) = fields.get(slot)
        && field.id == id
        && !field.relevance.is_erased()
        && (slot == 0 || fields[slot - 1].id < id)
    {
        return Some(field);
    }
    fields
        .iter()
        .find(|field| field.id == id && !field.relevance.is_erased())
}

pub fn live_field_entry(
    fields: &[StructuralFieldDeclaration],
    identity: TerminalIdentityIndex,
) -> Option<(usize, &StructuralFieldDeclaration)> {
    fields
        .iter()
        .filter(|field| !field.relevance.is_erased())
        .enumerate()
        .find(|(_, field)| field.identity == identity)
}

pub fn find_structural_case(
    cases: &[StructuralCaseDeclaration],
    id: StructuralCaseId,
) -> Option<&StructuralCaseDeclaration> {
    if let Some(first) = cases.first()
        && let Some(slot) = id
            .get()
            .checked_sub(first.id.get())
            .and_then(|delta| usize::try_from(delta).ok())
        && let Some(case) = cases.get(slot)
        && case.id == id
        && (slot == 0 || cases[slot - 1].id < id)
    {
        return Some(case);
    }
    crate::find_by_identity(cases, id, |case| case.id)
}

pub fn structural_case_initializer_path(
    shape: &StructuralTypeShape,
    selected_case: StructuralCaseId,
    field_ordinal: usize,
    field: StructuralFieldId,
) -> Option<Vec<crate::StructuralPathSegment>> {
    structural_initializer_path(shape, Some(selected_case), field_ordinal, field)
}

pub fn structural_initializer_declarations(
    shape: &StructuralTypeShape,
    selected_case: Option<StructuralCaseId>,
) -> Option<impl Iterator<Item = (Option<StructuralCaseId>, &StructuralFieldDeclaration)>> {
    let fields = shape.direct_fields().unwrap_or_default();
    let payload = match selected_case {
        Some(case) => find_structural_case(shape.sum_cases()?, case)?
            .fields
            .as_slice(),
        None if matches!(shape, StructuralTypeShape::Record { .. }) => &[],
        None => return None,
    };
    Some(
        fields
            .iter()
            .map(|field| (None, field))
            .chain(payload.iter().map(move |field| (selected_case, field)))
            .filter(|(_, field)| !field.relevance.is_erased()),
    )
}

pub fn structural_initializer_path(
    shape: &StructuralTypeShape,
    selected_case: Option<StructuralCaseId>,
    ordinal: usize,
    field: StructuralFieldId,
) -> Option<Vec<crate::StructuralPathSegment>> {
    let (case, declaration) =
        structural_initializer_declarations(shape, selected_case)?.nth(ordinal)?;
    if declaration.id != field {
        return None;
    }
    let mut path = Vec::with_capacity(1 + usize::from(case.is_some()));
    path.extend(case.map(crate::StructuralPathSegment::Case));
    path.push(crate::StructuralPathSegment::Field(declaration.identity));
    Some(path)
}

/// A declared domain on a vacant member constrains its first store. The
/// constructor has no operand that could supply membership on that path.
pub fn uninitialized_constructor_member(
    shape: &StructuralTypeShape,
    selected_case: Option<StructuralCaseId>,
    fields: &[crate::RecordFieldInitializer],
    path: &[crate::StructuralPathSegment],
) -> bool {
    use crate::StructuralPathSegment::{Case, Field};
    let (case, member) = match path {
        [Field(member), ..] => (None, member),
        [Case(case), Field(member), ..] if Some(*case) == selected_case => (Some(*case), member),
        _ => return false,
    };
    structural_initializer_declarations(shape, selected_case).is_some_and(|declarations| {
        declarations
            .zip(fields)
            .any(|((namespace, declaration), initializer)| {
                namespace == case
                    && declaration.identity == *member
                    && declaration.id == initializer.field
                    && initializer.value == crate::RecordFieldValue::Uninitialized
            })
    })
}

pub fn structural_case_position(
    cases: &[StructuralCaseDeclaration],
    id: StructuralCaseId,
) -> Option<usize> {
    cases.iter().position(|case| case.id == id)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        BindingRelevance, StructuralAccess, StructuralMultiplicity, StructuralRecordStorage,
    };
    use semantic_vocabulary::ScalarType;

    fn decl(id: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            declaration_identity: TerminalIdentityIndex::ABSENT,
            shape,
            multiplicity: StructuralMultiplicity::Affine,
            owns_linear_claim: false,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            quotient_carrier: None,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    fn record(id: u64, children: &[u64]) -> StructuralTypeDeclaration {
        let fields = children
            .iter()
            .enumerate()
            .map(|(ordinal, child)| StructuralFieldDeclaration {
                id: StructuralFieldId::new((ordinal + 1) as u64).unwrap(),
                identity: TerminalIdentityIndex::ABSENT,
                declaration_identity: TerminalIdentityIndex::ABSENT,
                relevance: BindingRelevance::Relevant,
                field_type: StructuralFieldType::Structural(StructuralTypeId::new(*child).unwrap()),
                inline_carrier: None,
                storage: None,
            })
            .collect();
        decl(
            id,
            StructuralTypeShape::Record {
                fields,
                storage: StructuralRecordStorage::Packed,
            },
        )
    }

    #[test]
    fn structural_type_positions_respect_active_rows_and_unordered_declarations() {
        assert!(StructuralTypeId::new(0).is_none());
        let mut types = [1, 2, 7, u64::MAX].map(|id| record(id, &[]));
        let second = types[1].id;
        let sparse = types[2].id;
        let largest = types[3].id;
        let missing = StructuralTypeId::new(3).unwrap();
        assert_eq!(structural_type_position(&types, second), Some(1));
        assert_eq!(structural_type_position(&types, missing), None);
        assert_eq!(structural_type_position(&types, sparse), Some(2));
        assert_eq!(structural_type_position(&types[..3], largest), None);
        assert_eq!(structural_type_position(&types, largest), Some(3));
        assert!(unique_structural_declaration(&types, sparse, &[sparse]).is_none());

        types.swap(1, 3);
        assert_eq!(structural_type_position(&types, largest), Some(1));
        types[1].id = second;
        assert_eq!(structural_type_position(&types, second), Some(1));
        assert!(unique_structural_declaration(&types, second, &[]).is_none());
    }

    #[test]
    fn contains_walks_handle_leaves_cycles_and_overflow_above_inline_cap() {
        let scalar = StructuralTypeId::new(1).unwrap();
        let parameter = StructuralTypeId::new(2).unwrap();
        let reference = StructuralTypeId::new(3).unwrap();
        let cycle_plain_a = StructuralTypeId::new(4).unwrap();
        let cycle_plain_b = StructuralTypeId::new(5).unwrap();
        let cycle_with_ref = StructuralTypeId::new(6).unwrap();

        let mut types = vec![
            decl(
                1,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
            decl(2, StructuralTypeShape::TypeParameter),
            decl(
                3,
                StructuralTypeShape::Reference {
                    referent: scalar,
                    access: StructuralAccess::SharedBorrow,
                },
            ),
            record(4, &[5, 1]),
            record(5, &[4]),
            record(6, &[4, 3]),
        ];

        // Build a 24-node chain + fanout (exceeds INLINE_TYPE_WALK_CAP = 16)
        // both ending at a plain scalar (id 100) and ending at a reference (id 200).
        for step in 0..24u64 {
            let next = if step + 1 == 24 { 1 } else { 101 + step };
            types.push(record(100 + step, &[next]));
        }
        let wide_children: Vec<u64> = (100..124).collect();
        types.push(record(150, &wide_children));

        let mut wide_with_ref = wide_children;
        wide_with_ref.push(3);
        types.push(record(151, &wide_with_ref));

        let lookup = |id| find_structural_type(&types, id);
        let missing = StructuralTypeId::new(999).unwrap();

        assert!(!structural_type_contains_reference_by(lookup, missing));
        assert!(!structural_type_contains_concrete_reference_by(
            lookup, missing
        ));
        assert!(!structural_type_has_borrowed_storage_by(lookup, missing));

        assert!(!structural_type_contains_reference_by(lookup, scalar));
        assert!(!structural_type_contains_concrete_reference_by(
            lookup, scalar
        ));
        assert!(!structural_type_has_borrowed_storage_by(lookup, scalar));

        assert!(structural_type_contains_reference_by(lookup, parameter));
        assert!(!structural_type_contains_concrete_reference_by(
            lookup, parameter
        ));
        assert!(structural_type_has_borrowed_storage_by(lookup, parameter));

        assert!(structural_type_contains_reference_by(lookup, reference));
        assert!(structural_type_contains_concrete_reference_by(
            lookup, reference
        ));
        assert!(structural_type_has_borrowed_storage_by(lookup, reference));

        assert!(!structural_type_contains_reference_by(
            lookup,
            cycle_plain_a
        ));
        assert!(!structural_type_contains_concrete_reference_by(
            lookup,
            cycle_plain_b
        ));
        assert!(structural_type_contains_reference_by(
            lookup,
            cycle_with_ref
        ));
        assert!(structural_type_contains_concrete_reference_by(
            lookup,
            cycle_with_ref
        ));

        let plain_deep = StructuralTypeId::new(150).unwrap();
        let ref_deep = StructuralTypeId::new(151).unwrap();
        assert!(!structural_type_contains_reference_by(lookup, plain_deep));
        assert!(!structural_type_contains_concrete_reference_by(
            lookup, plain_deep
        ));
        assert!(!structural_type_has_borrowed_storage_by(lookup, plain_deep));

        assert!(structural_type_contains_reference_by(lookup, ref_deep));
        assert!(structural_type_contains_concrete_reference_by(
            lookup, ref_deep
        ));
        assert!(structural_type_has_borrowed_storage_by(lookup, ref_deep));
    }

    #[test]
    fn small_type_set_tracks_inline_and_overflow_ids() {
        let mut seen = SmallTypeSet::with_first(StructuralTypeId::new(1).unwrap());
        assert!(!seen.insert(StructuralTypeId::new(1).unwrap()));
        for raw in [255u64, 63, 64, 128, 192] {
            assert!(seen.insert(StructuralTypeId::new(raw).unwrap()));
        }
        assert!(seen.overflow_slots.is_none());
        for step in (0..40u64).rev() {
            assert!(seen.insert(StructuralTypeId::new(10_000 + step * 7).unwrap()));
        }
        assert!(seen.overflow_slots.as_ref().is_some_and(|s| s.len() >= 64));
        assert!(!seen.insert(StructuralTypeId::new(10_000 + 19 * 7).unwrap()));
    }
}
