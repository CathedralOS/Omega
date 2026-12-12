use super::{DescriptorLocation, DescriptorPathSegment};
use crate::exactly_one::exactly_one;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, PlaceId, ScalarType, StructuralFieldId, StructuralTypeId,
};
use terminal_psi::{
    ByteSequenceCarrier, StructuralFieldDeclaration, StructuralFieldType, StructuralPathSegment,
    StructuralTypeDeclaration, StructuralTypeShape,
};

#[derive(Clone, Copy)]
enum TypeSlot {
    Empty,
    Unique(usize),
    /// Keeps the first matching index so `find` matches `Iterator::find` while
    /// `unique` still rejects duplicate IDs.
    Duplicate(usize),
}

impl TypeSlot {
    fn record(&mut self, index: usize) {
        *self = match *self {
            Self::Empty => Self::Unique(index),
            Self::Unique(first) | Self::Duplicate(first) => Self::Duplicate(first),
        };
    }

    fn first(self) -> Option<usize> {
        match self {
            Self::Empty => None,
            Self::Unique(index) | Self::Duplicate(index) => Some(index),
        }
    }

    fn unique(self) -> Option<usize> {
        match self {
            Self::Unique(index) => Some(index),
            Self::Empty | Self::Duplicate(_) => None,
        }
    }
}

/// Classification of a deduplicated non-empty slot in a `SlotInventoryTemplate`
/// for `DescriptorDataflow::initial`, matching the last-write-wins order of unknown contents
/// followed by slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InitialSlotKind {
    Slot,
    UnknownValue,
    UnknownOther,
}

/// Pre-sorted, deduplicated non-empty initial slot entry for `DescriptorDataflow::initial`.
pub(crate) struct SortedInitialSlot {
    pub(crate) path: Vec<DescriptorPathSegment>,
    pub(crate) kind: InitialSlotKind,
    /// True when `path.contains(&Referent) || path.last() == Some(&UnknownContents)`.
    pub(crate) path_may_redirect: bool,
}

/// Root-independent slot inventory template for one `(StructuralTypeId, kind, scope)` tuple.
pub(crate) struct SlotInventoryTemplate {
    pub(crate) slots: Vec<Vec<DescriptorPathSegment>>,
    /// Indices into `slots`, sorted by `slots[i].as_slice()`, so consumers
    /// looking up prefixes and descendants of a query path avoid scanning the
    /// entire inventory.
    pub(crate) sorted_slot_indices: Vec<u32>,
    pub(crate) unknown_contents: Vec<(
        Vec<DescriptorPathSegment>,
        crate::descriptors::dataflow::UnknownContentsKind,
    )>,
    /// Strictly sorted, deduplicated non-empty slots across `unknown_contents`
    /// and `slots`, pre-classified so `DescriptorDataflow::initial` avoids re-sorting and
    /// per-slot `Referent` scans.
    pub(crate) sorted_non_empty: Vec<SortedInitialSlot>,
    /// True when the last empty-path entry in `unknown_contents` (if any) has
    /// `UnknownContentsKind::Value`.
    pub(crate) whole_unknown_value: bool,
    /// True when any entry in `sorted_non_empty` has `path_may_redirect`.
    pub(crate) any_path_may_redirect: bool,
}

const SLOT_INVENTORY_KEYS_PER_TYPE: usize = 8;

const HAS_BORROWED_STORAGE_KNOWN: u8 = 1 << 0;
const HAS_BORROWED_STORAGE_VALUE: u8 = 1 << 1;
const CONTAINS_REFERENCE_KNOWN: u8 = 1 << 2;
const CONTAINS_REFERENCE_VALUE: u8 = 1 << 3;
const CONTAINS_CONCRETE_REFERENCE_KNOWN: u8 = 1 << 4;
const CONTAINS_CONCRETE_REFERENCE_VALUE: u8 = 1 << 5;

/// Pre-indexed view over a module's structural type declarations so descriptor
/// dataflow resolves types, inline carriers, leaf carriers and representation
/// Lifetime-free structural type lookup tables detached from a module slice.
pub(crate) struct ReusableStructuralTypeIndex {
    len: usize,
    dense: Option<(u64, Vec<TypeSlot>)>,
    sparse: Vec<(StructuralTypeId, TypeSlot)>,
    leaf_indices: Vec<usize>,
    slot_inventories: Box<[std::sync::OnceLock<Option<SlotInventoryTemplate>>]>,
    shared_mutations: Box<[std::sync::OnceLock<crate::SharedMutation>]>,
    plain_owned_shapes: Box<[std::sync::OnceLock<bool>]>,
    borrow_flags: Box<[std::sync::atomic::AtomicU8]>,
}

/// views in O(1) instead of scanning the full declaration slice on every step.
pub struct StructuralTypeIndex<'a> {
    types: &'a [StructuralTypeDeclaration],
    dense: Option<(u64, Vec<TypeSlot>)>,
    sparse: Vec<(StructuralTypeId, TypeSlot)>,
    /// Indices of declarations whose shape can match `StructuralFieldType::declares_leaf`.
    leaf_indices: Vec<usize>,
    /// Lazily populated per-type slot inventory templates keyed by
    /// `position * SLOT_INVENTORY_KEYS_PER_TYPE + key`.
    slot_inventories: Box<[std::sync::OnceLock<Option<SlotInventoryTemplate>>]>,
    /// Lazily populated per-type `SharedMutation` results keyed by declaration position.
    shared_mutations: Box<[std::sync::OnceLock<crate::SharedMutation>]>,
    /// Lazily populated per-type `plain_owned_shape` results keyed by declaration position.
    plain_owned_shapes: Box<[std::sync::OnceLock<bool>]>,
    /// Lazily populated per-type bitflags for borrowed-storage and reference reachability.
    borrow_flags: Box<[std::sync::atomic::AtomicU8]>,
}

impl<'a> StructuralTypeIndex<'a> {
    pub(crate) fn into_reusable(self) -> ReusableStructuralTypeIndex {
        ReusableStructuralTypeIndex {
            len: self.types.len(),
            dense: self.dense,
            sparse: self.sparse,
            leaf_indices: self.leaf_indices,
            slot_inventories: self.slot_inventories,
            shared_mutations: self.shared_mutations,
            plain_owned_shapes: self.plain_owned_shapes,
            borrow_flags: self.borrow_flags,
        }
    }

    pub(crate) fn from_reusable(
        types: &'a [StructuralTypeDeclaration],
        carried: ReusableStructuralTypeIndex,
    ) -> Self {
        if types.len() != carried.len {
            return Self::new(types);
        }
        Self {
            types,
            dense: carried.dense,
            sparse: carried.sparse,
            leaf_indices: carried.leaf_indices,
            slot_inventories: carried.slot_inventories,
            shared_mutations: carried.shared_mutations,
            plain_owned_shapes: carried.plain_owned_shapes,
            borrow_flags: carried.borrow_flags,
        }
    }

    pub fn new(types: &'a [StructuralTypeDeclaration]) -> Self {
        let mut min_id = u64::MAX;
        let mut max_id = 0u64;
        let mut leaf_indices = Vec::new();
        for (index, declaration) in types.iter().enumerate() {
            let raw_id = declaration.id.get();
            min_id = min_id.min(raw_id);
            max_id = max_id.max(raw_id);
            if matches!(
                declaration.shape,
                StructuralTypeShape::PrimitiveScalar(_) | StructuralTypeShape::ByteSequence(_)
            ) {
                leaf_indices.push(index);
            }
        }
        let slot_inventories = (0..types.len().saturating_mul(SLOT_INVENTORY_KEYS_PER_TYPE))
            .map(|_| std::sync::OnceLock::new())
            .collect();
        let shared_mutations = (0..types.len())
            .map(|_| std::sync::OnceLock::new())
            .collect();
        let plain_owned_shapes = (0..types.len())
            .map(|_| std::sync::OnceLock::new())
            .collect();
        let borrow_flags = (0..types.len())
            .map(|_| std::sync::atomic::AtomicU8::new(0))
            .collect();
        let dense_limit = types.len().saturating_mul(4).saturating_add(64) as u64;
        if !types.is_empty() && max_id - min_id <= dense_limit {
            let mut dense = vec![TypeSlot::Empty; (max_id - min_id) as usize + 1];
            for (index, declaration) in types.iter().enumerate() {
                dense[(declaration.id.get() - min_id) as usize].record(index);
            }
            Self {
                types,
                dense: Some((min_id, dense)),
                sparse: Vec::new(),
                leaf_indices,
                slot_inventories,
                shared_mutations,
                plain_owned_shapes,
                borrow_flags,
            }
        } else {
            let mut entries: Vec<(StructuralTypeId, usize)> = types
                .iter()
                .enumerate()
                .map(|(index, declaration)| (declaration.id, index))
                .collect();
            if !entries.is_sorted_by_key(|(id, _)| *id) {
                entries.sort_by_key(|(id, _)| *id);
            }
            let mut sparse: Vec<(StructuralTypeId, TypeSlot)> = Vec::with_capacity(entries.len());
            for (id, index) in entries {
                if let Some((last_id, slot)) = sparse.last_mut()
                    && *last_id == id
                {
                    slot.record(index);
                } else {
                    sparse.push((id, TypeSlot::Unique(index)));
                }
            }
            Self {
                types,
                dense: None,
                sparse,
                leaf_indices,
                slot_inventories,
                shared_mutations,
                plain_owned_shapes,
                borrow_flags,
            }
        }
    }

    fn slot(&self, id: StructuralTypeId) -> TypeSlot {
        if let Some((base_id, dense)) = &self.dense {
            id.get()
                .checked_sub(*base_id)
                .and_then(|offset| usize::try_from(offset).ok())
                .and_then(|offset| dense.get(offset).copied())
                .unwrap_or(TypeSlot::Empty)
        } else {
            self.sparse
                .binary_search_by_key(&id, |(entry_id, _)| *entry_id)
                .map_or(TypeSlot::Empty, |pos| self.sparse[pos].1)
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.types.len()
    }

    pub(crate) fn types(&self) -> &'a [StructuralTypeDeclaration] {
        self.types
    }

    pub(crate) fn position(&self, id: StructuralTypeId) -> Option<usize> {
        self.slot(id).first()
    }

    pub(crate) fn unique_position(&self, id: StructuralTypeId) -> Option<usize> {
        self.slot(id).unique()
    }

    pub(crate) fn slot_inventory_cell(
        &self,
        position: usize,
        key: usize,
    ) -> &std::sync::OnceLock<Option<SlotInventoryTemplate>> {
        &self.slot_inventories[position * SLOT_INVENTORY_KEYS_PER_TYPE + key]
    }

    pub(crate) fn shared_mutation_cell(
        &self,
        position: usize,
    ) -> &std::sync::OnceLock<crate::SharedMutation> {
        &self.shared_mutations[position]
    }

    pub(crate) fn plain_owned_shape_cell(&self, position: usize) -> &std::sync::OnceLock<bool> {
        &self.plain_owned_shapes[position]
    }

    pub(crate) fn get(&self, position: usize) -> &'a StructuralTypeDeclaration {
        &self.types[position]
    }

    /// True if any declaration with `id` satisfies `predicate`, matching
    /// `types.iter().any(|d| d.id == id && predicate(d))` in O(1) when IDs are unique.
    pub(crate) fn any_with_id(
        &self,
        id: StructuralTypeId,
        predicate: impl Fn(&StructuralTypeDeclaration) -> bool,
    ) -> bool {
        match self.slot(id) {
            TypeSlot::Empty => false,
            TypeSlot::Unique(index) => predicate(&self.types[index]),
            TypeSlot::Duplicate(_) => self
                .types
                .iter()
                .any(|declaration| declaration.id == id && predicate(declaration)),
        }
    }

    pub fn find(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.slot(id).first().map(|index| &self.types[index])
    }

    pub fn unique(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.slot(id).unique().map(|index| &self.types[index])
    }

    pub fn is_descriptor(&self, id: StructuralTypeId) -> bool {
        self.unique(id)
            .is_some_and(|declaration| declaration.shape.is_view_descriptor())
    }

    fn cached_borrow_flag(
        &self,
        id: StructuralTypeId,
        known_bit: u8,
        value_bit: u8,
        compute: impl FnOnce() -> bool,
    ) -> bool {
        let Some(position) = self.position(id) else {
            return false;
        };
        let cell = &self.borrow_flags[position];
        let bits = cell.load(std::sync::atomic::Ordering::Relaxed);
        if bits & known_bit != 0 {
            return bits & value_bit != 0;
        }
        let result = compute();
        let update = known_bit | if result { value_bit } else { 0 };
        cell.fetch_or(update, std::sync::atomic::Ordering::Relaxed);
        result
    }

    pub fn has_borrowed_storage(&self, root: StructuralTypeId) -> bool {
        self.cached_borrow_flag(
            root,
            HAS_BORROWED_STORAGE_KNOWN,
            HAS_BORROWED_STORAGE_VALUE,
            || terminal_psi::structural_type_has_borrowed_storage_by(|id| self.find(id), root),
        )
    }

    pub fn contains_reference(&self, root: StructuralTypeId) -> bool {
        self.cached_borrow_flag(
            root,
            CONTAINS_REFERENCE_KNOWN,
            CONTAINS_REFERENCE_VALUE,
            || terminal_psi::structural_type_contains_reference_by(|id| self.find(id), root),
        )
    }

    pub fn contains_concrete_reference(&self, root: StructuralTypeId) -> bool {
        self.cached_borrow_flag(
            root,
            CONTAINS_CONCRETE_REFERENCE_KNOWN,
            CONTAINS_CONCRETE_REFERENCE_VALUE,
            || {
                terminal_psi::structural_type_contains_concrete_reference_by(
                    |id| self.find(id),
                    root,
                )
            },
        )
    }

    pub(crate) fn canonical_descriptor_location(
        &self,
        root: PlaceId,
        root_type: StructuralTypeId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Option<DescriptorLocation> {
        self.canonical_descriptor_location_with_field(root, root_type, path, None)
    }

    pub(crate) fn canonical_descriptor_location_with_field(
        &self,
        root: PlaceId,
        root_type: StructuralTypeId,
        path: &[CanonicalStructuralPathSegment],
        final_field: Option<StructuralFieldId>,
    ) -> Option<DescriptorLocation> {
        let mut converted = Vec::with_capacity(path.len() + usize::from(final_field.is_some()));
        converted.extend(path.iter().map(|segment| match segment {
            CanonicalStructuralPathSegment::Field(field) => DescriptorPathSegment::Field(*field),
            CanonicalStructuralPathSegment::FixedIndex(index) => {
                DescriptorPathSegment::FixedIndex(*index)
            }
            CanonicalStructuralPathSegment::Case(case) => DescriptorPathSegment::Case(*case),
            CanonicalStructuralPathSegment::Referent => DescriptorPathSegment::Referent,
        }));
        if let Some(field) = final_field {
            converted.push(DescriptorPathSegment::Field(field));
        }
        self.resolved_tip(root_type, &converted, |_, _, _| None)?;
        Some(DescriptorLocation {
            root,
            path: converted,
        })
    }

    pub fn descriptor_location(
        &self,
        root: PlaceId,
        root_type: StructuralTypeId,
        path: &[StructuralPathSegment],
        final_field: Option<StructuralFieldId>,
    ) -> Option<DescriptorLocation> {
        descriptor_location_with(&self, root, root_type, path, final_field)
    }

    pub fn view_element_descriptor_prefix(
        &self,
        root_type: StructuralTypeId,
        path: &[DescriptorPathSegment],
    ) -> Result<Option<usize>, &'static str> {
        view_element_descriptor_prefix_with(self, root_type, path, false)
    }

    pub fn resolved_view_element_descriptor_prefix(
        &self,
        root_type: StructuralTypeId,
        path: &[DescriptorPathSegment],
    ) -> Result<Option<usize>, &'static str> {
        view_element_descriptor_prefix_with(self, root_type, path, true)
    }

    pub fn descriptor_location_type(
        &self,
        root_type: StructuralTypeId,
        path: &[DescriptorPathSegment],
    ) -> Option<StructuralTypeId> {
        resolved_tip_with(&self, root_type, path, |_, _, _| None)?
    }

    pub fn descriptor_path(
        &self,
        root_type: StructuralTypeId,
        path: &[DescriptorPathSegment],
    ) -> Option<Vec<StructuralPathSegment>> {
        Some(resolved_path_with(&self, root_type, path, |_, _, _| None)?.0)
    }

    pub(crate) fn resolved_path(
        &self,
        root_type: StructuralTypeId,
        path: &[DescriptorPathSegment],
        constructor_element: impl FnMut(
            &[DescriptorPathSegment],
            StructuralTypeId,
            u64,
        ) -> Option<StructuralTypeId>,
    ) -> Option<(Vec<StructuralPathSegment>, Option<StructuralTypeId>)> {
        resolved_path_with(&self, root_type, path, constructor_element)
    }

    pub(crate) fn resolved_tip(
        &self,
        root_type: StructuralTypeId,
        path: &[DescriptorPathSegment],
        constructor_element: impl FnMut(
            &[DescriptorPathSegment],
            StructuralTypeId,
            u64,
        ) -> Option<StructuralTypeId>,
    ) -> Option<Option<StructuralTypeId>> {
        resolved_tip_with(&self, root_type, path, constructor_element)
    }
}

// Each list reader accepts exactly one row with the identity it looks up, so
// handing it that row alone, found by the index, gives its answer over the
// whole list. A leaf reader only ever accepts a primitive or byte carrier.
impl<'a> crate::StructuralDeclarations<'a> for &StructuralTypeIndex<'a> {
    fn find_declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        StructuralTypeIndex::find(self, id)
    }

    fn any_with_id(
        &self,
        id: StructuralTypeId,
        predicate: impl Fn(&StructuralTypeDeclaration) -> bool,
    ) -> bool {
        StructuralTypeIndex::any_with_id(self, id, predicate)
    }

    fn unique(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        StructuralTypeIndex::unique(self, id)
    }

    fn representation_view(
        &self,
        view: StructuralTypeId,
        stored: Option<ScalarType>,
    ) -> Option<&'a StructuralTypeDeclaration> {
        let declaration = StructuralTypeIndex::unique(self, view)?;
        crate::representation_view_declaration(std::iter::once(declaration), view, stored)
    }

    fn inline_carrier(
        &self,
        field: &StructuralFieldDeclaration,
    ) -> Option<&'a StructuralTypeDeclaration> {
        if field.relevance.is_erased() {
            return None;
        }
        let carrier = StructuralTypeIndex::unique(self, field.inline_carrier?)?;
        crate::inline_carrier_declaration(std::iter::once(carrier), field)
    }

    fn leaf_declaration(
        &self,
        field_type: &StructuralFieldType,
    ) -> Option<&'a StructuralTypeDeclaration> {
        if let StructuralFieldType::Structural(id) = field_type {
            return StructuralTypeIndex::unique(self, *id);
        }
        field_type.leaf_declaration(self.leaf_indices.iter().map(|&index| &self.types[index]))
    }
}

/// Type-declaration lookup that uses an already-built `StructuralTypeIndex`
/// when one is available and falls back to scanning the slice otherwise.
#[derive(Clone, Copy)]
pub(crate) enum IndexedOrSlice<'a> {
    Indexed(&'a StructuralTypeIndex<'a>),
    Slice(&'a [StructuralTypeDeclaration]),
}

impl<'a> IndexedOrSlice<'a> {
    pub(crate) fn new(
        types: Option<&'a StructuralTypeIndex<'a>>,
        declarations: &'a [StructuralTypeDeclaration],
    ) -> Self {
        match types {
            Some(index) => Self::Indexed(index),
            None => Self::Slice(declarations),
        }
    }
}

impl<'a> crate::StructuralDeclarations<'a> for IndexedOrSlice<'a> {
    fn find_declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        match self {
            Self::Indexed(index) => StructuralTypeIndex::find(index, id),
            Self::Slice(declarations) => declarations.iter().find(|row| row.id == id),
        }
    }

    fn any_with_id(
        &self,
        id: StructuralTypeId,
        predicate: impl Fn(&StructuralTypeDeclaration) -> bool,
    ) -> bool {
        match self {
            Self::Indexed(index) => StructuralTypeIndex::any_with_id(index, id, predicate),
            Self::Slice(declarations) => declarations
                .iter()
                .any(|row| row.id == id && predicate(row)),
        }
    }

    fn unique(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        match self {
            Self::Indexed(index) => StructuralTypeIndex::unique(index, id),
            Self::Slice(declarations) => declarations.iter().unique(id),
        }
    }

    fn representation_view(
        &self,
        view: StructuralTypeId,
        stored: Option<ScalarType>,
    ) -> Option<&'a StructuralTypeDeclaration> {
        match self {
            Self::Indexed(index) => index.representation_view(view, stored),
            Self::Slice(declarations) => declarations.iter().representation_view(view, stored),
        }
    }

    fn inline_carrier(
        &self,
        field: &StructuralFieldDeclaration,
    ) -> Option<&'a StructuralTypeDeclaration> {
        match self {
            Self::Indexed(index) => index.inline_carrier(field),
            Self::Slice(declarations) => declarations.iter().inline_carrier(field),
        }
    }

    fn leaf_declaration(
        &self,
        field_type: &StructuralFieldType,
    ) -> Option<&'a StructuralTypeDeclaration> {
        match self {
            Self::Indexed(index) => index.leaf_declaration(field_type),
            Self::Slice(declarations) => declarations.iter().leaf_declaration(field_type),
        }
    }
}

pub fn canonical_descriptor_location(
    types: &[StructuralTypeDeclaration],
    root: PlaceId,
    root_type: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
) -> Option<DescriptorLocation> {
    let path = path
        .iter()
        .map(|segment| match segment {
            CanonicalStructuralPathSegment::Field(field) => DescriptorPathSegment::Field(*field),
            CanonicalStructuralPathSegment::FixedIndex(index) => {
                DescriptorPathSegment::FixedIndex(*index)
            }
            CanonicalStructuralPathSegment::Case(case) => DescriptorPathSegment::Case(*case),
            CanonicalStructuralPathSegment::Referent => DescriptorPathSegment::Referent,
        })
        .collect::<Vec<_>>();
    resolved_tip_with(&types.iter(), root_type, &path, |_, _, _| None)?;
    Some(DescriptorLocation { root, path })
}

pub fn descriptor_location(
    types: &[StructuralTypeDeclaration],
    root: PlaceId,
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    final_field: Option<StructuralFieldId>,
) -> Option<DescriptorLocation> {
    descriptor_location_with(&types.iter(), root, root_type, path, final_field)
}

fn descriptor_location_with<'a, L: crate::StructuralDeclarations<'a>>(
    types: &L,
    root: PlaceId,
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    final_field: Option<StructuralFieldId>,
) -> Option<DescriptorLocation> {
    let mut result = DescriptorLocation {
        root,
        path: Vec::with_capacity(path.len() + usize::from(final_field.is_some())),
    };
    let mut tip = Some(root_type);
    let mut case_fields = None;
    for (position, segment) in path.iter().enumerate() {
        if let StructuralPathSegment::RepresentationView {
            structural_type,
            stored_scalar,
        } = segment
        {
            if case_fields.is_some()
                || tip.is_some_and(|root| {
                    types.unique(root).is_none_or(|declaration| {
                        matches!(
                            declaration.shape,
                            StructuralTypeShape::Opaque
                                | StructuralTypeShape::BorrowingOpaque { .. }
                                | StructuralTypeShape::Reference { .. }
                                | StructuralTypeShape::AtomicCell(_)
                        )
                    })
                })
            {
                return None;
            }
            tip = Some(
                types
                    .representation_view(*structural_type, *stored_scalar)?
                    .id,
            );
            result.path.push(DescriptorPathSegment::RepresentationView {
                structural_type: *structural_type,
                stored_scalar: *stored_scalar,
            });
            continue;
        }
        let declaration = types.unique(tip?)?;
        let canonical = match segment {
            StructuralPathSegment::Referent if case_fields.is_none() => {
                let StructuralTypeShape::Reference { referent, .. } = declaration.shape else {
                    return None;
                };
                tip = Some(referent);
                DescriptorPathSegment::Referent
            }
            StructuralPathSegment::FixedIndex(index) if case_fields.is_none() => {
                tip = fixed_element(&declaration.shape, *index)?;
                DescriptorPathSegment::FixedIndex(*index)
            }
            StructuralPathSegment::FixedRange { start, end }
                if case_fields.is_none()
                    && matches!(
                        path.get(position + 1),
                        None | Some(StructuralPathSegment::RepresentationView { .. })
                    ) =>
            {
                declaration.shape.fixed_range_element(*start, *end)?;
                tip = None;
                DescriptorPathSegment::FixedRange {
                    start: *start,
                    end: *end,
                }
            }
            StructuralPathSegment::Case(id) if case_fields.is_none() => {
                let cases = declaration.shape.sum_cases()?;
                let case = exactly_one(cases.iter(), |case| case.id == *id)?;
                case_fields = Some(case.fields.as_slice());
                DescriptorPathSegment::Case(*id)
            }
            StructuralPathSegment::Field(name) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => fields(declaration)?,
                };
                let mut matching = fields
                    .iter()
                    .filter(|field| field.identity == *name && !field.relevance.is_erased());
                let field = matching.next()?;
                if matching.next().is_some()
                    || fields.iter().filter(|other| other.id == field.id).count() != 1
                {
                    return None;
                }
                tip = match field.field_type {
                    StructuralFieldType::Structural(id) => Some(id),
                    _ => None,
                };
                DescriptorPathSegment::Field(field.id)
            }
            _ => return None,
        };
        result.path.push(canonical);
    }
    if let Some(id) = final_field {
        let declaration = types.unique(tip?)?;
        let fields = match case_fields.take() {
            Some(fields) => fields,
            None => fields(declaration)?,
        };
        let mut matching = fields
            .iter()
            .filter(|field| field.id == id && !field.relevance.is_erased());
        let field = matching.next()?;
        if matching.next().is_some()
            || fields
                .iter()
                .filter(|other| other.identity == field.identity)
                .count()
                != 1
        {
            return None;
        }
        result.path.push(DescriptorPathSegment::Field(id));
    }
    case_fields.is_none().then_some(result)
}

pub fn fixed_runtime_index_alternatives(
    types: &[StructuralTypeDeclaration],
    root: PlaceId,
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<Vec<DescriptorLocation>> {
    let index_at = path
        .iter()
        .position(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))?;
    let suffix = &path[index_at + 1..];
    if suffix
        .iter()
        .any(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))
    {
        return None;
    }
    fixed_element_paths(types, root, root_type, &path[..index_at], suffix, None)?
        .map(|path| descriptor_location(types, root, root_type, &path, None))
        .collect()
}

/// One member is selected at run time. A caller may check each member for
/// overlap or availability, but cannot use the set as a single coordinate.
pub(crate) fn fixed_element_paths<'path>(
    types: &[StructuralTypeDeclaration],
    root: PlaceId,
    root_type: StructuralTypeId,
    prefix: &'path [StructuralPathSegment],
    suffix: &'path [StructuralPathSegment],
    interval: Option<std::ops::Range<u64>>,
) -> Option<impl Iterator<Item = Vec<StructuralPathSegment>> + use<'path>> {
    let prefix_location = descriptor_location(types, root, root_type, prefix, None)?;
    let prefix_type = descriptor_location_type(types, root_type, &prefix_location.path)?;
    let length = indexed_carrier_length(types, prefix_type)?;
    let interval = interval.unwrap_or(0..length);
    if interval.is_empty() || interval.end > length || interval.end - interval.start > 4096 {
        return None;
    }
    let crosses_reference = matches!(
        declaration(types, prefix_type)?.shape,
        StructuralTypeShape::Reference { .. }
    );
    Some(interval.map(move |index| {
        let mut path =
            Vec::with_capacity(prefix.len() + usize::from(crosses_reference) + 1 + suffix.len());
        path.extend_from_slice(prefix);
        if crosses_reference {
            path.push(StructuralPathSegment::Referent);
        }
        path.push(StructuralPathSegment::FixedIndex(index));
        path.extend_from_slice(suffix);
        path
    }))
}

fn indexed_carrier_length(
    types: &[StructuralTypeDeclaration],
    structural_type: StructuralTypeId,
) -> Option<u64> {
    let shape = &declaration(types, structural_type)?.shape;
    match shape {
        StructuralTypeShape::FixedArray { length, .. } => length.literal(),
        StructuralTypeShape::ByteSequence(
            ByteSequenceCarrier::BoundedView { capacity, .. }
            | ByteSequenceCarrier::BoundedOwned { capacity },
        ) => Some(*capacity),
        StructuralTypeShape::Reference { referent, .. } => indexed_carrier_length(types, *referent),
        _ => None,
    }
}

/// Indexing a view borrows through that descriptor, even when the
/// selected element is an ordinary scalar. This identifies permission,
/// not the address or extent of the payload.
pub fn view_element_descriptor_prefix(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    path: &[DescriptorPathSegment],
) -> Result<Option<usize>, &'static str> {
    view_element_descriptor_prefix_with(types.iter(), root_type, path, false)
}

/// Like [`view_element_descriptor_prefix`], for a post-`backing` resolved
/// lineage that may legitimately chain through earlier captured view elements
/// or stored references (for example `partitions[selected].records[position]`
/// or `items[i].state.Referent`). Returns the innermost view descriptor
/// prefix after the last `Referent`, if any.
pub fn resolved_view_element_descriptor_prefix(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    path: &[DescriptorPathSegment],
) -> Result<Option<usize>, &'static str> {
    view_element_descriptor_prefix_with(types.iter(), root_type, path, true)
}

fn view_element_descriptor_prefix_with<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root_type: StructuralTypeId,
    path: &[DescriptorPathSegment],
    allow_chained_captures: bool,
) -> Result<Option<usize>, &'static str> {
    let mut tip = Some(root_type);
    let mut case_fields = None;
    let mut view_prefix = None;
    for (position, segment) in path.iter().enumerate() {
        if let DescriptorPathSegment::RepresentationView {
            structural_type,
            stored_scalar,
        } = segment
        {
            if case_fields.is_some() {
                return Err("a loan path has no exact typed projection");
            }
            if let Some(root) = tip {
                let owner = types
                    .unique(root)
                    .ok_or("a loan path has no exact structural declaration")?;
                if matches!(
                    owner.shape,
                    StructuralTypeShape::Opaque
                        | StructuralTypeShape::BorrowingOpaque { .. }
                        | StructuralTypeShape::Reference { .. }
                        | StructuralTypeShape::AtomicCell(_)
                ) {
                    return Err("a loan path has no exact typed projection");
                }
            }
            tip = Some(
                types
                    .representation_view(*structural_type, *stored_scalar)
                    .ok_or("a loan presentation has no exact declaration")?
                    .id,
            );
            continue;
        }
        let owner = types
            .unique(tip.ok_or("a loan path crosses a scalar leaf")?)
            .ok_or("a loan path has no exact structural declaration")?;
        if case_fields.is_none()
            && matches!(
                segment,
                DescriptorPathSegment::FixedIndex(_) | DescriptorPathSegment::RuntimeIndex { .. }
            )
            && owner.shape.is_view_descriptor()
            && view_prefix.replace(position).is_some()
            && !allow_chained_captures
        {
            return Err("an inner view needs its own captured descriptor");
        }
        tip = match segment {
            DescriptorPathSegment::Field(id) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => fields(owner).ok_or("a loan field has no record owner")?,
                };
                let field = exactly_one(fields.iter(), |field| {
                    field.id == *id && !field.relevance.is_erased()
                })
                .ok_or("a loan field has no exact declaration")?;
                match field.field_type {
                    StructuralFieldType::Structural(id) => Some(id),
                    _ => types
                        .inline_carrier(field)
                        .map(|declaration| declaration.id),
                }
            }
            DescriptorPathSegment::Case(id) if case_fields.is_none() => {
                let cases = owner
                    .shape
                    .sum_cases()
                    .ok_or("a loan case has no sum owner")?;
                let case = exactly_one(cases.iter(), |case| case.id == *id)
                    .ok_or("a loan case has no exact declaration")?;
                case_fields = Some(case.fields.as_slice());
                Some(owner.id)
            }
            DescriptorPathSegment::Referent if case_fields.is_none() => {
                if view_prefix.is_some() {
                    if allow_chained_captures {
                        view_prefix = None;
                    } else {
                        return Err("reference backing beneath an unresolved element selector");
                    }
                }
                let StructuralTypeShape::Reference { referent, .. } = owner.shape else {
                    return Err("a loan referent has no reference descriptor");
                };
                Some(referent)
            }
            DescriptorPathSegment::FixedIndex(_)
            | DescriptorPathSegment::RuntimeIndex { .. }
            | DescriptorPathSegment::AnyElement
                if case_fields.is_none() =>
            {
                match owner.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => Some(element),
                    StructuralTypeShape::ByteSequence(_) => None,
                    _ => return Err("a loan index has no array or view owner"),
                }
            }
            DescriptorPathSegment::FixedRange { start, end }
                if case_fields.is_none()
                    && owner.shape.fixed_range_element(*start, *end).is_some()
                    && matches!(
                        path.get(position + 1),
                        None | Some(DescriptorPathSegment::RepresentationView { .. })
                    ) =>
            {
                None
            }
            // Extent observations name the descriptor's storage, not
            // its separately borrowed bytes.
            DescriptorPathSegment::Extent => return Ok(view_prefix),
            _ => return Err("a loan path has no exact typed projection"),
        };
    }
    Ok(view_prefix)
}

pub fn descriptor_location_type(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    path: &[DescriptorPathSegment],
) -> Option<StructuralTypeId> {
    resolved_tip_with(&types.iter(), root_type, path, |_, _, _| None)?
}
pub fn descriptor_path(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    path: &[DescriptorPathSegment],
) -> Option<Vec<StructuralPathSegment>> {
    Some(resolved_path_with(&types.iter(), root_type, path, |_, _, _| None)?.0)
}
pub(crate) fn resolved_path(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    path: &[DescriptorPathSegment],
    constructor_element: impl FnMut(
        &[DescriptorPathSegment],
        StructuralTypeId,
        u64,
    ) -> Option<StructuralTypeId>,
) -> Option<(Vec<StructuralPathSegment>, Option<StructuralTypeId>)> {
    resolved_path_with(&types.iter(), root_type, path, constructor_element)
}

fn resolved_path_with<'a, L: crate::StructuralDeclarations<'a>>(
    types: &L,
    root_type: StructuralTypeId,
    path: &[DescriptorPathSegment],
    mut constructor_element: impl FnMut(
        &[DescriptorPathSegment],
        StructuralTypeId,
        u64,
    ) -> Option<StructuralTypeId>,
) -> Option<(Vec<StructuralPathSegment>, Option<StructuralTypeId>)> {
    let mut result = Vec::with_capacity(path.len());
    let mut tip = Some(root_type);
    let mut case_fields = None;
    for (position, segment) in path.iter().enumerate() {
        if let DescriptorPathSegment::RepresentationView {
            structural_type,
            stored_scalar,
        } = segment
        {
            if case_fields.is_some()
                || tip.is_some_and(|root| {
                    types.unique(root).is_none_or(|declaration| {
                        matches!(
                            declaration.shape,
                            StructuralTypeShape::Opaque
                                | StructuralTypeShape::BorrowingOpaque { .. }
                                | StructuralTypeShape::Reference { .. }
                                | StructuralTypeShape::AtomicCell(_)
                        )
                    })
                })
            {
                return None;
            }
            tip = Some(
                types
                    .representation_view(*structural_type, *stored_scalar)?
                    .id,
            );
            result.push(StructuralPathSegment::RepresentationView {
                structural_type: *structural_type,
                stored_scalar: *stored_scalar,
            });
            continue;
        }
        let declaration = types.unique(tip?)?;
        result.push(match segment {
            DescriptorPathSegment::Referent if case_fields.is_none() => {
                let StructuralTypeShape::Reference { referent, .. } = declaration.shape else {
                    return None;
                };
                tip = Some(referent);
                StructuralPathSegment::Referent
            }
            DescriptorPathSegment::FixedRange { start, end }
                if case_fields.is_none()
                    && declaration
                        .shape
                        .fixed_range_element(*start, *end)
                        .is_some()
                    && matches!(
                        path.get(position + 1),
                        None | Some(DescriptorPathSegment::RepresentationView { .. })
                    ) =>
            {
                tip = None;
                StructuralPathSegment::FixedRange {
                    start: *start,
                    end: *end,
                }
            }
            DescriptorPathSegment::FixedIndex(index) if case_fields.is_none() => {
                tip = match declaration.shape {
                    StructuralTypeShape::ElementView {
                        access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
                        ..
                    } => {
                        let prefix = &path[..result.len()];
                        Some(constructor_element(prefix, declaration.id, *index)?)
                    }
                    _ => fixed_element(&declaration.shape, *index)?,
                };
                StructuralPathSegment::FixedIndex(*index)
            }
            DescriptorPathSegment::Case(id) if case_fields.is_none() => {
                let cases = declaration.shape.sum_cases()?;
                let case = exactly_one(cases.iter(), |case| case.id == *id)?;
                case_fields = Some(case.fields.as_slice());
                StructuralPathSegment::Case(*id)
            }
            DescriptorPathSegment::Field(id) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => fields(declaration)?,
                };
                let field = exactly_one(fields.iter(), |field| {
                    field.id == *id && !field.relevance.is_erased()
                })?;
                // A leaf field that states its carrier names its
                // exact declaration. Reading it back from the leaf
                // shape finds nothing as soon as two declarations
                // share that shape, as the byte views of two regions
                // do, and a path ending at such a field would then
                // have no type at all.
                tip = match field.field_type {
                    StructuralFieldType::Structural(id) => Some(id),
                    _ => types
                        .inline_carrier(field)
                        .or_else(|| {
                            field
                                .field_type
                                .canonical_leaf_type()
                                .and_then(|leaf| types.leaf_declaration(&leaf))
                        })
                        .map(|declaration| declaration.id),
                };
                StructuralPathSegment::Field(field.identity)
            }
            _ => return None,
        });
    }
    case_fields.is_none().then_some((result, tip))
}

fn resolved_tip_with<'a, L: crate::StructuralDeclarations<'a>>(
    types: &L,
    root_type: StructuralTypeId,
    path: &[DescriptorPathSegment],
    mut constructor_element: impl FnMut(
        &[DescriptorPathSegment],
        StructuralTypeId,
        u64,
    ) -> Option<StructuralTypeId>,
) -> Option<Option<StructuralTypeId>> {
    let mut tip = Some(root_type);
    let mut case_fields = None;
    for (index, segment) in path.iter().enumerate() {
        if let DescriptorPathSegment::RepresentationView {
            structural_type,
            stored_scalar,
        } = segment
        {
            if case_fields.is_some()
                || tip.is_some_and(|root| {
                    types.unique(root).is_none_or(|declaration| {
                        matches!(
                            declaration.shape,
                            StructuralTypeShape::Opaque
                                | StructuralTypeShape::BorrowingOpaque { .. }
                                | StructuralTypeShape::Reference { .. }
                                | StructuralTypeShape::AtomicCell(_)
                        )
                    })
                })
            {
                return None;
            }
            tip = Some(
                types
                    .representation_view(*structural_type, *stored_scalar)?
                    .id,
            );
            continue;
        }
        let declaration = types.unique(tip?)?;
        match segment {
            DescriptorPathSegment::Referent if case_fields.is_none() => {
                let StructuralTypeShape::Reference { referent, .. } = declaration.shape else {
                    return None;
                };
                tip = Some(referent);
            }
            DescriptorPathSegment::FixedRange { start, end }
                if case_fields.is_none()
                    && declaration
                        .shape
                        .fixed_range_element(*start, *end)
                        .is_some()
                    && matches!(
                        path.get(index + 1),
                        None | Some(DescriptorPathSegment::RepresentationView { .. })
                    ) =>
            {
                tip = None;
            }
            DescriptorPathSegment::FixedIndex(ordinal) if case_fields.is_none() => {
                tip = match declaration.shape {
                    StructuralTypeShape::ElementView {
                        access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
                        ..
                    } => {
                        let prefix = &path[..index];
                        Some(constructor_element(prefix, declaration.id, *ordinal)?)
                    }
                    _ => fixed_element(&declaration.shape, *ordinal)?,
                };
            }
            DescriptorPathSegment::Case(id) if case_fields.is_none() => {
                let cases = declaration.shape.sum_cases()?;
                let case = exactly_one(cases.iter(), |case| case.id == *id)?;
                case_fields = Some(case.fields.as_slice());
            }
            DescriptorPathSegment::Field(id) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => fields(declaration)?,
                };
                let field = exactly_one(fields.iter(), |field| {
                    field.id == *id && !field.relevance.is_erased()
                })?;
                tip = match field.field_type {
                    StructuralFieldType::Structural(id) => Some(id),
                    _ => types
                        .inline_carrier(field)
                        .or_else(|| {
                            field
                                .field_type
                                .canonical_leaf_type()
                                .and_then(|leaf| types.leaf_declaration(&leaf))
                        })
                        .map(|declaration| declaration.id),
                };
            }
            _ => return None,
        }
    }
    case_fields.is_none().then_some(tip)
}

fn declaration(
    types: &[StructuralTypeDeclaration],
    id: StructuralTypeId,
) -> Option<&StructuralTypeDeclaration> {
    let mut matching = types.iter().filter(|declaration| declaration.id == id);
    let declaration = matching.next()?;
    matching.next().is_none().then_some(declaration)
}
fn fields(
    declaration: &StructuralTypeDeclaration,
) -> Option<&[terminal_psi::StructuralFieldDeclaration]> {
    match &declaration.shape {
        terminal_psi::record_or_mixed_shape_pattern!(fields) => Some(fields),
        _ => None,
    }
}

fn fixed_element(shape: &StructuralTypeShape, index: u64) -> Option<Option<StructuralTypeId>> {
    match shape {
        StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        } if index < *length => Some(Some(*element)),
        StructuralTypeShape::ByteSequence(
            ByteSequenceCarrier::BoundedView { capacity, .. }
            | ByteSequenceCarrier::BoundedOwned { capacity },
        ) if index < *capacity => Some(None),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::ScalarType;
    use terminal_psi::{StructuralMultiplicity, TerminalIdentityIndex};

    fn scalar_decl(id: u64, scalar: ScalarType) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            declaration_identity: TerminalIdentityIndex::ABSENT,
            shape: StructuralTypeShape::PrimitiveScalar(scalar),
            multiplicity: StructuralMultiplicity::Unrestricted,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            quotient_carrier: None,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    #[test]
    fn indexed_view_prefixes_preserve_long_paths_and_capture_boundaries() {
        use DescriptorPathSegment::{AnyElement, Extent, FixedIndex, Referent};
        let type_id = |id| StructuralTypeId::new(id).unwrap();
        let mut declarations: [_; 10] =
            std::array::from_fn(|position| scalar_decl(position as u64 + 1, ScalarType::Boolean));
        for (position, declaration) in declarations[..6].iter_mut().enumerate() {
            declaration.shape = StructuralTypeShape::FixedArray {
                element: type_id(position as u64 + 2),
                length: terminal_psi::ArrayExtent::Literal(1),
            };
        }
        declarations[6].shape = StructuralTypeShape::ElementView {
            element: type_id(8),
            access: None,
        };
        declarations[7].shape = StructuralTypeShape::Reference {
            referent: type_id(9),
            access: terminal_psi::StructuralAccess::SharedBorrow,
        };
        declarations[8].shape = StructuralTypeShape::ElementView {
            element: type_id(10),
            access: None,
        };
        let index = StructuralTypeIndex::new(&declarations);
        let mut path = [FixedIndex(0); 9];
        path[7] = Referent;
        for length in 0..=path.len() {
            let prefix = &path[..length];
            assert_eq!(
                index.view_element_descriptor_prefix(type_id(1), prefix),
                view_element_descriptor_prefix(&declarations, type_id(1), prefix)
            );
            assert_eq!(
                index.resolved_view_element_descriptor_prefix(type_id(1), prefix),
                resolved_view_element_descriptor_prefix(&declarations, type_id(1), prefix)
            );
        }
        assert_eq!(
            index.view_element_descriptor_prefix(type_id(1), &path[..7]),
            Ok(Some(6))
        );
        assert_eq!(
            index.view_element_descriptor_prefix(type_id(1), &path),
            Err("reference backing beneath an unresolved element selector")
        );
        assert_eq!(
            index.resolved_view_element_descriptor_prefix(type_id(1), &path[..8]),
            Ok(None)
        );
        assert_eq!(
            index.resolved_view_element_descriptor_prefix(type_id(1), &path),
            Ok(Some(8))
        );
        assert_eq!(
            index.view_element_descriptor_prefix(type_id(7), &[FixedIndex(0), Extent, Referent]),
            Ok(Some(0))
        );
        assert_eq!(
            index.view_element_descriptor_prefix(type_id(7), &[AnyElement]),
            Ok(None)
        );

        declarations[7].shape = StructuralTypeShape::ElementView {
            element: type_id(9),
            access: None,
        };
        let chained = StructuralTypeIndex::new(&declarations);
        let indices = [FixedIndex(0), FixedIndex(0)];
        assert_eq!(
            chained.view_element_descriptor_prefix(type_id(7), &indices),
            Err("an inner view needs its own captured descriptor")
        );
        assert_eq!(
            chained.resolved_view_element_descriptor_prefix(type_id(7), &indices),
            Ok(Some(1))
        );
        declarations[9].id = type_id(7);
        let ambiguous = StructuralTypeIndex::new(&declarations);
        assert_eq!(
            ambiguous.view_element_descriptor_prefix(type_id(1), &path),
            Err("a loan path has no exact structural declaration")
        );
    }

    #[test]
    fn type_index_matches_linear_lookup_for_dense_sparse_and_duplicate_ids() {
        let dense = [
            scalar_decl(1, ScalarType::Boolean),
            scalar_decl(
                2,
                ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32),
            ),
            scalar_decl(
                2,
                ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64),
            ),
        ];
        let index = StructuralTypeIndex::new(&dense);
        assert!(index.dense.is_some());
        let id1 = StructuralTypeId::new(1).unwrap();
        let id2 = StructuralTypeId::new(2).unwrap();
        let id3 = StructuralTypeId::new(3).unwrap();
        assert_eq!(
            index.find(id1),
            terminal_psi::find_structural_type(&dense, id1)
        );
        assert_eq!(index.unique(id1), declaration(&dense, id1));
        assert_eq!(
            index.find(id2),
            terminal_psi::find_structural_type(&dense, id2)
        );
        assert_eq!(index.unique(id2), None);
        assert_eq!(index.find(id3), None);
        assert_eq!(index.unique(id3), None);

        let sparse = [
            scalar_decl(1, ScalarType::Boolean),
            scalar_decl(
                1_000_000,
                ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32),
            ),
            scalar_decl(
                1_000_000,
                ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64),
            ),
        ];
        let sparse_index = StructuralTypeIndex::new(&sparse);
        assert!(sparse_index.dense.is_none());
        let big = StructuralTypeId::new(1_000_000).unwrap();
        assert_eq!(
            sparse_index.find(id1),
            terminal_psi::find_structural_type(&sparse, id1)
        );
        assert_eq!(sparse_index.unique(id1), declaration(&sparse, id1));
        assert_eq!(
            sparse_index.find(big),
            terminal_psi::find_structural_type(&sparse, big)
        );
        assert_eq!(sparse_index.unique(big), None);
        assert_eq!(sparse_index.find(id3), None);
    }

    #[test]
    fn type_index_cached_borrow_predicates_match_unindexed_walks() {
        let mut ref_decl = scalar_decl(2, ScalarType::Boolean);
        ref_decl.shape = StructuralTypeShape::Reference {
            referent: StructuralTypeId::new(1).unwrap(),
            access: terminal_psi::StructuralAccess::SharedBorrow,
        };
        let mut param_decl = scalar_decl(3, ScalarType::Boolean);
        param_decl.shape = StructuralTypeShape::TypeParameter;
        let mut view_decl = scalar_decl(4, ScalarType::Boolean);
        view_decl.shape = StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
            access: Some(terminal_psi::StructuralAccess::SharedBorrow),
        });
        // Duplicate ID 2 with a non-reference shape second: `find` picks the first row.
        let dup_plain = scalar_decl(2, ScalarType::Boolean);
        let types = [
            scalar_decl(1, ScalarType::Boolean),
            ref_decl,
            param_decl,
            view_decl,
            dup_plain,
        ];
        let index = StructuralTypeIndex::new(&types);
        for raw in [1u64, 2, 3, 4, 99] {
            let id = StructuralTypeId::new(raw).unwrap();
            let lookup = |ty| terminal_psi::find_structural_type(&types, ty);
            // Query twice to verify both uncached compute and cached fast path agree.
            for _ in 0..2 {
                assert_eq!(
                    index.has_borrowed_storage(id),
                    terminal_psi::structural_type_has_borrowed_storage_by(lookup, id)
                );
                assert_eq!(
                    index.contains_reference(id),
                    terminal_psi::structural_type_contains_reference_by(lookup, id)
                );
                assert_eq!(
                    index.contains_concrete_reference(id),
                    terminal_psi::structural_type_contains_concrete_reference_by(lookup, id)
                );
            }
        }
        assert!(index.contains_concrete_reference(StructuralTypeId::new(2).unwrap()));
        assert!(!index.contains_concrete_reference(StructuralTypeId::new(3).unwrap()));
        assert!(index.contains_reference(StructuralTypeId::new(3).unwrap()));
        assert!(index.has_borrowed_storage(StructuralTypeId::new(4).unwrap()));
        assert!(!index.contains_reference(StructuralTypeId::new(4).unwrap()));
    }
}
