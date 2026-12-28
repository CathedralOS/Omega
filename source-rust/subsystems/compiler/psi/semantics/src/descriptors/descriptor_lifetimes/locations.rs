// Support for descriptor_lifetimes: indexes structural type declarations and resolves descriptor paths, view prefixes, and fixed-element alternatives.

use super::{DescriptorLocation, DescriptorPathSegment};
use crate::exactly_one::exactly_one;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, PlaceId, ScalarType, StructuralFieldId, StructuralTypeId,
};
use terminal_psi::{
    ByteSequenceCarrier, StructuralFieldDeclaration, StructuralFieldType, StructuralPathSegment,
    StructuralTypeDeclaration, StructuralTypeShape,
};

/// Zero is empty. The remaining values hold a one-based declaration
/// position with the high bit reserved for repeated IDs. A slice of
/// nonzero-sized declarations fits in isize::MAX bytes, so even the last
/// position fits below the flag.
#[derive(Clone, Copy, Default)]
struct TypeSlot(usize);

impl TypeSlot {
    const DUPLICATE: usize = 1 << (usize::BITS - 1);

    fn at(position: usize) -> Self {
        debug_assert!(position < isize::MAX as usize);
        Self(position + 1)
    }

    /// Declarations arrive in source order, so keep the first for find().
    fn record(&mut self, declaration: Self) {
        if self.0 == 0 {
            *self = declaration;
        } else {
            self.0 |= Self::DUPLICATE;
        }
    }

    fn first(self) -> Option<usize> {
        (self.0 & !Self::DUPLICATE).checked_sub(1)
    }

    fn is_duplicate(self) -> bool {
        self.0 & Self::DUPLICATE != 0
    }

    fn unique(self) -> Option<usize> {
        if self.is_duplicate() {
            None
        } else {
            self.first()
        }
    }
}

enum TypeSlots {
    Dense { base: u64, slots: Box<[TypeSlot]> },
    Sparse(Box<[(StructuralTypeId, TypeSlot)]>),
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

// A worker often queries one kind and scope for a handful of places. Give
// each requested kind and scope its own column of declaration positions.
type SlotInventoryCell = std::sync::OnceLock<Option<std::sync::Arc<SlotInventoryTemplate>>>;
type SlotInventoryColumn = std::sync::OnceLock<Box<[SlotInventoryCell]>>;
type SlotInventories =
    std::sync::OnceLock<Box<[SlotInventoryColumn; SLOT_INVENTORY_KEYS_PER_TYPE]>>;

const HAS_BORROWED_STORAGE_KNOWN: u8 = 1 << 0;
const HAS_BORROWED_STORAGE_VALUE: u8 = 1 << 1;
const CONTAINS_REFERENCE_KNOWN: u8 = 1 << 2;
const CONTAINS_REFERENCE_VALUE: u8 = 1 << 3;
const CONTAINS_CONCRETE_REFERENCE_KNOWN: u8 = 1 << 4;
const CONTAINS_CONCRETE_REFERENCE_VALUE: u8 = 1 << 5;
const ORDINARY_TYPE_KNOWN: u8 = 1 << 6;
const ORDINARY_TYPE_VALUE: u8 = 1 << 7;
const CONTAINS_CASE_KNOWN: u8 = 1 << 0;
const CONTAINS_CASE_VALUE: u8 = 1 << 1;

/// Lifetime-free lookup tables detached from a module slice.
pub(crate) struct ReusableStructuralTypeIndex {
    len: usize,
    slots: TypeSlots,
    leaf_indices: std::sync::OnceLock<Vec<usize>>,
    slot_inventories: SlotInventories,
    shared_mutations:
        std::sync::OnceLock<std::sync::Arc<[std::sync::OnceLock<crate::SharedMutation>]>>,
    plain_owned_shapes: std::sync::OnceLock<std::sync::Arc<[std::sync::OnceLock<bool>]>>,
    borrow_flags: std::sync::OnceLock<std::sync::Arc<[std::sync::atomic::AtomicU8]>>,
    case_type_flags: std::sync::OnceLock<std::sync::Arc<[std::sync::atomic::AtomicU8]>>,
    copyable_case_subtypes: std::sync::OnceLock<
        std::sync::Arc<[std::sync::OnceLock<std::sync::Arc<[StructuralTypeId]>>]>,
    >,
    type_defaults: std::sync::OnceLock<Result<std::sync::Arc<[bool]>, &'static str>>,
}

/// Descriptor dataflow looks up contiguous type IDs directly and sparse
/// IDs by binary search. Both paths distinguish first and unique matches.
pub struct StructuralTypeIndex<'a> {
    types: &'a [StructuralTypeDeclaration], // Module declarations in source order; TypeSlot positions index into this slice.
    slots: TypeSlots, // Direct table when IDs are dense, sorted binary-search slice when sparse.
    /// Indices of declarations whose shape can match `StructuralFieldType::declares_leaf`.
    leaf_indices: std::sync::OnceLock<Vec<usize>>,
    /// Inventory templates by descriptor family, storage scope and declaration.
    slot_inventories: SlotInventories,
    /// Lazily populated per-type `SharedMutation` results keyed by declaration position.
    shared_mutations:
        std::sync::OnceLock<std::sync::Arc<[std::sync::OnceLock<crate::SharedMutation>]>>,
    /// Lazily populated per-type `plain_owned_shape` results keyed by declaration position.
    plain_owned_shapes: std::sync::OnceLock<std::sync::Arc<[std::sync::OnceLock<bool>]>>,
    /// Lazily populated per-type bitflags for borrowed-storage, reference, and
    /// ordinary-type reachability.
    borrow_flags: std::sync::OnceLock<std::sync::Arc<[std::sync::atomic::AtomicU8]>>,
    /// Lazily populated per-type case-flow reachability bitflags (`CONTAINS_CASE_*`).
    case_type_flags: std::sync::OnceLock<std::sync::Arc<[std::sync::atomic::AtomicU8]>>,
    /// Lazily populated sorted unique copyable sum-bearing subtypes reachable
    /// from each declaration position (populated only when `contains_sum_case` is true).
    copyable_case_subtypes: std::sync::OnceLock<
        std::sync::Arc<[std::sync::OnceLock<std::sync::Arc<[StructuralTypeId]>>]>,
    >,
    /// Lazily populated per-type default-requirement reachability flags.
    type_defaults: std::sync::OnceLock<Result<std::sync::Arc<[bool]>, &'static str>>,
}

impl<'a> StructuralTypeIndex<'a> {
    pub(crate) fn into_reusable(self) -> ReusableStructuralTypeIndex {
        ReusableStructuralTypeIndex {
            len: self.types.len(),
            slots: self.slots,
            leaf_indices: self.leaf_indices,
            slot_inventories: self.slot_inventories,
            shared_mutations: self.shared_mutations,
            plain_owned_shapes: self.plain_owned_shapes,
            borrow_flags: self.borrow_flags,
            case_type_flags: self.case_type_flags,
            copyable_case_subtypes: self.copyable_case_subtypes,
            type_defaults: self.type_defaults,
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
            slots: carried.slots,
            leaf_indices: carried.leaf_indices,
            slot_inventories: carried.slot_inventories,
            shared_mutations: carried.shared_mutations,
            plain_owned_shapes: carried.plain_owned_shapes,
            borrow_flags: carried.borrow_flags,
            case_type_flags: carried.case_type_flags,
            copyable_case_subtypes: carried.copyable_case_subtypes,
            type_defaults: carried.type_defaults,
        }
    }

    pub fn new(types: &'a [StructuralTypeDeclaration]) -> Self {
        let mut min_id = u64::MAX;
        let mut max_id = 0u64;
        for declaration in types {
            let raw_id = declaration.id.get();
            min_id = min_id.min(raw_id);
            max_id = max_id.max(raw_id);
        }
        // Only allocate a direct-indexed table when the ID span fits within
        // 4 * len + 64 slots; wider gaps fall back to a sorted sparse slice
        // so a single large ID cannot force a huge allocation.
        let dense_limit = types.len().saturating_mul(4).saturating_add(64) as u64;
        let slots = if !types.is_empty() && max_id - min_id <= dense_limit {
            let mut slots = vec![TypeSlot::default(); (max_id - min_id) as usize + 1];
            for (position, declaration) in types.iter().enumerate() {
                slots[(declaration.id.get() - min_id) as usize].record(TypeSlot::at(position));
            }
            TypeSlots::Dense {
                base: min_id,
                slots: slots.into_boxed_slice(),
            }
        } else {
            let mut entries: Vec<_> = types
                .iter()
                .enumerate()
                .map(|(position, declaration)| (declaration.id, TypeSlot::at(position)))
                .collect();
            // Break ties by declaration position so an in-place unstable
            // sort preserves the first match for each ID.
            if !entries.is_sorted_by_key(|(id, _)| *id) {
                entries.sort_unstable_by_key(|(id, slot)| (*id, slot.0));
            }
            entries.dedup_by(|(id, slot), (previous_id, previous)| {
                if id != previous_id {
                    return false;
                }
                previous.record(*slot);
                true
            });
            TypeSlots::Sparse(entries.into_boxed_slice())
        };
        Self {
            types,
            slots,
            leaf_indices: std::sync::OnceLock::new(),
            slot_inventories: std::sync::OnceLock::new(),
            shared_mutations: std::sync::OnceLock::new(),
            plain_owned_shapes: std::sync::OnceLock::new(),
            borrow_flags: std::sync::OnceLock::new(),
            case_type_flags: std::sync::OnceLock::new(),
            copyable_case_subtypes: std::sync::OnceLock::new(),
            type_defaults: std::sync::OnceLock::new(),
        }
    }

    fn slot(&self, id: StructuralTypeId) -> TypeSlot {
        match &self.slots {
            TypeSlots::Dense { base, slots } => id
                .get()
                .checked_sub(*base)
                .and_then(|offset| usize::try_from(offset).ok())
                .and_then(|offset| slots.get(offset).copied())
                .unwrap_or_default(),
            TypeSlots::Sparse(entries) => entries
                .binary_search_by_key(&id, |(entry_id, _)| *entry_id)
                .map_or_else(|_| TypeSlot::default(), |position| entries[position].1),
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

    pub(crate) fn slot_inventory_cell(&self, position: usize, key: usize) -> &SlotInventoryCell {
        let columns = self.slot_inventories.get_or_init(Default::default);
        let cells = columns[key].get_or_init(|| {
            (0..self.types.len())
                .map(|_| SlotInventoryCell::new())
                .collect()
        });
        &cells[position]
    }

    pub(crate) fn shared_mutation_cell(
        &self,
        position: usize,
    ) -> &std::sync::OnceLock<crate::SharedMutation> {
        let table = self.shared_mutations.get_or_init(|| {
            (0..self.types.len())
                .map(|_| std::sync::OnceLock::new())
                .collect()
        });
        &table[position]
    }

    pub(crate) fn plain_owned_shape_cell(&self, position: usize) -> &std::sync::OnceLock<bool> {
        let table = self.plain_owned_shapes.get_or_init(|| {
            (0..self.types.len())
                .map(|_| std::sync::OnceLock::new())
                .collect()
        });
        &table[position]
    }

    pub(crate) fn type_defaults(&self) -> Result<&[bool], &'static str> {
        self.type_defaults
            .get_or_init(|| {
                crate::structural_qualifications::compute_type_defaults(self.types)
                    .map(std::sync::Arc::from)
            })
            .as_deref()
            .map_err(|&detail| detail)
    }

    fn leaf_indices(&self) -> &[usize] {
        self.leaf_indices.get_or_init(|| {
            self.types
                .iter()
                .enumerate()
                .filter_map(|(index, declaration)| {
                    matches!(
                        declaration.shape,
                        StructuralTypeShape::PrimitiveScalar(_)
                            | StructuralTypeShape::ByteSequence(_)
                            | StructuralTypeShape::AtomicCell(_)
                    )
                    .then_some(index)
                })
                .collect()
        })
    }

    fn borrow_flags_table(&self) -> &[std::sync::atomic::AtomicU8] {
        self.borrow_flags.get_or_init(|| {
            (0..self.types.len())
                .map(|_| std::sync::atomic::AtomicU8::new(0))
                .collect()
        })
    }

    pub(crate) fn get(&self, position: usize) -> &'a StructuralTypeDeclaration {
        &self.types[position]
    }

    /// True if any declaration with `id` satisfies `predicate`, matching
    /// `types.iter().any(|d| d.id == id && predicate(d))` without a full scan for unique IDs.
    pub(crate) fn any_with_id(
        &self,
        id: StructuralTypeId,
        predicate: impl Fn(&StructuralTypeDeclaration) -> bool,
    ) -> bool {
        let slot = self.slot(id);
        if slot.is_duplicate() {
            self.types
                .iter()
                .any(|declaration| declaration.id == id && predicate(declaration))
        } else {
            slot.first()
                .is_some_and(|position| predicate(&self.types[position]))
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
        let cell = &self.borrow_flags_table()[position];
        // Relaxed ordering is sound here because every cached predicate is a
        // pure function of immutable `self.types`, so racing threads compute
        // the same bit and `fetch_or` is idempotent.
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

    fn case_type_flags_table(&self) -> &[std::sync::atomic::AtomicU8] {
        self.case_type_flags.get_or_init(|| {
            (0..self.types.len())
                .map(|_| std::sync::atomic::AtomicU8::new(0))
                .collect()
        })
    }

    /// True iff `root` and every transitively embedded by-value structural type
    /// has a plain owned shape and is not an access record (and is acyclic).
    pub(crate) fn is_ordinary_type(&self, root: StructuralTypeId) -> bool {
        self.cached_borrow_flag(root, ORDINARY_TYPE_KNOWN, ORDINARY_TYPE_VALUE, || {
            let mut active = Vec::new();
            self.compute_ordinary_type(root, &mut active)
        })
    }

    fn compute_ordinary_type(
        &self,
        structural_type: StructuralTypeId,
        active: &mut Vec<StructuralTypeId>,
    ) -> bool {
        if active.contains(&structural_type) {
            return false;
        }
        if let Some(position) = self.position(structural_type) {
            let bits =
                self.borrow_flags_table()[position].load(std::sync::atomic::Ordering::Relaxed);
            if bits & ORDINARY_TYPE_KNOWN != 0 {
                return bits & ORDINARY_TYPE_VALUE != 0;
            }
        }
        if !crate::descriptors::descriptor_results::plain_owned_shape_indexed(self, structural_type)
        {
            return false;
        }
        let Some(declaration) = self.find(structural_type) else {
            return false;
        };
        active.push(structural_type);
        let ordinary = match &declaration.shape {
            StructuralTypeShape::FixedArray { element, .. } => {
                self.compute_ordinary_type(*element, active)
            }
            shape => {
                !shape.is_access_record()
                    && shape
                        .fields()
                        .filter_map(|field| field.field_type.as_structural())
                        .all(|child| self.compute_ordinary_type(child, active))
            }
        };
        active.pop();
        ordinary
    }

    /// True iff `root` or any transitively embedded by-value structural type
    /// declares at least one sum case.
    pub(crate) fn contains_sum_case(&self, root: StructuralTypeId) -> bool {
        let Some(position) = self.position(root) else {
            return false;
        };
        let cell = &self.case_type_flags_table()[position];
        let bits = cell.load(std::sync::atomic::Ordering::Relaxed);
        if bits & CONTAINS_CASE_KNOWN != 0 {
            return bits & CONTAINS_CASE_VALUE != 0;
        }
        let mut active = Vec::new();
        let result = self.compute_contains_sum_case(root, &mut active);
        let update = CONTAINS_CASE_KNOWN | if result { CONTAINS_CASE_VALUE } else { 0 };
        cell.fetch_or(update, std::sync::atomic::Ordering::Relaxed);
        result
    }

    fn compute_contains_sum_case(
        &self,
        structural_type: StructuralTypeId,
        active: &mut Vec<StructuralTypeId>,
    ) -> bool {
        if active.contains(&structural_type) {
            return false;
        }
        if let Some(position) = self.position(structural_type) {
            let bits =
                self.case_type_flags_table()[position].load(std::sync::atomic::Ordering::Relaxed);
            if bits & CONTAINS_CASE_KNOWN != 0 {
                return bits & CONTAINS_CASE_VALUE != 0;
            }
        }
        let Some(declaration) = self.find(structural_type) else {
            return false;
        };
        active.push(structural_type);
        let result = match &declaration.shape {
            StructuralTypeShape::FixedArray { element, .. } => {
                self.compute_contains_sum_case(*element, active)
            }
            shape => {
                !shape.cases().is_empty()
                    || shape
                        .fields()
                        .filter_map(|field| field.field_type.as_structural())
                        .any(|child| self.compute_contains_sum_case(child, active))
            }
        };
        active.pop();
        result
    }

    /// Sorted unique copyable structural types reachable from `root` (including
    /// `root`) that contain at least one sum case. Empty whenever
    /// `!self.contains_sum_case(root)`.
    pub(crate) fn copyable_case_subtypes(&self, root: StructuralTypeId) -> &[StructuralTypeId] {
        if !self.contains_sum_case(root) {
            return &[];
        }
        let Some(position) = self.position(root) else {
            return &[];
        };
        let table = self.copyable_case_subtypes.get_or_init(|| {
            (0..self.types.len())
                .map(|_| std::sync::OnceLock::new())
                .collect()
        });
        table[position]
            .get_or_init(|| {
                let mut visited = Vec::new();
                let mut found = Vec::new();
                let mut pending = vec![root];
                while let Some(current) = pending.pop() {
                    if visited.contains(&current) {
                        continue;
                    }
                    visited.push(current);
                    if !self.contains_sum_case(current) {
                        continue;
                    }
                    let Some(declaration) = self.find(current) else {
                        continue;
                    };
                    if declaration.is_copyable() {
                        found.push(current);
                    }
                    match &declaration.shape {
                        StructuralTypeShape::FixedArray { element, .. } => {
                            pending.push(*element);
                        }
                        shape => {
                            for field in shape.fields() {
                                if let Some(child) = field.field_type.as_structural() {
                                    pending.push(child);
                                }
                            }
                        }
                    }
                }
                if found.len() > 1 {
                    found.sort_unstable();
                    found.dedup();
                }
                std::sync::Arc::from(found)
            })
            .as_ref()
    }

    pub(crate) fn canonical_descriptor_location(
        &self,
        root: PlaceId,
        root_type: StructuralTypeId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Option<DescriptorLocation> {
        self.canonical_descriptor_location_with_field(root, root_type, path, None)
    }

    pub fn canonical_descriptor_location_with_field(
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
        field_type.leaf_declaration(self.leaf_indices().iter().map(|&index| &self.types[index]))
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
    if path.is_empty() && final_field.is_none() {
        return Some(DescriptorLocation {
            root,
            path: Vec::new(),
        });
    }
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
                    !types.unique(root).is_some_and(|declaration| {
                        !matches!(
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
                let mut matched_index = None;
                for (field_index, candidate) in fields.iter().enumerate() {
                    if candidate.identity == *name && !candidate.relevance.is_erased() {
                        if matched_index.is_some() {
                            return None;
                        }
                        matched_index = Some(field_index);
                    }
                }
                let matched_index = matched_index?;
                let field = &fields[matched_index];
                if fields.iter().enumerate().any(|(other_index, other)| {
                    other_index != matched_index && other.id == field.id
                }) {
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
        let mut matched_index = None;
        for (field_index, candidate) in fields.iter().enumerate() {
            if candidate.id == id && !candidate.relevance.is_erased() {
                if matched_index.is_some() {
                    return None;
                }
                matched_index = Some(field_index);
            }
        }
        let matched_index = matched_index?;
        let field = &fields[matched_index];
        if fields.iter().enumerate().any(|(other_index, other)| {
            other_index != matched_index && other.identity == field.identity
        }) {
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
    // Cap runtime-index expansion at 4096 elements so huge fixed arrays
    // cannot explode path enumeration.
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
                    !types.unique(root).is_some_and(|declaration| {
                        !matches!(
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
                    !types.unique(root).is_some_and(|declaration| {
                        !matches!(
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
        let mut declarations: [_; 10] = std::array::from_fn(|position| {
            scalar_decl(
                position as u64 + 1,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            )
        });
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
    fn type_slots_leave_zero_empty_and_preserve_the_first_position() {
        assert_eq!(size_of::<TypeSlot>(), size_of::<usize>());
        let empty = TypeSlot::default();
        assert_eq!(empty.first(), None);
        assert_eq!(empty.unique(), None);
        for position in [0, 7, isize::MAX as usize - 1] {
            let mut slot = empty;
            slot.record(TypeSlot::at(position));
            assert_eq!(slot.unique(), Some(position));
            slot.record(TypeSlot::at(1));
            slot.record(TypeSlot::at(2));
            assert_eq!(slot.first(), Some(position));
            assert_eq!(slot.unique(), None);
        }
    }

    #[test]
    fn inventory_queries_stay_separate_across_types_scopes_and_reuse() {
        let declarations = [
            scalar_decl(
                3,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            scalar_decl(
                7,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
        ];
        let index = StructuralTypeIndex::new(&declarations);
        let key = SLOT_INVENTORY_KEYS_PER_TYPE - 1;
        assert!(index.slot_inventory_cell(0, key).set(None).is_ok());
        let reused = StructuralTypeIndex::from_reusable(&declarations, index.into_reusable());
        assert!(matches!(
            reused.slot_inventory_cell(0, key).get(),
            Some(None)
        ));
        assert!(reused.slot_inventory_cell(1, key).get().is_none());
        assert!(reused.slot_inventory_cell(0, 0).get().is_none());
    }

    #[test]
    fn compact_type_slots_match_linear_search_across_declaration_orders() {
        for ids in [[5, 6, 8], [5, 1_000_000, u64::MAX]] {
            for mut order in 0..3usize.pow(5) {
                let declarations: [_; 5] = std::array::from_fn(|_| {
                    let id = ids[order % ids.len()];
                    order /= ids.len();
                    scalar_decl(
                        id,
                        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    )
                });
                let index = StructuralTypeIndex::new(&declarations);
                let reused =
                    StructuralTypeIndex::from_reusable(&declarations, index.into_reusable());
                for raw in ids.into_iter().chain([1, 7]) {
                    let id = StructuralTypeId::new(raw).unwrap();
                    let mut matches = declarations
                        .iter()
                        .enumerate()
                        .filter(|(_, declaration)| declaration.id == id)
                        .map(|(position, _)| position);
                    let first = matches.next();
                    assert_eq!(reused.position(id), first);
                    assert_eq!(
                        reused.unique_position(id),
                        first.filter(|_| matches.next().is_none())
                    );
                    for candidate in &declarations {
                        assert_eq!(
                            reused.any_with_id(id, |declaration| std::ptr::eq(
                                declaration,
                                candidate
                            )),
                            candidate.id == id
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn type_index_matches_linear_lookup_for_dense_sparse_and_duplicate_ids() {
        let dense = [
            scalar_decl(
                1,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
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
        assert!(matches!(index.slots, TypeSlots::Dense { .. }));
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
            scalar_decl(
                1,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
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
        assert!(matches!(sparse_index.slots, TypeSlots::Sparse(_)));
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
        let mut ref_declaration = scalar_decl(
            2,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        );
        ref_declaration.shape = StructuralTypeShape::Reference {
            referent: StructuralTypeId::new(1).unwrap(),
            access: terminal_psi::StructuralAccess::SharedBorrow,
        };
        let mut parameter_declaration = scalar_decl(
            3,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        );
        parameter_declaration.shape = StructuralTypeShape::TypeParameter;
        let mut view_declaration = scalar_decl(
            4,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        );
        view_declaration.shape =
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(terminal_psi::StructuralAccess::SharedBorrow),
            });
        // Duplicate ID 2 with a non-reference shape second: `find` picks the first row.
        let dup_plain = scalar_decl(
            2,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        );
        let types = [
            scalar_decl(
                1,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            ref_declaration,
            parameter_declaration,
            view_declaration,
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
