//! Additive zero-copy Stage 03 typed side-table over pure dense `u32` slot indices.
//!
//! Mirrors `source/subsystems/compiler/source-to-psi/representations/typed-trees/type_records/type_system_indices/typed_syntax_side_table.omg`
//! and `symbol-resolved-trees/side_table.rs`:
//! - Dense per-slot type assignments (`expr_types`, `type_ref_types`, `item_types`,
//!   `local_types`, `symbol_types`) live in flat [`DenseU32Table`] arrays (`0 = NONE`).
//! - Canonical interned types live in [`TypePool`] with pre-seeded builtins `1..=18`.
//! - Sparse typing metadata (`coercions`, `member_fields`, `call_targets`,
//!   `field_applications`) stays in flat sorted vectors with O(log K) binary-search lookup
//!   and zero `HashMap`/`BTreeMap`.
//! - Keeps zero Cargo dependency on `syntax-trees` or `symbol-resolved-trees` so downstream
//!   publication stages stay source-free and `check-boundary` stays green.

use source_text::SourceSpan;

pub use crate::plan_laid_schema::{
    PlanLaidFieldLayoutSource, PlanLaidSchemaField, PlanLaidSchemaFieldKind,
};

#[cfg(test)]
mod tests;

/// Shared reference access tag stored in `TypeRow::data_second` for [`TypeKind::Reference`].
pub const REFERENCE_ACCESS_SHARED: u32 = 0;
/// Mutable reference access tag stored in `TypeRow::data_second` for [`TypeKind::Reference`].
pub const REFERENCE_ACCESS_MUTABLE: u32 = 1;

/// Dense 1-based canonical type identifier (`0` is reserved as [`Self::NONE`] in sentinel tables).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct TypeId(u32);

impl TypeId {
    /// Sentinel value marking an unassigned or absent type in dense tables.
    pub const NONE: u32 = DenseU32Table::NONE;

    // Pre-seeded canonical builtin TypeIds (1..=18), matching `typed_syntax_side_table.omg`.
    pub const UNIT: Self = Self(1);
    pub const BOOL: Self = Self(2);
    pub const NEVER: Self = Self(3);
    pub const STR: Self = Self(4);
    pub const U8: Self = Self(5);
    pub const U16: Self = Self(6);
    pub const U32: Self = Self(7);
    pub const U64: Self = Self(8);
    pub const I8: Self = Self(9);
    pub const I16: Self = Self(10);
    pub const I32: Self = Self(11);
    pub const I64: Self = Self(12);
    /// Address and landed address literals share the unsigned width-zero carrier.
    pub const ADDRESS: Self = Self(13);
    pub const USIZE: Self = Self::ADDRESS;
    pub const ISIZE: Self = Self(14);
    pub const F32: Self = Self(15);
    pub const F64: Self = Self(16);
    pub const UNTYPED_INT: Self = Self(17);
    pub const UNTYPED_FLOAT: Self = Self(18);

    /// Wraps a raw 1-based type ID, returning `None` for `0` (`NONE`).
    #[inline]
    pub const fn new(raw: u32) -> Option<Self> {
        if raw == Self::NONE {
            None
        } else {
            Some(Self(raw))
        }
    }

    /// Converts a 0-based type pool row index into its 1-based [`TypeId`].
    #[inline]
    pub fn from_zero_based(slot_index: usize) -> Self {
        let one_based = u32::try_from(slot_index)
            .ok()
            .and_then(|value| value.checked_add(1))
            .expect("type id exceeds u32");
        Self(one_based)
    }

    /// Raw nonzero 1-based `u32` representation.
    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Zero-based [`TypePool`] row index (`raw - 1`).
    #[inline]
    pub const fn zero_based_index(self) -> usize {
        (self.0 - 1) as usize
    }
}

/// Dense `u32`-indexed sentinel array (`0 = NONE`) storing 1-based IDs without hash maps.
#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct DenseU32Table {
    entries: Vec<u32>,
}

impl DenseU32Table {
    /// Sentinel value marking an unassigned slot.
    pub const NONE: u32 = 0;

    /// Allocates a zero-initialized (`NONE`) dense table of `slot_count` entries.
    pub fn new(slot_count: usize) -> Self {
        Self {
            entries: vec![Self::NONE; slot_count],
        }
    }

    /// Number of dense slots in this table.
    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when this table has zero slots.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Read-only view of the underlying dense `u32` sentinel slice.
    #[inline]
    pub fn as_slice(&self) -> &[u32] {
        &self.entries
    }

    /// Extends the table with `NONE` sentinel slots if `slot_count` exceeds current length.
    pub fn ensure_slot_capacity(&mut self, slot_count: usize) {
        if self.entries.len() < slot_count {
            self.entries.resize(slot_count, Self::NONE);
        }
    }

    /// Writes `raw_value` at dense `slot`. Returns `false` if `slot` is out of bounds.
    #[inline]
    pub fn set_raw(&mut self, slot: u32, raw_value: u32) -> bool {
        let Some(entry) = self.entries.get_mut(slot as usize) else {
            return false;
        };
        *entry = raw_value;
        true
    }

    /// Reads the raw nonzero `u32` value at dense `slot`, or `None` if unbound/out of bounds.
    #[inline]
    pub fn get_raw(&self, slot: u32) -> Option<u32> {
        let raw_value = *self.entries.get(slot as usize)?;
        (raw_value != Self::NONE).then_some(raw_value)
    }

    /// Binds dense `slot` to `type_id`. Returns `false` if `slot` is out of bounds.
    #[inline]
    pub fn set_type(&mut self, slot: u32, type_id: TypeId) -> bool {
        self.set_raw(slot, type_id.raw())
    }

    /// Looks up the [`TypeId`] bound at dense `slot`, or `None` if unbound/out of bounds.
    #[inline]
    pub fn get_type(&self, slot: u32) -> Option<TypeId> {
        self.get_raw(slot).and_then(TypeId::new)
    }
}

/// Canonical [`TypePool`] node kind tags (mirrors `TY_KIND_*` in `typed_syntax_side_table.omg`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
#[repr(u8)]
pub enum TypeKind {
    Unit = 1,
    Bool = 2,
    Never = 3,
    Str = 4,
    Int = 5,
    Float = 6,
    UntypedInt = 7,
    UntypedFloat = 8,
    Data = 9,
    GenericParam = 10,
    Reference = 11,
    Slice = 12,
    Array = 13,
    Tuple = 14,
    GenericInstance = 15,
    Machine = 16,
    MathematicalSort = 17,
    MathematicalInteger = 18,
    PolicyInteger = 19,
    ConstInteger = 20,
}

/// Fixed-array extent stored in [`TypePool::array_extents`] using pure `u32`/`u64` slot IDs.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, record_storage::Record)]
pub enum FixedArrayExtent {
    #[default]
    Missing,
    Literal(u64),
    ConstParameter {
        symbol_slot: u32,
    },
    Expression {
        module_slot: u32,
        type_reference_slot: u32,
    },
}

/// Fixed-size canonical type row stored densely in [`TypePool::rows`].
///
/// Field layout by [`TypeKind`]:
/// - `Int`: `data_first` = signed (`0` unsigned, `1` signed), `data_second` = bit width (`0` for address/isize).
/// - `Float`: `data_first` = bit width (`32` or `64`).
/// - `Data` / `GenericParam` / `MathematicalSort`: `data_first` = 1-based symbol ID.
/// - `Reference`: `data_first` = referent [`TypeId`], `data_second` = access tag (`REFERENCE_ACCESS_*`).
/// - `Slice`: `data_first` = element [`TypeId`].
/// - `Array`: `data_first` = element [`TypeId`], `data_second` = 1-based [`TypePool::array_extents`] ID.
/// - `Tuple`: `data_first` = start offset in [`TypePool::arguments`], `data_second` = element count.
/// - `GenericInstance`: `data_first` = owner symbol ID, `data_second` = arg offset, `data_third` = arg count.
/// - `Machine`: `data_first` = param offset in [`TypePool::arguments`], `data_second` = param count, `data_third` = return [`TypeId`].
/// - `PolicyInteger`: `data_first` = integer carrier [`TypeId`], `data_second` = domain symbol ID.
/// - `ConstInteger`: `data_first` = carrier [`TypeId`], `data_second` = low 32 bits, `data_third` = high 32 bits.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub struct TypeRow {
    pub kind: TypeKind,
    pub data_first: u32,
    pub data_second: u32,
    pub data_third: u32,
}

#[inline]
const fn mix_type_hash(mut value: u64) -> u64 {
    value ^= value >> 33;
    value = value.wrapping_mul(0xff51_afd7_ed55_8ccd);
    value ^= value >> 33;
    value = value.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    value ^ (value >> 33)
}

#[inline]
fn hash_type_words(mut acc: u64, words: &[u32]) -> u64 {
    for &word in words {
        acc = mix_type_hash(acc ^ u64::from(word));
    }
    acc
}

/// Open-addressed hash table indexing [`TypePool::rows`] by canonical structural identity.
#[derive(Debug, Clone, Default)]
struct TypeRowIndex {
    /// 1-based [`TypeId`] raw values (`0` = empty slot).
    buckets: Vec<u32>,
    /// Precomputed structural hashes aligned with `TypePool::rows[..indexed_rows]`.
    hashes: Vec<u64>,
    indexed_rows: usize,
}

#[inline]
const fn hash_array_extent(extent: FixedArrayExtent) -> u64 {
    match extent {
        FixedArrayExtent::Missing => 0,
        FixedArrayExtent::Literal(value) => mix_type_hash(1 ^ mix_type_hash(value)),
        FixedArrayExtent::ConstParameter { symbol_slot } => {
            mix_type_hash(2 ^ mix_type_hash(symbol_slot as u64))
        }
        FixedArrayExtent::Expression {
            module_slot,
            type_reference_slot,
        } => mix_type_hash(
            3 ^ mix_type_hash(((module_slot as u64) << 32) | (type_reference_slot as u64)),
        ),
    }
}

/// Open-addressed hash table indexing [`TypePool::array_extents`] in O(1).
#[derive(Debug, Clone, Default)]
struct ArrayExtentIndex {
    /// 1-based array extent IDs (`0` = empty slot).
    buckets: Vec<u32>,
    /// Precomputed hashes aligned with `TypePool::array_extents[..indexed_extents]`.
    hashes: Vec<u64>,
    indexed_extents: usize,
}

/// Flat canonical interned type pool with pre-seeded builtin [`TypeId`]s (`1..=18`).
#[derive(Debug, Clone, record_storage::Record)]
pub struct TypePool {
    pub rows: Vec<TypeRow>,
    pub arguments: Vec<u32>,
    pub array_extents: Vec<FixedArrayExtent>,
    #[record(skip)]
    intern_index: TypeRowIndex,
    #[record(skip)]
    extent_index: ArrayExtentIndex,
}

impl PartialEq for TypePool {
    fn eq(&self, other: &Self) -> bool {
        self.rows == other.rows
            && self.arguments == other.arguments
            && self.array_extents == other.array_extents
    }
}

impl Eq for TypePool {}

impl Default for TypePool {
    fn default() -> Self {
        Self::new()
    }
}

impl TypePool {
    /// Creates a [`TypePool`] pre-seeded with the 18 canonical builtin types in exact
    /// `TypeId::UNIT..=TypeId::UNTYPED_FLOAT` order.
    pub fn new() -> Self {
        let mut pool = Self {
            rows: Vec::with_capacity(32),
            arguments: Vec::new(),
            array_extents: Vec::new(),
            intern_index: TypeRowIndex::default(),
            extent_index: ArrayExtentIndex::default(),
        };
        pool.seed_builtins();
        pool
    }

    fn seed_builtins(&mut self) {
        let builtins = [
            (TypeKind::Unit, 0, 0, 0),
            (TypeKind::Bool, 0, 0, 0),
            (TypeKind::Never, 0, 0, 0),
            (TypeKind::Str, 0, 0, 0),
            (TypeKind::Int, 0, 8, 0),
            (TypeKind::Int, 0, 16, 0),
            (TypeKind::Int, 0, 32, 0),
            (TypeKind::Int, 0, 64, 0),
            (TypeKind::Int, 1, 8, 0),
            (TypeKind::Int, 1, 16, 0),
            (TypeKind::Int, 1, 32, 0),
            (TypeKind::Int, 1, 64, 0),
            (TypeKind::Int, 0, 0, 0),
            (TypeKind::Int, 1, 0, 0),
            (TypeKind::Float, 32, 0, 0),
            (TypeKind::Float, 64, 0, 0),
            (TypeKind::UntypedInt, 0, 0, 0),
            (TypeKind::UntypedFloat, 0, 0, 0),
        ];
        for (kind, data_first, data_second, data_third) in builtins {
            self.rows.push(TypeRow {
                kind,
                data_first,
                data_second,
                data_third,
            });
        }
    }

    /// Number of interned type rows in this pool.
    #[inline]
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    /// Returns `true` when this pool contains zero rows.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// Returns the [`TypeRow`] for `type_id`, or `None` if out of range.
    #[inline]
    pub fn row(&self, type_id: TypeId) -> Option<TypeRow> {
        self.rows.get(type_id.zero_based_index()).copied()
    }

    /// Returns the [`TypeKind`] for `type_id`, or `None` if out of range.
    #[inline]
    pub fn kind(&self, type_id: TypeId) -> Option<TypeKind> {
        self.row(type_id).map(|row| row.kind)
    }

    /// Returns the contiguous argument slice at `(start_offset, element_count)`, or empty if invalid.
    #[inline]
    pub fn arguments_slice(&self, start_offset: u32, element_count: u32) -> &[u32] {
        let start = start_offset as usize;
        let Some(end) = start.checked_add(element_count as usize) else {
            return &[];
        };
        self.arguments.get(start..end).unwrap_or(&[])
    }

    /// Appends a single raw argument ID to [`Self::arguments`] and returns its offset.
    pub fn append_argument(&mut self, argument_id: u32) -> u32 {
        let offset = u32::try_from(self.arguments.len()).expect("type argument pool exceeds u32");
        self.arguments.push(argument_id);
        offset
    }

    /// Appends a slice of raw argument IDs to [`Self::arguments`] and returns `(start_offset, count)`.
    pub fn append_arguments(&mut self, argument_ids: &[u32]) -> (u32, u32) {
        let start_offset =
            u32::try_from(self.arguments.len()).expect("type argument pool exceeds u32");
        let element_count =
            u32::try_from(argument_ids.len()).expect("type argument count exceeds u32");
        self.arguments.extend_from_slice(argument_ids);
        (start_offset, element_count)
    }

    fn same_argument_span(
        &self,
        first_offset: u32,
        second_offset: u32,
        element_count: u32,
    ) -> bool {
        let first_slice = self.arguments_slice(first_offset, element_count);
        let second_slice = self.arguments_slice(second_offset, element_count);
        first_slice.len() == element_count as usize && first_slice == second_slice
    }

    fn row_matches(
        &self,
        existing: TypeRow,
        kind: TypeKind,
        data_first: u32,
        data_second: u32,
        data_third: u32,
    ) -> bool {
        if existing.kind != kind {
            return false;
        }
        match kind {
            TypeKind::Machine => {
                existing.data_third == data_third
                    && existing.data_second == data_second
                    && self.same_argument_span(existing.data_first, data_first, data_second)
            }
            TypeKind::GenericInstance => {
                existing.data_first == data_first
                    && existing.data_third == data_third
                    && self.same_argument_span(existing.data_second, data_second, data_third)
            }
            TypeKind::Tuple => {
                existing.data_second == data_second
                    && self.same_argument_span(existing.data_first, data_first, data_second)
            }
            _ => {
                existing.data_first == data_first
                    && existing.data_second == data_second
                    && existing.data_third == data_third
            }
        }
    }

    fn hash_row_parts(
        &self,
        kind: TypeKind,
        data_first: u32,
        data_second: u32,
        data_third: u32,
    ) -> u64 {
        let base = mix_type_hash(u64::from(kind as u8));
        match kind {
            TypeKind::Machine => {
                let acc =
                    mix_type_hash(base ^ (((data_third as u64) << 32) | u64::from(data_second)));
                hash_type_words(acc, self.arguments_slice(data_first, data_second))
            }
            TypeKind::GenericInstance => {
                let acc =
                    mix_type_hash(base ^ (((data_first as u64) << 32) | u64::from(data_third)));
                hash_type_words(acc, self.arguments_slice(data_second, data_third))
            }
            TypeKind::Tuple => {
                let acc = mix_type_hash(base ^ u64::from(data_second));
                hash_type_words(acc, self.arguments_slice(data_first, data_second))
            }
            _ => mix_type_hash(
                base ^ (((data_first as u64) << 32) | u64::from(data_second))
                    ^ (u64::from(data_third).rotate_left(17)),
            ),
        }
    }

    fn rebuild_intern_index(&mut self, min_capacity: usize) {
        let capacity = min_capacity
            .max(self.rows.len().saturating_mul(2))
            .next_power_of_two()
            .max(64);
        let mask = capacity - 1;
        let mut buckets = vec![0u32; capacity];
        let mut hashes = Vec::with_capacity(self.rows.len());
        for (slot_index, &row) in self.rows.iter().enumerate() {
            let hash =
                self.hash_row_parts(row.kind, row.data_first, row.data_second, row.data_third);
            hashes.push(hash);
            let mut bucket = (hash as usize) & mask;
            while buckets[bucket] != 0 {
                bucket = (bucket + 1) & mask;
            }
            buckets[bucket] = (slot_index as u32) + 1;
        }
        self.intern_index = TypeRowIndex {
            buckets,
            hashes,
            indexed_rows: self.rows.len(),
        };
    }

    /// Interns a canonical [`TypeRow`], returning an existing [`TypeId`] when structurally equal.
    pub fn intern(
        &mut self,
        kind: TypeKind,
        data_first: u32,
        data_second: u32,
        data_third: u32,
    ) -> TypeId {
        if self.intern_index.indexed_rows != self.rows.len()
            || self.intern_index.buckets.is_empty()
            || (self.rows.len() + 1) * 10 >= self.intern_index.buckets.len() * 7
        {
            let target_cap = self
                .intern_index
                .buckets
                .len()
                .saturating_mul(2)
                .max(self.rows.len().saturating_mul(2))
                .max(64);
            self.rebuild_intern_index(target_cap);
        }
        let hash = self.hash_row_parts(kind, data_first, data_second, data_third);
        let mask = self.intern_index.buckets.len() - 1;
        let mut bucket = (hash as usize) & mask;
        loop {
            let entry_id = self.intern_index.buckets[bucket];
            if entry_id == 0 {
                let slot_index = self.rows.len();
                self.rows.push(TypeRow {
                    kind,
                    data_first,
                    data_second,
                    data_third,
                });
                self.intern_index.hashes.push(hash);
                self.intern_index.indexed_rows = self.rows.len();
                self.intern_index.buckets[bucket] = (slot_index as u32) + 1;
                return TypeId::from_zero_based(slot_index);
            }
            let slot_index = (entry_id - 1) as usize;
            if self.intern_index.hashes[slot_index] == hash
                && self.row_matches(
                    self.rows[slot_index],
                    kind,
                    data_first,
                    data_second,
                    data_third,
                )
            {
                return TypeId::from_zero_based(slot_index);
            }
            bucket = (bucket + 1) & mask;
        }
    }

    /// Interns a reference type (`@T` or `@mutable T`).
    pub fn intern_reference(&mut self, referent: TypeId, access: u32) -> TypeId {
        self.intern(TypeKind::Reference, referent.raw(), access, 0)
    }

    /// Interns a slice type (`[T]`).
    pub fn intern_slice(&mut self, element: TypeId) -> TypeId {
        self.intern(TypeKind::Slice, element.raw(), 0, 0)
    }

    fn rebuild_extent_index(&mut self, min_capacity: usize) {
        let capacity = min_capacity
            .max(self.array_extents.len().saturating_mul(2))
            .next_power_of_two()
            .max(32);
        let mask = capacity - 1;
        let mut buckets = vec![0u32; capacity];
        let mut hashes = Vec::with_capacity(self.array_extents.len());
        for (slot_index, &extent) in self.array_extents.iter().enumerate() {
            let hash = hash_array_extent(extent);
            hashes.push(hash);
            let mut bucket = (hash as usize) & mask;
            while buckets[bucket] != 0 {
                bucket = (bucket + 1) & mask;
            }
            buckets[bucket] = u32::try_from(slot_index)
                .ok()
                .and_then(|value| value.checked_add(1))
                .expect("array extent id exceeds u32");
        }
        self.extent_index = ArrayExtentIndex {
            buckets,
            hashes,
            indexed_extents: self.array_extents.len(),
        };
    }

    /// Interns a fixed-size array type (`[T; N]`), returning `None` if `extent` is [`FixedArrayExtent::Missing`].
    pub fn intern_array(&mut self, element: TypeId, extent: FixedArrayExtent) -> Option<TypeId> {
        if matches!(extent, FixedArrayExtent::Missing) {
            return None;
        }
        if self.extent_index.indexed_extents != self.array_extents.len()
            || self.extent_index.buckets.is_empty()
            || (self.array_extents.len() + 1) * 10 >= self.extent_index.buckets.len() * 7
        {
            let target_cap = self
                .extent_index
                .buckets
                .len()
                .saturating_mul(2)
                .max(self.array_extents.len().saturating_mul(2))
                .max(32);
            self.rebuild_extent_index(target_cap);
        }
        let hash = hash_array_extent(extent);
        let mask = self.extent_index.buckets.len() - 1;
        let mut bucket = (hash as usize) & mask;
        let extent_id = loop {
            let raw = self.extent_index.buckets[bucket];
            if raw == 0 {
                let next_index = self.array_extents.len();
                let new_id = u32::try_from(next_index)
                    .ok()
                    .and_then(|value| value.checked_add(1))
                    .expect("array extent id exceeds u32");
                self.array_extents.push(extent);
                self.extent_index.hashes.push(hash);
                self.extent_index.buckets[bucket] = new_id;
                self.extent_index.indexed_extents = self.array_extents.len();
                break new_id;
            }
            let slot_index = (raw - 1) as usize;
            if self.extent_index.hashes[slot_index] == hash
                && self.array_extents[slot_index] == extent
            {
                break raw;
            }
            bucket = (bucket + 1) & mask;
        };
        Some(self.intern(TypeKind::Array, element.raw(), extent_id, 0))
    }

    /// Returns the [`FixedArrayExtent`] of an array [`TypeId`], or [`FixedArrayExtent::Missing`].
    pub fn array_extent(&self, array_type: TypeId) -> FixedArrayExtent {
        let Some(row) = self.row(array_type) else {
            return FixedArrayExtent::Missing;
        };
        if row.kind != TypeKind::Array || row.data_second == 0 {
            return FixedArrayExtent::Missing;
        }
        self.array_extents
            .get((row.data_second - 1) as usize)
            .copied()
            .unwrap_or(FixedArrayExtent::Missing)
    }

    /// Interns a nominal `data` declaration type by its 1-based symbol ID.
    pub fn intern_data(&mut self, symbol_id: u32) -> TypeId {
        self.intern(TypeKind::Data, symbol_id, 0, 0)
    }

    /// Interns a tuple type from its element [`TypeId`] slice.
    pub fn intern_tuple(&mut self, elements: &[TypeId]) -> TypeId {
        let start_offset =
            u32::try_from(self.arguments.len()).expect("type argument pool exceeds u32");
        let element_count = u32::try_from(elements.len()).expect("tuple arity exceeds u32");
        self.arguments.extend(elements.iter().map(|ty| ty.raw()));
        let interned = self.intern(TypeKind::Tuple, start_offset, element_count, 0);
        // Reclaim newly appended arguments if an identical tuple already existed earlier.
        if let Some(row) = self.row(interned)
            && row.data_first != start_offset
        {
            self.arguments.truncate(start_offset as usize);
        }
        interned
    }

    /// Interns a generic type application (`Owner<Arg0, Arg1, ...>`).
    pub fn intern_generic_instance(
        &mut self,
        owner_symbol_id: u32,
        type_arguments: &[u32],
    ) -> TypeId {
        let (start_offset, argument_count) = self.append_arguments(type_arguments);
        let interned = self.intern(
            TypeKind::GenericInstance,
            owner_symbol_id,
            start_offset,
            argument_count,
        );
        if let Some(row) = self.row(interned)
            && row.data_second != start_offset
        {
            self.arguments.truncate(start_offset as usize);
        }
        interned
    }

    /// Interns a machine signature type `(Param0, Param1, ...) -> ReturnType`.
    pub fn intern_machine(&mut self, parameter_types: &[TypeId], return_type: TypeId) -> TypeId {
        let start_offset =
            u32::try_from(self.arguments.len()).expect("type argument pool exceeds u32");
        let parameter_count =
            u32::try_from(parameter_types.len()).expect("machine parameter count exceeds u32");
        self.arguments
            .extend(parameter_types.iter().map(|ty| ty.raw()));
        let interned = self.intern(
            TypeKind::Machine,
            start_offset,
            parameter_count,
            return_type.raw(),
        );
        if let Some(row) = self.row(interned)
            && row.data_first != start_offset
        {
            self.arguments.truncate(start_offset as usize);
        }
        interned
    }

    /// Interns a `u64` const-integer static argument.
    pub fn intern_const_u64(&mut self, value: u64) -> TypeId {
        let low_bits = (value & u64::from(u32::MAX)) as u32;
        let high_bits = (value >> 32) as u32;
        self.intern(
            TypeKind::ConstInteger,
            TypeId::U64.raw(),
            low_bits,
            high_bits,
        )
    }

    /// Extracts the literal `u64` value from a `u64` [`TypeKind::ConstInteger`] row.
    pub fn const_u64_value(&self, type_id: TypeId) -> Option<u64> {
        let row = self.row(type_id)?;
        if row.kind != TypeKind::ConstInteger || row.data_first != TypeId::U64.raw() {
            return None;
        }
        Some(u64::from(row.data_second) | (u64::from(row.data_third) << 32))
    }

    /// Returns `true` when `type_id` is a fixed integer or untyped integer literal type.
    #[inline]
    pub fn is_integer(&self, type_id: TypeId) -> bool {
        matches!(
            self.kind(type_id),
            Some(TypeKind::Int | TypeKind::UntypedInt)
        )
    }

    /// Returns `true` when `type_id` is a fixed float or untyped float literal type.
    #[inline]
    pub fn is_float(&self, type_id: TypeId) -> bool {
        matches!(
            self.kind(type_id),
            Some(TypeKind::Float | TypeKind::UntypedFloat)
        )
    }

    /// Returns `true` when `type_id` is numeric (integer or floating-point).
    #[inline]
    pub fn is_numeric(&self, type_id: TypeId) -> bool {
        self.is_integer(type_id) || self.is_float(type_id)
    }

    /// Peels outer [`TypeKind::Reference`] layers with a bounded step budget.
    pub fn peel_references(&self, mut current: TypeId) -> TypeId {
        let max_steps = self.rows.len();
        for _ in 0..max_steps {
            let Some(row) = self.row(current) else {
                break;
            };
            if row.kind != TypeKind::Reference {
                break;
            }
            let Some(inner) = TypeId::new(row.data_first) else {
                break;
            };
            current = inner;
        }
        current
    }

    /// Returns `true` when `actual` is directly compatible with `expected` (including `Never`
    /// and untyped numeric literal materialization).
    pub fn types_compatible(&self, expected: TypeId, actual: TypeId) -> bool {
        if expected == actual || actual == TypeId::NEVER || expected == TypeId::NEVER {
            return true;
        }
        matches!(
            (self.kind(expected), self.kind(actual)),
            (Some(TypeKind::Int), Some(TypeKind::UntypedInt))
                | (Some(TypeKind::UntypedInt), Some(TypeKind::Int))
                | (Some(TypeKind::Float), Some(TypeKind::UntypedFloat))
                | (Some(TypeKind::UntypedFloat), Some(TypeKind::Float))
        )
    }

    /// Unifies two types, preferring concrete types over `Never` and untyped literals.
    pub fn unify_types(&self, first: TypeId, second: TypeId) -> Option<TypeId> {
        if first == second {
            return Some(first);
        }
        if first == TypeId::NEVER {
            return Some(second);
        }
        if second == TypeId::NEVER {
            return Some(first);
        }
        match (self.kind(first), self.kind(second)) {
            (Some(TypeKind::UntypedInt), Some(TypeKind::Int))
            | (Some(TypeKind::UntypedFloat), Some(TypeKind::Float)) => Some(second),
            (Some(TypeKind::Int), Some(TypeKind::UntypedInt))
            | (Some(TypeKind::Float), Some(TypeKind::UntypedFloat)) => Some(first),
            _ => None,
        }
    }
}

/// Coercion kind applied to an expression without mutating the frozen syntax tree.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
#[repr(u8)]
pub enum CoercionKind {
    UntypedIntMaterialize = 1,
    UntypedFloatMaterialize = 2,
    MutableToSharedReference = 3,
    ArrayToSlice = 4,
    NeverToExpected = 5,
    DomainCarrier = 6,
}

/// Sparse coercion entry keyed by dense expression slot (`0..expression_count`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct CoercionEntry {
    pub expression_slot: u32,
    pub kind: CoercionKind,
    pub source_type: TypeId,
    pub target_type: TypeId,
}

/// Sparse member-field binding keyed by dense expression slot (`0..expression_count`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct MemberFieldEntry {
    pub expression_slot: u32,
    pub field_symbol: u32,
}

/// Sparse overloaded call-target resolution keyed by dense expression slot (`0..expression_count`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct CallTargetEntry {
    pub expression_slot: u32,
    pub target_symbol: u32,
}

/// Sparse instantiated field type keyed by `(receiver_type, field_symbol)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct FieldApplicationEntry {
    pub receiver_type: TypeId,
    pub field_symbol: u32,
    pub field_type: TypeId,
}

/// Fail-closed Stage 03 typing refusal kinds (mirrors `TYPE_REFUSAL_*` in `typed_syntax_side_table.omg`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
#[repr(u8)]
pub enum TypeRefusalKind {
    TypeMismatch = 1,
    ArityMismatch = 2,
    UnknownField = 3,
    NotCallable = 4,
    NotIndexable = 5,
    InvalidOperator = 6,
    NonBoolCondition = 7,
    AliasCycle = 8,
    UnresolvedSymbol = 9,
    Capacity = 10,
    InvalidHandle = 11,
    MissingAnnotation = 12,
    InvalidCast = 13,
    AuthoredAssembly = 14,
    DomainCarrier = 15,
    DomainAmbiguous = 16,
    UndeclaredType = 17,
    InvalidAtomicOrdering = 18,
    NonExhaustive = 19,
    PatternMismatch = 20,
    ContractMismatch = 21,
    BorrowTarget = 22,
    PackageField = 23,
    PackageOpening = 24,
    PackageEscape = 25,
    UnsupportedMathematics = 27,
    InvalidArrayExtent = 28,
    InvalidLifetimeArgument = 29,
}

/// Structured Stage 03 typing refusal anchored to an authored source span.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TypeRefusal {
    pub kind: TypeRefusalKind,
    pub span: SourceSpan,
    pub expected_type: Option<TypeId>,
    pub found_type: Option<TypeId>,
}

/// ZII-safe Stage 03 typing work metrics (mirrors `TypedMetrics` in `typed_syntax_side_table.omg`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TypedMetrics {
    pub lowered_type_refs: u32,
    pub typed_expressions: u32,
    pub local_bindings_indexed: u32,
    pub lowered_expressions_indexed: u32,
    pub domain_checks: u32,
    pub exhaustiveness_checks: u32,
    pub pattern_checks: u32,
    pub callable_contract_checks: u32,
    pub atomic_checks: u32,
    pub package_safety_checks: u32,
    pub borrow_checks: u32,
}

/// Dense arena slot counts used to pre-size a [`TypedSideTable`] in O(1) without
/// importing `syntax-trees`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TypedSideTableCounts {
    pub expression_count: usize,
    pub type_reference_count: usize,
    pub item_count: usize,
    pub statement_count: usize,
    pub symbol_count: usize,
}

#[derive(Debug, Clone, Default)]
struct SparseKeyIndex {
    buckets: Vec<u32>,
    indexed_len: usize,
}

#[inline]
fn hash_sparse_key(key: u64) -> usize {
    mix_type_hash(key) as usize
}

#[inline]
fn field_application_key(receiver_type: TypeId, field_symbol: u32) -> u64 {
    (u64::from(receiver_type.raw()) << 32) | u64::from(field_symbol)
}

impl SparseKeyIndex {
    fn rebuild<T>(&mut self, entries: &[T], min_capacity: usize, key_of: impl Fn(&T) -> u64) {
        let capacity = min_capacity
            .max(entries.len().saturating_mul(2))
            .next_power_of_two()
            .max(32);
        let mask = capacity - 1;
        let mut buckets = vec![0u32; capacity];
        for (slot_index, entry) in entries.iter().enumerate() {
            let mut bucket = hash_sparse_key(key_of(entry)) & mask;
            while buckets[bucket] != 0 {
                bucket = (bucket + 1) & mask;
            }
            buckets[bucket] = u32::try_from(slot_index)
                .ok()
                .and_then(|value| value.checked_add(1))
                .expect("sparse side-table entry count exceeds u32");
        }
        self.buckets = buckets;
        self.indexed_len = entries.len();
    }

    #[inline]
    fn find<T>(&self, entries: &[T], key: u64, key_of: impl Fn(&T) -> u64) -> Option<usize> {
        if entries.is_empty() {
            return None;
        }
        if self.indexed_len == entries.len() && !self.buckets.is_empty() {
            let mask = self.buckets.len() - 1;
            let mut bucket = hash_sparse_key(key) & mask;
            loop {
                let raw = self.buckets[bucket];
                if raw == 0 {
                    return None;
                }
                let slot_index = (raw - 1) as usize;
                if let Some(entry) = entries.get(slot_index)
                    && key_of(entry) == key
                {
                    return Some(slot_index);
                }
                bucket = (bucket + 1) & mask;
            }
        }
        entries.iter().position(|entry| key_of(entry) == key)
    }

    fn upsert<T>(&mut self, entries: &mut Vec<T>, entry: T, key_of: impl Fn(&T) -> u64) {
        let key = key_of(&entry);
        if self.indexed_len != entries.len()
            || self.buckets.is_empty()
            || (entries.len() + 1) * 10 >= self.buckets.len() * 7
        {
            let target_cap = self
                .buckets
                .len()
                .saturating_mul(2)
                .max(entries.len().saturating_mul(2))
                .max(32);
            self.rebuild(entries, target_cap, &key_of);
        }
        let mask = self.buckets.len() - 1;
        let mut bucket = hash_sparse_key(key) & mask;
        loop {
            let raw = self.buckets[bucket];
            if raw == 0 {
                let slot_index = entries.len();
                let encoded = u32::try_from(slot_index)
                    .ok()
                    .and_then(|value| value.checked_add(1))
                    .expect("sparse side-table entry count exceeds u32");
                entries.push(entry);
                self.buckets[bucket] = encoded;
                self.indexed_len = entries.len();
                return;
            }
            let slot_index = (raw - 1) as usize;
            if key_of(&entries[slot_index]) == key {
                entries[slot_index] = entry;
                return;
            }
            bucket = (bucket + 1) & mask;
        }
    }
}

/// Additive Stage 03 typed side-table indexed by pure dense `u32` slots (`0 = NONE`).
///
/// Dense per-slot type bindings (`expr_types`, `type_ref_types`, `item_types`, `local_types`,
/// `symbol_types`) use [`DenseU32Table`] pre-sized from [`TypedSideTableCounts`]. Sparse
/// typing records (`coercions`, `member_fields`, `call_targets`, `field_applications`) are
/// stored in flat vectors indexed by open-addressed `u32` bucket tables for O(1) lookup and
/// insertion with zero `HashMap`/`BTreeMap` overhead.
#[derive(Debug, Clone, Default, record_storage::Record)]
pub struct TypedSideTable {
    pub type_pool: TypePool,
    pub expr_types: DenseU32Table,
    pub type_ref_types: DenseU32Table,
    pub item_types: DenseU32Table,
    pub local_types: DenseU32Table,
    pub symbol_types: DenseU32Table,
    pub sym_storage_usage: Vec<u8>,
    pub expr_meaning_kinds: Vec<u8>,
    pub expr_result_routes: Vec<u8>,
    pub coercions: Vec<CoercionEntry>,
    pub member_fields: Vec<MemberFieldEntry>,
    pub call_targets: Vec<CallTargetEntry>,
    pub field_applications: Vec<FieldApplicationEntry>,
    pub type_refusals: Vec<TypeRefusal>,
    pub metrics: TypedMetrics,
    #[record(skip)]
    coercion_index: SparseKeyIndex,
    #[record(skip)]
    member_field_index: SparseKeyIndex,
    #[record(skip)]
    call_target_index: SparseKeyIndex,
    #[record(skip)]
    field_application_index: SparseKeyIndex,
}

impl PartialEq for TypedSideTable {
    fn eq(&self, other: &Self) -> bool {
        self.type_pool == other.type_pool
            && self.expr_types == other.expr_types
            && self.type_ref_types == other.type_ref_types
            && self.item_types == other.item_types
            && self.local_types == other.local_types
            && self.symbol_types == other.symbol_types
            && self.sym_storage_usage == other.sym_storage_usage
            && self.expr_meaning_kinds == other.expr_meaning_kinds
            && self.expr_result_routes == other.expr_result_routes
            && self.coercions == other.coercions
            && self.member_fields == other.member_fields
            && self.call_targets == other.call_targets
            && self.field_applications == other.field_applications
            && self.type_refusals == other.type_refusals
            && self.metrics == other.metrics
    }
}

impl Eq for TypedSideTable {}

impl TypedSideTable {
    /// Pre-sizes all dense sentinel tables in O(1) from arena slot counts and pre-seeds
    /// canonical builtin types (`1..=18`) in [`Self::type_pool`].
    pub fn from_counts(counts: TypedSideTableCounts) -> Self {
        Self {
            type_pool: TypePool::new(),
            expr_types: DenseU32Table::new(counts.expression_count),
            type_ref_types: DenseU32Table::new(counts.type_reference_count),
            item_types: DenseU32Table::new(counts.item_count),
            local_types: DenseU32Table::new(counts.statement_count),
            symbol_types: DenseU32Table::new(counts.symbol_count),
            sym_storage_usage: vec![0; counts.symbol_count],
            expr_meaning_kinds: vec![0; counts.expression_count],
            expr_result_routes: vec![0; counts.expression_count],
            coercions: Vec::new(),
            member_fields: Vec::new(),
            call_targets: Vec::new(),
            field_applications: Vec::new(),
            type_refusals: Vec::new(),
            metrics: TypedMetrics::default(),
            coercion_index: SparseKeyIndex::default(),
            member_field_index: SparseKeyIndex::default(),
            call_target_index: SparseKeyIndex::default(),
            field_application_index: SparseKeyIndex::default(),
        }
    }

    /// Returns `true` when no typing refusals have been recorded.
    #[inline]
    pub fn is_ok(&self) -> bool {
        self.type_refusals.is_empty()
    }

    /// Binds dense `expression_slot` to `type_id` in `expr_types`.
    #[inline]
    pub fn bind_expression_type(&mut self, expression_slot: u32, type_id: TypeId) -> bool {
        self.expr_types.set_type(expression_slot, type_id)
    }

    /// Looks up the [`TypeId`] bound to `expression_slot`, or `None` if unbound/out of range.
    #[inline]
    pub fn expression_type(&self, expression_slot: u32) -> Option<TypeId> {
        self.expr_types.get_type(expression_slot)
    }

    /// Binds dense `type_reference_slot` to `type_id` in `type_ref_types`.
    #[inline]
    pub fn bind_type_reference_type(&mut self, type_reference_slot: u32, type_id: TypeId) -> bool {
        self.type_ref_types.set_type(type_reference_slot, type_id)
    }

    /// Looks up the [`TypeId`] bound to `type_reference_slot`, or `None` if unbound/out of range.
    #[inline]
    pub fn type_reference_type(&self, type_reference_slot: u32) -> Option<TypeId> {
        self.type_ref_types.get_type(type_reference_slot)
    }

    /// Binds dense `item_slot` to `type_id` in `item_types`.
    #[inline]
    pub fn bind_item_type(&mut self, item_slot: u32, type_id: TypeId) -> bool {
        self.item_types.set_type(item_slot, type_id)
    }

    /// Looks up the [`TypeId`] bound to `item_slot`, or `None` if unbound/out of range.
    #[inline]
    pub fn item_type(&self, item_slot: u32) -> Option<TypeId> {
        self.item_types.get_type(item_slot)
    }

    /// Binds dense local-binding `statement_slot` to `type_id` in `local_types`.
    #[inline]
    pub fn bind_local_type(&mut self, statement_slot: u32, type_id: TypeId) -> bool {
        self.local_types.set_type(statement_slot, type_id)
    }

    /// Looks up the [`TypeId`] bound to local-binding `statement_slot`, or `None` if unbound/out of range.
    #[inline]
    pub fn local_type(&self, statement_slot: u32) -> Option<TypeId> {
        self.local_types.get_type(statement_slot)
    }

    /// Binds 0-based `symbol_slot` to `type_id` in `symbol_types`.
    #[inline]
    pub fn bind_symbol_type(&mut self, symbol_slot: u32, type_id: TypeId) -> bool {
        self.symbol_types.set_type(symbol_slot, type_id)
    }

    /// Looks up the [`TypeId`] bound to 0-based `symbol_slot`, or `None` if unbound/out of range.
    #[inline]
    pub fn symbol_type(&self, symbol_slot: u32) -> Option<TypeId> {
        self.symbol_types.get_type(symbol_slot)
    }

    /// Records or updates a sparse [`CoercionEntry`] keyed by `expression_slot` in O(1) amortized time.
    pub fn record_coercion(&mut self, entry: CoercionEntry) {
        self.coercion_index
            .upsert(&mut self.coercions, entry, |row| {
                u64::from(row.expression_slot)
            });
    }

    /// Looks up the [`CoercionEntry`] for `expression_slot` in O(1).
    #[inline]
    pub fn coercion_for_expression(&self, expression_slot: u32) -> Option<CoercionEntry> {
        let position =
            self.coercion_index
                .find(&self.coercions, u64::from(expression_slot), |row| {
                    u64::from(row.expression_slot)
                })?;
        Some(self.coercions[position])
    }

    /// Records or updates a sparse member-field binding keyed by `expression_slot` in O(1) amortized time.
    pub fn record_member_field(&mut self, expression_slot: u32, field_symbol: u32) {
        let entry = MemberFieldEntry {
            expression_slot,
            field_symbol,
        };
        self.member_field_index
            .upsert(&mut self.member_fields, entry, |row| {
                u64::from(row.expression_slot)
            });
    }

    /// Looks up the resolved field symbol for member-access `expression_slot` in O(1).
    #[inline]
    pub fn member_field_for_expression(&self, expression_slot: u32) -> Option<u32> {
        let position = self.member_field_index.find(
            &self.member_fields,
            u64::from(expression_slot),
            |row| u64::from(row.expression_slot),
        )?;
        Some(self.member_fields[position].field_symbol)
    }

    /// Records or updates a sparse overloaded call target keyed by `expression_slot` in O(1) amortized time.
    pub fn record_call_target(&mut self, expression_slot: u32, target_symbol: u32) {
        let entry = CallTargetEntry {
            expression_slot,
            target_symbol,
        };
        self.call_target_index
            .upsert(&mut self.call_targets, entry, |row| {
                u64::from(row.expression_slot)
            });
    }

    /// Looks up the resolved call target symbol for `expression_slot` in O(1).
    #[inline]
    pub fn call_target_for_expression(&self, expression_slot: u32) -> Option<u32> {
        let position =
            self.call_target_index
                .find(&self.call_targets, u64::from(expression_slot), |row| {
                    u64::from(row.expression_slot)
                })?;
        Some(self.call_targets[position].target_symbol)
    }

    /// Records or updates an instantiated field type keyed by `(receiver_type, field_symbol)` in O(1) amortized time.
    pub fn record_field_application(&mut self, entry: FieldApplicationEntry) {
        self.field_application_index
            .upsert(&mut self.field_applications, entry, |row| {
                field_application_key(row.receiver_type, row.field_symbol)
            });
    }

    /// Looks up the instantiated field [`TypeId`] for `(receiver_type, field_symbol)` in O(1).
    #[inline]
    pub fn applied_field_type(&self, receiver_type: TypeId, field_symbol: u32) -> Option<TypeId> {
        let key = field_application_key(receiver_type, field_symbol);
        let position = self
            .field_application_index
            .find(&self.field_applications, key, |row| {
                field_application_key(row.receiver_type, row.field_symbol)
            })?;
        Some(self.field_applications[position].field_type)
    }

    /// Appends a fail-closed typing refusal.
    pub fn record_refusal(&mut self, refusal: TypeRefusal) {
        self.type_refusals.push(refusal);
    }

    /// Returns all recorded typing refusals in insertion order.
    #[inline]
    pub fn refusals(&self) -> &[TypeRefusal] {
        &self.type_refusals
    }
}

#[cfg(test)]
mod intern_index_tests {
    use super::*;

    #[test]
    fn type_pool_intern_index_deduplicates_across_rehashes_and_arg_slices() {
        let mut pool = TypePool::new();
        assert_eq!(pool.intern(TypeKind::Bool, 0, 0, 0), TypeId::BOOL);
        assert_eq!(pool.intern(TypeKind::Int, 0, 64, 0), TypeId::U64);

        let mut data_ids = Vec::new();
        for sym in 1..=150u32 {
            let id = pool.intern_data(sym);
            assert_eq!(pool.intern_data(sym), id);
            data_ids.push(id);
        }
        for (i, &id) in data_ids.iter().enumerate() {
            assert_eq!(pool.intern_data((i as u32) + 1), id);
        }

        let tuple_a = pool.intern_tuple(&[TypeId::U64, data_ids[0], TypeId::BOOL]);
        let arg_len_after_first = pool.arguments.len();
        let tuple_b = pool.intern_tuple(&[TypeId::U64, data_ids[0], TypeId::BOOL]);
        assert_eq!(tuple_a, tuple_b);
        assert_eq!(pool.arguments.len(), arg_len_after_first);

        let machine_a = pool.intern_machine(&[data_ids[1], TypeId::U32], TypeId::U64);
        let machine_b = pool.intern_machine(&[data_ids[1], TypeId::U32], TypeId::U64);
        assert_eq!(machine_a, machine_b);

        let gen_a = pool.intern_generic_instance(42, &[TypeId::U64.raw(), data_ids[2].raw()]);
        let gen_b = pool.intern_generic_instance(42, &[TypeId::U64.raw(), data_ids[2].raw()]);
        assert_eq!(gen_a, gen_b);

        // A freshly constructed pool with copied rows rebuilds its index transparently.
        let mut rebuilt = TypePool {
            rows: pool.rows.clone(),
            arguments: pool.arguments.clone(),
            array_extents: pool.array_extents.clone(),
            intern_index: TypeRowIndex::default(),
            extent_index: ArrayExtentIndex::default(),
        };
        assert_eq!(rebuilt, pool);
        assert_eq!(rebuilt.intern_data(42), data_ids[41]);
        assert_eq!(
            rebuilt.intern_machine(&[data_ids[1], TypeId::U32], TypeId::U64),
            machine_a
        );
    }

    #[test]
    fn type_pool_array_extent_index_deduplicates_across_rehashes_and_rebuild() {
        let mut pool = TypePool::new();
        assert_eq!(
            pool.intern_array(TypeId::U8, FixedArrayExtent::Missing),
            None
        );

        let mut literal_ids = Vec::new();
        for len in 1..=96u64 {
            let id = pool
                .intern_array(TypeId::U8, FixedArrayExtent::Literal(len))
                .expect("literal array extent should intern");
            assert_eq!(
                pool.intern_array(TypeId::U8, FixedArrayExtent::Literal(len)),
                Some(id)
            );
            literal_ids.push(id);
        }
        assert_eq!(pool.array_extents.len(), 96);

        let const_id = pool
            .intern_array(
                TypeId::U32,
                FixedArrayExtent::ConstParameter { symbol_slot: 17 },
            )
            .unwrap();
        let expr_id = pool
            .intern_array(
                TypeId::U64,
                FixedArrayExtent::Expression {
                    module_slot: 3,
                    type_reference_slot: 9,
                },
            )
            .unwrap();
        assert_eq!(pool.array_extents.len(), 98);
        assert_eq!(
            pool.intern_array(
                TypeId::U32,
                FixedArrayExtent::ConstParameter { symbol_slot: 17 },
            ),
            Some(const_id)
        );
        assert_eq!(
            pool.intern_array(
                TypeId::U64,
                FixedArrayExtent::Expression {
                    module_slot: 3,
                    type_reference_slot: 9,
                },
            ),
            Some(expr_id)
        );

        // Freshly decoded pool with empty extent_index rebuilds cleanly on next intern_array.
        let mut decoded = TypePool {
            rows: pool.rows.clone(),
            arguments: pool.arguments.clone(),
            array_extents: pool.array_extents.clone(),
            intern_index: TypeRowIndex::default(),
            extent_index: ArrayExtentIndex::default(),
        };
        assert_eq!(
            decoded.intern_array(TypeId::U8, FixedArrayExtent::Literal(42)),
            Some(literal_ids[41])
        );
        assert_eq!(
            decoded.intern_array(
                TypeId::U64,
                FixedArrayExtent::Expression {
                    module_slot: 3,
                    type_reference_slot: 9,
                },
            ),
            Some(expr_id)
        );
        assert_eq!(decoded.array_extents.len(), 98);
    }

    #[test]
    fn sparse_side_table_indices_rehash_overwrite_and_fallback_on_external_mutation() {
        let mut table = TypedSideTable::default();
        for idx in (0..120u32).rev() {
            table.record_coercion(CoercionEntry {
                expression_slot: idx,
                kind: CoercionKind::UntypedIntMaterialize,
                source_type: TypeId::UNTYPED_INT,
                target_type: TypeId::U64,
            });
            table.record_member_field(idx, idx + 100);
            table.record_call_target(idx, idx + 200);
            table.record_field_application(FieldApplicationEntry {
                receiver_type: TypeId::U64,
                field_symbol: idx + 1,
                field_type: TypeId::U32,
            });
        }
        assert_eq!(table.coercions.len(), 120);
        assert_eq!(table.member_fields.len(), 120);
        assert_eq!(table.call_targets.len(), 120);
        assert_eq!(table.field_applications.len(), 120);

        // Overwrite existing entries without growing vectors.
        table.record_field_application(FieldApplicationEntry {
            receiver_type: TypeId::U64,
            field_symbol: 42,
            field_type: TypeId::BOOL,
        });
        assert_eq!(table.field_applications.len(), 120);
        assert_eq!(
            table.applied_field_type(TypeId::U64, 42),
            Some(TypeId::BOOL)
        );
        assert_eq!(table.applied_field_type(TypeId::U64, 7), Some(TypeId::U32));
        assert_eq!(table.applied_field_type(TypeId::U64, 999), None);
        assert_eq!(table.member_field_for_expression(55), Some(155));
        assert_eq!(table.call_target_for_expression(55), Some(255));
        assert_eq!(
            table.coercion_for_expression(55).map(|c| c.target_type),
            Some(TypeId::U64)
        );

        // External mutation falls back cleanly on lookup and self-heals on next upsert.
        table.field_applications.push(FieldApplicationEntry {
            receiver_type: TypeId::BOOL,
            field_symbol: 777,
            field_type: TypeId::I32,
        });
        assert_eq!(
            table.applied_field_type(TypeId::BOOL, 777),
            Some(TypeId::I32)
        );
        table.record_field_application(FieldApplicationEntry {
            receiver_type: TypeId::BOOL,
            field_symbol: 778,
            field_type: TypeId::U8,
        });
        assert_eq!(
            table.applied_field_type(TypeId::BOOL, 777),
            Some(TypeId::I32)
        );
        assert_eq!(
            table.applied_field_type(TypeId::BOOL, 778),
            Some(TypeId::U8)
        );
    }
}
