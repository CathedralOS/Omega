// Additive zero-copy Stage 03 typed side-table over pure dense `u32` slot indices.
// Dense per-slot type assignments (`expr_types`, `type_ref_types`, `item_types`,
// `local_types`, `symbol_types`) live in pre-sized `DenseU32Table` arrays (`0 = NONE`).
// Canonical interned types live in `TypePool` (`rows`, shared variable-arity `arguments`,
// and `array_extents`), with builtins `1..=17` pre-seeded so `intern` hits a zero-allocation
// fast path before allocating hash buckets. Sparse tables (`coercions`, `member_fields`,
// `call_targets`, `field_applications`, etc.) pair flat `Vec` storage with `#[record(skip)]`
// derived indices (`SparseEntryIndex` or direct-mapped `ExpressionEntryIndex`) that detect
// decoded or externally mutated vectors via length mismatch and heal on the next write.

// Scope boundary: stores canonical types and per-slot typing, dispatch, and refusal facts
// only — no syntax trees, symbol tables, or source text, keeping downstream publication
// stages source-free.

// Provenance: mirrors `source/subsystems/compiler/source-to-psi/representations/typed-trees/type_records/type_system_indices/typed_syntax_side_table.omg`
// and `symbol-resolved-trees/side_table.rs`. Tests live in `side_table/tests.rs` and the
// `intern_index_tests` module at the bottom of this file.

use source_text::SourceSpan;
mod qualifications;
pub use qualifications::{DomainQualification, Qualifications, TraitRelations};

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

    // @Volatile: pre-seeded canonical builtin TypeIds (1..=17) must match `typed_syntax_side_table.omg`
    // and `TypePool::seed_builtins` in exact order.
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
    pub const F32: Self = Self(14);
    pub const F64: Self = Self(15);
    pub const UNTYPED_INT: Self = Self(16);
    pub const UNTYPED_FLOAT: Self = Self(17);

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
// @Volatile: keep discriminant values in sync with `TY_KIND_*` in `typed_syntax_side_table.omg`.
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
    ClassifiedScalar = 24,
}

/// Concrete secret modality tag in `TypeRow::data_second` for [`TypeKind::ClassifiedScalar`].
pub const SECRECY_MODALITY_SECRET: u32 = 0;
/// Generic `const S: Secrecy` modality tag in `TypeRow::data_second` for [`TypeKind::ClassifiedScalar`].
pub const SECRECY_MODALITY_PARAM: u32 = 1;

/// Non-public secrecy modality carried by a [`TypeKind::ClassifiedScalar`] row.
/// `Secrecy::Public` always normalizes to the unwrapped carrier type and is never stored here.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClassifiedModality {
    Secret,
    Param(u32),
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
        expression_slot: u32,
    },
}

/// Fixed-size canonical type row stored densely in [`TypePool::rows`].
///
/// Field layout by [`TypeKind`]:
/// - `Bool`: `data_first` = 0, `data_second` and `data_third` = low and high width words.
///   The seeded truth row has no explicit width and keeps both words zero.
/// - `Int`: `data_first` = signed (`0` unsigned, `1` signed), `data_second` = bit width (`0` for address and open integers).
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
/// - `ClassifiedScalar`: `data_first` = scalar carrier [`TypeId`], `data_second` = `SECRECY_MODALITY_*`,
///   `data_third` = `0` for `Secret` or const-parameter symbol ID for `Param`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub struct TypeRow {
    pub kind: TypeKind,
    pub data_first: u32,
    pub data_second: u32,
    pub data_third: u32,
}

impl TypeRow {
    /// The truth-only Boolean row has no explicit storage width.
    pub fn is_truth_only_boolean(self) -> bool {
        self.kind == TypeKind::Bool
            && self.data_first == 0
            && self.data_second == 0
            && self.data_third == 0
    }

    /// Width of an explicitly sized Boolean. A truth-only row has no width.
    pub fn boolean_width(self) -> Option<u64> {
        if self.kind != TypeKind::Bool || self.data_first != 0 {
            return None;
        }
        let width = u64::from(self.data_second) | (u64::from(self.data_third) << 32);
        (width != 0).then_some(width)
    }
}

const HASH_STEP_MULTIPLIER: u64 = 0x517c_c1b7_2722_0a95;
const HASH_FINAL_MULTIPLIER: u64 = 0x9e37_79b9_7f4a_7c15;

#[inline]
const fn finalize_hash_u32(mut value: u64) -> u32 {
    value ^= value >> 32;
    value = value.wrapping_mul(HASH_FINAL_MULTIPLIER);
    ((value >> 32) ^ value) as u32
}

#[inline]
const fn fold_hash_word(accumulator: u64, word: u32) -> u64 {
    (accumulator ^ (word as u64)).wrapping_mul(HASH_STEP_MULTIPLIER)
}

#[inline]
const fn hash_row_header(kind: TypeKind, first: u32, second: u32) -> u64 {
    ((((first as u64) << 32) | (second as u64)).wrapping_mul(HASH_STEP_MULTIPLIER))
        ^ (kind as u8 as u64)
}

#[inline]
fn hash_type_words_u32(mut accumulator: u64, words: &[u32]) -> u32 {
    for &word in words {
        accumulator = fold_hash_word(accumulator, word);
    }
    finalize_hash_u32(accumulator)
}

#[inline]
fn hash_type_ids_u32(mut accumulator: u64, ids: &[TypeId]) -> u32 {
    for &id in ids {
        accumulator = fold_hash_word(accumulator, id.raw());
    }
    finalize_hash_u32(accumulator)
}

#[inline]
fn type_ids_match_raw(ids: &[TypeId], raw: &[u32]) -> bool {
    ids.len() == raw.len()
        && ids
            .iter()
            .zip(raw.iter())
            .all(|(id, &raw_id)| id.raw() == raw_id)
}

/// Open-addressed hash table indexing [`TypePool::rows`] by canonical structural identity.
#[derive(Debug, Clone, Default)]
struct TypeRowIndex {
    /// `(hash, 1-based TypeId raw)` pairs (`(_, 0)` = empty slot).
    buckets: Vec<(u32, u32)>,
    indexed_rows: usize,
}

#[inline]
const fn hash_array_extent(extent: FixedArrayExtent) -> u32 {
    match extent {
        FixedArrayExtent::Missing => 0,
        FixedArrayExtent::Literal(value) => {
            finalize_hash_u32(value.wrapping_mul(HASH_STEP_MULTIPLIER) ^ 1)
        }
        FixedArrayExtent::ConstParameter { symbol_slot } => {
            finalize_hash_u32((symbol_slot as u64).wrapping_mul(HASH_STEP_MULTIPLIER) ^ 2)
        }
        FixedArrayExtent::Expression {
            module_slot,
            expression_slot,
        } => finalize_hash_u32(
            (((module_slot as u64) << 32) | (expression_slot as u64))
                .wrapping_mul(HASH_STEP_MULTIPLIER)
                ^ 3,
        ),
    }
}

/// Open-addressed hash table indexing [`TypePool::array_extents`] in O(1).
#[derive(Debug, Clone, Default)]
struct ArrayExtentIndex {
    /// `(hash, 1-based array extent ID)` pairs (`(_, 0)` = empty slot).
    buckets: Vec<(u32, u32)>,
    indexed_extents: usize,
}

/// Flat canonical interned type pool with pre-seeded builtin [`TypeId`]s (`1..=17`).
#[derive(Debug, Clone, record_storage::Record)]
pub struct TypePool {
    pub rows: Vec<TypeRow>,
    pub arguments: Vec<u32>,
    pub array_extents: Vec<FixedArrayExtent>,
    // Pool interning rebuilds these derived indexes on the first write after decode.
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
    /// Creates a [`TypePool`] pre-seeded with the 17 canonical builtin types in exact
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

    /// Source spelling for closed scalar type arguments in visitor diagnostics.
    pub fn scalar_name(&self, carrier: TypeId) -> Option<String> {
        let row = self.row(carrier)?;
        match row.kind {
            TypeKind::Bool => row.boolean_width().map(|width| format!("bool{width}")),
            TypeKind::Int if row.data_second > 0 && row.data_third == 0 => {
                let sign = if row.data_first == 0 { 'u' } else { 'i' };
                Some(format!("{sign}{}", row.data_second))
            }
            TypeKind::Float => Some(format!("f{}", row.data_first)),
            TypeKind::Unit
            | TypeKind::Never
            | TypeKind::Str
            | TypeKind::Int
            | TypeKind::UntypedInt
            | TypeKind::UntypedFloat
            | TypeKind::Data
            | TypeKind::GenericParam
            | TypeKind::Reference
            | TypeKind::Slice
            | TypeKind::Array
            | TypeKind::Tuple
            | TypeKind::GenericInstance
            | TypeKind::Machine
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger
            | TypeKind::ClassifiedScalar => None,
        }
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
            TypeKind::Unit
            | TypeKind::Bool
            | TypeKind::Never
            | TypeKind::Str
            | TypeKind::Int
            | TypeKind::Float
            | TypeKind::UntypedInt
            | TypeKind::UntypedFloat
            | TypeKind::Data
            | TypeKind::GenericParam
            | TypeKind::Reference
            | TypeKind::Slice
            | TypeKind::Array
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger
            | TypeKind::ClassifiedScalar => {
                existing.data_first == data_first
                    && existing.data_second == data_second
                    && existing.data_third == data_third
            }
        }
    }

    #[inline]
    const fn seeded_builtin_id(
        kind: TypeKind,
        data_first: u32,
        data_second: u32,
        data_third: u32,
    ) -> Option<TypeId> {
        if data_third != 0 {
            return None;
        }
        match kind {
            TypeKind::Unit if data_first == 0 && data_second == 0 => Some(TypeId::UNIT),
            TypeKind::Bool if data_first == 0 && data_second == 0 => Some(TypeId::BOOL),
            TypeKind::Never if data_first == 0 && data_second == 0 => Some(TypeId::NEVER),
            TypeKind::Str if data_first == 0 && data_second == 0 => Some(TypeId::STR),
            TypeKind::Int => match (data_first, data_second) {
                (0, 8) => Some(TypeId::U8),
                (0, 16) => Some(TypeId::U16),
                (0, 32) => Some(TypeId::U32),
                (0, 64) => Some(TypeId::U64),
                (1, 8) => Some(TypeId::I8),
                (1, 16) => Some(TypeId::I16),
                (1, 32) => Some(TypeId::I32),
                (1, 64) => Some(TypeId::I64),
                (0, 0) => Some(TypeId::ADDRESS),
                _ => None,
            },
            TypeKind::Float if data_second == 0 => match data_first {
                32 => Some(TypeId::F32),
                64 => Some(TypeId::F64),
                _ => None,
            },
            TypeKind::UntypedInt if data_first == 0 && data_second == 0 => {
                Some(TypeId::UNTYPED_INT)
            }
            TypeKind::UntypedFloat if data_first == 0 && data_second == 0 => {
                Some(TypeId::UNTYPED_FLOAT)
            }
            TypeKind::Unit
            | TypeKind::Bool
            | TypeKind::Never
            | TypeKind::Str
            | TypeKind::Float
            | TypeKind::UntypedInt
            | TypeKind::UntypedFloat
            | TypeKind::Data
            | TypeKind::GenericParam
            | TypeKind::Reference
            | TypeKind::Slice
            | TypeKind::Array
            | TypeKind::Tuple
            | TypeKind::GenericInstance
            | TypeKind::Machine
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger
            | TypeKind::ClassifiedScalar => None,
        }
    }

    #[inline]
    fn hash_row_parts(
        &self,
        kind: TypeKind,
        data_first: u32,
        data_second: u32,
        data_third: u32,
    ) -> u32 {
        match kind {
            TypeKind::Machine => hash_type_words_u32(
                hash_row_header(TypeKind::Machine, data_third, data_second),
                self.arguments_slice(data_first, data_second),
            ),
            TypeKind::GenericInstance => hash_type_words_u32(
                hash_row_header(TypeKind::GenericInstance, data_first, data_third),
                self.arguments_slice(data_second, data_third),
            ),
            TypeKind::Tuple => hash_type_words_u32(
                hash_row_header(TypeKind::Tuple, data_second, 0),
                self.arguments_slice(data_first, data_second),
            ),
            TypeKind::Unit
            | TypeKind::Bool
            | TypeKind::Never
            | TypeKind::Str
            | TypeKind::Int
            | TypeKind::Float
            | TypeKind::UntypedInt
            | TypeKind::UntypedFloat
            | TypeKind::Data
            | TypeKind::GenericParam
            | TypeKind::Reference
            | TypeKind::Slice
            | TypeKind::Array
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger
            | TypeKind::ClassifiedScalar => finalize_hash_u32(
                hash_row_header(kind, data_first, data_second) ^ (u64::from(data_third) << 8),
            ),
        }
    }

    #[cold]
    fn rebuild_intern_index(&mut self, min_capacity: usize) {
        let capacity = min_capacity
            .max(self.rows.len().saturating_mul(2))
            .next_power_of_two()
            .max(64);
        let mask = capacity - 1;
        let mut buckets = vec![(0u32, 0u32); capacity];
        for (slot_index, &row) in self.rows.iter().enumerate() {
            let hash =
                self.hash_row_parts(row.kind, row.data_first, row.data_second, row.data_third);
            let mut bucket = (hash as usize) & mask;
            while buckets[bucket].1 != 0 {
                bucket = (bucket + 1) & mask;
            }
            buckets[bucket] = (hash, (slot_index as u32) + 1);
        }
        self.intern_index = TypeRowIndex {
            buckets,
            indexed_rows: self.rows.len(),
        };
    }

    #[cold]
    fn grow_intern_index(&mut self, min_capacity: usize) {
        let capacity = min_capacity
            .max(self.rows.len().saturating_mul(2))
            .next_power_of_two()
            .max(64);
        let mask = capacity - 1;
        let mut buckets = vec![(0u32, 0u32); capacity];
        for &(entry_hash, entry_id) in &self.intern_index.buckets {
            if entry_id == 0 {
                continue;
            }
            let mut bucket = (entry_hash as usize) & mask;
            while buckets[bucket].1 != 0 {
                bucket = (bucket + 1) & mask;
            }
            buckets[bucket] = (entry_hash, entry_id);
        }
        self.intern_index.buckets = buckets;
    }

    #[inline]
    fn ensure_intern_index_capacity(&mut self) {
        if self.intern_index.indexed_rows != self.rows.len() || self.intern_index.buckets.is_empty()
        {
            let target_cap = self.rows.len().saturating_mul(2).max(64);
            self.rebuild_intern_index(target_cap);
        } else if (self.rows.len() + 1) * 10 >= self.intern_index.buckets.len() * 7 {
            // Integer 70% load-factor check avoids float math and division on the intern hot path.
            let target_cap = self
                .intern_index
                .buckets
                .len()
                .saturating_mul(2)
                .max(self.rows.len().saturating_mul(2))
                .max(64);
            self.grow_intern_index(target_cap);
        }
    }

    fn intern_indexed(
        &mut self,
        kind: TypeKind,
        data_first: u32,
        data_second: u32,
        data_third: u32,
    ) -> TypeId {
        self.ensure_intern_index_capacity();
        let hash = self.hash_row_parts(kind, data_first, data_second, data_third);
        let mask = self.intern_index.buckets.len() - 1;
        let mut bucket = (hash as usize) & mask;
        loop {
            let (entry_hash, entry_id) = self.intern_index.buckets[bucket];
            if entry_id == 0 {
                let slot_index = self.rows.len();
                self.rows.push(TypeRow {
                    kind,
                    data_first,
                    data_second,
                    data_third,
                });
                self.intern_index.indexed_rows = self.rows.len();
                self.intern_index.buckets[bucket] = (hash, (slot_index as u32) + 1);
                return TypeId::from_zero_based(slot_index);
            }
            if entry_hash == hash {
                let slot_index = (entry_id - 1) as usize;
                if self.row_matches(
                    self.rows[slot_index],
                    kind,
                    data_first,
                    data_second,
                    data_third,
                ) {
                    return TypeId::from_zero_based(slot_index);
                }
            }
            bucket = (bucket + 1) & mask;
        }
    }

    /// Interns a canonical [`TypeRow`], returning an existing [`TypeId`] when structurally equal.
    #[inline]
    pub fn intern(
        &mut self,
        kind: TypeKind,
        data_first: u32,
        data_second: u32,
        data_third: u32,
    ) -> TypeId {
        // Fast-path seeded builtins without allocating `intern_index`; we still check the
        // actual row so a hand-built pool with non-standard row order falls back safely.
        if (kind as u8) <= (TypeKind::UntypedFloat as u8)
            && let Some(builtin_id) =
                Self::seeded_builtin_id(kind, data_first, data_second, data_third)
            && self.rows.get(builtin_id.zero_based_index()).copied()
                == Some(TypeRow {
                    kind,
                    data_first,
                    data_second,
                    data_third,
                })
        {
            return builtin_id;
        }
        self.intern_indexed(kind, data_first, data_second, data_third)
    }

    /// Interns a closed Boolean carrier. Zero must never select the seeded truth row.
    pub fn intern_boolean(&mut self, width: u64) -> Option<TypeId> {
        if width == 0 {
            return None;
        }
        Some(self.intern_indexed(TypeKind::Bool, 0, width as u32, (width >> 32) as u32))
    }

    /// Interns a reference type (`@T` or `@mutable T`).
    #[inline]
    pub fn intern_reference(&mut self, referent: TypeId, access: u32) -> TypeId {
        self.intern_indexed(TypeKind::Reference, referent.raw(), access, 0)
    }

    /// Interns a slice type (`[T]`).
    #[inline]
    pub fn intern_slice(&mut self, element: TypeId) -> TypeId {
        self.intern_indexed(TypeKind::Slice, element.raw(), 0, 0)
    }

    #[cold]
    fn rebuild_extent_index(&mut self, min_capacity: usize) {
        let capacity = min_capacity
            .max(self.array_extents.len().saturating_mul(2))
            .next_power_of_two()
            .max(32);
        let mask = capacity - 1;
        let mut buckets = vec![(0u32, 0u32); capacity];
        for (slot_index, &extent) in self.array_extents.iter().enumerate() {
            let hash = hash_array_extent(extent);
            let mut bucket = (hash as usize) & mask;
            while buckets[bucket].1 != 0 {
                bucket = (bucket + 1) & mask;
            }
            let one_based = u32::try_from(slot_index)
                .ok()
                .and_then(|value| value.checked_add(1))
                .expect("array extent id exceeds u32");
            buckets[bucket] = (hash, one_based);
        }
        self.extent_index = ArrayExtentIndex {
            buckets,
            indexed_extents: self.array_extents.len(),
        };
    }

    #[cold]
    fn grow_extent_index(&mut self, min_capacity: usize) {
        let capacity = min_capacity
            .max(self.array_extents.len().saturating_mul(2))
            .next_power_of_two()
            .max(32);
        let mask = capacity - 1;
        let mut buckets = vec![(0u32, 0u32); capacity];
        for &(entry_hash, entry_id) in &self.extent_index.buckets {
            if entry_id == 0 {
                continue;
            }
            let mut bucket = (entry_hash as usize) & mask;
            while buckets[bucket].1 != 0 {
                bucket = (bucket + 1) & mask;
            }
            buckets[bucket] = (entry_hash, entry_id);
        }
        self.extent_index.buckets = buckets;
    }

    /// Interns a fixed-size array type (`[T; N]`), returning `None` if `extent` is [`FixedArrayExtent::Missing`].
    pub fn intern_array(&mut self, element: TypeId, extent: FixedArrayExtent) -> Option<TypeId> {
        if matches!(extent, FixedArrayExtent::Missing) {
            return None;
        }
        if self.extent_index.indexed_extents != self.array_extents.len()
            || self.extent_index.buckets.is_empty()
        {
            let target_cap = self.array_extents.len().saturating_mul(2).max(32);
            self.rebuild_extent_index(target_cap);
        } else if (self.array_extents.len() + 1) * 10 >= self.extent_index.buckets.len() * 7 {
            let target_cap = self
                .extent_index
                .buckets
                .len()
                .saturating_mul(2)
                .max(self.array_extents.len().saturating_mul(2))
                .max(32);
            self.grow_extent_index(target_cap);
        }
        let hash = hash_array_extent(extent);
        let mask = self.extent_index.buckets.len() - 1;
        let mut bucket = (hash as usize) & mask;
        let extent_id = loop {
            let (entry_hash, raw) = self.extent_index.buckets[bucket];
            if raw == 0 {
                let next_index = self.array_extents.len();
                let new_id = u32::try_from(next_index)
                    .ok()
                    .and_then(|value| value.checked_add(1))
                    .expect("array extent id exceeds u32");
                self.array_extents.push(extent);
                self.extent_index.buckets[bucket] = (hash, new_id);
                self.extent_index.indexed_extents = self.array_extents.len();
                break new_id;
            }
            if entry_hash == hash {
                let slot_index = (raw - 1) as usize;
                if self.array_extents[slot_index] == extent {
                    break raw;
                }
            }
            bucket = (bucket + 1) & mask;
        };
        Some(self.intern_indexed(TypeKind::Array, element.raw(), extent_id, 0))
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
    #[inline]
    pub fn intern_data(&mut self, symbol_id: u32) -> TypeId {
        self.intern_indexed(TypeKind::Data, symbol_id, 0, 0)
    }

    /// Interns a tuple type from its element [`TypeId`] slice.
    pub fn intern_tuple(&mut self, elements: &[TypeId]) -> TypeId {
        let element_count = u32::try_from(elements.len()).expect("tuple arity exceeds u32");
        self.ensure_intern_index_capacity();
        let hash = hash_type_ids_u32(hash_row_header(TypeKind::Tuple, element_count, 0), elements);
        let mask = self.intern_index.buckets.len() - 1;
        let mut bucket = (hash as usize) & mask;
        // Probe before appending to `self.arguments` so duplicate tuple hits never grow the buffer.
        loop {
            let (entry_hash, entry_id) = self.intern_index.buckets[bucket];
            if entry_id == 0 {
                let start_offset =
                    u32::try_from(self.arguments.len()).expect("type argument pool exceeds u32");
                self.arguments.extend(elements.iter().map(|ty| ty.raw()));
                let slot_index = self.rows.len();
                self.rows.push(TypeRow {
                    kind: TypeKind::Tuple,
                    data_first: start_offset,
                    data_second: element_count,
                    data_third: 0,
                });
                self.intern_index.indexed_rows = self.rows.len();
                self.intern_index.buckets[bucket] = (hash, (slot_index as u32) + 1);
                return TypeId::from_zero_based(slot_index);
            }
            if entry_hash == hash {
                let slot_index = (entry_id - 1) as usize;
                let existing = self.rows[slot_index];
                if existing.kind == TypeKind::Tuple
                    && existing.data_second == element_count
                    && type_ids_match_raw(
                        elements,
                        self.arguments_slice(existing.data_first, element_count),
                    )
                {
                    return TypeId::from_zero_based(slot_index);
                }
            }
            bucket = (bucket + 1) & mask;
        }
    }

    /// The owner and the complete ordered argument slice form the application key.
    /// Return its existing ID or the vacant bucket and hash for insertion.
    fn probe_application(
        &self,
        owner: u32,
        args: &[u32],
        count: u32,
    ) -> Result<TypeId, (usize, u32)> {
        let hash = hash_type_words_u32(
            hash_row_header(TypeKind::GenericInstance, owner, count),
            args,
        );
        let mask = self.intern_index.buckets.len() - 1;
        let mut bucket = (hash as usize) & mask;
        loop {
            let (entry_hash, entry_id) = self.intern_index.buckets[bucket];
            if entry_id == 0 {
                return Err((bucket, hash));
            }
            if entry_hash == hash {
                let slot = (entry_id - 1) as usize;
                if self.matches_application(self.rows[slot], owner, args, count) {
                    return Ok(TypeId::from_zero_based(slot));
                }
            }
            bucket = (bucket + 1) & mask;
        }
    }

    fn matches_application(&self, row: TypeRow, owner: u32, args: &[u32], count: u32) -> bool {
        row.kind == TypeKind::GenericInstance
            && row.data_first == owner
            && row.data_third == count
            && self.arguments_slice(row.data_second, count) == args
    }

    /// Rebuilds the internal intern index when a `TypePool` is populated directly.
    pub fn prepare_intern_index(&mut self) {
        self.ensure_intern_index_capacity();
    }

    /// Resolve a specialization against the indexed type pool.
    pub fn generic_instance(&self, owner: u32, args: &[u32]) -> Option<TypeId> {
        let count = u32::try_from(args.len()).ok()?;
        if self.intern_index.buckets.is_empty() || self.intern_index.indexed_rows != self.rows.len()
        {
            return None;
        }
        self.probe_application(owner, args, count).ok()
    }

    /// Interns a generic type application (`Owner<Arg0, Arg1, ...>`).
    pub fn intern_generic_instance(
        &mut self,
        owner_symbol_id: u32,
        type_arguments: &[u32],
    ) -> TypeId {
        let argument_count =
            u32::try_from(type_arguments.len()).expect("type argument count exceeds u32");
        self.ensure_intern_index_capacity();
        let (bucket, hash) =
            match self.probe_application(owner_symbol_id, type_arguments, argument_count) {
                Ok(id) => return id,
                Err(vacancy) => vacancy,
            };
        let start_offset =
            u32::try_from(self.arguments.len()).expect("type argument pool exceeds u32");
        self.arguments.extend_from_slice(type_arguments);
        let id = TypeId::from_zero_based(self.rows.len());
        self.rows.push(TypeRow {
            kind: TypeKind::GenericInstance,
            data_first: owner_symbol_id,
            data_second: start_offset,
            data_third: argument_count,
        });
        self.intern_index.indexed_rows = self.rows.len();
        self.intern_index.buckets[bucket] = (hash, id.raw());
        id
    }

    /// Interns a machine signature type `(Param0, Param1, ...) -> ReturnType`.
    pub fn intern_machine(&mut self, parameter_types: &[TypeId], return_type: TypeId) -> TypeId {
        let parameter_count =
            u32::try_from(parameter_types.len()).expect("machine parameter count exceeds u32");
        let return_raw = return_type.raw();
        self.ensure_intern_index_capacity();
        let hash = hash_type_ids_u32(
            hash_row_header(TypeKind::Machine, return_raw, parameter_count),
            parameter_types,
        );
        let mask = self.intern_index.buckets.len() - 1;
        let mut bucket = (hash as usize) & mask;
        loop {
            let (entry_hash, entry_id) = self.intern_index.buckets[bucket];
            if entry_id == 0 {
                let start_offset =
                    u32::try_from(self.arguments.len()).expect("type argument pool exceeds u32");
                self.arguments
                    .extend(parameter_types.iter().map(|ty| ty.raw()));
                let slot_index = self.rows.len();
                self.rows.push(TypeRow {
                    kind: TypeKind::Machine,
                    data_first: start_offset,
                    data_second: parameter_count,
                    data_third: return_raw,
                });
                self.intern_index.indexed_rows = self.rows.len();
                self.intern_index.buckets[bucket] = (hash, (slot_index as u32) + 1);
                return TypeId::from_zero_based(slot_index);
            }
            if entry_hash == hash {
                let slot_index = (entry_id - 1) as usize;
                let existing = self.rows[slot_index];
                if existing.kind == TypeKind::Machine
                    && existing.data_third == return_raw
                    && existing.data_second == parameter_count
                    && type_ids_match_raw(
                        parameter_types,
                        self.arguments_slice(existing.data_first, parameter_count),
                    )
                {
                    return TypeId::from_zero_based(slot_index);
                }
            }
            bucket = (bucket + 1) & mask;
        }
    }

    /// Interns a `u64` const-integer static argument.
    #[inline]
    pub fn intern_const_u64(&mut self, value: u64) -> TypeId {
        let low_bits = (value & u64::from(u32::MAX)) as u32;
        let high_bits = (value >> 32) as u32;
        self.intern_indexed(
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

    /// Interns a `bool` const static argument.
    #[inline]
    pub fn intern_const_bool(&mut self, value: bool) -> TypeId {
        self.intern_indexed(
            TypeKind::ConstInteger,
            TypeId::BOOL.raw(),
            u32::from(value),
            0,
        )
    }

    /// Extracts the literal `bool` value from a `bool` [`TypeKind::ConstInteger`] row.
    pub fn const_bool_value(&self, type_id: TypeId) -> Option<bool> {
        let row = self.row(type_id)?;
        if row.kind != TypeKind::ConstInteger || row.data_first != TypeId::BOOL.raw() {
            return None;
        }
        Some(row.data_second != 0)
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
    #[inline]
    pub fn array_matches_slice(&self, subject: TypeId, target: TypeId) -> bool {
        matches!(
            (self.row(subject), self.row(target)),
            (Some(s), Some(t))
                if s.kind == TypeKind::Array
                    && t.kind == TypeKind::Slice
                    && s.data_first == t.data_first
        )
    }

    pub fn peel_references(&self, current: TypeId) -> TypeId {
        let Some(row) = self.row(current) else {
            return current;
        };
        if row.kind != TypeKind::Reference {
            return current;
        }
        self.peel_references_loop(current)
    }

    fn peel_references_loop(&self, mut current: TypeId) -> TypeId {
        // Bound iterations by total pool rows so malformed cyclic reference chains still terminate.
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
    #[inline]
    pub fn types_compatible(&self, expected: TypeId, actual: TypeId) -> bool {
        if expected == actual || actual == TypeId::NEVER {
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

    /// Interns a concrete `Secret<T>` (`Classified<T, Secrecy::Secret>`) scalar type.
    #[inline]
    pub fn intern_classified_secret(&mut self, carrier: TypeId) -> TypeId {
        self.intern_indexed(
            TypeKind::ClassifiedScalar,
            carrier.raw(),
            SECRECY_MODALITY_SECRET,
            0,
        )
    }

    /// Interns a generic `Classified<T, S>` scalar type parameterized by `param_symbol`.
    #[inline]
    pub fn intern_classified_param(&mut self, carrier: TypeId, param_symbol: u32) -> TypeId {
        self.intern_indexed(
            TypeKind::ClassifiedScalar,
            carrier.raw(),
            SECRECY_MODALITY_PARAM,
            param_symbol,
        )
    }

    /// Interns a classified scalar for `modality` (`None` = `Public`, normalizing to `carrier`).
    #[inline]
    pub fn intern_classified(
        &mut self,
        carrier: TypeId,
        modality: Option<ClassifiedModality>,
    ) -> TypeId {
        match modality {
            None => carrier,
            Some(ClassifiedModality::Secret) => self.intern_classified_secret(carrier),
            Some(ClassifiedModality::Param(symbol)) => {
                self.intern_classified_param(carrier, symbol)
            }
        }
    }

    /// Returns `(carrier, modality)` if `type_id` is a non-public [`TypeKind::ClassifiedScalar`].
    #[inline]
    pub fn classified_scalar_parts(&self, type_id: TypeId) -> Option<(TypeId, ClassifiedModality)> {
        let row = self.row(type_id)?;
        if row.kind != TypeKind::ClassifiedScalar {
            return None;
        }
        let carrier = TypeId::new(row.data_first)?;
        let modality = match row.data_second {
            SECRECY_MODALITY_SECRET => ClassifiedModality::Secret,
            SECRECY_MODALITY_PARAM if row.data_third != 0 => {
                ClassifiedModality::Param(row.data_third)
            }
            _ => return None,
        };
        Some((carrier, modality))
    }

    /// Returns `true` when `carrier` is an admitted concrete plain fixed-width integer or Boolean.
    #[inline]
    pub fn is_admitted_classified_carrier(&self, carrier: TypeId) -> bool {
        let Some(row) = self.row(carrier) else {
            return false;
        };
        match row.kind {
            TypeKind::Bool => true,
            TypeKind::Int => row.data_second > 0 && row.data_third == 0,
            TypeKind::Unit
            | TypeKind::Never
            | TypeKind::Str
            | TypeKind::Float
            | TypeKind::UntypedInt
            | TypeKind::UntypedFloat
            | TypeKind::Data
            | TypeKind::GenericParam
            | TypeKind::Reference
            | TypeKind::Slice
            | TypeKind::Array
            | TypeKind::Tuple
            | TypeKind::GenericInstance
            | TypeKind::Machine
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger
            | TypeKind::ClassifiedScalar => false,
        }
    }

    /// Returns `true` when `type_id` is a non-public classified scalar.
    #[inline]
    pub fn is_classified_scalar(&self, type_id: TypeId) -> bool {
        self.kind(type_id) == Some(TypeKind::ClassifiedScalar)
    }

    /// Returns the underlying scalar carrier if `type_id` is classified, or `type_id` unchanged.
    #[inline]
    pub fn peel_classified_carrier(&self, type_id: TypeId) -> TypeId {
        self.classified_scalar_parts(type_id)
            .map_or(type_id, |(carrier, _)| carrier)
    }

    /// Returns `true` for bare unsized `bool` or `Classified<bool, _>`.
    #[inline]
    pub fn is_truth_only_boolean_or_classified(&self, type_id: TypeId) -> bool {
        let carrier = self.peel_classified_carrier(type_id);
        self.row(carrier)
            .is_some_and(TypeRow::is_truth_only_boolean)
    }

    /// Unifies two types, preferring concrete types over `Never` and untyped literals.
    #[inline]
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

/// The callback declarations selected at a reflection primitive call.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct VisitorBinding {
    pub expression_slot: u32,
    pub case_symbol: Option<u32>,
    pub field_symbol: u32,
}

/// A method in a resolved trait's declaration-order signature table.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TraitMethodId {
    pub trait_symbol: u32,
    pub signature_index: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
struct TraitMethodCall {
    expression_slot: u32,
    method: TraitMethodId,
}

/// An applied static type written as a path without a type-reference handle.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
struct AppliedCallArgument {
    expression_slot: u32,
    ordinal: u32,
    argument_type: TypeId,
}

#[inline]
const fn hash_call_argument((slot, ordinal): (u32, u32)) -> u32 {
    hash_u64_pair(slot, ordinal)
}

/// A named conformance selected an inherited body. The trait application
/// contains the captured arguments before the method's own binders enter scope.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TraitDefaultCall {
    pub expression_slot: u32,
    pub conformance_symbol: u32,
    pub trait_application: TypeId,
    pub signature_index: u32,
    pub member_index: u32,
}

/// Sparse instantiated field type keyed by `(receiver_type, field_symbol)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct FieldApplicationEntry {
    pub receiver_type: TypeId,
    pub field_symbol: u32,
    pub field_type: TypeId,
}

/// Fail-closed Stage 03 typing refusal kinds (mirrors `TYPE_REFUSAL_*` in `typed_syntax_side_table.omg`).
// @Volatile: keep discriminant values in sync with `TYPE_REFUSAL_*` in `typed_syntax_side_table.omg`.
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
    DomainConstraint = 26,
    UnsupportedMathematics = 27,
    InvalidArrayExtent = 28,
    InvalidLifetimeArgument = 29,
    VisitorPrecondition = 30,
    VisitorTypeRequirement = 31,
    InspectorPrecondition = 32,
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

/// Flat power-of-two open-addressed index (`(_, 0) = empty`, `(hash, 1..=N) = 1-based entry index`)
/// backing sparse side-table vectors in O(1) amortized time without `HashMap`/`BTreeMap`
/// or `Vec::insert` shifts.
// :DerivedIndexInvalidation
#[derive(Debug, Clone, Default)]
struct SparseEntryIndex {
    buckets: Vec<(u32, u32)>,
    indexed_len: usize,
}

impl SparseEntryIndex {
    #[cold]
    fn rebuild<T, K: Copy + Eq>(
        &mut self,
        entries: &[T],
        min_entries: usize,
        key_of: impl Fn(&T) -> K,
        hash_key: impl Fn(K) -> u32,
    ) {
        if entries.is_empty() && min_entries == 0 {
            return;
        }
        let needed = entries.len().max(min_entries);
        let capacity = needed.saturating_mul(2).next_power_of_two().max(16);
        self.buckets.clear();
        self.buckets.resize(capacity, (0, 0));
        let mask = capacity - 1;
        for (index, entry) in entries.iter().enumerate() {
            let key = key_of(entry);
            let hash = hash_key(key);
            let mut bucket = (hash as usize) & mask;
            loop {
                let (entry_hash, slot) = self.buckets[bucket];
                if slot == 0 || (entry_hash == hash && key_of(&entries[(slot - 1) as usize]) == key)
                {
                    // Later entries win on duplicate keys.
                    self.buckets[bucket] = (hash, (index as u32) + 1);
                    break;
                }
                bucket = (bucket + 1) & mask;
            }
        }
        self.indexed_len = entries.len();
    }

    #[cold]
    fn grow_buckets(&mut self, min_entries: usize) {
        let capacity = min_entries
            .saturating_mul(2)
            .next_power_of_two()
            .max(self.buckets.len().saturating_mul(2))
            .max(16);
        let mask = capacity - 1;
        let mut next = vec![(0u32, 0u32); capacity];
        for &(entry_hash, slot) in &self.buckets {
            if slot == 0 {
                continue;
            }
            let mut bucket = (entry_hash as usize) & mask;
            while next[bucket].1 != 0 {
                bucket = (bucket + 1) & mask;
            }
            next[bucket] = (entry_hash, slot);
        }
        self.buckets = next;
    }

    #[inline]
    fn record<T, K: Copy + Eq>(
        &mut self,
        entries: &mut Vec<T>,
        entry: T,
        key_of: impl Fn(&T) -> K,
        hash_key: impl Fn(K) -> u32,
    ) {
        assert!(
            entries.len() < u32::MAX as usize,
            "sparse typed side-table exceeds u32"
        );
        if self.indexed_len != entries.len() || self.buckets.is_empty() {
            self.rebuild(entries, entries.len() + 1, &key_of, &hash_key);
        } else if (entries.len() + 1).saturating_mul(2) > self.buckets.len() {
            self.grow_buckets(entries.len() + 1);
        }
        let key = key_of(&entry);
        let hash = hash_key(key);
        let mask = self.buckets.len() - 1;
        let mut bucket = (hash as usize) & mask;
        loop {
            let (entry_hash, slot) = self.buckets[bucket];
            if slot == 0 {
                entries.push(entry);
                let one_based = entries.len() as u32;
                self.buckets[bucket] = (hash, one_based);
                self.indexed_len = entries.len();
                return;
            }
            if entry_hash == hash {
                let position = (slot - 1) as usize;
                if key_of(&entries[position]) == key {
                    entries[position] = entry;
                    return;
                }
            }
            bucket = (bucket + 1) & mask;
        }
    }

    #[inline]
    fn find<T, K: Copy + Eq>(
        &self,
        entries: &[T],
        key: K,
        key_of: impl Fn(&T) -> K,
        hash_key: impl Fn(K) -> u32,
    ) -> Option<usize> {
        if entries.is_empty() {
            return None;
        }
        if self.indexed_len == entries.len() && !self.buckets.is_empty() {
            let hash = hash_key(key);
            let mask = self.buckets.len() - 1;
            let mut bucket = (hash as usize) & mask;
            loop {
                let (entry_hash, slot) = self.buckets[bucket];
                if slot == 0 {
                    return None;
                }
                if entry_hash == hash {
                    let position = (slot - 1) as usize;
                    if key_of(&entries[position]) == key {
                        return Some(position);
                    }
                }
                bucket = (bucket + 1) & mask;
            }
        }
        None
    }
}

/// Direct-mapped index for expression-keyed side-table vectors (`call_targets`,
/// `member_fields`), avoiding hashing and bucket growth whenever slots lie within
/// `expr_types.len()` and falling back to [`SparseEntryIndex`] otherwise.
// :DerivedIndexInvalidation
#[derive(Debug, Clone, Default)]
enum ExpressionEntryIndex {
    #[default]
    Empty,
    Dense {
        slots: Vec<u32>,
        indexed_len: usize,
    },
    Sparse(SparseEntryIndex),
}

impl ExpressionEntryIndex {
    fn from_rows<T>(entries: &[T], slot_count: usize, slot_of: impl Fn(&T) -> u32) -> Self {
        if entries.is_empty() {
            return Self::Empty;
        }
        if entries
            .iter()
            .all(|entry| (slot_of(entry) as usize) < slot_count)
        {
            let mut slots = vec![0; slot_count];
            for (position, entry) in entries.iter().enumerate() {
                slots[slot_of(entry) as usize] = position as u32 + 1;
            }
            return Self::Dense {
                slots,
                indexed_len: entries.len(),
            };
        }
        let mut sparse = SparseEntryIndex::default();
        sparse.rebuild(entries, 0, slot_of, hash_u32_key);
        Self::Sparse(sparse)
    }

    #[inline]
    fn record<T>(
        &mut self,
        entries: &mut Vec<T>,
        entry: T,
        slot_count: usize,
        slot_of: impl Fn(&T) -> u32,
    ) {
        if matches!(self, Self::Empty) && (slot_of(&entry) as usize) < slot_count {
            *self = Self::Dense {
                slots: vec![0; slot_count],
                indexed_len: 0,
            };
        }
        if let Self::Dense { slots, indexed_len } = self
            && *indexed_len == entries.len()
            && let Some(cell) = slots.get_mut(slot_of(&entry) as usize)
        {
            if *cell == 0 {
                assert!(
                    entries.len() < u32::MAX as usize,
                    "sparse typed side-table exceeds u32"
                );
                entries.push(entry);
                *cell = entries.len() as u32;
                *indexed_len = entries.len();
            } else {
                entries[(*cell - 1) as usize] = entry;
            }
            return;
        }
        if !matches!(self, Self::Sparse(_)) {
            *self = Self::Sparse(SparseEntryIndex::default());
        }
        if let Self::Sparse(sparse) = self {
            sparse.record(entries, entry, slot_of, hash_u32_key);
        }
    }

    #[inline]
    fn find<T>(
        &self,
        entries: &[T],
        expression_slot: u32,
        slot_of: impl Fn(&T) -> u32,
    ) -> Option<usize> {
        if entries.is_empty() {
            return None;
        }
        match self {
            Self::Dense { slots, indexed_len } if *indexed_len == entries.len() => {
                let one_based = *slots.get(expression_slot as usize)?;
                one_based.checked_sub(1).map(|index| index as usize)
            }
            Self::Sparse(sparse) => sparse.find(entries, expression_slot, slot_of, hash_u32_key),
            Self::Empty | Self::Dense { .. } => None,
        }
    }
}

#[inline]
const fn hash_u32_key(mut key: u32) -> u32 {
    key ^= key >> 16;
    key = key.wrapping_mul(0x7feb_352d);
    key ^= key >> 15;
    key = key.wrapping_mul(0x846c_a68b);
    key ^ (key >> 16)
}

#[inline]
const fn hash_u64_pair(first: u32, second: u32) -> u32 {
    let packed = ((first as u64) << 32) | (second as u64);
    finalize_hash_u32(packed.wrapping_mul(HASH_STEP_MULTIPLIER))
}

#[inline]
const fn hash_field_application_key(key: (TypeId, u32)) -> u32 {
    hash_u64_pair(key.0.raw(), key.1)
}

/// Additive Stage 03 typed side-table indexed by pure dense `u32` slots (`0 = NONE`).
///
/// Dense per-slot type bindings (`expr_types`, `type_ref_types`, `item_types`, `local_types`,
/// `symbol_types`) use [`DenseU32Table`] pre-sized from [`TypedSideTableCounts`]. Sparse
/// typing records (`coercions`, `member_fields`, `call_targets`, `field_applications`) are
/// backed by flat open-addressed `u32` bucket indices for O(1) amortized updates and lookup
/// with zero `HashMap`/`BTreeMap`.
#[derive(Debug, Clone, Default)]
pub struct TypedSideTable {
    /// Unlanded finite decimal operands, sorted by dense expression slot.
    exact_decimals: Vec<(u32, (bignum::BigInt, bignum::BigInt))>,
    /// Primitive type operands in static paths and proof expressions without a type-reference slot.
    builtin_operands: Vec<(SourceSpan, TypeId)>,
    pub qualifications: Qualifications,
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
    binding_references: DenseU32Table,
    pub call_targets: Vec<CallTargetEntry>,
    carrier_domains: Vec<(u32, u32)>,
    build_only_machines: Vec<u32>,
    build_methods: Vec<(u32, language_core::build_operations::BuildFacetMethod)>,
    visitor_bindings: Vec<VisitorBinding>,
    trait_method_calls: Vec<TraitMethodCall>,
    projected_methods: Vec<Option<TraitMethodId>>,
    applied_call_arguments: Vec<AppliedCallArgument>,
    pub trait_default_calls: Vec<TraitDefaultCall>,
    pub inherited_conformance_defaults: Vec<TraitDefaultCall>,
    pub field_applications: Vec<FieldApplicationEntry>,
    pub type_refusals: Vec<TypeRefusal>,
    pub metrics: TypedMetrics,
    coercions_index: SparseEntryIndex,
    member_fields_index: ExpressionEntryIndex,
    call_targets_index: ExpressionEntryIndex,
    trait_method_calls_index: ExpressionEntryIndex,
    applied_call_arguments_index: SparseEntryIndex,
    trait_default_calls_index: SparseEntryIndex,
    field_applications_index: SparseEntryIndex,
}

// Keep the record in declaration order. Derived indexes never enter the record.
macro_rules! typed_table_record {
    ($($field:ident),+ $(,)?) => {
        impl record_storage::Record for TypedSideTable {
            fn write(&self, output: &mut record_storage::RecordWriter) -> Result<(), record_storage::RecordError> {
                output.record(|output| {
                    $(self.$field.write(output)?;)+
                    Ok(())
                })
            }
            fn read<Context>(input: &mut record_storage::RecordReader<'_, Context>) -> Result<Self, record_storage::RecordError> {
                input.record(|input| {
                    let mut table = Self {
                        $($field: record_storage::Record::read(input)?,)+
                        ..Self::default()
                    };
                    table.rebuild_indexes();
                    Ok(table)
                })
            }
        }
    };
}
typed_table_record!(
    exact_decimals,
    builtin_operands,
    qualifications,
    type_pool,
    expr_types,
    type_ref_types,
    item_types,
    local_types,
    symbol_types,
    sym_storage_usage,
    expr_meaning_kinds,
    expr_result_routes,
    coercions,
    member_fields,
    binding_references,
    call_targets,
    carrier_domains,
    build_only_machines,
    build_methods,
    visitor_bindings,
    trait_method_calls,
    projected_methods,
    applied_call_arguments,
    trait_default_calls,
    inherited_conformance_defaults,
    field_applications,
    type_refusals,
    metrics
);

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
            && self.exact_decimals == other.exact_decimals
            && self.builtin_operands == other.builtin_operands
            && self.expr_result_routes == other.expr_result_routes
            && self.coercions == other.coercions
            && self.member_fields == other.member_fields
            && self.binding_references == other.binding_references
            && self.call_targets == other.call_targets
            && self.carrier_domains == other.carrier_domains
            && self.qualifications == other.qualifications
            && self.build_only_machines == other.build_only_machines
            && self.build_methods == other.build_methods
            && self.visitor_bindings == other.visitor_bindings
            && self.trait_method_calls == other.trait_method_calls
            && self.projected_methods == other.projected_methods
            && self.applied_call_arguments == other.applied_call_arguments
            && self.trait_default_calls == other.trait_default_calls
            && self.inherited_conformance_defaults == other.inherited_conformance_defaults
            && self.field_applications == other.field_applications
            && self.type_refusals == other.type_refusals
            && self.metrics == other.metrics
    }
}

impl Eq for TypedSideTable {}

impl TypedSideTable {
    fn rebuild_indexes(&mut self) {
        self.coercions_index.rebuild(
            &self.coercions,
            0,
            |entry| entry.expression_slot,
            hash_u32_key,
        );
        self.trait_default_calls_index.rebuild(
            &self.trait_default_calls,
            0,
            |entry| entry.expression_slot,
            hash_u32_key,
        );
        self.applied_call_arguments_index.rebuild(
            &self.applied_call_arguments,
            0,
            |entry| (entry.expression_slot, entry.ordinal),
            hash_call_argument,
        );
        self.field_applications_index.rebuild(
            &self.field_applications,
            0,
            |entry| (entry.receiver_type, entry.field_symbol),
            hash_field_application_key,
        );
        let slots = self.expr_types.len();
        self.member_fields_index =
            ExpressionEntryIndex::from_rows(&self.member_fields, slots, |entry| {
                entry.expression_slot
            });
        self.call_targets_index =
            ExpressionEntryIndex::from_rows(&self.call_targets, slots, |entry| {
                entry.expression_slot
            });
        self.trait_method_calls_index =
            ExpressionEntryIndex::from_rows(&self.trait_method_calls, slots, |entry| {
                entry.expression_slot
            });
    }

    /// Releases expression/local typing tables and their open-addressed indices
    /// once Stage 05 has extracted all machine bodies, keeping `type_pool`,
    /// `qualifications`, and item/type-reference tables intact.
    pub fn release_body_tables(&mut self) {
        self.exact_decimals = Vec::new();
        self.builtin_operands = Vec::new();
        self.expr_types = DenseU32Table::default();
        self.local_types = DenseU32Table::default();
        self.sym_storage_usage = Vec::new();
        self.expr_meaning_kinds = Vec::new();
        self.expr_result_routes = Vec::new();
        self.coercions = Vec::new();
        self.coercions_index = SparseEntryIndex::default();
        self.member_fields = Vec::new();
        self.member_fields_index = ExpressionEntryIndex::default();
        self.binding_references = DenseU32Table::default();
        self.call_targets = Vec::new();
        self.call_targets_index = ExpressionEntryIndex::default();
        self.visitor_bindings = Vec::new();
        self.trait_method_calls = Vec::new();
        self.trait_method_calls_index = ExpressionEntryIndex::default();
        self.applied_call_arguments = Vec::new();
        self.applied_call_arguments_index = SparseEntryIndex::default();
        self.trait_default_calls = Vec::new();
        self.trait_default_calls_index = SparseEntryIndex::default();
        self.inherited_conformance_defaults = Vec::new();
        self.field_applications = Vec::new();
        self.field_applications_index = SparseEntryIndex::default();
    }

    pub fn set_builtin_operands(&mut self, mut operands: Vec<(SourceSpan, TypeId)>) {
        operands
            .sort_unstable_by_key(|(span, _)| (span.source_id.0, span.span.start, span.span.end));
        operands.dedup();
        self.builtin_operands = operands;
    }

    pub fn builtin_operand(&self, span: SourceSpan) -> Option<TypeId> {
        let key = (span.source_id.0, span.span.start, span.span.end);
        let index = self
            .builtin_operands
            .binary_search_by_key(&key, |(source, _)| {
                (source.source_id.0, source.span.start, source.span.end)
            })
            .ok()?;
        Some(self.builtin_operands[index].1)
    }

    /// Called in dense expression order, including untyped mathematical clauses.
    pub fn record_decimal(&mut self, slot: u32, literal: &numeric_literals::FloatLiteral) {
        if literal.landing().is_none()
            && let Some(value) = bignum::BigRational::from_decimal_str(literal.text())
        {
            debug_assert!(
                self.exact_decimals
                    .last()
                    .is_none_or(|(previous, _)| *previous < slot)
            );
            self.exact_decimals.push((
                slot,
                (value.numerator().clone(), value.denominator().clone()),
            ));
        }
    }

    pub fn exact_decimal(&self, slot: u32) -> Option<&(bignum::BigInt, bignum::BigInt)> {
        let index = self
            .exact_decimals
            .binary_search_by_key(&slot, |(key, _)| *key)
            .ok()?;
        Some(&self.exact_decimals[index].1)
    }
    /// Pre-sizes all dense sentinel tables in O(1) from arena slot counts and pre-seeds
    /// canonical builtin types (`1..=17`) in [`Self::type_pool`].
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
            exact_decimals: Vec::new(),
            builtin_operands: Vec::new(),
            expr_result_routes: vec![0; counts.expression_count],
            coercions: Vec::new(),
            member_fields: Vec::new(),
            binding_references: DenseU32Table::default(),
            call_targets: Vec::new(),
            carrier_domains: Vec::new(),
            qualifications: Qualifications::default(),
            build_only_machines: Vec::new(),
            build_methods: Vec::new(),
            visitor_bindings: Vec::new(),
            trait_method_calls: Vec::new(),
            projected_methods: Vec::new(),
            applied_call_arguments: Vec::new(),
            trait_default_calls: Vec::new(),
            inherited_conformance_defaults: Vec::new(),
            field_applications: Vec::new(),
            type_refusals: Vec::new(),
            metrics: TypedMetrics::default(),
            coercions_index: SparseEntryIndex::default(),
            member_fields_index: ExpressionEntryIndex::Empty,
            call_targets_index: ExpressionEntryIndex::Empty,
            trait_method_calls_index: ExpressionEntryIndex::Empty,
            applied_call_arguments_index: SparseEntryIndex::default(),
            trait_default_calls_index: SparseEntryIndex::default(),
            field_applications_index: SparseEntryIndex::default(),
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

    /// Record Build declarations deliberately excluded from product typing.
    /// A missing type alone never authorizes omitting a machine.
    pub fn record_build_only_machine(&mut self, item_slot: u32) {
        if let Err(position) = self.build_only_machines.binary_search(&item_slot) {
            self.build_only_machines.insert(position, item_slot);
        }
    }

    pub fn is_build_only_machine(&self, item_slot: u32) -> bool {
        self.build_only_machines.binary_search(&item_slot).is_ok()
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
    #[inline]
    pub fn record_coercion(&mut self, entry: CoercionEntry) {
        self.coercions_index.record(
            &mut self.coercions,
            entry,
            |existing| existing.expression_slot,
            hash_u32_key,
        );
    }

    /// Looks up the [`CoercionEntry`] for `expression_slot` in O(1).
    #[inline]
    pub fn coercion_for_expression(&self, expression_slot: u32) -> Option<CoercionEntry> {
        let position = self.coercions_index.find(
            &self.coercions,
            expression_slot,
            |entry| entry.expression_slot,
            hash_u32_key,
        )?;
        Some(self.coercions[position])
    }

    /// Keep the declaration behind a qualified or generic binding use. Its pooled type
    /// can share a carrier with a differently qualified application.
    pub fn record_binding_reference(&mut self, expression_slot: u32, type_reference_slot: u32) {
        let encoded = type_reference_slot
            .checked_add(1)
            .expect("type reference index fits u32");
        self.binding_references
            .ensure_slot_capacity(expression_slot as usize + 1);
        assert!(self.binding_references.set_raw(expression_slot, encoded));
    }

    pub fn binding_reference(&self, expression_slot: u32) -> Option<u32> {
        self.binding_references
            .get_raw(expression_slot)
            .map(|encoded| encoded - 1)
    }

    /// Records or updates a sparse member-field binding keyed by `expression_slot` in O(1) amortized time.
    #[inline]
    pub fn record_member_field(&mut self, expression_slot: u32, field_symbol: u32) {
        self.member_fields_index.record(
            &mut self.member_fields,
            MemberFieldEntry {
                expression_slot,
                field_symbol,
            },
            self.expr_types.len(),
            |existing| existing.expression_slot,
        );
    }

    /// Looks up the resolved field symbol for member-access `expression_slot` in O(1).
    #[inline]
    pub fn member_field_for_expression(&self, expression_slot: u32) -> Option<u32> {
        let position =
            self.member_fields_index
                .find(&self.member_fields, expression_slot, |entry| {
                    entry.expression_slot
                })?;
        Some(self.member_fields[position].field_symbol)
    }

    #[inline]
    pub fn record_trait_default_call(&mut self, call: TraitDefaultCall) {
        self.trait_default_calls_index.record(
            &mut self.trait_default_calls,
            call,
            |entry| entry.expression_slot,
            hash_u32_key,
        );
    }

    #[inline]
    pub fn trait_default_call(&self, expression_slot: u32) -> Option<&TraitDefaultCall> {
        let position = self.trait_default_calls_index.find(
            &self.trait_default_calls,
            expression_slot,
            |entry| entry.expression_slot,
            hash_u32_key,
        )?;
        self.trait_default_calls.get(position)
    }

    /// Records or updates a sparse overloaded call target keyed by `expression_slot` in O(1) amortized time.
    #[inline]
    pub fn record_call_target(&mut self, expression_slot: u32, target_symbol: u32) {
        self.call_targets_index.record(
            &mut self.call_targets,
            CallTargetEntry {
                expression_slot,
                target_symbol,
            },
            self.expr_types.len(),
            |existing| existing.expression_slot,
        );
    }

    /// Looks up the resolved call target symbol for `expression_slot` in O(1).
    #[inline]
    pub fn call_target_for_expression(&self, expression_slot: u32) -> Option<u32> {
        let position =
            self.call_targets_index
                .find(&self.call_targets, expression_slot, |entry| {
                    entry.expression_slot
                })?;
        Some(self.call_targets[position].target_symbol)
    }

    /// The subject type disambiguates equally named members of the imported module.
    pub fn bind_carrier_domain(&mut self, slot: u32, symbol: u32) {
        match self
            .carrier_domains
            .binary_search_by_key(&slot, |entry| entry.0)
        {
            Ok(index) => self.carrier_domains[index].1 = symbol,
            Err(index) => self.carrier_domains.insert(index, (slot, symbol)),
        }
    }

    pub fn carrier_domain(&self, slot: u32) -> Option<u32> {
        let index = self
            .carrier_domains
            .binary_search_by_key(&slot, |entry| entry.0)
            .ok()?;
        Some(self.carrier_domains[index].1)
    }

    pub fn record_build_method(
        &mut self,
        slot: u32,
        method: language_core::build_operations::BuildFacetMethod,
    ) {
        match self
            .build_methods
            .binary_search_by_key(&slot, |entry| entry.0)
        {
            Ok(index) => self.build_methods[index].1 = method,
            Err(index) => self.build_methods.insert(index, (slot, method)),
        }
    }

    pub fn build_method(
        &self,
        slot: u32,
    ) -> Option<language_core::build_operations::BuildFacetMethod> {
        let index = self
            .build_methods
            .binary_search_by_key(&slot, |entry| entry.0)
            .ok()?;
        Some(self.build_methods[index].1)
    }

    /// Store the requirement implemented by a resolved conformance member.
    pub fn bind_projected_method(&mut self, member: u32, method: TraitMethodId) {
        let slot = member as usize;
        if slot >= self.projected_methods.len() {
            self.projected_methods.resize(slot + 1, None);
        }
        self.projected_methods[slot] = Some(method);
    }

    pub fn projected_method(&self, member: u32) -> Option<TraitMethodId> {
        self.projected_methods
            .get(member as usize)
            .copied()
            .flatten()
    }

    pub fn record_trait_method(&mut self, expression_slot: u32, method: TraitMethodId) {
        self.trait_method_calls_index.record(
            &mut self.trait_method_calls,
            TraitMethodCall {
                expression_slot,
                method,
            },
            self.expr_types.len(),
            |entry| entry.expression_slot,
        );
    }

    pub fn trait_method(&self, expression_slot: u32) -> Option<TraitMethodId> {
        let position = self.trait_method_calls_index.find(
            &self.trait_method_calls,
            expression_slot,
            |entry| entry.expression_slot,
        )?;
        Some(self.trait_method_calls[position].method)
    }

    #[inline]
    pub fn record_applied_call_argument(
        &mut self,
        expression_slot: u32,
        ordinal: u32,
        argument_type: TypeId,
    ) {
        self.applied_call_arguments_index.record(
            &mut self.applied_call_arguments,
            AppliedCallArgument {
                expression_slot,
                ordinal,
                argument_type,
            },
            |entry| (entry.expression_slot, entry.ordinal),
            hash_call_argument,
        );
    }

    #[inline]
    pub fn applied_call_argument(&self, expression_slot: u32, ordinal: u32) -> Option<TypeId> {
        let position = self.applied_call_arguments_index.find(
            &self.applied_call_arguments,
            (expression_slot, ordinal),
            |entry| (entry.expression_slot, entry.ordinal),
            hash_call_argument,
        )?;
        Some(self.applied_call_arguments[position].argument_type)
    }

    pub fn record_visitors(&mut self, binding: VisitorBinding) {
        match self
            .visitor_bindings
            .binary_search_by_key(&binding.expression_slot, |entry| entry.expression_slot)
        {
            Ok(position) => self.visitor_bindings[position] = binding,
            Err(position) => self.visitor_bindings.insert(position, binding),
        }
    }

    pub fn visitors(&self, expression_slot: u32) -> Option<VisitorBinding> {
        let position = self
            .visitor_bindings
            .binary_search_by_key(&expression_slot, |entry| entry.expression_slot)
            .ok()?;
        Some(self.visitor_bindings[position])
    }

    /// Records or updates an instantiated field type keyed by `(receiver_type, field_symbol)` in O(1) amortized time.
    #[inline]
    pub fn record_field_application(&mut self, entry: FieldApplicationEntry) {
        self.field_applications_index.record(
            &mut self.field_applications,
            entry,
            |existing| (existing.receiver_type, existing.field_symbol),
            hash_field_application_key,
        );
    }

    /// Looks up the instantiated field [`TypeId`] for `(receiver_type, field_symbol)` in O(1).
    #[inline]
    pub fn applied_field_type(&self, receiver_type: TypeId, field_symbol: u32) -> Option<TypeId> {
        let position = self.field_applications_index.find(
            &self.field_applications,
            (receiver_type, field_symbol),
            |entry| (entry.receiver_type, entry.field_symbol),
            hash_field_application_key,
        )?;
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
        for symbol in 1..=150u32 {
            let id = pool.intern_data(symbol);
            assert_eq!(pool.intern_data(symbol), id);
            data_ids.push(id);
        }
        for (i, &id) in data_ids.iter().enumerate() {
            assert_eq!(pool.intern_data((i as u32) + 1), id);
        }

        let tuple_a = pool.intern_tuple(&[TypeId::U64, data_ids[0], TypeId::BOOL]);
        let argument_length_after_first = pool.arguments.len();
        let tuple_b = pool.intern_tuple(&[TypeId::U64, data_ids[0], TypeId::BOOL]);
        assert_eq!(tuple_a, tuple_b);
        assert_eq!(pool.arguments.len(), argument_length_after_first);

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
                    expression_slot: 9,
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
                    expression_slot: 9,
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
                    expression_slot: 9,
                },
            ),
            Some(expr_id)
        );
        assert_eq!(decoded.array_extents.len(), 98);
    }

    #[test]
    fn type_pool_builtin_fast_path_covers_all_seeded_builtins_and_respects_custom_rows() {
        let mut pool = TypePool::new();
        let expected = [
            ((TypeKind::Unit, 0, 0, 0), TypeId::UNIT),
            ((TypeKind::Bool, 0, 0, 0), TypeId::BOOL),
            ((TypeKind::Never, 0, 0, 0), TypeId::NEVER),
            ((TypeKind::Str, 0, 0, 0), TypeId::STR),
            ((TypeKind::Int, 0, 8, 0), TypeId::U8),
            ((TypeKind::Int, 0, 16, 0), TypeId::U16),
            ((TypeKind::Int, 0, 32, 0), TypeId::U32),
            ((TypeKind::Int, 0, 64, 0), TypeId::U64),
            ((TypeKind::Int, 1, 8, 0), TypeId::I8),
            ((TypeKind::Int, 1, 16, 0), TypeId::I16),
            ((TypeKind::Int, 1, 32, 0), TypeId::I32),
            ((TypeKind::Int, 1, 64, 0), TypeId::I64),
            ((TypeKind::Int, 0, 0, 0), TypeId::ADDRESS),
            ((TypeKind::Float, 32, 0, 0), TypeId::F32),
            ((TypeKind::Float, 64, 0, 0), TypeId::F64),
            ((TypeKind::UntypedInt, 0, 0, 0), TypeId::UNTYPED_INT),
            ((TypeKind::UntypedFloat, 0, 0, 0), TypeId::UNTYPED_FLOAT),
        ];
        for ((kind, d1, d2, d3), id) in expected {
            assert_eq!(pool.intern(kind, d1, d2, d3), id);
        }
        assert!(
            pool.intern_index.buckets.is_empty(),
            "builtin fast path should not allocate intern buckets"
        );
        // Non-canonical width integer still interns into the row table.
        let i128_ty = pool.intern(TypeKind::Int, 1, 128, 0);
        assert_eq!(i128_ty.raw(), TypeId::UNTYPED_FLOAT.raw() + 1);
        assert_eq!(pool.intern(TypeKind::Int, 1, 128, 0), i128_ty);

        // Hand-built pool with non-standard row ordering falls back safely to indexed interning.
        let mut custom = TypePool {
            rows: vec![TypeRow {
                kind: TypeKind::Bool,
                data_first: 0,
                data_second: 0,
                data_third: 0,
            }],
            arguments: Vec::new(),
            array_extents: Vec::new(),
            intern_index: TypeRowIndex::default(),
            extent_index: ArrayExtentIndex::default(),
        };
        assert_eq!(custom.intern(TypeKind::Bool, 0, 0, 0), TypeId::UNIT);
        assert_eq!(custom.intern(TypeKind::Unit, 0, 0, 0), TypeId::BOOL);
    }

    #[test]
    fn type_pool_slice_backed_interning_avoids_argument_growth_on_hits_and_matches_rebuild() {
        let mut pool = TypePool::new();
        let tuple = pool.intern_tuple(&[TypeId::U32, TypeId::BOOL, TypeId::STR]);
        let generic_instance_type =
            pool.intern_generic_instance(77, &[TypeId::U64.raw(), tuple.raw()]);
        let mach = pool.intern_machine(&[generic_instance_type, TypeId::I32], TypeId::BOOL);
        let empty_tuple = pool.intern_tuple(&[]);
        let empty_mach = pool.intern_machine(&[], TypeId::UNIT);
        let argument_length = pool.arguments.len();

        // Repeated hits must not touch `arguments` even across bucket grows.
        for symbol in 1..=200u32 {
            let _ = pool.intern_data(symbol);
        }
        assert_eq!(
            pool.intern_tuple(&[TypeId::U32, TypeId::BOOL, TypeId::STR]),
            tuple
        );
        assert_eq!(
            pool.intern_generic_instance(77, &[TypeId::U64.raw(), tuple.raw()]),
            generic_instance_type
        );
        assert_eq!(
            pool.intern_machine(&[generic_instance_type, TypeId::I32], TypeId::BOOL),
            mach
        );
        assert_eq!(pool.intern_tuple(&[]), empty_tuple);
        assert_eq!(pool.intern_machine(&[], TypeId::UNIT), empty_mach);
        assert_eq!(pool.arguments.len(), argument_length);

        // Rebuilt index from decoded rows must match hashes identically.
        let mut decoded = TypePool {
            rows: pool.rows.clone(),
            arguments: pool.arguments.clone(),
            array_extents: pool.array_extents.clone(),
            intern_index: TypeRowIndex::default(),
            extent_index: ArrayExtentIndex::default(),
        };
        decoded.prepare_intern_index();
        for types in [&pool, &decoded] {
            let args = [TypeId::U64.raw(), tuple.raw()];
            assert_eq!(
                types.generic_instance(77, &args),
                Some(generic_instance_type)
            );
            assert_eq!(types.generic_instance(78, &args), None);
            assert_eq!(
                types.generic_instance(77, &[tuple.raw(), TypeId::U64.raw()]),
                None
            );
            assert_eq!(types.generic_instance(77, &args[..1]), None);
        }
        assert_eq!(
            decoded.intern_tuple(&[TypeId::U32, TypeId::BOOL, TypeId::STR]),
            tuple
        );
        assert_eq!(
            decoded.intern_generic_instance(77, &[TypeId::U64.raw(), tuple.raw()]),
            generic_instance_type
        );
        assert_eq!(
            decoded.intern_machine(&[generic_instance_type, TypeId::I32], TypeId::BOOL),
            mach
        );
        assert_eq!(decoded.intern_tuple(&[]), empty_tuple);
        assert_eq!(decoded.intern_machine(&[], TypeId::UNIT), empty_mach);
        assert_eq!(decoded.arguments.len(), argument_length);
    }

    #[test]
    fn sparse_entry_index_grows_preserves_updates_on_duplicate_keys() {
        let mut entries = Vec::new();
        let mut index = SparseEntryIndex::default();

        for i in 0..200u32 {
            index.record(
                &mut entries,
                CallTargetEntry {
                    expression_slot: i * 3 + 1,
                    target_symbol: 1000 + i,
                },
                |e| e.expression_slot,
                hash_u32_key,
            );
        }
        assert_eq!(entries.len(), 200);
        for i in 0..200u32 {
            let pos = index
                .find(&entries, i * 3 + 1, |e| e.expression_slot, hash_u32_key)
                .expect("recorded key should resolve after bucket grows");
            assert_eq!(entries[pos].target_symbol, 1000 + i);
        }
        assert_eq!(
            index.find(&entries, 999_999, |e| e.expression_slot, hash_u32_key),
            None
        );

        index.record(
            &mut entries,
            CallTargetEntry {
                expression_slot: 1,
                target_symbol: 9999,
            },
            |entry| entry.expression_slot,
            hash_u32_key,
        );
        assert_eq!(
            index
                .find(&entries, 1, |e| e.expression_slot, hash_u32_key)
                .map(|p| entries[p].target_symbol),
            Some(9999)
        );
        index.record(
            &mut entries,
            CallTargetEntry {
                expression_slot: 777_777,
                target_symbol: 42,
            },
            |e| e.expression_slot,
            hash_u32_key,
        );
        assert_eq!(
            index
                .find(&entries, 1, |e| e.expression_slot, hash_u32_key)
                .map(|p| entries[p].target_symbol),
            Some(9999)
        );
        assert_eq!(
            index
                .find(&entries, 777_777, |e| e.expression_slot, hash_u32_key)
                .map(|p| entries[p].target_symbol),
            Some(42)
        );
    }

    #[test]
    fn expression_entry_index_uses_dense_slots_and_promotes_out_of_range_slots() {
        let mut table = TypedSideTable::from_counts(TypedSideTableCounts {
            expression_count: 64,
            type_reference_count: 0,
            item_count: 0,
            statement_count: 0,
            symbol_count: 0,
        });
        assert!(matches!(
            table.call_targets_index,
            ExpressionEntryIndex::Empty
        ));

        for slot in (0..64u32).step_by(3) {
            table.record_call_target(slot, 500 + slot);
            table.record_member_field(slot, 900 + slot);
        }
        assert!(matches!(
            table.call_targets_index,
            ExpressionEntryIndex::Dense { .. }
        ));
        assert!(matches!(
            table.member_fields_index,
            ExpressionEntryIndex::Dense { .. }
        ));

        // Update in place in dense mode.
        table.record_call_target(6, 7777);
        assert_eq!(table.call_target_for_expression(6), Some(7777));
        assert_eq!(table.call_target_for_expression(7), None);
        assert_eq!(table.call_target_for_expression(999), None);
        assert_eq!(table.member_field_for_expression(9), Some(909));

        table.record_call_target(3, 8888);
        assert_eq!(table.call_target_for_expression(3), Some(8888));
        table.record_call_target(10, 1234);
        assert!(matches!(
            table.call_targets_index,
            ExpressionEntryIndex::Dense { .. }
        ));
        assert_eq!(table.call_target_for_expression(3), Some(8888));
        assert_eq!(table.call_target_for_expression(10), Some(1234));

        // Out-of-range slot transitions cleanly to Sparse without losing existing bindings.
        table.record_call_target(128, 4242);
        assert!(matches!(
            table.call_targets_index,
            ExpressionEntryIndex::Sparse(_)
        ));
        assert_eq!(table.call_target_for_expression(3), Some(8888));
        assert_eq!(table.call_target_for_expression(6), Some(7777));
        assert_eq!(table.call_target_for_expression(10), Some(1234));
        assert_eq!(table.call_target_for_expression(128), Some(4242));
    }
}
