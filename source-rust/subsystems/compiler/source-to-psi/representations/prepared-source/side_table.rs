// Additive zero-copy Stage 04 prepared side-table over frozen syntax and typing
// slots. Every table uses flat contiguous `Vec`s addressed by 1-based `u32` IDs
// (`0 = NONE_SENTINEL`) and `DenseSliceRange` headers, so generic
// specializations share the frozen template body without cloning `SyntaxTrees`
// or fragmenting the heap with `Vec<Vec<_>>`.
//
// How the data flows:
// - Compile-time constants live in `const_values` (inline `Copy` scalars) plus
//   the deduplicated `evaluated_constants` pool for rich payloads, indexed by
//   1-based `ConstValueId`. Expression constants use direct positions. Sparse symbol mappings use
//   flat open-addressed `SparseEntryIndex` tables (`0 = empty`, `1..=N = slot`)
//   for O(1) lookup/update without `HashMap`/`BTreeMap` or `Vec::insert` shifts.
// - Generic and monomorphic specializations live in `specs`, keyed by
//   `(declaration_symbol_id, type_args, type_arg_refs)` via `SpecLookupIndex`
//   with a 64-bit FNV-1a key hash. Each new specialization appends zeroed
//   slices of length `body_expression_count` into four flat backing vectors
//   (`spec_expr_types`, `spec_expr_symbols`, `spec_expr_coercions`,
//   `spec_expr_consts`).
// - Closed call targets, provider bindings, settled `FixedLayout` evaluations,
//   metrics, and fail-closed `PrepareRefusal` records live alongside in flat
//   vectors. Open-addressed indices track `indexed_len` / `indexed_specs` and
//   fall back cleanly to a scan (then rebuild on the next write) if a caller
//   mutates the backing `Vec` directly.

// Scope boundary: this module holds pure `u32` slot indices and carries no
// dependency on `syntax-trees` or `symbol-resolved-trees` so `check-boundary`
// stays green. It stores prepared facts only and never performs AST rewriting.

// Provenance: mirrors the Omega-written side-table at
// `source/subsystems/compiler/source-to-psi/representations/prepared-source/prepared_syntax_side_table.omg`
// and `wiki/drafts/designs/compiler_pipeline_architecture.md`. Unit tests live
// in `side_table/tests.rs` and the inline `spec_lookup_index_tests` module.

use core::ops::Range;

use numeric_literals::EvaluatedConstant;

/// One-based positions keyed by dense syntax slot. Keep insertion order for
/// lowering and update the index and rows together, including after decoding.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ExpressionConstants {
    positions: Vec<u32>,
    rows: Vec<ExpressionConstEntry>,
}
impl ExpressionConstants {
    fn lookup(&self, slot: u32) -> Option<&ExpressionConstEntry> {
        let position = self.positions.get(slot as usize)?.checked_sub(1)?;
        Some(&self.rows[position as usize])
    }

    fn record(&mut self, entry: ExpressionConstEntry) {
        let slot = entry.expression_slot as usize;
        if slot >= self.positions.len() {
            self.positions
                .resize(slot.checked_add(1).expect("expression slot fits usize"), 0);
        }
        let position = &mut self.positions[slot];
        if *position == 0 {
            *position = u32::try_from(self.rows.len() + 1).expect("expression row count fits u32");
            self.rows.push(entry);
        } else {
            self.rows[(*position - 1) as usize] = entry;
        }
    }
}
impl std::ops::Deref for ExpressionConstants {
    type Target = [ExpressionConstEntry];
    fn deref(&self) -> &Self::Target {
        &self.rows
    }
}
impl<'rows> IntoIterator for &'rows ExpressionConstants {
    type Item = &'rows ExpressionConstEntry;
    type IntoIter = std::slice::Iter<'rows, ExpressionConstEntry>;
    fn into_iter(self) -> Self::IntoIter {
        self.rows.iter()
    }
}

#[cfg(test)]
mod tests;

/// Sentinel value marking an absent or unbound entry in dense `u32` side-tables.
pub const NONE_SENTINEL: u32 = 0;

/// Dense 1-based specialization identifier (`0` is reserved as [`Self::NONE`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SpecId(u32);

impl SpecId {
    /// Sentinel value marking an absent specialization in dense tables.
    pub const NONE: u32 = NONE_SENTINEL;

    /// Wraps a raw 1-based specialization ID, returning `None` for `0` (`NONE`).
    #[inline]
    pub const fn new(raw: u32) -> Option<Self> {
        if raw == Self::NONE {
            None
        } else {
            Some(Self(raw))
        }
    }

    /// Converts a 0-based specialization table slot into its 1-based [`SpecId`].
    #[inline]
    pub fn from_zero_based(slot_index: usize) -> Self {
        let one_based = u32::try_from(slot_index)
            .ok()
            .and_then(|value| value.checked_add(1))
            .expect("specialization id exceeds u32");
        Self(one_based)
    }

    /// Raw nonzero 1-based `u32` representation.
    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Zero-based index into [`PreparedSideTable::specs`].
    #[inline]
    pub const fn zero_based_index(self) -> usize {
        (self.0 - 1) as usize
    }
}

/// Dense 1-based constant-value pool identifier (`0` is reserved as [`Self::NONE`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ConstValueId(u32);

impl ConstValueId {
    /// Sentinel value marking an absent constant value in dense tables.
    pub const NONE: u32 = NONE_SENTINEL;

    /// Wraps a raw 1-based constant value ID, returning `None` for `0` (`NONE`).
    #[inline]
    pub const fn new(raw: u32) -> Option<Self> {
        if raw == Self::NONE {
            None
        } else {
            Some(Self(raw))
        }
    }

    /// Converts a 0-based pool slot into its 1-based [`ConstValueId`].
    #[inline]
    pub fn from_zero_based(slot_index: usize) -> Self {
        let one_based = u32::try_from(slot_index)
            .ok()
            .and_then(|value| value.checked_add(1))
            .expect("constant value id exceeds u32");
        Self(one_based)
    }

    /// Raw nonzero 1-based `u32` representation.
    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Zero-based index into [`PreparedSideTable::const_values`].
    #[inline]
    pub const fn zero_based_index(self) -> usize {
        (self.0 - 1) as usize
    }
}

/// Contiguous `(offset, length)` range header addressing a slice inside a flat
/// backing `Vec` without per-specialization heap allocations.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct DenseSliceRange {
    pub offset: u32,
    pub length: u32,
}

impl DenseSliceRange {
    /// Empty slice range at offset `0`.
    pub const EMPTY: Self = Self {
        offset: 0,
        length: 0,
    };

    /// Creates a new contiguous slice range header.
    #[inline]
    pub const fn new(offset: u32, length: u32) -> Self {
        Self { offset, length }
    }

    /// Returns `true` when this slice contains no elements.
    #[inline]
    pub const fn is_empty(self) -> bool {
        self.length == 0
    }

    /// Converts this header to a `usize` range for indexing into its flat backing vector.
    #[inline]
    pub const fn as_usize_range(self) -> Range<usize> {
        let start = self.offset as usize;
        let end = start + (self.length as usize);
        start..end
    }

    /// Resolves a local index within this slice to an absolute backing-vector index.
    #[inline]
    pub const fn backing_index(self, local_index: u32) -> Option<usize> {
        if local_index < self.length {
            Some((self.offset as usize) + (local_index as usize))
        } else {
            None
        }
    }
}

// :SpecArgTagSpace
// Specialization `spec_type_args` entries pack four disjoint namespaces into
// the top two bits of a `u32` so heterogeneous static arguments stay in one
// flat `Vec<u32>`:
//   0x0000_0000..0x3fff_ffff  TypeId / small-literal entries
//   0x4000_0001..0x5fff_ffff  Static declaration symbol IDs (`encode_spec_symbol`)
//   0x6000_0000..0x7fff_ffff  Unevaluated `StaticSyntaxArgument` indices (`syntax_argument`)
//   0x8000_0000..0xbfff_ffff  1-based `ConstValueId` (`encode_spec_const_value`)
//   0xc000_0000..0xffff_ffff  Applied callable `SpecId` (`encode_spec_callable`)

/// Tag bit identifying a [`ConstValueId`] carried inside a specialization's `spec_type_args`
/// slice (disjoint from `0x0000_0000..0x3fff_ffff` `TypeId`/small-literal entries and
/// `0x4000_0000..0x7fff_ffff` FNV-1a symbol/slot hash tags).
pub const SPEC_ARG_CONST_VALUE_TAG: u32 = 0x8000_0000;

/// Encodes a 1-based [`ConstValueId`] for storage in a specialization's `spec_type_args` slice.
#[inline]
pub const fn encode_spec_const_value(value_id: ConstValueId) -> u32 {
    SPEC_ARG_CONST_VALUE_TAG | (value_id.raw() & 0x3fff_ffff)
}

/// Decodes a [`ConstValueId`] previously encoded with [`encode_spec_const_value`].
#[inline]
pub fn decode_spec_const_value(raw_argument: u32) -> Option<ConstValueId> {
    ((raw_argument & 0xc000_0000) == SPEC_ARG_CONST_VALUE_TAG)
        .then(|| ConstValueId::new(raw_argument & 0x3fff_ffff))
        .flatten()
}

// :SpecArgTagSpace
/// Static declarations and unevaluated syntax occupy disjoint parts of the
/// non-type argument range. Never mask a declaration into another symbol.
pub fn encode_spec_symbol(symbol: u32) -> Option<u32> {
    (1..0x2000_0000)
        .contains(&symbol)
        .then_some(0x4000_0000 | symbol)
}

pub fn decode_spec_symbol(argument: u32) -> Option<u32> {
    (0x4000_0001..0x6000_0000)
        .contains(&argument)
        .then_some(argument & 0x1fff_ffff)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StaticSyntaxArgument {
    TypeReference(u32),
    Projection {
        call_slot: u32,
        ordinal: u32,
    },
    FixedWidthInt {
        signed: bool,
        bits: u16,
    },
    RequirementBinding {
        machine_symbol: u32,
        trait_symbol: u32,
        requirement_ordinal: u32,
    },
}

// :SpecArgTagSpace
/// Applied callable arguments occupy the remaining two-bit namespace.
const SPEC_CALLABLE: u32 = 0xc000_0000;

pub fn encode_spec_callable(target: SpecId) -> u32 {
    assert_eq!(target.raw() & SPEC_CALLABLE, 0);
    SPEC_CALLABLE | target.raw()
}

pub fn decode_spec_callable(argument: u32) -> Option<SpecId> {
    (argument & SPEC_CALLABLE == SPEC_CALLABLE)
        .then(|| SpecId::new(argument & !SPEC_CALLABLE))
        .flatten()
}

/// High-bit namespace tag for synthesized conformance-member machine symbol IDs
/// that do not carry their own root `ItemHandle` symbol.
pub const CONFORMANCE_METHOD_SYMBOL_TAG: u32 = 0x8000_0000;

/// Encodes a conformance item's `conformance_symbol_id` and `member_index` into a
/// deterministic synthesized symbol ID for `PreparedSideTable` machine specializations.
#[inline]
pub const fn encode_conformance_method_symbol(
    conformance_symbol_id: u32,
    member_index: usize,
) -> u32 {
    CONFORMANCE_METHOD_SYMBOL_TAG
        | ((conformance_symbol_id & 0x000f_ffff) << 10)
        | ((member_index as u32) & 0x03ff)
}

/// Decodes a synthesized conformance-member symbol ID into `(conformance_symbol_id, member_index)`.
#[inline]
pub const fn decode_conformance_method_symbol(symbol_id: u32) -> Option<(u32, usize)> {
    if (symbol_id & CONFORMANCE_METHOD_SYMBOL_TAG) == 0 {
        return None;
    }
    let conformance_symbol_id = (symbol_id >> 10) & 0x000f_ffff;
    let member_index = (symbol_id & 0x03ff) as usize;
    Some((conformance_symbol_id, member_index))
}

/// Compact evaluated compile-time constant value stored in [`PreparedSideTable::const_values`].
///
/// Primitive scalars and nullary sum constructors are stored inline (`Copy`);
/// arbitrary-precision or composite encoded constants reference an entry in
/// [`PreparedSideTable::evaluated_constants`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PreparedConstValue {
    Uint(u64),
    Int(i64),
    Bool(bool),
    FloatBits(u64),
    NullaryCase { symbol_id: u32 },
    EvaluatedRef { index: u32 },
}

/// Payloads are interned in topological order. A receipt is only for external
/// declaration transport. It is never parsed to recover a type or an element.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PreparedPayload {
    Receipt,
    Bytes(std::sync::Arc<[u8]>),
    Word(i64),
    Signed(i128),
    Unsigned(u128),
    DeferredLayout {
        expression_slot: u32,
    },
    Array(std::sync::Arc<[PreparedConstValue]>),
    Record {
        owner: Option<symbols::SymbolHandle>,
        application: Option<typed_trees::side_table::TypeId>,
        name: Box<str>,
        fields: std::sync::Arc<[(Box<str>, PreparedConstValue)]>,
    },
    Case {
        variant: Box<str>,
        fields: std::sync::Arc<[(Box<str>, PreparedConstValue)]>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PreparedConstant {
    payload: PreparedPayload,
    receipt: EvaluatedConstant,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
#[repr(u8)]
pub enum ConstEvalState {
    #[default]
    Unvisited = 0,
    InProgress = 1,
    Evaluated = 2,
}

/// Sparse evaluated constant entry keyed by 1-based declaration `symbol_id`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SymbolConstEntry {
    pub symbol_id: u32,
    pub value_id: ConstValueId,
}

/// Sparse evaluated constant entry keyed by monomorphic dense `expression_slot`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExpressionConstEntry {
    pub expression_slot: u32,
    pub value_id: ConstValueId,
}

/// Sparse cycle-tracking state entry keyed by 1-based declaration `symbol_id`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SymbolConstEvalStateEntry {
    pub symbol_id: u32,
    pub state: ConstEvalState,
}

/// Resolved call target for a prepared call site (mirrors `CallTarget` in Omega).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub enum PreparedCallTarget {
    #[default]
    Missing,
    Machine {
        spec_id: SpecId,
    },
    Boundary {
        application_id: u32,
    },
    Selection {
        request_id: u32,
    },
    Provider {
        binding_index: u32,
    },
}

/// Sparse per-specialization resolved call target keyed by
/// `(caller_spec, local_expression_index)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ClosedCallEntry {
    pub caller_spec: SpecId,
    pub local_expression_index: u32,
    pub target: PreparedCallTarget,
}

/// Kind of provider binding resolved during Stage 04 preparation.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ProviderBindingKind {
    #[default]
    Capability = 0,
    ExternMachine = 1,
    HostService = 2,
    TargetConstant = 3,
    BoundaryRequirement = 4,
}

/// Flat sorted provider binding mapping a required declaration (and optional
/// specialization) to its admitted provider declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProviderBindingEntry {
    pub requirement_symbol_id: u32,
    pub specialization: Option<SpecId>,
    pub provider_symbol_id: u32,
    pub kind: ProviderBindingKind,
    pub binding_slot: u32,
}

/// One specialization header in [`PreparedSideTable::specs`], keyed by
/// `(declaration_symbol_id, type_args)`.
///
/// All variable-length type arguments and per-specialization expression data
/// live in flat contiguous backing vectors addressed by [`DenseSliceRange`]
/// headers so frozen syntax trees are never cloned per specialization.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SpecializationEntry {
    /// Method whose conformance selects sibling requirements for a local helper.
    pub enclosing_method: Option<SpecId>,
    pub declaration_symbol_id: u32,
    pub declaration_index: u32,
    pub is_nested: bool,
    pub type_args: DenseSliceRange,
    pub type_arg_refs: DenseSliceRange,
    pub key_hash: u64,
    pub body_expression_base: u32,
    pub body_expression_count: u32,
    pub specialized_types: DenseSliceRange,
    pub specialized_symbols: DenseSliceRange,
    pub specialized_coercions: DenseSliceRange,
    pub specialized_consts: DenseSliceRange,
}

/// Open-addressed hash table indexing [`PreparedSideTable::specs`] by
/// `(declaration_symbol_id, type_args)` in O(1) without hash maps or `Vec::insert`.
#[derive(Debug, Clone, Default)]
struct SpecLookupIndex {
    /// 1-based [`SpecId`] raw values (`0` = empty slot).
    buckets: Vec<u32>,
    indexed_specs: usize,
}

/// Flat power-of-two open-addressed index (`0 = empty`, `1..=N = 1-based entry index`)
/// backing sparse side-table vectors in O(1) amortized time without `HashMap`/`BTreeMap`
/// or `Vec::insert` shifts.
#[derive(Debug, Clone, Default)]
struct SparseEntryIndex<const INTERN: bool = false> {
    buckets: Vec<u32>,
    indexed_len: usize,
}

impl<const INTERN: bool> SparseEntryIndex<INTERN> {
    fn rebuild<T, K: Copy + Eq>(
        &mut self,
        entries: &[T],
        min_entries: usize,
        key_of: impl Fn(&T) -> K,
        hash_key: impl Fn(K) -> usize,
    ) {
        let needed = entries.len().max(min_entries);
        let capacity = needed.saturating_mul(2).next_power_of_two().max(16);
        self.buckets.clear();
        self.buckets.resize(capacity, 0);
        let mask = capacity - 1;
        for (index, entry) in entries.iter().enumerate() {
            let key = key_of(entry);
            let mut bucket = hash_key(key) & mask;
            loop {
                let slot = self.buckets[bucket];
                if slot == 0 || key_of(&entries[(slot - 1) as usize]) == key {
                    // Interning keeps the first ID. Updatable tables prefer
                    // the last row, matching their reverse-linear fallback.
                    if slot == 0 || !INTERN {
                        self.buckets[bucket] = (index as u32) + 1;
                    }
                    break;
                }
                bucket = (bucket + 1) & mask;
            }
        }
        self.indexed_len = entries.len();
    }

    /// Inserts or updates `entry` by key in O(1) amortized time.
    /// Returns the entry's zero-based position and whether it was appended.
    fn record<T, K: Copy + Eq>(
        &mut self,
        entries: &mut Vec<T>,
        entry: T,
        key_of: impl Fn(&T) -> K,
        hash_key: impl Fn(K) -> usize,
    ) -> (usize, bool) {
        assert!(
            entries.len() < u32::MAX as usize,
            "sparse prepared side-table exceeds u32"
        );
        if self.indexed_len != entries.len()
            || self.buckets.is_empty()
            || (entries.len() + 1).saturating_mul(2) > self.buckets.len()
        {
            self.rebuild(entries, entries.len() + 1, &key_of, &hash_key);
        }
        let key = key_of(&entry);
        let mask = self.buckets.len() - 1;
        let mut bucket = hash_key(key) & mask;
        loop {
            let slot = self.buckets[bucket];
            if slot == 0 {
                entries.push(entry);
                self.buckets[bucket] = entries.len() as u32;
                self.indexed_len = entries.len();
                return (entries.len() - 1, true);
            }
            let position = (slot - 1) as usize;
            if key_of(&entries[position]) == key {
                if !INTERN {
                    entries[position] = entry;
                }
                return (position, false);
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
        hash_key: impl Fn(K) -> usize,
    ) -> Option<usize> {
        if entries.is_empty() {
            return None;
        }
        if self.indexed_len == entries.len() && !self.buckets.is_empty() {
            let mask = self.buckets.len() - 1;
            let mut bucket = hash_key(key) & mask;
            loop {
                let slot = self.buckets[bucket];
                if slot == 0 {
                    return None;
                }
                let position = (slot - 1) as usize;
                if key_of(&entries[position]) == key {
                    return Some(position);
                }
                bucket = (bucket + 1) & mask;
            }
        }
        // Fallback if `entries` was mutated directly outside the indexed setters.
        entries.iter().rposition(|entry| key_of(entry) == key)
    }
}

/// Open-addressed hash index deduplicating [`PreparedSideTable::evaluated_constants`]
/// in O(1) amortized time without `HashMap` or linear scans.
#[derive(Debug, Clone, Default)]
struct EvaluatedConstantIndex {
    /// 1-based index into [`PreparedSideTable::evaluated_constants`] (`0` = empty slot).
    buckets: Vec<u32>,
    /// Parallel [`ConstValueId`] for each slot in [`PreparedSideTable::evaluated_constants`].
    const_ids: Vec<ConstValueId>,
    indexed_len: usize,
}

impl EvaluatedConstantIndex {
    fn rebuild(
        &mut self,
        entries: &[PreparedConstant],
        const_values: &[PreparedConstValue],
        min_entries: usize,
    ) {
        let needed = entries.len().max(min_entries);
        let capacity = needed.saturating_mul(2).next_power_of_two().max(16);
        self.buckets.clear();
        self.buckets.resize(capacity, 0);
        if self.const_ids.len() != entries.len() {
            self.const_ids.clear();
            self.const_ids.reserve(entries.len());
            for entry_index in 0..entries.len() {
                let target = PreparedConstValue::EvaluatedRef {
                    index: entry_index as u32,
                };
                let value_id = const_values
                    .iter()
                    .position(|existing| *existing == target)
                    .map(ConstValueId::from_zero_based)
                    .unwrap_or_else(|| ConstValueId::from_zero_based(0));
                self.const_ids.push(value_id);
            }
        }
        let mask = capacity - 1;
        for (index, entry) in entries.iter().enumerate() {
            let mut bucket = hash_evaluated_constant(&entry.receipt) & mask;
            loop {
                let slot = self.buckets[bucket];
                if slot == 0 {
                    self.buckets[bucket] = (index as u32) + 1;
                    break;
                }
                if entries[(slot - 1) as usize] == *entry {
                    break;
                }
                bucket = (bucket + 1) & mask;
            }
        }
        self.indexed_len = entries.len();
    }
}

/// Fail-closed Stage 04 preparation refusal kinds (mirrors `PREP_REFUSAL_*` in Omega).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum PrepareRefusalKind {
    NonConstExpression = 1,
    ConstOverflow = 2,
    DivisionByZero = 3,
    UnresolvedCallTarget = 4,
    Capacity = 5,
    InvalidHandle = 6,
    ConstCycle = 7,
    CallArityMismatch = 8,
    StaticArityMismatch = 9,
    CopyConstraint = 10,
    ConformanceMismatch = 11,
    BinderContract = 12,
    DomainApplication = 13,
    TemplateInvalid = 14,
    UnsupportedMeasure = 15,
    UnresolvedProviderBinding = 16,
    SpecializationDepthLimit = 17,
}

/// Structured Stage 04 preparation refusal anchored to a byte span.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PrepareRefusal {
    pub kind: PrepareRefusalKind,
    pub span_start: u64,
    pub span_end: u64,
    pub related_symbol_id: u32,
    pub specialization: Option<SpecId>,
}

/// Stage 04 preparation work counters (mirrors `PreparedMetrics` in Omega).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct PreparedMetrics {
    pub const_folded_count: u32,
    pub projection_folded_count: u32,
    pub call_sites_bound_count: u32,
    pub generic_specializations_count: u32,
    pub provider_bindings_count: u32,
    pub conformance_checks_count: u32,
    pub domain_checks_count: u32,
    pub binder_checks_count: u32,
    pub template_checks_count: u32,
}

/// Computes a deterministic 64-bit FNV-1a key hash over `(declaration_symbol_id, type_args)`.
#[inline]
pub fn hash_specialization_key(declaration_symbol_id: u32, type_arguments: &[u32]) -> u64 {
    hash_specialization_key_with_refs(declaration_symbol_id, type_arguments, &[])
}

/// Computes a deterministic 64-bit FNV-1a key hash over
/// `(declaration_symbol_id, type_args, type_arg_refs)`.
#[inline]
pub fn hash_specialization_key_with_refs(
    declaration_symbol_id: u32,
    type_arguments: &[u32],
    type_arg_refs: &[u64],
) -> u64 {
    const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
    const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

    let mut hash = FNV_OFFSET_BASIS;
    hash ^= u64::from(declaration_symbol_id);
    hash = hash.wrapping_mul(FNV_PRIME);
    hash ^= type_arguments.len() as u64;
    hash = hash.wrapping_mul(FNV_PRIME);
    for &type_arg in type_arguments {
        hash ^= u64::from(type_arg);
        hash = hash.wrapping_mul(FNV_PRIME);
    }
    if !type_arg_refs.is_empty() {
        hash ^= type_arg_refs.len() as u64;
        hash = hash.wrapping_mul(FNV_PRIME);
        for &arg_ref in type_arg_refs {
            hash ^= arg_ref;
            hash = hash.wrapping_mul(FNV_PRIME);
        }
    }
    hash
}

/// One validated field placement inside a settled [`PreparedFixedLayoutEntry`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedFieldStorage {
    /// Zero-based declaration position of the non-erased field in the value data declaration.
    pub declaration_position: u32,
    /// Validated direct byte offset or bit-fragment placement.
    pub storage: semantic_vocabulary::AuthoredFieldStorage,
}

/// One placed `PrivateCallbackSlot` field inside a settled [`PreparedFixedLayoutEntry`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedPrivateFieldStorage {
    /// Stage 02 symbol ID of the `PrivateCallbackSlot` conformance declaration.
    pub slot_symbol_id: u32,
    /// Byte offset inside the enclosing `LayoutStorage` object.
    pub byte_offset: u64,
}

/// Settled compile-time `FixedLayout<Value>` evaluation for one closed
/// `LayoutStorage<Value, Policy>` application and target.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedFixedLayoutEntry {
    /// Interned `TypeId` of the `LayoutStorage<Value, Policy>` application (`0` if synthesized during specialization).
    pub layout_storage_type: u32,
    /// Symbol ID of the wrapped `Value` data declaration.
    pub value_symbol_id: u32,
    /// Symbol ID of the `FixedLayout` conformance policy declaration.
    pub policy_symbol_id: u32,
    /// Resolved `u64` const arguments applied to the policy conformance (in declaration order).
    pub policy_const_args: Vec<u64>,
    /// Target profile name this realization was evaluated for.
    pub target_name: Box<str>,
    pub pointer_size: u64,
    pub pointer_alignment: u64,
    pub case_tag_size: u64,
    pub case_tag_alignment: u64,
    pub little_endian: bool,
    pub policy_identity: Box<str>,
    pub plan_identity: Box<str>,
    pub schema_fields: Vec<typed_trees::PlanLaidSchemaField>,
    pub retired_field_identities: Vec<u64>,
    pub byte_size: u64,
    pub byte_alignment: u64,
    pub field_storages: Vec<PreparedFieldStorage>,
    pub private_fields: Vec<PreparedPrivateFieldStorage>,
    pub is_overlay: bool,
    pub overlay_members: Vec<(u32, u64)>,
    pub tagged: Option<PreparedTaggedLayout>,
}

/// Validated per-case tagged-sum layout payload for one `PreparedFixedLayoutEntry`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedTaggedCase {
    pub key: u64,
    pub identity: Option<u64>,
    pub ordinal: u32,
    pub tag: u64,
    pub fields: Vec<typed_trees::PlanLaidSchemaField>,
    pub retired_payload_identities: Vec<u64>,
    pub field_storages: Vec<PreparedFieldStorage>,
}

/// Validated tagged-sum layout metadata for one `PreparedFixedLayoutEntry`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedTaggedLayout {
    pub tag_byte_offset: u64,
    pub tag_byte_size: u64,
    pub cases: Vec<PreparedTaggedCase>,
}

/// Additive zero-copy Stage 04 prepared side-table.
///
/// All dense and sparse tables live in flat contiguous `Vec`s with zero
/// `HashMap`/`BTreeMap` and pure `u32` slot indexing.
#[derive(Debug, Clone, Default)]
pub struct PreparedSideTable {
    syntax_arguments: Vec<StaticSyntaxArgument>,
    /// Callable TypeId, closed unsigned argument and its encoded specialization argument.
    pub finite_callable_rows: Vec<(u32, u64, u32)>,
    /// Arena pool of compact evaluated constant values indexed by [`ConstValueId`].
    pub const_values: Vec<PreparedConstValue>,
    /// Integer and nullary constructor keys refer directly to the shared pool.
    scalar_index: SparseEntryIndex<true>,
    /// Specialization keys contain constant IDs. Repeated Boolean arguments,
    /// including those folded inside another specialization, share one ID per value.
    boolean_ids: [Option<ConstValueId>; 2],
    /// Side pool of rich encoded constants referenced by [`PreparedConstValue::EvaluatedRef`].
    evaluated_constants: Vec<PreparedConstant>,
    /// Open-addressed hash index deduplicating [`Self::evaluated_constants`] in O(1).
    evaluated_constants_index: EvaluatedConstantIndex,
    /// Sparse declaration constant values keyed by `symbol_id`.
    pub symbol_consts: Vec<SymbolConstEntry>,
    /// Open-addressed hash index over [`Self::symbol_consts`] for O(1) lookup and update.
    symbol_consts_index: SparseEntryIndex,
    /// Sparse monomorphic expression constant values keyed by `expression_slot`.
    pub expression_consts: ExpressionConstants,
    /// Array extent expression slots whose call chain lacks a unique provider.
    pub unbound_extent_slots: Vec<u32>,
    /// Sparse constant evaluation cycle states keyed by `symbol_id`.
    pub const_eval_states: Vec<SymbolConstEvalStateEntry>,
    /// Open-addressed hash index over [`Self::const_eval_states`] for O(1) lookup and update.
    const_eval_states_index: SparseEntryIndex,

    /// Dense specialization headers indexed by 1-based [`SpecId`].
    pub specs: Vec<SpecializationEntry>,
    /// Each closed record visit paired with its field implementations.
    pub record_visitors: Vec<(SpecId, SpecId)>,
    /// Flat contiguous backing buffer of type argument IDs for all [`Self::specs`].
    pub spec_type_args: Vec<u32>,
    /// Flat contiguous backing buffer of packed constrained `TypeReferenceHandle`s for [`Self::specs`].
    pub spec_type_arg_refs: Vec<u64>,
    /// Open-addressed hash index over [`Self::specs`] for O(1) lookup and registration.
    spec_lookup_index: SpecLookupIndex,

    /// Flat contiguous per-specialization specialized `TypeId` slices (`0 = NONE`).
    pub spec_expr_types: Vec<u32>,
    /// Flat contiguous per-specialization resolved trait/method `SymbolId` slices (`0 = NONE`).
    pub spec_expr_symbols: Vec<u32>,
    /// Flat contiguous per-specialization coercion ID slices (`0 = NONE`).
    pub spec_expr_coercions: Vec<u32>,
    /// Flat contiguous per-specialization `ConstValueId` slices (`0 = NONE`).
    pub spec_expr_consts: Vec<u32>,

    /// Per-specialization resolved call targets keyed by
    /// `(caller_spec, local_expression_index)`.
    pub closed_calls: Vec<ClosedCallEntry>,
    /// Open-addressed hash index over [`Self::closed_calls`] for O(1) lookup and update.
    closed_call_index: SparseEntryIndex,
    /// Initializer calls have no caller specialization. A use needs its exact
    /// expression target, while reachability needs all targets of the constant.
    initializer_calls: Vec<(u32, SpecId)>,
    initializer_callees: Vec<(u32, SpecId)>,
    /// (called specialization, formal position, callback specialization).
    /// The formal contract remains necessary when a product retains that body.
    pub initializer_callbacks: Vec<(SpecId, usize, SpecId)>,
    /// Flat sorted provider bindings keyed by `(requirement_symbol_id, specialization)`.
    pub provider_bindings: Vec<ProviderBindingEntry>,
    /// Settled compile-time `FixedLayout` evaluations for closed `LayoutStorage<Value, Policy>` applications.
    pub fixed_layouts: Vec<PreparedFixedLayoutEntry>,
    pub view_layouts: Vec<crate::view_policies::PreparedViewLayout>,
    pub view_access: Vec<crate::view_policies::PreparedViewAccess>,
    pub access_policies: Vec<crate::view_policies::PreparedPolicy>,
    /// Fail-closed Stage 04 preparation refusals in insertion order.
    pub prepare_refusals: Vec<PrepareRefusal>,
    /// Details captured while the offending static arguments are in scope.
    refusal_details: Vec<(usize, Box<str>)>,
    /// Work-trigger counters for `--stats` reporting.
    pub metrics: PreparedMetrics,
}

impl PartialEq for PreparedSideTable {
    fn eq(&self, other: &Self) -> bool {
        self.syntax_arguments == other.syntax_arguments
            && self.const_values == other.const_values
            && self.evaluated_constants == other.evaluated_constants
            && self.symbol_consts == other.symbol_consts
            && self.expression_consts == other.expression_consts
            && self.unbound_extent_slots == other.unbound_extent_slots
            && self.const_eval_states == other.const_eval_states
            && self.specs == other.specs
            && self.spec_type_args == other.spec_type_args
            && self.spec_expr_types == other.spec_expr_types
            && self.spec_expr_symbols == other.spec_expr_symbols
            && self.spec_expr_coercions == other.spec_expr_coercions
            && self.spec_expr_consts == other.spec_expr_consts
            && self.closed_calls == other.closed_calls
            && self.initializer_calls == other.initializer_calls
            && self.initializer_callees == other.initializer_callees
            && self.initializer_callbacks == other.initializer_callbacks
            && self.provider_bindings == other.provider_bindings
            && self.fixed_layouts == other.fixed_layouts
            && self.view_layouts == other.view_layouts
            && self.view_access == other.view_access
            && self.access_policies == other.access_policies
            && self.prepare_refusals == other.prepare_refusals
            && self.refusal_details == other.refusal_details
            && self.metrics == other.metrics
    }
}

impl Eq for PreparedSideTable {}

impl PreparedSideTable {
    /// Releases per-expression specialization, call-target, and constant tables
    /// once Stage 05 has extracted all machine bodies, keeping specialization
    /// headers/type arguments (`specs`, `spec_type_args`) and layout/policy
    /// tables intact for post-lowering assembly.
    pub fn release_body_tables(&mut self) {
        self.syntax_arguments = Vec::new();
        self.const_values = Vec::new();
        self.scalar_index = SparseEntryIndex::default();
        self.evaluated_constants = Vec::new();
        self.evaluated_constants_index = EvaluatedConstantIndex::default();
        self.expression_consts = ExpressionConstants::default();
        self.unbound_extent_slots = Vec::new();
        self.const_eval_states = Vec::new();
        self.const_eval_states_index = SparseEntryIndex::default();
        self.record_visitors = Vec::new();
        self.spec_type_arg_refs = Vec::new();
        self.spec_lookup_index = SpecLookupIndex::default();
        self.spec_expr_types = Vec::new();
        self.spec_expr_symbols = Vec::new();
        self.spec_expr_coercions = Vec::new();
        self.spec_expr_consts = Vec::new();
        self.closed_calls = Vec::new();
        self.closed_call_index = SparseEntryIndex::default();
        self.initializer_calls = Vec::new();
        self.initializer_callees = Vec::new();
        self.initializer_callbacks = Vec::new();
        self.provider_bindings = Vec::new();
    }

    // :SpecArgTagSpace
    pub fn syntax_argument(&mut self, key: StaticSyntaxArgument) -> Option<u32> {
        let index = self
            .syntax_arguments
            .iter()
            .position(|candidate| *candidate == key)
            .unwrap_or_else(|| {
                let next = self.syntax_arguments.len();
                self.syntax_arguments.push(key);
                next
            });
        (index < 0x2000_0000).then_some(0x6000_0000 | index as u32)
    }

    pub fn decode_syntax_argument(&self, raw: u32) -> Option<StaticSyntaxArgument> {
        ((raw & 0xe000_0000) == 0x6000_0000)
            .then(|| {
                self.syntax_arguments
                    .get((raw & 0x1fff_ffff) as usize)
                    .copied()
            })
            .flatten()
    }

    /// Creates an empty [`PreparedSideTable`].
    pub fn new() -> Self {
        Self::default()
    }

    /// Pre-sizes specialization and flat backing buffers from estimated counts.
    pub fn with_capacity(
        specialization_capacity: usize,
        type_arg_capacity: usize,
        specialized_expression_capacity: usize,
    ) -> Self {
        Self {
            specs: Vec::with_capacity(specialization_capacity),
            spec_type_args: Vec::with_capacity(type_arg_capacity),
            spec_lookup_index: SpecLookupIndex::default(),
            spec_expr_types: Vec::with_capacity(specialized_expression_capacity / 8),
            spec_expr_symbols: Vec::new(),
            spec_expr_coercions: Vec::new(),
            spec_expr_consts: Vec::with_capacity(specialized_expression_capacity / 8),
            ..Self::default()
        }
    }

    /// Returns `true` when no Stage 04 preparation refusals have been recorded.
    #[inline]
    pub fn is_ok(&self) -> bool {
        self.prepare_refusals.is_empty()
    }

    // -------------------------------------------------------------------------
    // Compile-time constants
    // -------------------------------------------------------------------------

    /// Interns a compact [`PreparedConstValue`] into [`Self::const_values`] and
    /// returns its 1-based [`ConstValueId`].
    pub fn push_const_value(&mut self, value: PreparedConstValue) -> ConstValueId {
        if let PreparedConstValue::Bool(flag) = value
            && let Some(existing) = self.boolean_ids[usize::from(flag)]
            && self.const_value(existing) == Some(value)
        {
            return existing;
        }
        if matches!(
            value,
            PreparedConstValue::Uint(_)
                | PreparedConstValue::Int(_)
                | PreparedConstValue::NullaryCase { .. }
        ) {
            let (index, _) = self.scalar_index.record(
                &mut self.const_values,
                value,
                |&constant| constant,
                hash_const_value,
            );
            return ConstValueId::from_zero_based(index);
        }
        // Other values occupy IDs but never participate in scalar lookup.
        // Keep the index current even when the two kinds alternate.
        if self.scalar_index.indexed_len == self.const_values.len() {
            self.scalar_index.indexed_len += 1;
        }
        let id = ConstValueId::from_zero_based(self.const_values.len());
        self.const_values.push(value);
        if let PreparedConstValue::Bool(flag) = value {
            self.boolean_ids[usize::from(flag)] = Some(id);
        }
        id
    }

    /// Interns a rich [`EvaluatedConstant`] into [`Self::evaluated_constants`]
    /// (deduplicating identical constants in O(1) amortized time so specialization
    /// keys remain canonical) and returns a 1-based [`ConstValueId`] referencing it.
    pub fn push_evaluated_constant(&mut self, receipt: EvaluatedConstant) -> ConstValueId {
        self.intern_payload(PreparedPayload::Receipt, receipt)
    }

    pub fn payload(&self, index: u32) -> Option<&PreparedPayload> {
        Some(&self.evaluated_constants.get(index as usize)?.payload)
    }

    pub fn receipt(&self, index: u32) -> Option<&EvaluatedConstant> {
        Some(&self.evaluated_constants.get(index as usize)?.receipt)
    }

    pub fn push_payload(&mut self, payload: PreparedPayload) -> ConstValueId {
        use std::fmt::Write;
        let mut output = String::new();
        let append = |value: &PreparedConstValue, output: &mut String| {
            match value {
                PreparedConstValue::Uint(value) => write!(output, "u:{value}"),
                PreparedConstValue::Int(value) => write!(output, "i:{value}"),
                PreparedConstValue::Bool(value) => write!(output, "b:{value}"),
                PreparedConstValue::FloatBits(bits) => write!(output, "f:{bits:016x}"),
                PreparedConstValue::NullaryCase { symbol_id } => write!(output, "c:{symbol_id}"),
                PreparedConstValue::EvaluatedRef { index } => {
                    let receipt = self
                        .receipt(*index)
                        .expect("constant child precedes its parent");
                    let bytes = receipt.encoding().unwrap_or("nan");
                    write!(output, "{}:{bytes}", bytes.len())
                }
            }
            .expect("write to string")
        };
        match &payload {
            PreparedPayload::Bytes(bytes) => {
                output.push_str("bytes:");
                for byte in bytes.iter() {
                    write!(output, "{byte:02x}").unwrap();
                }
            }
            PreparedPayload::Word(number) => output = format!("word:{number}"),
            PreparedPayload::Signed(number) => output = format!("i:{number}"),
            PreparedPayload::Unsigned(number) => output = format!("u:{number}"),
            PreparedPayload::DeferredLayout { expression_slot } => {
                output = format!("layout_query:{expression_slot}")
            }
            PreparedPayload::Array(elements) => {
                output.push_str("array:[");
                for element in elements.iter() {
                    append(element, &mut output);
                    output.push(',');
                }
                output.push(']');
            }
            PreparedPayload::Record { name, fields, .. }
            | PreparedPayload::Case {
                variant: name,
                fields,
            } => {
                output.push_str(if matches!(payload, PreparedPayload::Case { .. }) {
                    "case:"
                } else {
                    "record:"
                });
                write!(output, "{}:{name}{{", name.len()).unwrap();
                for (field, value) in fields.iter() {
                    write!(output, "{}:{field}=", field.len()).unwrap();
                    append(value, &mut output);
                    output.push(',');
                }
                output.push('}');
            }
            PreparedPayload::Receipt => {
                unreachable!("use push_evaluated_constant for external receipts")
            }
        }
        self.intern_payload(payload, EvaluatedConstant::from(output))
    }

    fn intern_payload(
        &mut self,
        payload: PreparedPayload,
        receipt: EvaluatedConstant,
    ) -> ConstValueId {
        let constant = PreparedConstant { payload, receipt };
        let evaluated_constant_count = self.evaluated_constants.len();
        if self.evaluated_constants_index.indexed_len != evaluated_constant_count
            || self.evaluated_constants_index.const_ids.len() != evaluated_constant_count
            || self.evaluated_constants_index.buckets.is_empty()
            || (evaluated_constant_count + 1).saturating_mul(2)
                > self.evaluated_constants_index.buckets.len()
        {
            self.evaluated_constants_index.rebuild(
                &self.evaluated_constants,
                &self.const_values,
                evaluated_constant_count + 1,
            );
        }
        let mask = self.evaluated_constants_index.buckets.len() - 1;
        let mut bucket = hash_evaluated_constant(&constant.receipt) & mask;
        loop {
            let slot = self.evaluated_constants_index.buckets[bucket];
            if slot == 0 {
                let index = u32::try_from(self.evaluated_constants.len())
                    .expect("evaluated constant index exceeds u32");
                self.evaluated_constants.push(constant);
                let value_id = self.push_const_value(PreparedConstValue::EvaluatedRef { index });
                self.evaluated_constants_index.const_ids.push(value_id);
                self.evaluated_constants_index.buckets[bucket] = index + 1;
                self.evaluated_constants_index.indexed_len = self.evaluated_constants.len();
                return value_id;
            }
            let existing_index = (slot - 1) as usize;
            if self.evaluated_constants[existing_index] == constant {
                return self.evaluated_constants_index.const_ids[existing_index];
            }
            bucket = (bucket + 1) & mask;
        }
    }

    /// Looks up the compact [`PreparedConstValue`] for `value_id`.
    #[inline]
    pub fn const_value(&self, value_id: ConstValueId) -> Option<PreparedConstValue> {
        self.const_values.get(value_id.zero_based_index()).copied()
    }

    /// Looks up the rich [`EvaluatedConstant`] referenced by `value_id`, if any.
    #[inline]
    pub fn evaluated_constant(&self, value_id: ConstValueId) -> Option<&EvaluatedConstant> {
        match self.const_value(value_id)? {
            PreparedConstValue::EvaluatedRef { index } => self.receipt(index),
            PreparedConstValue::Uint(_)
            | PreparedConstValue::Int(_)
            | PreparedConstValue::Bool(_)
            | PreparedConstValue::FloatBits(_)
            | PreparedConstValue::NullaryCase { .. } => None,
        }
    }

    /// Compares two [`ConstValueId`]s for structural value equality, resolving
    /// [`PreparedConstValue::EvaluatedRef`] entries through [`Self::evaluated_constants`].
    pub fn const_values_equal(&self, left: ConstValueId, right: ConstValueId) -> bool {
        if left == right {
            return true;
        }
        match (self.const_value(left), self.const_value(right)) {
            (
                Some(PreparedConstValue::EvaluatedRef { index: left_idx }),
                Some(PreparedConstValue::EvaluatedRef { index: right_idx }),
            ) => {
                self.evaluated_constants.get(left_idx as usize)
                    == self.evaluated_constants.get(right_idx as usize)
            }
            (Some(left_val), Some(right_val)) => left_val == right_val,
            _ => false,
        }
    }

    pub fn const_array_element(
        &self,
        value_id: ConstValueId,
        element_index: usize,
    ) -> Option<PreparedConstValue> {
        let PreparedConstValue::EvaluatedRef { index } = self.const_value(value_id)? else {
            return None;
        };
        let PreparedPayload::Array(elements) = self.payload(index)? else {
            return None;
        };
        elements.get(element_index).copied()
    }

    pub fn const_record_field(
        &self,
        value_id: ConstValueId,
        field_name: &str,
    ) -> Option<PreparedConstValue> {
        let PreparedConstValue::EvaluatedRef { index } = self.const_value(value_id)? else {
            return None;
        };
        let PreparedPayload::Record { fields, .. } = self.payload(index)? else {
            return None;
        };
        let mut matching = fields
            .iter()
            .filter(|(field, _)| field.as_ref() == field_name);
        let (_, value) = matching.next()?;
        matching.next().is_none().then_some(*value)
    }

    /// Records or updates the evaluated constant bound to declaration `symbol_id` in O(1)
    /// amortized time using the dense position column.
    /// Returns `false` if `symbol_id == NONE_SENTINEL`.
    pub fn record_symbol_const(&mut self, symbol_id: u32, value_id: ConstValueId) -> bool {
        if symbol_id == NONE_SENTINEL {
            return false;
        }
        self.symbol_consts_index.record(
            &mut self.symbol_consts,
            SymbolConstEntry {
                symbol_id,
                value_id,
            },
            |existing| existing.symbol_id,
            hash_u32_key,
        );
        true
    }

    /// Looks up the [`ConstValueId`] for declaration `symbol_id` in O(1).
    #[inline]
    pub fn symbol_const_id(&self, symbol_id: u32) -> Option<ConstValueId> {
        if symbol_id == NONE_SENTINEL {
            return None;
        }
        let position = self.symbol_consts_index.find(
            &self.symbol_consts,
            symbol_id,
            |entry| entry.symbol_id,
            hash_u32_key,
        )?;
        Some(self.symbol_consts[position].value_id)
    }

    /// Looks up the [`PreparedConstValue`] for declaration `symbol_id` in O(1).
    #[inline]
    pub fn symbol_const_value(&self, symbol_id: u32) -> Option<PreparedConstValue> {
        let value_id = self.symbol_const_id(symbol_id)?;
        self.const_value(value_id)
    }

    /// Records or updates the evaluated constant bound to monomorphic `expression_slot` in O(1)
    /// amortized time using the dense position column.
    pub fn record_expression_const(&mut self, expression_slot: u32, value_id: ConstValueId) {
        self.expression_consts.record(ExpressionConstEntry {
            expression_slot,
            value_id,
        });
    }

    /// Looks up the [`ConstValueId`] for monomorphic `expression_slot` in O(1).
    #[inline]
    pub fn expression_const_id(&self, expression_slot: u32) -> Option<ConstValueId> {
        Some(self.expression_consts.lookup(expression_slot)?.value_id)
    }

    /// Looks up the [`PreparedConstValue`] for monomorphic `expression_slot` in O(1).
    #[inline]
    pub fn expression_const_value(&self, expression_slot: u32) -> Option<PreparedConstValue> {
        let value_id = self.expression_const_id(expression_slot)?;
        self.const_value(value_id)
    }

    /// Records or updates the constant evaluation cycle state for `symbol_id` in O(1) amortized time.
    /// Returns `false` if `symbol_id == NONE_SENTINEL`.
    pub fn set_const_eval_state(&mut self, symbol_id: u32, state: ConstEvalState) -> bool {
        if symbol_id == NONE_SENTINEL {
            return false;
        }
        self.const_eval_states_index.record(
            &mut self.const_eval_states,
            SymbolConstEvalStateEntry { symbol_id, state },
            |existing| existing.symbol_id,
            hash_u32_key,
        );
        true
    }

    /// Looks up the constant evaluation state for `symbol_id` in O(1),
    /// defaulting to [`ConstEvalState::Unvisited`].
    #[inline]
    pub fn const_eval_state(&self, symbol_id: u32) -> ConstEvalState {
        if symbol_id == NONE_SENTINEL {
            return ConstEvalState::Unvisited;
        }
        self.const_eval_states_index
            .find(
                &self.const_eval_states,
                symbol_id,
                |entry| entry.symbol_id,
                hash_u32_key,
            )
            .map_or(ConstEvalState::Unvisited, |position| {
                self.const_eval_states[position].state
            })
    }

    // -------------------------------------------------------------------------
    // Specializations and per-specialization dense slices
    // -------------------------------------------------------------------------

    fn rebuild_spec_lookup_index(&mut self, min_capacity: usize) {
        let capacity = min_capacity
            .max(self.specs.len().saturating_mul(2))
            .next_power_of_two()
            .max(64);
        let mask = capacity - 1;
        let mut buckets = vec![0u32; capacity];
        for (slot_index, entry) in self.specs.iter().enumerate() {
            let mut bucket = (entry.key_hash as usize) & mask;
            while buckets[bucket] != 0 {
                bucket = (bucket + 1) & mask;
            }
            buckets[bucket] = SpecId::from_zero_based(slot_index).raw();
        }
        self.spec_lookup_index = SpecLookupIndex {
            buckets,
            indexed_specs: self.specs.len(),
        };
    }

    #[inline]
    fn spec_slot_matches(
        &self,
        slot_index: usize,
        enclosing_method: Option<SpecId>,
        key_hash: u64,
        declaration_symbol_id: u32,
        type_arg_count: u32,
        type_arguments: &[u32],
        type_arg_refs: &[u64],
    ) -> bool {
        let Some(entry) = self.specs.get(slot_index) else {
            return false;
        };
        entry.key_hash == key_hash
            && entry.enclosing_method == enclosing_method
            && entry.declaration_symbol_id == declaration_symbol_id
            && entry.type_args.length == type_arg_count
            && entry.type_arg_refs.length == type_arg_refs.len() as u32
            && self
                .spec_type_args
                .get(entry.type_args.as_usize_range())
                .is_some_and(|stored| stored == type_arguments)
            && self
                .spec_type_arg_refs
                .get(entry.type_arg_refs.as_usize_range())
                .is_some_and(|stored| stored == type_arg_refs)
    }

    /// Finds an existing specialization matching `(declaration_symbol_id, type_args)`
    /// in O(1) using the open-addressed lookup table (falling back to a linear scan
    /// if [`Self::specs`] was mutated externally).
    pub fn find_specialization(
        &self,
        declaration_symbol_id: u32,
        type_arguments: &[u32],
    ) -> Option<SpecId> {
        if declaration_symbol_id == NONE_SENTINEL || self.specs.is_empty() {
            return None;
        }
        let key_hash = hash_specialization_key(declaration_symbol_id, type_arguments);
        let type_arg_count = u32::try_from(type_arguments.len()).ok()?;
        if self.spec_lookup_index.indexed_specs == self.specs.len()
            && !self.spec_lookup_index.buckets.is_empty()
        {
            let mask = self.spec_lookup_index.buckets.len() - 1;
            let mut bucket = (key_hash as usize) & mask;
            loop {
                let raw = self.spec_lookup_index.buckets[bucket];
                if raw == 0 {
                    return None;
                }
                let slot_index = (raw - 1) as usize;
                if self.spec_slot_matches(
                    slot_index,
                    None,
                    key_hash,
                    declaration_symbol_id,
                    type_arg_count,
                    type_arguments,
                    &[],
                ) {
                    return SpecId::new(raw);
                }
                bucket = (bucket + 1) & mask;
            }
        }
        for slot_index in 0..self.specs.len() {
            if self.spec_slot_matches(
                slot_index,
                None,
                key_hash,
                declaration_symbol_id,
                type_arg_count,
                type_arguments,
                &[],
            ) {
                return Some(SpecId::from_zero_based(slot_index));
            }
        }
        None
    }

    /// Convenience lookup for a monomorphic specialization (`type_args = &[]`).
    #[inline]
    pub fn find_monomorphic_specialization(&self, declaration_symbol_id: u32) -> Option<SpecId> {
        self.find_specialization(declaration_symbol_id, &[])
    }

    /// Registers `(declaration_symbol_id, type_args)` or returns its existing [`SpecId`]
    /// in O(1) amortized time.
    ///
    /// For a newly registered specialization, pre-allocates contiguous zeroed
    /// (`0 = NONE`) slices of length `body_expression_count` in the four flat
    /// per-specialization backing vectors (`spec_expr_types`, `spec_expr_symbols`,
    /// `spec_expr_coercions`, `spec_expr_consts`) with zero per-spec heap vectors.
    /// Returns `None` if `declaration_symbol_id == NONE_SENTINEL`.
    pub fn register_specialization(
        &mut self,
        declaration_symbol_id: u32,
        declaration_index: u32,
        is_nested: bool,
        type_arguments: &[u32],
        body_expression_base: u32,
        body_expression_count: u32,
    ) -> Option<SpecId> {
        self.register_specialization_with_arg_refs(
            declaration_symbol_id,
            declaration_index,
            is_nested,
            type_arguments,
            &[],
            body_expression_base,
            body_expression_count,
        )
    }

    pub fn register_specialization_with_arg_refs(
        &mut self,
        declaration_symbol_id: u32,
        declaration_index: u32,
        is_nested: bool,
        type_arguments: &[u32],
        type_arg_refs: &[u64],
        body_expression_base: u32,
        body_expression_count: u32,
    ) -> Option<SpecId> {
        self.register_method_specialization(
            None,
            declaration_symbol_id,
            declaration_index,
            is_nested,
            type_arguments,
            type_arg_refs,
            body_expression_base,
            body_expression_count,
        )
    }

    pub fn register_method_specialization(
        &mut self,
        enclosing_method: Option<SpecId>,
        declaration_symbol_id: u32,
        declaration_index: u32,
        is_nested: bool,
        type_args: &[u32],
        type_arg_refs: &[u64],
        body_expression_base: u32,
        body_expression_count: u32,
    ) -> Option<SpecId> {
        if declaration_symbol_id == NONE_SENTINEL {
            return None;
        }
        let type_arg_count =
            u32::try_from(type_args.len()).expect("specialization type_args length exceeds u32");
        let type_arg_ref_count = u32::try_from(type_arg_refs.len())
            .expect("specialization type_arg_refs length exceeds u32");
        let key_hash =
            hash_specialization_key_with_refs(declaration_symbol_id, type_args, type_arg_refs);

        if self.spec_lookup_index.indexed_specs != self.specs.len()
            || self.spec_lookup_index.buckets.is_empty()
            // Keep open-addressed load factor < 70% using integer math to avoid division.
            || (self.specs.len() + 1) * 10 >= self.spec_lookup_index.buckets.len() * 7
        {
            let target_cap = self
                .spec_lookup_index
                .buckets
                .len()
                .saturating_mul(2)
                .max(self.specs.len().saturating_mul(2))
                .max(64);
            self.rebuild_spec_lookup_index(target_cap);
        }

        let mask = self.spec_lookup_index.buckets.len() - 1;
        let mut bucket = (key_hash as usize) & mask;
        loop {
            let raw = self.spec_lookup_index.buckets[bucket];
            if raw == 0 {
                break;
            }
            let slot_index = (raw - 1) as usize;
            if self.spec_slot_matches(
                slot_index,
                enclosing_method,
                key_hash,
                declaration_symbol_id,
                type_arg_count,
                type_args,
                type_arg_refs,
            ) {
                return SpecId::new(raw);
            }
            bucket = (bucket + 1) & mask;
        }

        let type_arg_offset =
            u32::try_from(self.spec_type_args.len()).expect("spec_type_args offset exceeds u32");
        self.spec_type_args.extend_from_slice(type_args);
        let type_arg_ref_offset = u32::try_from(self.spec_type_arg_refs.len())
            .expect("spec_type_arg_refs offset exceeds u32");
        self.spec_type_arg_refs.extend_from_slice(type_arg_refs);

        let specialized_types =
            allocate_zeroed_slice(&mut self.spec_expr_types, body_expression_count);
        let specialized_symbols =
            allocate_zeroed_slice(&mut self.spec_expr_symbols, body_expression_count);
        let specialized_coercions =
            allocate_zeroed_slice(&mut self.spec_expr_coercions, body_expression_count);
        let specialized_consts =
            allocate_zeroed_slice(&mut self.spec_expr_consts, body_expression_count);

        let spec_id = SpecId::from_zero_based(self.specs.len());
        self.specs.push(SpecializationEntry {
            enclosing_method,
            declaration_symbol_id,
            declaration_index,
            is_nested,
            type_args: DenseSliceRange::new(type_arg_offset, type_arg_count),
            type_arg_refs: DenseSliceRange::new(type_arg_ref_offset, type_arg_ref_count),
            key_hash,
            body_expression_base,
            body_expression_count,
            specialized_types,
            specialized_symbols,
            specialized_coercions,
            specialized_consts,
        });
        self.spec_lookup_index.buckets[bucket] = spec_id.raw();
        self.spec_lookup_index.indexed_specs = self.specs.len();

        if !type_args.is_empty() {
            self.metrics.generic_specializations_count =
                self.metrics.generic_specializations_count.saturating_add(1);
        }
        Some(spec_id)
    }

    /// Convenience registration for a monomorphic specialization (`type_args = &[]`).
    #[inline]
    pub fn register_monomorphic_specialization(
        &mut self,
        declaration_symbol_id: u32,
        declaration_index: u32,
        is_nested: bool,
        body_expression_base: u32,
        body_expression_count: u32,
    ) -> Option<SpecId> {
        self.register_specialization(
            declaration_symbol_id,
            declaration_index,
            is_nested,
            &[],
            body_expression_base,
            body_expression_count,
        )
    }

    /// Populates the body expression span and allocates per-specialization dense
    /// slices for a specialization previously registered with `body_expression_count == 0`.
    pub fn initialize_specialization_body_span(
        &mut self,
        spec_id: SpecId,
        body_expression_base: u32,
        body_expression_count: u32,
    ) -> Option<SpecializationEntry> {
        let slot = spec_id.zero_based_index();
        let entry = self.specs.get(slot)?;
        if entry.body_expression_count == 0 && body_expression_count > 0 {
            let specialized_types =
                allocate_zeroed_slice(&mut self.spec_expr_types, body_expression_count);
            let specialized_symbols =
                allocate_zeroed_slice(&mut self.spec_expr_symbols, body_expression_count);
            let specialized_coercions =
                allocate_zeroed_slice(&mut self.spec_expr_coercions, body_expression_count);
            let specialized_consts =
                allocate_zeroed_slice(&mut self.spec_expr_consts, body_expression_count);
            let entry_mut = &mut self.specs[slot];
            entry_mut.body_expression_base = body_expression_base;
            entry_mut.body_expression_count = body_expression_count;
            entry_mut.specialized_types = specialized_types;
            entry_mut.specialized_symbols = specialized_symbols;
            entry_mut.specialized_coercions = specialized_coercions;
            entry_mut.specialized_consts = specialized_consts;
        }
        self.specs.get(slot).copied()
    }

    /// Populates the body expression span for a specialization while skipping
    /// redundant per-specialization columns (monomorphic bodies fall back to
    /// `TypedSideTable`/`ResolvedSideTable`; constant slices are committed only
    /// when a body actually folds at least one constant).
    pub fn initialize_specialization_body_span_selective(
        &mut self,
        spec_id: SpecId,
        body_expression_base: u32,
        body_expression_count: u32,
        allocate_types: bool,
    ) -> Option<SpecializationEntry> {
        let slot = spec_id.zero_based_index();
        let entry = self.specs.get(slot)?;
        if entry.body_expression_count == 0 && body_expression_count > 0 {
            let specialized_types = if allocate_types {
                allocate_zeroed_slice(&mut self.spec_expr_types, body_expression_count)
            } else {
                DenseSliceRange::EMPTY
            };
            let entry_mut = &mut self.specs[slot];
            entry_mut.body_expression_base = body_expression_base;
            entry_mut.body_expression_count = body_expression_count;
            entry_mut.specialized_types = specialized_types;
            entry_mut.specialized_symbols = DenseSliceRange::EMPTY;
            entry_mut.specialized_coercions = DenseSliceRange::EMPTY;
            entry_mut.specialized_consts = DenseSliceRange::EMPTY;
        }
        self.specs.get(slot).copied()
    }

    /// Commits a non-empty per-specialization folded constant slice into
    /// `spec_expr_consts` once a body folds at least one constant.
    pub fn commit_specialized_consts(&mut self, spec_id: SpecId, folded_consts: &[u32]) {
        let slot = spec_id.zero_based_index();
        let Some(entry) = self.specs.get(slot) else {
            return;
        };
        if folded_consts.is_empty() || entry.specialized_consts.length != 0 {
            return;
        }
        let offset = u32::try_from(self.spec_expr_consts.len())
            .expect("spec_expr_consts offset exceeds u32");
        let length =
            u32::try_from(folded_consts.len()).expect("spec_expr_consts length exceeds u32");
        self.spec_expr_consts.extend_from_slice(folded_consts);
        self.specs[slot].specialized_consts = DenseSliceRange::new(offset, length);
    }

    /// Writes any nonzero specialized type, symbol, coercion, and constant IDs for
    /// `(spec_id, local_expression_index)` in one header lookup.
    #[inline]
    pub fn set_specialized_expression(
        &mut self,
        spec_id: SpecId,
        local_expression_index: u32,
        type_id: u32,
        symbol_id: u32,
        coercion_id: u32,
        const_id: u32,
    ) -> bool {
        let Some(entry) = self.specs.get(spec_id.zero_based_index()) else {
            return false;
        };
        if local_expression_index >= entry.body_expression_count {
            return false;
        }
        let local = local_expression_index as usize;
        if type_id != NONE_SENTINEL {
            self.spec_expr_types[(entry.specialized_types.offset as usize) + local] = type_id;
        }
        if symbol_id != NONE_SENTINEL {
            self.spec_expr_symbols[(entry.specialized_symbols.offset as usize) + local] = symbol_id;
        }
        if coercion_id != NONE_SENTINEL {
            self.spec_expr_coercions[(entry.specialized_coercions.offset as usize) + local] =
                coercion_id;
        }
        if const_id != NONE_SENTINEL {
            self.spec_expr_consts[(entry.specialized_consts.offset as usize) + local] = const_id;
        }
        true
    }

    /// Returns the number of registered specializations.
    #[inline]
    pub fn specialization_count(&self) -> usize {
        self.specs.len()
    }

    /// Looks up the [`SpecializationEntry`] header for `spec_id`.
    #[inline]
    pub fn specialization(&self, spec_id: SpecId) -> Option<&SpecializationEntry> {
        self.specs.get(spec_id.zero_based_index())
    }

    /// Returns the concrete type argument IDs for `spec_id`.
    #[inline]
    pub fn specialization_type_args(&self, spec_id: SpecId) -> &[u32] {
        let Some(entry) = self.specialization(spec_id) else {
            return &[];
        };
        &self.spec_type_args[entry.type_args.as_usize_range()]
    }

    /// Returns the optional packed `TypeReferenceHandle`s for constrained type
    /// arguments of `spec_id` (empty when all arguments are unconstrained).
    #[inline]
    pub fn specialization_type_arg_refs(&self, spec_id: SpecId) -> &[u64] {
        let Some(entry) = self.specialization(spec_id) else {
            return &[];
        };
        &self.spec_type_arg_refs[entry.type_arg_refs.as_usize_range()]
    }

    pub fn record_initializer_call(&mut self, owner: u32, expression_slot: u32, target: SpecId) {
        self.initializer_calls.push((expression_slot, target));
        self.initializer_callees.push((owner, target));
    }

    /// A callback passed by value is reachable without a call at its own slot.
    pub fn record_initializer_callback(
        &mut self,
        owner: u32,
        callee: SpecId,
        formal: usize,
        target: SpecId,
    ) {
        self.initializer_callees.push((owner, target));
        self.initializer_callbacks.push((callee, formal, target));
    }

    pub fn finish_initializer_calls(&mut self) {
        self.initializer_calls
            .sort_unstable_by_key(|&(slot, _)| slot);
        self.initializer_callees.sort_unstable();
        self.initializer_callees.dedup();
        self.initializer_callbacks.sort_unstable();
        self.initializer_callbacks.dedup();
    }

    pub fn initializer_callees(&self, owner: u32) -> impl Iterator<Item = SpecId> + '_ {
        let start = self
            .initializer_callees
            .partition_point(|&(symbol, _)| symbol < owner);
        self.initializer_callees[start..]
            .iter()
            .take_while(move |&&(symbol, _)| symbol == owner)
            .map(|&(_, target)| target)
    }

    pub fn initializer_target(&self, expression_slot: u32) -> Option<SpecId> {
        let index = self
            .initializer_calls
            .binary_search_by_key(&expression_slot, |&(slot, _)| slot)
            .ok()?;
        Some(self.initializer_calls[index].1)
    }

    /// Translates a frozen AST global expression slot into a template-local
    /// `local_expression_index` for `spec_id`, returning `None` if out of range.
    #[inline]
    pub fn local_expression_index(
        &self,
        spec_id: SpecId,
        global_expression_slot: u32,
    ) -> Option<u32> {
        let entry = self.specialization(spec_id)?;
        let local_index = global_expression_slot.checked_sub(entry.body_expression_base)?;
        (local_index < entry.body_expression_count).then_some(local_index)
    }

    /// Binds a specialized `type_id` at `(spec_id, local_expression_index)`.
    /// Returns `false` if `spec_id` or `local_expression_index` is out of bounds.
    #[inline]
    pub fn set_specialized_type(
        &mut self,
        spec_id: SpecId,
        local_expression_index: u32,
        type_id: u32,
    ) -> bool {
        let Some(entry) = self.specs.get(spec_id.zero_based_index()) else {
            return false;
        };
        let Some(backing_index) = entry
            .specialized_types
            .backing_index(local_expression_index)
        else {
            return false;
        };
        self.spec_expr_types[backing_index] = type_id;
        true
    }

    /// Reads the specialized `TypeId` at `(spec_id, local_expression_index)`,
    /// returning `None` when unbound (`0 = NONE`) or out of bounds.
    #[inline]
    pub fn specialized_type(&self, spec_id: SpecId, local_expression_index: u32) -> Option<u32> {
        let entry = self.specialization(spec_id)?;
        let backing_index = entry
            .specialized_types
            .backing_index(local_expression_index)?;
        nonzero_u32(self.spec_expr_types[backing_index])
    }

    /// Returns the contiguous dense slice of specialized `TypeId`s (`0 = NONE`) for `spec_id`.
    #[inline]
    pub fn specialized_types_slice(&self, spec_id: SpecId) -> &[u32] {
        let Some(entry) = self.specialization(spec_id) else {
            return &[];
        };
        &self.spec_expr_types[entry.specialized_types.as_usize_range()]
    }

    /// Binds a specialized trait/method/callee `symbol_id` at `(spec_id, local_expression_index)`.
    #[inline]
    pub fn set_specialized_symbol(
        &mut self,
        spec_id: SpecId,
        local_expression_index: u32,
        symbol_id: u32,
    ) -> bool {
        let Some(entry) = self.specs.get(spec_id.zero_based_index()) else {
            return false;
        };
        let Some(backing_index) = entry
            .specialized_symbols
            .backing_index(local_expression_index)
        else {
            return false;
        };
        self.spec_expr_symbols[backing_index] = symbol_id;
        true
    }

    /// Reads the specialized `SymbolId` at `(spec_id, local_expression_index)`.
    #[inline]
    pub fn specialized_symbol(&self, spec_id: SpecId, local_expression_index: u32) -> Option<u32> {
        let entry = self.specialization(spec_id)?;
        let backing_index = entry
            .specialized_symbols
            .backing_index(local_expression_index)?;
        nonzero_u32(self.spec_expr_symbols[backing_index])
    }

    /// Returns the contiguous dense slice of specialized `SymbolId`s (`0 = NONE`) for `spec_id`.
    #[inline]
    pub fn specialized_symbols_slice(&self, spec_id: SpecId) -> &[u32] {
        let Some(entry) = self.specialization(spec_id) else {
            return &[];
        };
        &self.spec_expr_symbols[entry.specialized_symbols.as_usize_range()]
    }

    /// Binds a specialized coercion ID at `(spec_id, local_expression_index)`.
    #[inline]
    pub fn set_specialized_coercion(
        &mut self,
        spec_id: SpecId,
        local_expression_index: u32,
        coercion_id: u32,
    ) -> bool {
        let Some(entry) = self.specs.get(spec_id.zero_based_index()) else {
            return false;
        };
        let Some(backing_index) = entry
            .specialized_coercions
            .backing_index(local_expression_index)
        else {
            return false;
        };
        self.spec_expr_coercions[backing_index] = coercion_id;
        true
    }

    /// Reads the specialized coercion ID at `(spec_id, local_expression_index)`.
    #[inline]
    pub fn specialized_coercion(
        &self,
        spec_id: SpecId,
        local_expression_index: u32,
    ) -> Option<u32> {
        let entry = self.specialization(spec_id)?;
        let backing_index = entry
            .specialized_coercions
            .backing_index(local_expression_index)?;
        nonzero_u32(self.spec_expr_coercions[backing_index])
    }

    /// Returns the contiguous dense slice of specialized coercion IDs (`0 = NONE`) for `spec_id`.
    #[inline]
    pub fn specialized_coercions_slice(&self, spec_id: SpecId) -> &[u32] {
        let Some(entry) = self.specialization(spec_id) else {
            return &[];
        };
        &self.spec_expr_coercions[entry.specialized_coercions.as_usize_range()]
    }

    /// Binds a specialized [`ConstValueId`] at `(spec_id, local_expression_index)`.
    #[inline]
    pub fn set_specialized_const(
        &mut self,
        spec_id: SpecId,
        local_expression_index: u32,
        value_id: ConstValueId,
    ) -> bool {
        let Some(entry) = self.specs.get(spec_id.zero_based_index()) else {
            return false;
        };
        let Some(backing_index) = entry
            .specialized_consts
            .backing_index(local_expression_index)
        else {
            return false;
        };
        self.spec_expr_consts[backing_index] = value_id.raw();
        true
    }

    /// Reads the specialized [`ConstValueId`] at `(spec_id, local_expression_index)`.
    #[inline]
    pub fn specialized_const_id(
        &self,
        spec_id: SpecId,
        local_expression_index: u32,
    ) -> Option<ConstValueId> {
        let entry = self.specialization(spec_id)?;
        let backing_index = entry
            .specialized_consts
            .backing_index(local_expression_index)?;
        ConstValueId::new(self.spec_expr_consts[backing_index])
    }

    /// Reads the specialized [`PreparedConstValue`] at `(spec_id, local_expression_index)`.
    #[inline]
    pub fn specialized_const_value(
        &self,
        spec_id: SpecId,
        local_expression_index: u32,
    ) -> Option<PreparedConstValue> {
        let value_id = self.specialized_const_id(spec_id, local_expression_index)?;
        self.const_value(value_id)
    }

    /// Returns the contiguous dense slice of specialized raw `ConstValueId`s (`0 = NONE`) for `spec_id`.
    #[inline]
    pub fn specialized_consts_slice(&self, spec_id: SpecId) -> &[u32] {
        let Some(entry) = self.specialization(spec_id) else {
            return &[];
        };
        &self.spec_expr_consts[entry.specialized_consts.as_usize_range()]
    }

    // -------------------------------------------------------------------------
    // Closed call targets
    // -------------------------------------------------------------------------

    /// Records or updates the resolved call target for `(caller_spec, local_expression_index)`
    /// in O(1) amortized time using the flat open-addressed index (zero `Vec::insert` memmoves).
    pub fn record_closed_call(
        &mut self,
        caller_spec: SpecId,
        local_expression_index: u32,
        target: PreparedCallTarget,
    ) -> bool {
        let Some(entry) = self.specialization(caller_spec) else {
            return false;
        };
        if local_expression_index >= entry.body_expression_count {
            return false;
        }
        let (_, inserted) = self.closed_call_index.record(
            &mut self.closed_calls,
            ClosedCallEntry {
                caller_spec,
                local_expression_index,
                target,
            },
            |existing| (existing.caller_spec, existing.local_expression_index),
            hash_closed_call_key,
        );
        if inserted {
            self.metrics.call_sites_bound_count =
                self.metrics.call_sites_bound_count.saturating_add(1);
        }
        true
    }

    /// Looks up the resolved [`PreparedCallTarget`] for `(caller_spec, local_expression_index)`
    /// in O(1) using the open-addressed index (falling back to a reverse linear scan if
    /// [`Self::closed_calls`] was mutated externally).
    #[inline]
    pub fn closed_call_target(
        &self,
        caller_spec: SpecId,
        local_expression_index: u32,
    ) -> Option<PreparedCallTarget> {
        let position = self.closed_call_index.find(
            &self.closed_calls,
            (caller_spec, local_expression_index),
            |entry| (entry.caller_spec, entry.local_expression_index),
            hash_closed_call_key,
        )?;
        Some(self.closed_calls[position].target)
    }

    // -------------------------------------------------------------------------
    // Provider bindings
    // -------------------------------------------------------------------------

    /// Records or updates a provider binding, keeping `provider_bindings` sorted
    /// by `(requirement_symbol_id, specialization)` for O(log K) lookup.
    /// Returns `false` if `requirement_symbol_id == NONE_SENTINEL`.
    pub fn record_provider_binding(&mut self, entry: ProviderBindingEntry) -> bool {
        if entry.requirement_symbol_id == NONE_SENTINEL {
            return false;
        }
        let key = provider_binding_key(entry.requirement_symbol_id, entry.specialization);
        if self.provider_bindings.last().is_none_or(|last| {
            provider_binding_key(last.requirement_symbol_id, last.specialization) < key
        }) {
            self.provider_bindings.push(entry);
            self.metrics.provider_bindings_count =
                self.metrics.provider_bindings_count.saturating_add(1);
            return true;
        }
        match self
            .provider_bindings
            .binary_search_by_key(&key, |existing| {
                provider_binding_key(existing.requirement_symbol_id, existing.specialization)
            }) {
            Ok(position) => self.provider_bindings[position] = entry,
            Err(position) => {
                self.provider_bindings.insert(position, entry);
                self.metrics.provider_bindings_count =
                    self.metrics.provider_bindings_count.saturating_add(1);
            }
        }
        true
    }

    /// Looks up the provider binding for `(requirement_symbol_id, specialization)`
    /// via O(log K) binary search.
    #[inline]
    pub fn provider_binding(
        &self,
        requirement_symbol_id: u32,
        specialization: Option<SpecId>,
    ) -> Option<ProviderBindingEntry> {
        if requirement_symbol_id == NONE_SENTINEL {
            return None;
        }
        let key = provider_binding_key(requirement_symbol_id, specialization);
        let position = self
            .provider_bindings
            .binary_search_by_key(&key, |entry| {
                provider_binding_key(entry.requirement_symbol_id, entry.specialization)
            })
            .ok()?;
        Some(self.provider_bindings[position])
    }

    /// Returns all provider bindings associated with `requirement_symbol_id` as a
    /// contiguous sub-slice in O(log K).
    #[inline]
    pub fn provider_bindings_for_requirement(
        &self,
        requirement_symbol_id: u32,
    ) -> &[ProviderBindingEntry] {
        if requirement_symbol_id == NONE_SENTINEL {
            return &[];
        }
        let start = self
            .provider_bindings
            .partition_point(|entry| entry.requirement_symbol_id < requirement_symbol_id);
        let end = self
            .provider_bindings
            .partition_point(|entry| entry.requirement_symbol_id <= requirement_symbol_id);
        &self.provider_bindings[start..end]
    }

    // -------------------------------------------------------------------------
    // Refusals
    // -------------------------------------------------------------------------

    /// Appends a fail-closed Stage 04 preparation refusal.
    pub fn record_refusal(&mut self, refusal: PrepareRefusal) {
        self.prepare_refusals.push(refusal);
    }

    /// Attach the diagnostic while recording its refusal, before the
    /// instantiated arguments leave scope.
    pub fn record_detailed_refusal(&mut self, refusal: PrepareRefusal, detail: String) {
        self.refusal_details
            .push((self.prepare_refusals.len(), detail.into_boxed_str()));
        self.record_refusal(refusal);
    }

    pub fn refusal_detail(&self, index: usize) -> Option<&str> {
        let slot = self
            .refusal_details
            .binary_search_by_key(&index, |(slot, _)| *slot)
            .ok()?;
        Some(&self.refusal_details[slot].1)
    }

    /// Returns all recorded Stage 04 preparation refusals in insertion order.
    #[inline]
    pub fn refusals(&self) -> &[PrepareRefusal] {
        &self.prepare_refusals
    }
}

#[inline]
fn allocate_zeroed_slice(buffer: &mut Vec<u32>, length: u32) -> DenseSliceRange {
    let offset = u32::try_from(buffer.len()).expect("per-specialization slice offset exceeds u32");
    if length > 0 {
        buffer.resize(buffer.len() + (length as usize), NONE_SENTINEL);
    }
    DenseSliceRange::new(offset, length)
}

#[inline]
const fn nonzero_u32(raw: u32) -> Option<u32> {
    if raw == NONE_SENTINEL {
        None
    } else {
        Some(raw)
    }
}

#[inline]
const fn provider_binding_key(
    requirement_symbol_id: u32,
    specialization: Option<SpecId>,
) -> (u32, u32) {
    let spec_raw = match specialization {
        Some(spec_id) => spec_id.raw(),
        None => SpecId::NONE,
    };
    (requirement_symbol_id, spec_raw)
}

#[inline]
const fn hash_u32_key(key: u32) -> usize {
    hash_u64_key(key as u64)
}

#[inline]
const fn hash_u64_key(key: u64) -> usize {
    let mut mixed = key.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    mixed ^= mixed >> 30;
    mixed = mixed.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    (mixed ^ (mixed >> 27)) as usize
}

#[inline]
const fn hash_const_value(value: PreparedConstValue) -> usize {
    // A rebuild sees the entire pool. Equality still compares the full variant.
    hash_u64_key(match value {
        PreparedConstValue::Uint(number) => number,
        PreparedConstValue::Int(number) => !(number as u64),
        PreparedConstValue::NullaryCase { symbol_id } => (symbol_id as u64) << 32,
        PreparedConstValue::Bool(flag) => flag as u64,
        PreparedConstValue::FloatBits(bits) => bits,
        PreparedConstValue::EvaluatedRef { index } => index as u64,
    })
}

#[inline]
fn hash_evaluated_constant(constant: &EvaluatedConstant) -> usize {
    match constant {
        EvaluatedConstant::Encoded(text) => {
            let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
            for &byte in text.as_bytes() {
                hash ^= u64::from(byte);
                hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
            }
            (hash ^ (hash >> 32)) as usize
        }
        EvaluatedConstant::UndeterminedNaN(_) => 0x517c_c1b7_2722_0a95,
    }
}

#[inline]
const fn hash_closed_call_key(key: (SpecId, u32)) -> usize {
    let mixed = (key.0.raw() as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)
        ^ (key.1 as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    (mixed ^ (mixed >> 30)) as usize
}

#[cfg(test)]
mod spec_lookup_index_tests {
    use super::*;

    #[test]
    fn scalar_specialization_keys_keep_first_ids_across_mixed_pool_growth() {
        use PreparedConstValue::{FloatBits, Int, NullaryCase, Uint};

        let mut table = PreparedSideTable::new();
        // These distinct keys include equal bit patterns and hash collisions.
        let values = [
            Uint(0),
            Int(-1),
            Int(0),
            Uint(u64::MAX),
            NullaryCase { symbol_id: 1 },
            Uint(1 << 32),
        ];
        let ids = values.map(|value| table.push_const_value(value));
        for (position, id) in ids.iter().enumerate() {
            assert_eq!(id.zero_based_index(), position);
        }
        for number in 1..512 {
            let first = table.push_const_value(FloatBits(number));
            let second = table.push_const_value(FloatBits(number));
            assert_ne!(first, second);
            let integer = table.push_const_value(Uint(number));
            assert_eq!(table.const_value(integer), Some(Uint(number)));
        }
        let receipt = PreparedPayload::Bytes(std::sync::Arc::from([1, 2]));
        let rich = table.push_payload(receipt.clone());
        // A direct append forces the next insertion to rebuild the index.
        table.const_values.push(Uint(0));
        let length = table.const_values.len();
        for (value, id) in values.into_iter().zip(ids) {
            assert_eq!(table.push_const_value(value), id);
            assert_eq!(table.const_value(id), Some(value));
        }
        assert_eq!(table.push_payload(receipt), rich);
        assert_eq!(table.const_values.len(), length);
    }

    #[test]
    fn boolean_specialization_keys_reuse_values_across_other_constants() {
        let mut table = PreparedSideTable::new();
        let enabled = table.push_const_value(PreparedConstValue::Bool(true));
        table.push_const_value(PreparedConstValue::Uint(1));
        let disabled = table.push_const_value(PreparedConstValue::Bool(false));
        assert_ne!(enabled, disabled);
        assert_eq!(
            enabled,
            table.push_const_value(PreparedConstValue::Bool(true))
        );
        assert_eq!(
            disabled,
            table.push_const_value(PreparedConstValue::Bool(false))
        );
        assert_eq!(table.const_values.len(), 3);
    }

    #[test]
    fn const_sparse_indices_handle_rehashes_updates_and_external_mutation() {
        let mut table = PreparedSideTable::new();
        let mut ids = Vec::new();
        for value in 0..120u64 {
            ids.push(table.push_const_value(PreparedConstValue::Uint(value)));
        }
        let replacement_id = table.push_const_value(PreparedConstValue::Int(-999));

        // Insert out-of-order across multiple power-of-two rehashes for all three const tables.
        for step in (0..120u32).rev() {
            let sym = step * 5 + 1;
            let expression = step * 7 + 3;
            assert!(table.record_symbol_const(sym, ids[step as usize]));
            table.record_expression_const(expression, ids[step as usize]);
            let state = if step % 2 == 0 {
                ConstEvalState::Evaluated
            } else {
                ConstEvalState::InProgress
            };
            assert!(table.set_const_eval_state(sym, state));
        }
        assert_eq!(table.symbol_consts.len(), 120);
        assert_eq!(table.expression_consts.len(), 120);
        assert_eq!(table.const_eval_states.len(), 120);

        // In-place updates preserve table lengths and overwrite values.
        assert!(table.record_symbol_const(42 * 5 + 1, replacement_id));
        table.record_expression_const(42 * 7 + 3, replacement_id);
        assert!(table.set_const_eval_state(42 * 5 + 1, ConstEvalState::InProgress));
        assert_eq!(table.symbol_consts.len(), 120);
        assert_eq!(table.expression_consts.len(), 120);
        assert_eq!(table.const_eval_states.len(), 120);

        for step in 0..120u32 {
            let sym = step * 5 + 1;
            let expression = step * 7 + 3;
            if step == 42 {
                assert_eq!(table.symbol_const_id(sym), Some(replacement_id));
                assert_eq!(table.expression_const_id(expression), Some(replacement_id));
                assert_eq!(table.const_eval_state(sym), ConstEvalState::InProgress);
            } else {
                assert_eq!(table.symbol_const_id(sym), Some(ids[step as usize]));
                assert_eq!(
                    table.expression_const_id(expression),
                    Some(ids[step as usize])
                );
                let expected_state = if step % 2 == 0 {
                    ConstEvalState::Evaluated
                } else {
                    ConstEvalState::InProgress
                };
                assert_eq!(table.const_eval_state(sym), expected_state);
            }
        }
        assert_eq!(table.symbol_const_id(999_999), None);
        assert_eq!(table.expression_const_id(999_999), None);
        assert_eq!(table.const_eval_state(999_999), ConstEvalState::Unvisited);

        // Direct external mutation falls back cleanly and self-heals on next record_*.
        table.symbol_consts.push(SymbolConstEntry {
            symbol_id: 88_888,
            value_id: replacement_id,
        });
        table.record_expression_const(77_777, replacement_id);
        table.const_eval_states.push(SymbolConstEvalStateEntry {
            symbol_id: 88_888,
            state: ConstEvalState::InProgress,
        });
        assert_eq!(table.symbol_const_id(88_888), Some(replacement_id));
        assert_eq!(table.expression_const_id(77_777), Some(replacement_id));
        assert_eq!(table.const_eval_state(88_888), ConstEvalState::InProgress);

        assert!(table.record_symbol_const(88_889, ids[0]));
        table.record_expression_const(77_778, ids[1]);
        assert!(table.set_const_eval_state(88_889, ConstEvalState::Evaluated));
        assert_eq!(table.symbol_const_id(88_888), Some(replacement_id));
        assert_eq!(table.symbol_const_id(88_889), Some(ids[0]));
        assert_eq!(table.expression_const_id(77_777), Some(replacement_id));
        assert_eq!(table.expression_const_id(77_778), Some(ids[1]));
        assert_eq!(table.const_eval_state(88_888), ConstEvalState::InProgress);
        assert_eq!(table.const_eval_state(88_889), ConstEvalState::Evaluated);
    }

    #[test]
    fn closed_call_index_handles_rehashes_updates_and_external_mutation() {
        let mut table = PreparedSideTable::new();
        let spec_a = table
            .register_monomorphic_specialization(10, 0, false, 0, 200)
            .unwrap();
        let spec_b = table
            .register_monomorphic_specialization(20, 1, false, 200, 200)
            .unwrap();

        // Insert out-of-order closed calls across multiple rehashes.
        for site in (0..150u32).rev() {
            assert!(table.record_closed_call(
                spec_b,
                site,
                PreparedCallTarget::Boundary {
                    application_id: site + 1000,
                },
            ));
            assert!(table.record_closed_call(
                spec_a,
                site,
                PreparedCallTarget::Selection { request_id: site },
            ));
        }
        assert_eq!(table.closed_calls.len(), 300);
        assert_eq!(table.metrics.call_sites_bound_count, 300);

        // In-place update preserves count and updates the resolved target.
        let replacement = PreparedCallTarget::Provider { binding_index: 77 };
        assert!(table.record_closed_call(spec_a, 42, replacement));
        assert_eq!(table.closed_calls.len(), 300);
        assert_eq!(table.metrics.call_sites_bound_count, 300);
        assert_eq!(table.closed_call_target(spec_a, 42), Some(replacement));
        assert_eq!(
            table.closed_call_target(spec_b, 42),
            Some(PreparedCallTarget::Boundary {
                application_id: 1042,
            })
        );
        assert_eq!(table.closed_call_target(spec_a, 199), None);

        // External mutation falls back cleanly and self-heals on next record_closed_call.
        let manual_target = PreparedCallTarget::Machine { spec_id: spec_b };
        table.closed_calls.push(ClosedCallEntry {
            caller_spec: spec_a,
            local_expression_index: 180,
            target: manual_target,
        });
        assert_eq!(table.closed_call_target(spec_a, 180), Some(manual_target));
        let healed_target = PreparedCallTarget::Selection { request_id: 999 };
        assert!(table.record_closed_call(spec_a, 181, healed_target));
        assert_eq!(table.closed_call_target(spec_a, 180), Some(manual_target));
        assert_eq!(table.closed_call_target(spec_a, 181), Some(healed_target));
    }

    #[test]
    fn local_specializations_keep_the_selected_method() {
        let mut table = PreparedSideTable::new();
        let first = table
            .register_monomorphic_specialization(1, 1, false, 0, 0)
            .unwrap();
        let second = table
            .register_monomorphic_specialization(2, 2, false, 0, 0)
            .unwrap();
        let mut helper = |owner| {
            table
                .register_method_specialization(Some(owner), 3, 3, true, &[8, 2], &[], 0, 0)
                .unwrap()
        };
        let selected = helper(first);
        assert_ne!(selected, helper(second));
        assert_eq!(selected, helper(first));
        assert_eq!(table.find_specialization(3, &[8, 2]), None);
    }

    #[test]
    fn specialization_index_deduplicates_across_rehashes_and_external_mutation() {
        let mut table = PreparedSideTable::new();
        let mut mono_ids = Vec::new();
        for symbol in 1..=120u32 {
            let id = table
                .register_monomorphic_specialization(symbol, symbol, false, 0, 0)
                .expect("monomorphic specialization should register");
            assert_eq!(
                table.register_monomorphic_specialization(symbol, symbol, false, 0, 0),
                Some(id)
            );
            mono_ids.push(id);
        }
        for (index, &id) in mono_ids.iter().enumerate() {
            assert_eq!(
                table.find_monomorphic_specialization((index as u32) + 1),
                Some(id)
            );
        }

        let mut generic_ids = Vec::new();
        for argument in 1..=80u32 {
            let id = table
                .register_specialization(500, 10, false, &[argument, argument + 1], 0, 2)
                .expect("generic specialization should register");
            assert_eq!(
                table.register_specialization(500, 10, false, &[argument, argument + 1], 0, 2),
                Some(id)
            );
            generic_ids.push(id);
        }
        for (index, &id) in generic_ids.iter().enumerate() {
            let argument = (index as u32) + 1;
            assert_eq!(
                table.find_specialization(500, &[argument, argument + 1]),
                Some(id)
            );
        }
        assert_eq!(table.find_specialization(500, &[999, 1000]), None);

        // External mutation falls back cleanly on lookup and self-heals on next registration.
        let manual_offset = u32::try_from(table.spec_type_args.len()).unwrap();
        table.spec_type_args.extend_from_slice(&[777, 888]);
        let manual_id = SpecId::from_zero_based(table.specs.len());
        table.specs.push(SpecializationEntry {
            enclosing_method: None,
            declaration_symbol_id: 900,
            declaration_index: 1,
            is_nested: false,
            type_args: DenseSliceRange::new(manual_offset, 2),
            type_arg_refs: DenseSliceRange::EMPTY,
            key_hash: hash_specialization_key(900, &[777, 888]),
            body_expression_base: 0,
            body_expression_count: 0,
            specialized_types: DenseSliceRange::EMPTY,
            specialized_symbols: DenseSliceRange::EMPTY,
            specialized_coercions: DenseSliceRange::EMPTY,
            specialized_consts: DenseSliceRange::EMPTY,
        });
        assert_eq!(table.find_specialization(900, &[777, 888]), Some(manual_id));
        let next = table
            .register_monomorphic_specialization(901, 2, false, 0, 0)
            .unwrap();
        assert_eq!(table.find_specialization(900, &[777, 888]), Some(manual_id));
        assert_eq!(table.find_monomorphic_specialization(901), Some(next));
    }

    #[test]
    fn evaluated_constant_dedup_and_deferred_body_span_work() {
        let mut table = PreparedSideTable::new();
        let mut ids = Vec::new();
        for index in 0..40u32 {
            let id = table
                .push_evaluated_constant(EvaluatedConstant::from(format!("string:entry-{index}")));
            ids.push(id);
        }
        assert_eq!(table.evaluated_constants.len(), 40);
        for (index, &expected) in ids.iter().enumerate() {
            let duplicate = table
                .push_evaluated_constant(EvaluatedConstant::from(format!("string:entry-{index}")));
            assert_eq!(duplicate, expected);
        }
        assert_eq!(table.evaluated_constants.len(), 40);

        let spec = table
            .register_monomorphic_specialization(77, 5, false, 0, 0)
            .expect("register spec");
        assert_eq!(table.local_expression_index(spec, 100), None);
        assert!(!table.set_specialized_expression(spec, 0, 1, 2, 3, 4));

        let header = table
            .initialize_specialization_body_span(spec, 100, 4)
            .expect("initialize body span");
        assert_eq!(header.body_expression_base, 100);
        assert_eq!(header.body_expression_count, 4);
        assert_eq!(table.local_expression_index(spec, 102), Some(2));
        assert_eq!(table.local_expression_index(spec, 104), None);

        assert!(table.set_specialized_expression(spec, 2, 11, 22, 33, ids[0].raw()));
        assert!(!table.set_specialized_expression(spec, 4, 11, 22, 33, ids[0].raw()));
        assert_eq!(table.specialized_type(spec, 2), Some(11));
        assert_eq!(table.specialized_symbol(spec, 2), Some(22));
        assert_eq!(table.specialized_coercion(spec, 2), Some(33));
        assert_eq!(table.specialized_const_id(spec, 2), Some(ids[0]));
    }
}
