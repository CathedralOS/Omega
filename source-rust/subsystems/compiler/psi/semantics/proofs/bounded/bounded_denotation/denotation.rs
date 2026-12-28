// Owns `Denotation` — the signature, `TermArena`, interning tables, and shared
// kernel combinators that translate Psi propositions and arithmetic into
// `mathematical_kernel` declarations and terms.
//
// `Denotation` can start empty or seed from a pre-checked `CheckedIntegerPrefix`
// (`from_checked_integer_prefix` / `reset_for_checked_integer_prefix`) so pooled
// verifiers retain the verified prefix declarations and reset only local state
// between obligations. `FlatIndexMap` backs the intern tables with dense
// `(hash, key, value)` entries (linear scan for `<= 4` entries, `u32`
// open-addressed buckets above that) and drops oversized buffers on `clear`.
// `ClosedMathValues` splits prefix positions (`pos < base_len`) from local
// positions (`pos >= base_len`) so local numerals index a compact `Vec` instead
// of a prefix-sized array. `law` resolves `CoreLaw` requests against checked
// `IntegerTheory` theorems first (`checked_core_law`) and only falls back to
// table-driven assumptions for laws without a checked derivation.
//
// Scope boundary: this file owns `Denotation` state, arena/equality combinators,
// `CoreLaw` instantiation, and IEEE float meaning/order denotation; scalar and
// leaf-proposition translation lives in `denotation/carriers.rs`, and iterative
// `ProofNode` elaboration lives in `elaboration.rs`.

use super::*;
use semantic_vocabulary::{IeeeFloatComparisonKind, IeeeFloatFormat};
use std::hash::{BuildHasher, Hash};

// ============================================================================
// Core Denotation state, arena combinators, and table-driven CoreLaw builder
// ============================================================================

#[inline]
pub(super) fn flat_index_hash<K: Hash>(key: &K) -> u64 {
    arena::BuildIndexHasher.hash_one(key)
}

/// Compact dense-entries table indexed by `BuildIndexHasher`.
/// Small tables (`<= 4` entries) scan linearly with no bucket allocation;
/// larger tables use a `u32` open-addressed index (`0` = empty, `i + 1` =
/// `entries[i]`) and store each entry's `u64` hash so probe collisions skip
/// full key equality and table growth never re-hashes keys.
pub(super) struct FlatIndexMap<K, V> {
    entries: Vec<(u64, K, V)>,
    buckets: Vec<u32>,
}

impl<K, V> Default for FlatIndexMap<K, V> {
    #[inline]
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }
}

impl<K: Eq + Hash, V> FlatIndexMap<K, V> {
    const LINEAR_LIMIT: usize = 4;

    #[inline]
    pub(super) fn hash_key(key: &K) -> u64 {
        arena::BuildIndexHasher.hash_one(key)
    }

    #[inline]
    pub(super) fn get(&self, key: &K) -> Option<&V> {
        if self.entries.is_empty() {
            return None;
        }
        self.get_with_hash(Self::hash_key(key), key)
    }

    #[inline]
    pub(super) fn get_with_hash(&self, hash: u64, key: &K) -> Option<&V> {
        if self.entries.is_empty() {
            return None;
        }
        if self.buckets.is_empty() {
            for (entry_hash, existing, value) in &self.entries {
                if *entry_hash == hash && existing == key {
                    return Some(value);
                }
            }
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let bucket = self.buckets[slot];
            if bucket == 0 {
                return None;
            }
            let (entry_hash, existing, value) = &self.entries[(bucket - 1) as usize];
            if *entry_hash == hash && existing == key {
                return Some(value);
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    pub(super) fn insert(&mut self, key: K, value: V) -> Option<V> {
        let hash = Self::hash_key(&key);
        self.insert_with_hash(hash, key, value)
    }

    #[inline]
    pub(super) fn insert_with_hash(&mut self, hash: u64, key: K, value: V) -> Option<V> {
        if self.buckets.is_empty() {
            for (entry_hash, existing, existing_value) in &mut self.entries {
                if *entry_hash == hash && existing == &key {
                    return Some(std::mem::replace(existing_value, value));
                }
            }
            if self.entries.len() < Self::LINEAR_LIMIT {
                self.entries.push((hash, key, value));
                return None;
            }
            self.grow(16);
        }
        if (self.entries.len() + 1) * 10 >= self.buckets.len() * 7 {
            self.grow(self.buckets.len() * 2);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let bucket = self.buckets[slot];
            if bucket == 0 {
                self.entries.push((hash, key, value));
                debug_assert!(self.entries.len() <= u32::MAX as usize);
                self.buckets[slot] = self.entries.len() as u32;
                return None;
            }
            let (entry_hash, existing, existing_value) = &mut self.entries[(bucket - 1) as usize];
            if *entry_hash == hash && existing == &key {
                return Some(std::mem::replace(existing_value, value));
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    pub(super) fn clear(&mut self) {
        if self.entries.is_empty() {
            return;
        }
        if self.entries.capacity() > 256 || self.buckets.len() > 512 {
            // Release oversized buffers back to the allocator so one large
            // obligation does not bloat the thread-local pool permanently.
            self.entries = Vec::new();
            self.buckets = Vec::new();
            return;
        }
        self.entries.clear();
        if !self.buckets.is_empty() {
            self.buckets.fill(0);
        }
    }

    #[inline]
    pub(super) fn get_or_insert_with_hash(
        &mut self,
        hash: u64,
        key: &K,
        make_key: impl FnOnce() -> K,
        make_value: impl FnOnce() -> V,
    ) -> &V {
        if self.buckets.is_empty() {
            if let Some(entry_pos) = self
                .entries
                .iter()
                .position(|(entry_hash, existing, _)| *entry_hash == hash && existing == key)
            {
                return &self.entries[entry_pos].2;
            }
            if self.entries.len() < Self::LINEAR_LIMIT {
                self.entries.push((hash, make_key(), make_value()));
                return &self.entries.last().expect("entry just pushed").2;
            }
            self.grow(16);
        }
        if (self.entries.len() + 1) * 10 >= self.buckets.len() * 7 {
            self.grow(self.buckets.len() * 2);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let bucket = self.buckets[slot];
            if bucket == 0 {
                self.entries.push((hash, make_key(), make_value()));
                debug_assert!(self.entries.len() <= u32::MAX as usize);
                self.buckets[slot] = self.entries.len() as u32;
                return &self.entries.last().expect("entry just pushed").2;
            }
            let entry_index = (bucket - 1) as usize;
            let (entry_hash, existing, _) = &self.entries[entry_index];
            if *entry_hash == hash && existing == key {
                return &self.entries[entry_index].2;
            }
            slot = (slot + 1) & mask;
        }
    }

    pub(super) fn values(&self) -> impl Iterator<Item = &V> {
        self.entries.iter().map(|(_, _, entry_value)| entry_value)
    }

    #[cfg(test)]
    pub(super) fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.entries
            .iter()
            .map(|(_, entry_key, entry_value)| (entry_key, entry_value))
    }

    pub(super) fn entry(&mut self, key: K) -> FlatIndexEntry<'_, K, V> {
        FlatIndexEntry { map: self, key }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self, new_cap: usize) {
        self.buckets.clear();
        self.buckets.resize(new_cap, 0);
        let mask = new_cap - 1;
        for (index, &(entry_hash, _, _)) in self.entries.iter().enumerate() {
            let mut slot = (entry_hash as usize) & mask;
            while self.buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = (index + 1) as u32;
        }
    }
}

pub(super) struct FlatIndexEntry<'a, K, V> {
    map: &'a mut FlatIndexMap<K, V>,
    key: K,
}

impl<'a, K: Eq + Hash, V> FlatIndexEntry<'a, K, V> {
    pub(super) fn or_insert(self, default: V) -> &'a mut V {
        let hash = FlatIndexMap::<K, V>::hash_key(&self.key);
        if self.map.buckets.is_empty() {
            if let Some(entry_pos) = self
                .map
                .entries
                .iter()
                .position(|(entry_hash, existing, _)| *entry_hash == hash && existing == &self.key)
            {
                return &mut self.map.entries[entry_pos].2;
            }
            if self.map.entries.len() < FlatIndexMap::<K, V>::LINEAR_LIMIT {
                self.map.entries.push((hash, self.key, default));
                return &mut self.map.entries.last_mut().expect("inserted entry").2;
            }
            self.map.grow(16);
        }
        if (self.map.entries.len() + 1) * 10 >= self.map.buckets.len() * 7 {
            self.map.grow(self.map.buckets.len() * 2);
        }
        let mask = self.map.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let bucket = self.map.buckets[slot];
            if bucket == 0 {
                self.map.entries.push((hash, self.key, default));
                debug_assert!(self.map.entries.len() <= u32::MAX as usize);
                self.map.buckets[slot] = self.map.entries.len() as u32;
                return &mut self.map.entries.last_mut().expect("inserted entry").2;
            }
            let entry_index = (bucket - 1) as usize;
            if self.map.entries[entry_index].0 == hash
                && self.map.entries[entry_index].1 == self.key
            {
                return &mut self.map.entries[entry_index].2;
            }
            slot = (slot + 1) & mask;
        }
    }
}

#[cfg(test)]
impl<K: Eq + Hash, V> std::ops::Index<&K> for FlatIndexMap<K, V> {
    type Output = V;

    fn index(&self, key: &K) -> &Self::Output {
        self.get(key).expect("key present in FlatIndexMap")
    }
}

#[cfg(test)]
impl<'a, K, V> IntoIterator for &'a FlatIndexMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter =
        std::iter::Map<std::slice::Iter<'a, (u64, K, V)>, fn(&'a (u64, K, V)) -> (&'a K, &'a V)>;

    fn into_iter(self) -> Self::IntoIter {
        self.entries
            .iter()
            .map(|(_, entry_key, entry_value)| (entry_key, entry_value))
    }
}

pub(super) trait PositionRoster<K> {
    fn roster_position(&self, key: &K) -> Option<u32>;
    fn record_position(&mut self, key: K, position: u32);
}
impl<K: Eq + Hash> PositionRoster<K> for FlatIndexMap<K, u32> {
    fn roster_position(&self, k: &K) -> Option<u32> {
        self.get(k).copied()
    }
    fn record_position(&mut self, k: K, p: u32) {
        self.insert(k, p);
    }
}
impl<K: Eq + Hash, S: BuildHasher> PositionRoster<K> for HashMap<K, u32, S> {
    fn roster_position(&self, k: &K) -> Option<u32> {
        self.get(k).copied()
    }
    fn record_position(&mut self, k: K, p: u32) {
        self.insert(k, p);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum IndexedReadStep {
    Static(semantic_vocabulary::CanonicalStructuralPathSegment),
    Referent,
    Extent,
    Alignment,
    Index,
}

#[derive(PartialEq, Eq, Hash)]
pub(super) struct DeclarationIdentityKey {
    values: Vec<(
        semantic_vocabulary::ClauseCarrier,
        Option<semantic_vocabulary::ClauseOperand>,
    )>,
    left: u32,
    right: u32,
    carriers: Vec<TermHandle>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct FloatIntegerConversionKey {
    pub(super) projection: numerics::float_projection::FloatProjectionContractIdentity,
    pub(super) operation: numerics::float_semantics::FloatSemanticContractIdentity,
    pub(super) source_carrier: TermHandle,
    pub(super) result_carrier: TermHandle,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum BinaryScalarPredicateKind {
    PortWritten,
    ModelSpecificWritten,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct BinaryScalarPredicateKey {
    pub(super) kind: BinaryScalarPredicateKind,
    pub(super) left_carrier: TermHandle,
    pub(super) right_carrier: TermHandle,
}

/// Maps declaration indices to closed mathematical integer values without
/// allocating a dense prefix-sized vector when local numerals start after a
/// shared checked integer prefix.
#[derive(Default)]
pub(super) struct ClosedMathValues {
    base_len: u32, // Signature prefix boundary; indices `< base_len` go to `prefix`, `>= base_len` to `local`.
    prefix: FlatIndexMap<u32, BigInt>, // Sparse storage for any closed values recorded inside the shared prefix.
    local: Vec<Option<BigInt>>, // Dense storage indexed by `pos - base_len` for per-obligation numerals.
}

impl ClosedMathValues {
    pub(super) fn with_base_len(base_len: u32) -> Self {
        Self {
            base_len,
            prefix: FlatIndexMap::default(),
            local: Vec::new(),
        }
    }

    pub(super) fn reset(&mut self, base_len: u32) {
        self.base_len = base_len;
        self.prefix.clear();
        if self.local.capacity() > 256 {
            self.local = Vec::new();
        } else {
            self.local.clear();
        }
    }

    pub(super) fn record(&mut self, pos: u32, value: BigInt) {
        if pos < self.base_len {
            self.prefix.insert(pos, value);
            return;
        }
        let local_index = (pos - self.base_len) as usize;
        if self.local.len() <= local_index {
            self.local.resize(local_index + 1, None);
        }
        self.local[local_index] = Some(value);
    }

    #[inline]
    pub(super) fn get(&self, pos: u32) -> Option<&BigInt> {
        if pos < self.base_len {
            self.prefix.get(&pos)
        } else {
            self.local
                .get((pos - self.base_len) as usize)
                .and_then(Option::as_ref)
        }
    }

    #[inline]
    pub(super) fn contains(&self, pos: u32) -> bool {
        self.get(pos).is_some()
    }
}

#[derive(Default)]
pub(super) struct DenotationTables {
    meaning_carriers: FlatIndexMap<IeeeFloatFormat, u32>,
    projections: FlatIndexMap<IeeeFloatFormat, u32>,
    projected_terms: FlatIndexMap<ScalarTerm, TermHandle>,
    comparisons: FlatIndexMap<(IeeeFloatFormat, IeeeFloatComparisonKind), u32>,
    integer_float_exact: FlatIndexMap<IeeeFloatFormat, u32>,
    float_integer_exact_core: FlatIndexMap<(IeeeFloatFormat, IntegerType), u32>,
    float_integer_exact: FlatIndexMap<(IeeeFloatFormat, IntegerType), u32>,
    pub(super) atoms: FlatIndexMap<Proposition, u32>,
    pub(super) declaration_identity_predicates: FlatIndexMap<DeclarationIdentityKey, u32>,
    pub(super) float_integer_conversion_predicates: FlatIndexMap<FloatIntegerConversionKey, u32>,
    pub(super) binary_scalar_predicates: FlatIndexMap<BinaryScalarPredicateKey, u32>,
    pub(super) carriers: FlatIndexMap<ScalarType, u32>,
    pub(super) terms: FlatIndexMap<ScalarTerm, u32>,
    pub(super) content_carriers: FlatIndexMap<ContentAlgebra, TermHandle>,
    pub(super) content_families: [Option<u32>; 2],
    pub(super) content_parameters: FlatIndexMap<std::sync::Arc<str>, u32>,
    pub(super) content_terms: FlatIndexMap<(ContentAlgebra, ContentTerm), u32>,
    pub(super) integer: Option<u32>,
    pub(super) integer_theory: mathematical_kernel::arithmetic::IntegerTheory,
    pub(super) integer_less_than: Option<u32>,
    pub(super) integer_less_or_equal: Option<u32>,
    pub(super) binary_ops: [Option<u32>; 3],
    pub(super) numeral_zero: Option<u32>,
    pub(super) numeral_ctors: [Option<u32>; 3],
    pub(super) numeral_prefixes: FlatIndexMap<(NumeralCtor, u32), u32>,
    pub(super) laws: FlatIndexMap<CoreLaw, u32>,
    pub(super) numeral_equations: FlatIndexMap<(BinaryOp, BigInt, BigInt, BigInt), u32>,
    pub(super) numeral_quotients:
        FlatIndexMap<(IntegerType, IntegerValue, IntegerValue, IntegerValue), u32>,
    pub(super) positive_orders: FlatIndexMap<(u128, u128), (TermHandle, TermHandle, TermHandle)>,
    pub(super) pow2_literal_eqs:
        FlatIndexMap<u64, (TermHandle, TermHandle, TermHandle, TermHandle)>,
    pub(super) math_terms: FlatIndexMap<MathTermKey, u32>,
    pub(super) closed_math_values: ClosedMathValues,
    pub(super) scalar_integer_terms: FlatIndexMap<ScalarTerm, u32>,
    pub(super) indexed_reads: FlatIndexMap<
        (
            semantic_vocabulary::PlaceId,
            ScalarType,
            Vec<IndexedReadStep>,
        ),
        u32,
    >,
    pub(super) integer_operations: FlatIndexMap<IntegerOperation, u32>,
    pub(super) integer_operation_by_decl: FlatIndexMap<u32, IntegerOperation>,

    pub(super) carrier_bounds: FlatIndexMap<(ScalarTerm, bool), u32>,
}

impl DenotationTables {
    pub(super) fn reset_for_prefix(
        &mut self,
        base_len: u32,
        theory: mathematical_kernel::arithmetic::IntegerTheory,
    ) {
        let Self {
            meaning_carriers,
            projections,
            projected_terms,
            comparisons,
            integer_float_exact,
            float_integer_exact_core,
            float_integer_exact,
            atoms,
            declaration_identity_predicates,
            float_integer_conversion_predicates,
            binary_scalar_predicates,
            carriers,
            terms,
            content_carriers,
            content_families,
            content_parameters,
            content_terms,
            integer,
            integer_theory,
            integer_less_than,
            integer_less_or_equal,
            binary_ops,
            numeral_zero,
            numeral_ctors,
            numeral_prefixes,
            laws,
            numeral_equations,
            numeral_quotients,
            positive_orders,
            pow2_literal_eqs,
            math_terms,
            closed_math_values,
            scalar_integer_terms,
            indexed_reads,
            integer_operations,
            integer_operation_by_decl,
            carrier_bounds,
        } = self;

        meaning_carriers.clear();
        projections.clear();
        projected_terms.clear();
        comparisons.clear();
        integer_float_exact.clear();
        float_integer_exact_core.clear();
        float_integer_exact.clear();
        atoms.clear();
        declaration_identity_predicates.clear();
        float_integer_conversion_predicates.clear();
        binary_scalar_predicates.clear();
        carriers.clear();
        terms.clear();
        content_carriers.clear();
        *content_families = [None; 2];
        content_parameters.clear();
        content_terms.clear();
        *integer_theory = theory;
        if let Some(core) = theory.core() {
            *integer = Some(core.int);
            *integer_less_than = Some(core.int_lt);
            *integer_less_or_equal = Some(core.int_le);
            *binary_ops = [Some(core.int_add), Some(core.int_sub), Some(core.int_mul)];
            *numeral_zero = Some(core.int_zero);
            *numeral_ctors = [
                Some(core.int_double),
                Some(core.int_odd),
                Some(core.int_neg),
            ];
        } else {
            *integer = None;
            *integer_less_than = None;
            *integer_less_or_equal = None;
            *binary_ops = [None; 3];
            *numeral_zero = None;
            *numeral_ctors = [None; 3];
        }
        numeral_prefixes.clear();
        laws.clear();
        numeral_equations.clear();
        numeral_quotients.clear();
        positive_orders.clear();
        pow2_literal_eqs.clear();
        math_terms.clear();
        closed_math_values.reset(base_len);
        scalar_integer_terms.clear();
        indexed_reads.clear();
        integer_operations.clear();
        integer_operation_by_decl.clear();
        carrier_bounds.clear();
    }
}

pub(super) struct Denotation {
    pub(super) arena: TermArena,
    pub(super) type_zero: TermHandle,
    pub(super) two: TermHandle,
    pub(super) two_zero: TermHandle,
    pub(super) two_one: TermHandle,
    pub(super) boolean_equality: TermHandle, // Lazily built; `TermHandle::invalid()` until first Boolean equality transport.
    pub(super) declarations: Vec<Declaration>, // Prefix declarations (if seeded) followed by per-obligation declarations.
    pub(super) decisions: FlatIndexMap<TermHandle, u32>,
    pub(super) tables: DenotationTables,
    pub(super) denotations: logical::LogicalTable,
    pub(super) data: data_subjects::DataSubjectTables,
    pub(super) transport_seen: equality::transport::DenseIndexSet,
    pub(super) transport_no_redex: equality::transport::DenseIndexSet,
    pub(super) transport_no_redex_version: u64, // `u64::MAX` when `transport_no_redex` was just reset; otherwise matches `transport_no_redex_version()`.
    pub(super) transport_replacements: equality::transport::ReplacementTable,
    pub(super) no_inhabitant: equality::transport::DenseIndexSet, // Handles proved uninhabited at `no_inhabitant_version`.
    pub(super) no_inhabitant_version: u64, // `u64::MAX` when `no_inhabitant` was just reset; otherwise matches `transport_no_redex_version()`.
}

impl Denotation {
    pub(super) fn new() -> Self {
        Self::new_in(TermArena::new(), Vec::new())
    }

    pub(super) fn from_checked_integer_prefix(
        prefix: &mathematical_kernel::arithmetic::CheckedIntegerPrefix,
    ) -> Self {
        let (arena, declarations, theory) = prefix.instantiate();
        let mut denotation = Self::new_in(arena, declarations);
        denotation.tables.integer_theory = theory;
        if let Some(core) = theory.core() {
            denotation.tables.integer = Some(core.int);
            denotation.tables.integer_less_than = Some(core.int_lt);
            denotation.tables.integer_less_or_equal = Some(core.int_le);
            denotation.tables.binary_ops =
                [Some(core.int_add), Some(core.int_sub), Some(core.int_mul)];
            denotation.tables.numeral_zero = Some(core.int_zero);
            denotation.tables.numeral_ctors = [
                Some(core.int_double),
                Some(core.int_odd),
                Some(core.int_neg),
            ];
        }
        denotation
    }

    pub(super) fn reset_for_checked_integer_prefix(
        &mut self,
        same_tier: bool,
        prefix: &mathematical_kernel::arithmetic::CheckedIntegerPrefix,
    ) {
        let prefix_len = prefix.signature_len();
        if same_tier {
            self.declarations.truncate(prefix_len);
        } else {
            self.declarations.clear();
            self.declarations
                .extend_from_slice(prefix.signature_declarations());
        }
        prefix.reset_arena(&mut self.arena);
        self.type_zero = self.arena.insert_type_zero();
        self.two = self.arena.insert_two();
        self.two_zero = self.arena.insert_two_zero();
        self.two_one = self.arena.insert_two_one();
        self.boolean_equality = TermHandle::invalid();
        self.decisions.clear();
        let base_len = u32::try_from(prefix_len).unwrap_or(u32::MAX);
        self.tables.reset_for_prefix(base_len, prefix.theory());
        self.denotations.clear();
        self.data.clear();
        self.transport_seen.reset_for_arena(&self.arena);
        self.transport_no_redex.reset_for_arena(&self.arena);
        self.transport_no_redex_version = u64::MAX;
        self.transport_replacements.reset_bounded();
        self.no_inhabitant.reset_for_arena(&self.arena);
        self.no_inhabitant_version = u64::MAX;
    }

    pub(super) fn reset_empty(&mut self) {
        self.declarations.clear();
        self.arena.reset_empty();
        self.type_zero = self.arena.insert_type_zero();
        self.two = self.arena.insert_two();
        self.two_zero = self.arena.insert_two_zero();
        self.two_one = self.arena.insert_two_one();
        self.boolean_equality = TermHandle::invalid();
        self.decisions.clear();
        self.tables
            .reset_for_prefix(0, mathematical_kernel::arithmetic::IntegerTheory::default());
        self.denotations.clear();
        self.data.clear();
        self.transport_seen.reset_for_arena(&self.arena);
        self.transport_no_redex.reset_for_arena(&self.arena);
        self.transport_no_redex_version = u64::MAX;
        self.transport_replacements.reset_bounded();
        self.no_inhabitant.reset_for_arena(&self.arena);
        self.no_inhabitant_version = u64::MAX;
    }

    pub(super) fn new_in(mut arena: TermArena, declarations: Vec<Declaration>) -> Self {
        let type_zero = arena.insert_type_zero();
        let two = arena.insert_two();
        let two_zero = arena.insert_two_zero();
        let two_one = arena.insert_two_one();
        let prefix_decl_len = u32::try_from(declarations.len()).unwrap_or(u32::MAX);
        let tables = DenotationTables {
            closed_math_values: ClosedMathValues::with_base_len(prefix_decl_len),
            ..Default::default()
        };
        let transport_seen = equality::transport::DenseIndexSet::for_arena(&arena);
        let transport_no_redex = equality::transport::DenseIndexSet::for_arena(&arena);
        let no_inhabitant = equality::transport::DenseIndexSet::for_arena(&arena);
        Self {
            arena,
            type_zero,
            two,
            two_zero,
            two_one,
            boolean_equality: TermHandle::invalid(),
            declarations,
            decisions: FlatIndexMap::default(),
            tables,
            denotations: logical::LogicalTable::default(),
            data: data_subjects::DataSubjectTables::default(),
            transport_seen,
            transport_no_redex,
            transport_no_redex_version: u64::MAX,
            transport_replacements: equality::transport::ReplacementTable::default(),
            no_inhabitant,
            no_inhabitant_version: u64::MAX,
        }
    }

    #[inline]
    pub(super) fn transport_no_redex_version(&self) -> u64 {
        let theory = &self.tables.integer_theory;
        let mask = u64::from(theory.pow2_laws().is_some())
            | (u64::from(theory.clamp_laws().is_some()) << 1)
            | (u64::from(theory.div_ops().is_some()) << 2)
            | (u64::from(theory.bitwise_ops().is_some()) << 3)
            | (u64::from(theory.compare_ops().is_some()) << 4)
            | (u64::from(self.tables.binary_ops[0].is_some()) << 5);
        mask | ((self.tables.integer_operation_by_decl.entries.len() as u64) << 8)
    }

    #[inline]
    pub(super) fn var(&mut self, index: u32) -> TermHandle {
        self.arena.insert_variable(index)
    }
    #[inline]
    pub(super) fn pi(&mut self, domain: TermHandle, codomain: TermHandle) -> TermHandle {
        self.arena.insert_pi(domain, codomain)
    }
    #[inline]
    pub(super) fn lam(&mut self, domain: TermHandle, body: TermHandle) -> TermHandle {
        self.arena.insert_lambda(domain, body)
    }
    #[inline]
    pub(super) fn sigma(&mut self, domain: TermHandle, codomain: TermHandle) -> TermHandle {
        self.arena.insert_sigma(domain, codomain)
    }
    #[inline]
    pub(super) fn pair(&mut self, first: TermHandle, second: TermHandle) -> TermHandle {
        self.arena.insert_pair(first, second)
    }
    /// `(λ (x : ty). x) term`: the kernel checks `term` against `ty` and infers `ty`.
    pub(super) fn ascribe(&mut self, value_type: TermHandle, term: TermHandle) -> TermHandle {
        let bound = self.var(0);
        let identity = self.lam(value_type, bound);
        self.app(identity, term)
    }
    pub(super) fn fst(&mut self, pair: TermHandle) -> TermHandle {
        self.arena.insert(Term::Fst { pair })
    }
    pub(super) fn snd(&mut self, pair: TermHandle) -> TermHandle {
        self.arena.insert(Term::Snd { pair })
    }
    #[inline]
    pub(super) fn app(&mut self, function: TermHandle, argument: TermHandle) -> TermHandle {
        self.arena.insert_apply(function, argument)
    }
    pub(super) fn id(&mut self, ty: TermHandle, left: TermHandle, right: TermHandle) -> TermHandle {
        self.arena.insert(Term::Id { ty, left, right })
    }
    #[inline]
    pub(super) fn refl(&mut self, value_type: TermHandle, value: TermHandle) -> TermHandle {
        self.arena.insert_refl(value_type, value)
    }
    pub(super) fn empty_elim(&mut self, ty: TermHandle, scrutinee: TermHandle) -> TermHandle {
        self.arena.insert(Term::EmptyElim { ty, scrutinee })
    }
    pub(super) fn case_two(
        &mut self,
        motive: TermHandle,
        zero_branch: TermHandle,
        one_branch: TermHandle,
        scrutinee: TermHandle,
    ) -> TermHandle {
        self.arena.insert(Term::CaseTwo {
            motive,
            zero_branch,
            one_branch,
            scrutinee,
        })
    }

    pub(super) fn position(&self) -> Result<u32, BoundedDenotationError> {
        u32::try_from(self.declarations.len())
            .map_err(|_| BoundedDenotationError::DepthLimitExceeded)
    }

    #[inline]
    pub(super) fn constant(&mut self, declaration: u32) -> TermHandle {
        self.arena.insert_constant(declaration)
    }

    pub(super) fn record_closed_math_value(&mut self, pos: u32, value: BigInt) {
        self.tables.closed_math_values.record(pos, value);
    }

    #[inline]
    pub(super) fn closed_math_value_ref(&self, term: TermHandle) -> Option<&BigInt> {
        let Term::Constant { declaration, .. } = *self.arena.get_ref(term) else {
            return None;
        };
        self.tables.closed_math_values.get(declaration)
    }

    #[inline]
    pub(super) fn has_closed_math_value(&self, term: TermHandle) -> bool {
        self.closed_math_value_ref(term).is_some()
    }

    pub(super) fn closed_math_value(&self, term: TermHandle) -> Option<BigInt> {
        self.closed_math_value_ref(term).cloned()
    }

    pub(super) fn interned_slot(
        &mut self,
        slot: impl Fn(&mut Self) -> &mut Option<u32>,
        build_type: impl FnOnce(&mut Self) -> Result<TermHandle, BoundedDenotationError>,
    ) -> Result<u32, BoundedDenotationError> {
        if let Some(declaration_index) = *slot(self) {
            return Ok(declaration_index);
        }
        let declaration_type = build_type(self)?;
        if let Some(declaration_index) = *slot(self) {
            return Ok(declaration_index);
        }
        let declaration_index = self.position()?;
        self.declarations
            .push(Declaration::assumption(0, declaration_type));
        *slot(self) = Some(declaration_index);
        Ok(declaration_index)
    }

    pub(super) fn interned_keyed<K, M: PositionRoster<K>>(
        &mut self,
        roster: impl Fn(&mut Self) -> &mut M,
        key: K,
        build_type: impl FnOnce(&mut Self) -> Result<TermHandle, BoundedDenotationError>,
    ) -> Result<u32, BoundedDenotationError> {
        if let Some(declaration_index) = roster(self).roster_position(&key) {
            return Ok(declaration_index);
        }
        let declaration_type = build_type(self)?;
        let declaration_index = self.position()?;
        self.declarations
            .push(Declaration::assumption(0, declaration_type));
        roster(self).record_position(key, declaration_index);
        Ok(declaration_index)
    }

    pub(super) fn integer(&mut self) -> Result<u32, BoundedDenotationError> {
        if let Some(decl_pos) = self.tables.integer {
            return Ok(decl_pos);
        }
        let core = self
            .tables
            .integer_theory
            .ensure_core(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)?;
        self.tables
            .integer_theory
            .ensure_common_numerals(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)?;
        self.tables.integer = Some(core.int);
        self.tables.integer_less_than = Some(core.int_lt);
        self.tables.integer_less_or_equal = Some(core.int_le);
        self.tables.binary_ops = [Some(core.int_add), Some(core.int_sub), Some(core.int_mul)];
        self.tables.numeral_zero = Some(core.int_zero);
        self.tables.numeral_ctors = [
            Some(core.int_double),
            Some(core.int_odd),
            Some(core.int_neg),
        ];
        Ok(core.int)
    }
    pub(super) fn ensure_integer_order_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_order_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_integer_mul_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerMulLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_mul_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_integer_pow2_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerMulLaws,
            mathematical_kernel::arithmetic::IntegerPow2Laws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_pow2_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn integer_clamp_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerClampLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_clamp_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_ieee_ops(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::BinaryOps,
            mathematical_kernel::arithmetic::IeeeOps,
        ),
        BoundedDenotationError,
    > {
        self.tables
            .integer_theory
            .ensure_ieee_ops(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_ieee_order_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::BinaryOps,
            mathematical_kernel::arithmetic::BinaryOrderLaws,
            mathematical_kernel::arithmetic::IeeeOrderLaws,
        ),
        BoundedDenotationError,
    > {
        self.tables
            .integer_theory
            .ensure_ieee_order_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_ieee_basic_ops(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::BinaryOps,
            mathematical_kernel::arithmetic::BinaryArithOps,
            mathematical_kernel::arithmetic::IeeeOps,
            mathematical_kernel::arithmetic::IeeeBasicOps,
        ),
        BoundedDenotationError,
    > {
        self.tables
            .integer_theory
            .ensure_ieee_basic_ops(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_ieee_narrow_widen_law(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::BinaryOps,
            mathematical_kernel::arithmetic::BinaryArithOps,
            mathematical_kernel::arithmetic::IeeeOps,
            mathematical_kernel::arithmetic::IeeeBasicOps,
            mathematical_kernel::arithmetic::IeeeNarrowWidenLaw,
        ),
        BoundedDenotationError,
    > {
        self.tables
            .integer_theory
            .ensure_ieee_narrow_widen_law(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_ieee_arith_ops(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::BinaryOps,
            mathematical_kernel::arithmetic::BinaryArithOps,
            mathematical_kernel::arithmetic::IeeeOps,
            mathematical_kernel::arithmetic::IeeeBasicOps,
            mathematical_kernel::arithmetic::IeeeArithOps,
        ),
        BoundedDenotationError,
    > {
        self.tables
            .integer_theory
            .ensure_ieee_arith_ops(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_ieee_div_sqrt_ops(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::BinaryOps,
            mathematical_kernel::arithmetic::BinaryArithOps,
            mathematical_kernel::arithmetic::BinaryDivSqrtOps,
            mathematical_kernel::arithmetic::IeeeOps,
            mathematical_kernel::arithmetic::IeeeBasicOps,
            mathematical_kernel::arithmetic::IeeeArithOps,
            mathematical_kernel::arithmetic::IeeeDivSqrtOps,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_ieee_div_sqrt_ops(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_binary_int_bridge(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::BinaryOps,
            mathematical_kernel::arithmetic::BinaryArithOps,
            mathematical_kernel::arithmetic::BinaryIntBridge,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_binary_int_bridge(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn integer_compare_ops(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerCompareOps,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_compare_ops(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn integer_compare_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerCompareOps,
            mathematical_kernel::arithmetic::IntegerCompareLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_compare_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn is_integer_compare_bool(&self, declaration: u32) -> bool {
        self.tables
            .integer_theory
            .compare_ops()
            .is_some_and(|compare_ops| {
                declaration == compare_ops.int_le_bool
                    || declaration == compare_ops.int_lt_bool
                    || declaration == compare_ops.int_eq_bool
            })
    }
    pub(super) fn integer_div_ops(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerDivOps,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_div_ops(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn integer_div_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerMulLaws,
            mathematical_kernel::arithmetic::IntegerDivOps,
            mathematical_kernel::arithmetic::IntegerDivLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_div_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn int_quot_terms(
        &mut self,
        l: TermHandle,
        r: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, ops) = self.integer_div_ops()?;
        let head_fn = self.constant(ops.int_quot);
        Ok(self.arena.apply_binary(head_fn, l, r))
    }
    pub(super) fn int_rem_terms(
        &mut self,
        l: TermHandle,
        r: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, ops) = self.integer_div_ops()?;
        let head_fn = self.constant(ops.int_rem);
        Ok(self.arena.apply_binary(head_fn, l, r))
    }
    pub(super) fn integer_bitwise_ops(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerBitwiseOps,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_bitwise_ops(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn integer_bitwise_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerMulLaws,
            mathematical_kernel::arithmetic::IntegerPow2Laws,
            mathematical_kernel::arithmetic::IntegerBitwiseOps,
            mathematical_kernel::arithmetic::IntegerBitwiseLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_bitwise_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn int_and_terms(
        &mut self,
        l: TermHandle,
        r: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, ops) = self.integer_bitwise_ops()?;
        let head_fn = self.constant(ops.int_and);
        Ok(self.arena.apply_binary(head_fn, l, r))
    }
    pub(super) fn int_or_terms(
        &mut self,
        l: TermHandle,
        r: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, ops) = self.integer_bitwise_ops()?;
        let head_fn = self.constant(ops.int_or);
        Ok(self.arena.apply_binary(head_fn, l, r))
    }
    pub(super) fn clamp_nonneg_term(
        &mut self,
        value: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, _, clamp) = self.integer_clamp_laws()?;
        let op_fn = self.constant(clamp.int_clamp_nonneg);
        Ok(self.app(op_fn, value))
    }
    pub(super) fn clamp_range_term(
        &mut self,
        lo: TermHandle,
        hi: TermHandle,
        value: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, _, clamp) = self.integer_clamp_laws()?;
        let op_fn = self.constant(clamp.int_clamp_range);
        Ok(self.arena.apply_arguments(op_fn, &[lo, hi, value]))
    }
    pub(super) fn wrap_range_term(
        &mut self,
        lo: TermHandle,
        modulus: TermHandle,
        value: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, div_ops) = self.integer_div_ops()?;
        let op_fn = self.constant(div_ops.int_wrap_range);
        Ok(self.arena.apply_arguments(op_fn, &[lo, modulus, value]))
    }
    pub(super) fn integer_wrap_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerWrapLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_wrap_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn floor_div_term(
        &mut self,
        value: TermHandle,
        divisor: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, div_ops) = self.integer_div_ops()?;
        let op_fn = self.constant(div_ops.int_floor_div);
        Ok(self.arena.apply_binary(op_fn, value, divisor))
    }
    pub(super) fn integer_floor_div_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerMulLaws,
            mathematical_kernel::arithmetic::IntegerFloorDivLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_floor_div_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn integer_binary_add_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerBinaryAddLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_binary_add_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn pow2_term(
        &mut self,
        exponent: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, _, _, pow2) = self.ensure_integer_pow2_laws()?;
        let head = self.constant(pow2.int_pow2);
        Ok(self.app(head, exponent))
    }
    pub(super) fn integer_constant(&mut self) -> Result<TermHandle, BoundedDenotationError> {
        let int_pos = self.integer()?;
        Ok(self.constant(int_pos))
    }
    pub(super) fn integer_order_type(&mut self) -> Result<TermHandle, BoundedDenotationError> {
        let int = self.integer_constant()?;
        let pred_type = self.pi(int, self.type_zero);
        Ok(self.pi(int, pred_type))
    }
    pub(super) fn integer_less_than(&mut self) -> Result<u32, BoundedDenotationError> {
        self.interned_slot(
            |denotation| &mut denotation.tables.integer_less_than,
            Self::integer_order_type,
        )
    }
    pub(super) fn integer_less_or_equal(&mut self) -> Result<u32, BoundedDenotationError> {
        self.interned_slot(
            |denotation| &mut denotation.tables.integer_less_or_equal,
            Self::integer_order_type,
        )
    }
    pub(super) fn binary_op_position(
        &mut self,
        operation: BinaryOp,
    ) -> Result<u32, BoundedDenotationError> {
        self.interned_slot(
            |denotation| &mut denotation.tables.binary_ops[operation.slot()],
            |denotation| {
                let int = denotation.integer_constant()?;
                let inner = denotation.pi(int, int);
                Ok(denotation.pi(int, inner))
            },
        )
    }
    pub(super) fn binary_terms(
        &mut self,
        operation: BinaryOp,
        left_term: TermHandle,
        right_term: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let operation_declaration_index = self.binary_op_position(operation)?;
        let operation_term = self.constant(operation_declaration_index);
        Ok(self
            .arena
            .apply_binary(operation_term, left_term, right_term))
    }
    pub(super) fn order_term(
        &mut self,
        strict: bool,
        left_term: TermHandle,
        right_term: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let relation_declaration_index = if strict {
            self.integer_less_than()?
        } else {
            self.integer_less_or_equal()?
        };
        let operation_term = self.constant(relation_declaration_index);
        Ok(self
            .arena
            .apply_binary(operation_term, left_term, right_term))
    }

    // --- Table-driven CoreLaw instantiation ---

    pub(super) fn checked_core_law(
        &mut self,
        law: CoreLaw,
    ) -> Result<Option<u32>, BoundedDenotationError> {
        use CoreLaw as L;
        if self.tables.integer_theory.core().is_none() {
            return Ok(None);
        }
        let declaration_position = match law {
            L::EqToLe => self.ensure_integer_order_laws()?.1.int_eq_to_le,
            L::LtToLe => self.ensure_integer_order_laws()?.1.int_lt_to_le,
            L::LeTrans => self.ensure_integer_order_laws()?.1.int_le_trans,
            L::LtTrans => self.ensure_integer_order_laws()?.1.int_lt_trans,
            L::LtLeTrans => self.ensure_integer_order_laws()?.1.int_lt_le_trans,
            L::LeLtTrans => self.ensure_integer_order_laws()?.1.int_le_lt_trans,
            L::LtSubstLeft => self.ensure_integer_order_laws()?.1.int_lt_subst_left,
            L::LtSubstRight => self.ensure_integer_order_laws()?.1.int_lt_subst_right,
            L::LeSubstLeft => self.ensure_integer_order_laws()?.1.int_le_subst_left,
            L::LeSubstRight => self.ensure_integer_order_laws()?.1.int_le_subst_right,
            L::LtIrrefl => self.ensure_integer_order_laws()?.1.int_lt_irrefl,
            L::LeAntisym => self.ensure_integer_order_laws()?.1.int_le_antisym,
            L::DoubleZero => self.ensure_integer_order_laws()?.1.int_double_zero,
            L::NegateZero => self.ensure_integer_order_laws()?.1.int_negate_zero,
            L::EvenBeforeOdd => self.ensure_integer_order_laws()?.1.int_even_before_odd,
            L::OddBeforeNextEven => self.ensure_integer_order_laws()?.1.int_odd_before_next_even,
            L::NegateOrder => self.ensure_integer_order_laws()?.1.int_negate_order,
            L::AddMonotone => self.ensure_integer_order_laws()?.1.int_add_monotone,
            L::AddCancelSub => self.ensure_integer_order_laws()?.1.int_add_cancel_sub,
            L::AddMonotoneBoth => self.ensure_integer_order_laws()?.1.int_add_monotone_both,
            L::AddZeroRight => self.ensure_integer_order_laws()?.1.int_add_zero_right,
            L::AddZeroLeft => self.ensure_integer_order_laws()?.1.int_add_zero_left,
            L::SubZero => self.ensure_integer_order_laws()?.1.int_sub_zero,
            L::SubAntitone => self.ensure_integer_order_laws()?.1.int_sub_antitone,
            L::SubSelfZero => self.ensure_integer_order_laws()?.1.int_sub_self_zero,
            L::SubLeAntitone => self.ensure_integer_order_laws()?.1.int_sub_le_antitone,
            L::SubCancelAddLeft => self.ensure_integer_order_laws()?.1.int_sub_cancel_add_left,
            L::SubCancelAddRight => self.ensure_integer_order_laws()?.1.int_sub_cancel_add_right,
            L::SubMonotoneAntitone => {
                self.ensure_integer_order_laws()?
                    .1
                    .int_sub_monotone_antitone
            }
            L::AddRightInv => self.ensure_integer_order_laws()?.1.int_add_right_inv,
            L::SubRightInv => self.ensure_integer_order_laws()?.1.int_sub_right_inv,
            L::DivisorCaseSplit => self.ensure_integer_order_laws()?.1.int_divisor_case_split,
            L::MulDistributeAdd => self.ensure_integer_mul_laws()?.2.int_mul_distrib_add,
            L::MulMonotonePos => self.ensure_integer_mul_laws()?.2.int_mul_monotone_pos,
            L::MulAntitoneNeg => self.ensure_integer_mul_laws()?.2.int_mul_antitone_neg,
            L::QuotBound {
                upper, positive, ..
            } => {
                let laws = self.integer_div_laws()?.4;
                match (upper, positive) {
                    (false, false) => laws.int_quot_bound_neg_upper,
                    (false, true) => laws.int_quot_bound_pos_upper,
                    (true, false) => laws.int_quot_bound_neg_lower,
                    (true, true) => laws.int_quot_bound_pos_lower,
                }
            }
            L::IntegerValueRoundTrip(_) | L::CastId(_) | L::ExactOperationId(_) => return Ok(None),
            #[cfg(test)]
            L::DivBound { .. } | L::IntegerComparison { .. } => return Ok(None),
        };
        Ok(Some(declaration_position))
    }

    pub(super) fn law(
        &mut self,
        law: CoreLaw,
        operands: &[TermHandle],
    ) -> Result<TermHandle, BoundedDenotationError> {
        let law_position = if let Some(&declaration_position) = self.tables.laws.get(&law) {
            declaration_position
        } else {
            self.integer()?;
            let declaration_position = if let Some(checked) = self.checked_core_law(law)? {
                checked
            } else {
                let law_type = self.build_law_type(law)?;
                let declaration_position = self.position()?;
                self.declarations.push(Declaration::assumption(0, law_type));
                declaration_position
            };
            self.tables.laws.insert(law, declaration_position);
            declaration_position
        };
        let law_term = self.constant(law_position);
        Ok(self.arena.apply_arguments(law_term, operands))
    }

    fn law_expression(
        &mut self,
        expression: vocabulary::LawExpression,
        depth: u32,
    ) -> Result<TermHandle, BoundedDenotationError> {
        use vocabulary::LawExpression;
        Ok(match expression {
            LawExpression::Variable(index) => self.var(depth - 1 - u32::from(index)),
            LawExpression::Zero => {
                let declaration = self.numeral_zero()?;
                self.constant(declaration)
            }
            LawExpression::Literal(value) => {
                self.binary_term(value.is_negative(), u128::from(value.unsigned_abs()))?
            }
            LawExpression::Numeral(constructor, value) => {
                let operand = self.law_expression(*value, depth)?;
                let declaration = self.numeral_ctor(constructor)?;
                let function = self.constant(declaration);
                self.app(function, operand)
            }
            LawExpression::Binary(operation, left, right) => {
                let left = self.law_expression(*left, depth)?;
                let right = self.law_expression(*right, depth)?;
                self.binary_terms(operation, left, right)?
            }
            LawExpression::Quotient(left, right) => {
                let left = self.law_expression(*left, depth)?;
                let right = self.law_expression(*right, depth)?;
                self.int_quot_terms(left, right)?
            }
        })
    }

    pub(super) fn build_law_formula(
        &mut self,
        arity: u8,
        formula: &[vocabulary::LawAtom],
    ) -> Result<TermHandle, BoundedDenotationError> {
        let integer = self.integer_constant()?;
        let mut built = Vec::with_capacity(formula.len());
        for (ordinal, &vocabulary::LawAtom(relation, left, right)) in formula.iter().enumerate() {
            let depth = u32::from(arity) + ordinal as u32;
            match relation {
                RelOp::Le => {
                    self.integer_less_or_equal()?;
                }
                RelOp::Lt => {
                    self.integer_less_than()?;
                }
                RelOp::Eq => {}
            }
            let left = self.law_expression(left, depth)?;
            let right = self.law_expression(right, depth)?;
            built.push(match relation {
                RelOp::Le => self.order_term(false, left, right)?,
                RelOp::Lt => self.order_term(true, left, right)?,
                RelOp::Eq => self.id(integer, left, right),
            });
        }
        let mut conclusion = built.pop().expect("law conclusion");
        for premise in built.into_iter().rev() {
            conclusion = self.pi(premise, conclusion);
        }
        for _ in 0..arity {
            conclusion = self.pi(integer, conclusion);
        }
        Ok(conclusion)
    }

    pub(super) fn build_law_type(
        &mut self,
        law: CoreLaw,
    ) -> Result<TermHandle, BoundedDenotationError> {
        use CoreLaw as L;
        let int = self.integer_constant()?;
        match law {
            L::IntegerValueRoundTrip(ty) => {
                let var_term = self.var(0);
                let typed =
                    self.apply_integer_operation(IntegerOperation::TypedValue(ty), var_term, None)?;
                let numeric = self.apply_integer_operation(
                    IntegerOperation::MathematicalValue(ty),
                    typed,
                    None,
                )?;
                let mut result = self.id(int, numeric, var_term);
                // Only representable mathematical integers round-trip through T.
                let [min_ep, max_ep] = round_trip_endpoints(ty)?;
                for (lower, endpoint) in [(false, max_ep), (true, min_ep)] {
                    let Some(endpoint) = endpoint else {
                        continue;
                    };
                    let endpoint =
                        self.binary_digits(endpoint.is_negative(), magnitude_bits(&endpoint))?;
                    let endpoint = self.constant(endpoint);
                    let bound = if lower {
                        self.order_term(false, endpoint, var_term)?
                    } else {
                        self.order_term(false, var_term, endpoint)?
                    };
                    result = shift(&mut self.arena, result, 0, 1);
                    result = self.pi(bound, result);
                }
                return Ok(self.pi(int, result));
            }
            #[cfg(test)]
            L::IntegerComparison {
                ty,
                comparison_first,
            } => {
                let (var_term, right_var) = (self.var(1), self.var(0));
                let carrier = self.carrier(ScalarType::Integer(ty))?;
                let identity = self.id(carrier, var_term, right_var);
                let compared = self.apply_integer_operation(
                    IntegerOperation::TypedEqual(ty),
                    var_term,
                    Some(right_var),
                )?;
                let truth = self.id(self.two, compared, self.two_one);
                let (premise, conclusion) = if comparison_first {
                    (truth, identity)
                } else {
                    (identity, truth)
                };
                let conclusion = shift(&mut self.arena, conclusion, 0, 1);
                let implication = self.pi(premise, conclusion);
                let at_y = self.pi(carrier, implication);
                return Ok(self.pi(carrier, at_y));
            }
            L::LtIrrefl => {
                let lt = self.integer_less_than()?;
                let (lth, var_term, empty) = (
                    self.constant(lt),
                    self.var(0),
                    self.arena.insert(Term::Empty),
                );
                let dom = self.arena.apply_binary(lth, var_term, var_term);
                let cod = self.pi(dom, empty);
                return Ok(self.pi(int, cod));
            }
            L::CastId(binary_op) => {
                let op_pos = self.integer_operation(binary_op)?;
                let (fh, var_term) = (self.constant(op_pos), self.var(0));
                let app = self.app(fh, var_term);
                let eq = self.id(int, app, var_term);
                return Ok(self.pi(int, eq));
            }
            L::ExactOperationId(binary_op) => {
                let (var_term, right_var) = (self.var(1), self.var(0));
                let math = match binary_op {
                    IntegerOperation::Arith(ArithPolicy::Exact, ArithKind::Div, _) => {
                        self.int_quot_terms(var_term, right_var)?
                    }
                    IntegerOperation::Arith(
                        ArithPolicy::Wrapping | ArithPolicy::Saturating,
                        ArithKind::Div,
                        ty,
                    ) if ty.sign() == semantic_vocabulary::IntegerSign::Unsigned => {
                        self.int_quot_terms(var_term, right_var)?
                    }
                    IntegerOperation::Arith(
                        ArithPolicy::Exact | ArithPolicy::Wrapping | ArithPolicy::Saturating,
                        ArithKind::Rem,
                        _,
                    ) => self.int_rem_terms(var_term, right_var)?,
                    IntegerOperation::Shift(ShiftOp::ExactShl, _, _) => {
                        let pow = self.pow2_term(right_var)?;
                        self.binary_terms(BinaryOp::Mul, var_term, pow)?
                    }
                    #[cfg(test)]
                    IntegerOperation::TypedEqual(_) | IntegerOperation::MathQuot => {
                        return Err(BoundedDenotationError::Unsupported(
                            "exact operation correspondence",
                        ));
                    }
                    IntegerOperation::TypedValue(_)
                    | IntegerOperation::MathematicalValue(_)
                    | IntegerOperation::Unary(..)
                    | IntegerOperation::Bitwise(..)
                    | IntegerOperation::Shift(..)
                    | IntegerOperation::Arith(..) => {
                        return Err(BoundedDenotationError::Unsupported(
                            "exact operation correspondence",
                        ));
                    }
                };
                let app = self.apply_integer_operation(binary_op, var_term, Some(right_var))?;
                let eq = self.id(int, app, math);
                let inner = self.pi(int, eq);
                return Ok(self.pi(int, inner));
            }
            L::EqToLe
            | L::LtToLe
            | L::LeTrans
            | L::LtTrans
            | L::LtLeTrans
            | L::LeLtTrans
            | L::LtSubstLeft
            | L::LtSubstRight
            | L::LeSubstLeft
            | L::LeSubstRight => {
                self.integer_less_than()?;
                self.integer_less_or_equal()?;
            }
            L::DoubleZero
            | L::NegateZero
            | L::EvenBeforeOdd
            | L::OddBeforeNextEven
            | L::NegateOrder => {
                self.integer_less_than()?;
                self.declare_numerals()?;
            }
            L::AddMonotone
            | L::AddCancelSub
            | L::AddMonotoneBoth
            | L::AddZeroRight
            | L::AddZeroLeft => {
                self.binary_op_position(BinaryOp::Add)?;
            }
            L::SubZero
            | L::SubAntitone
            | L::SubSelfZero
            | L::SubLeAntitone
            | L::SubCancelAddLeft
            | L::SubCancelAddRight
            | L::SubMonotoneAntitone => {
                self.binary_op_position(BinaryOp::Sub)?;
                self.integer_less_than()?;
                self.binary_integer(false, 0)?;
            }
            L::MulDistributeAdd | L::MulMonotonePos | L::MulAntitoneNeg => {
                self.binary_op_position(BinaryOp::Mul)?;
                self.integer_less_or_equal()?;
                for (neg, mag) in [(false, 0), (false, 1), (true, 1)] {
                    self.binary_integer(neg, mag)?;
                }
            }
            #[cfg(test)]
            L::DivBound { .. } => {
                self.binary_op_position(BinaryOp::Mul)?;
                self.integer_less_or_equal()?;
                for (neg, mag) in [(false, 0), (false, 1), (true, 1)] {
                    self.binary_integer(neg, mag)?;
                }
            }
            L::AddRightInv
            | L::SubRightInv
            | L::QuotBound { .. }
            | L::LeAntisym
            | L::DivisorCaseSplit => {
                for binary_op in [BinaryOp::Add, BinaryOp::Sub, BinaryOp::Mul] {
                    self.binary_op_position(binary_op)?;
                }
                self.integer_less_or_equal()?;
                for (neg, mag) in [(false, 0), (false, 1), (true, 1), (true, 2)] {
                    self.binary_integer(neg, mag)?;
                }
            }
        }
        if law == L::DivisorCaseSplit {
            let (zero_term, one, m1, m2) = (
                self.binary_term(false, 0)?,
                self.binary_term(false, 1)?,
                self.binary_term(true, 1)?,
                self.binary_term(true, 2)?,
            );
            let (d1, d2, d3) = (self.var(1), self.var(2), self.var(3));
            let (c0, c1) = (
                self.id(int, d3, zero_term),
                self.order_term(false, one, d3)?,
            );
            let inner = self.tagged_sum(c0, c1);
            let cm1 = self.id(int, d2, m1);
            let mid = self.tagged_sum(cm1, inner);
            let cm2 = self.order_term(false, d1, m2)?;
            let top = self.tagged_sum(cm2, mid);
            return Ok(self.pi(int, top));
        }
        let (arity, formula) = match law {
            #[cfg(test)]
            L::DivBound {
                lower, positive, ..
            } => (
                2,
                DIV_BOUND_FORMULAS[usize::from(lower)][usize::from(positive)],
            ),
            L::QuotBound {
                upper, positive, ..
            } => (
                3,
                QUOT_BOUND_FORMULAS[usize::from(upper)][usize::from(positive)],
            ),
            _ => {
                let &(_, arity, formula) = CORE_LAW_FORMULAS
                    .iter()
                    .find(|&&(entry_law, ..)| entry_law == law)
                    .expect("law in table");
                (arity, formula)
            }
        };
        self.build_law_formula(arity, formula)
    }

    // --- Shared proof combinators ---

    pub(super) fn ord_subst(
        &mut self,
        strict: bool,
        left_side: bool,
        from: TermHandle,
        to: TermHandle,
        other: TermHandle,
        eq: TermHandle,
        order: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let law = match (strict, left_side) {
            (true, true) => CoreLaw::LtSubstLeft,
            (true, false) => CoreLaw::LtSubstRight,
            (false, true) => CoreLaw::LeSubstLeft,
            (false, false) => CoreLaw::LeSubstRight,
        };
        let arguments = if left_side {
            [from, to, other, eq, order]
        } else {
            [other, from, to, eq, order]
        };
        self.law(law, &arguments)
    }

    pub(super) fn ord_trans(
        &mut self,
        s1: bool,
        s2: bool,
        a: TermHandle,
        b: TermHandle,
        c: TermHandle,
        first: TermHandle,
        second: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let law = match (s1, s2) {
            (false, false) => CoreLaw::LeTrans,
            (true, true) => CoreLaw::LtTrans,
            (true, false) => CoreLaw::LtLeTrans,
            (false, true) => CoreLaw::LeLtTrans,
        };
        self.law(law, &[a, b, c, first, second])
    }

    pub(super) fn le_of_eq(
        &mut self,
        a: TermHandle,
        b: TermHandle,
        eq: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        self.law(CoreLaw::EqToLe, &[a, b, eq])
    }
    pub(super) fn le_of_lt(
        &mut self,
        a: TermHandle,
        b: TermHandle,
        lt: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        self.law(CoreLaw::LtToLe, &[a, b, lt])
    }
    pub(super) fn le_refl(
        &mut self,
        term_handle: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let int = self.integer_constant()?;
        let refl_proof = self.refl(int, term_handle);
        self.le_of_eq(term_handle, term_handle, refl_proof)
    }
    pub(super) fn irreflexive(
        &mut self,
        term_handle: TermHandle,
        ev: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        self.law(CoreLaw::LtIrrefl, &[term_handle, ev])
    }

    pub(super) fn id_elim(
        &mut self,
        value_type: TermHandle,
        from: TermHandle,
        endpoint: TermHandle,
        proof: TermHandle,
        base: TermHandle,
        body: TermHandle,
    ) -> TermHandle {
        let bound = self.var(0);
        let identity = self.id(value_type, from, bound);
        let inner = self.lam(identity, body);
        let motive = self.lam(value_type, inner);
        self.arena.insert(Term::IdElim {
            motive,
            base,
            endpoint,
            proof,
        })
    }

    pub(super) fn symmetry(
        &mut self,
        value_type: TermHandle,
        from: TermHandle,
        to: TermHandle,
        proof: TermHandle,
    ) -> TermHandle {
        let flipped = self.var(1);
        let body = self.id(value_type, flipped, from);
        let base = self.refl(value_type, from);
        self.id_elim(value_type, from, to, proof, base, body)
    }

    pub(super) fn transitivity(
        &mut self,
        value_type: TermHandle,
        left: TermHandle,
        mid: TermHandle,
        right: TermHandle,
        first: TermHandle,
        second: TermHandle,
    ) -> TermHandle {
        let ep = self.var(1);
        let body = self.id(value_type, left, ep);
        self.id_elim(value_type, mid, right, second, first, body)
    }

    pub(super) fn tagged_sum(&mut self, zero: TermHandle, one: TermHandle) -> TermHandle {
        let motive = self.lam(self.two, self.type_zero);
        let bound = self.var(0);
        let fam = self.case_two(motive, zero, one, bound);
        self.sigma(self.two, fam)
    }

    pub(super) fn tagged_sum_elim_with(
        &mut self,
        zero: TermHandle,
        rest: TermHandle,
        tag: TermHandle,
        payload: TermHandle,
        zb: TermHandle,
        ob: TermHandle,
        goal: TermHandle,
    ) -> TermHandle {
        let im = self.lam(self.two, self.type_zero);
        let bound = self.var(0);
        let fam = self.case_two(im, zero, rest, bound);
        let body = self.pi(fam, goal);
        let motive = self.lam(self.two, body);
        let elim = self.case_two(motive, zb, ob, tag);
        self.app(elim, payload)
    }

    pub(super) fn tagged_sum_elim(
        &mut self,
        zero: TermHandle,
        rest: TermHandle,
        scrutinee: TermHandle,
        zb: TermHandle,
        ob: TermHandle,
        goal: TermHandle,
    ) -> TermHandle {
        let (tag, payload) = (self.fst(scrutinee), self.snd(scrutinee));
        self.tagged_sum_elim_with(zero, rest, tag, payload, zb, ob, goal)
    }

    pub(super) fn directed_equality(
        &mut self,
        s: TermHandle,
        t: TermHandle,
        old: TermHandle,
        new: TermHandle,
        ev: TermHandle,
    ) -> Option<TermHandle> {
        if self.arena.structurally_equal(s, old) && self.arena.structurally_equal(t, new) {
            Some(ev)
        } else if self.arena.structurally_equal(s, new) && self.arena.structurally_equal(t, old) {
            let int = self.integer_constant().ok()?;
            Some(self.symmetry(int, s, t, ev))
        } else {
            None
        }
    }

    pub(super) fn directed_prop_eq(
        &mut self,
        prop: &Proposition,
        ev: TermHandle,
        old: TermHandle,
        new: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let denoted = self.denote(prop)?;
        let Some((_, from, to)) = self.identity_parts(denoted) else {
            return Ok(None);
        };
        Ok(self.directed_equality(from, to, old, new, ev))
    }

    pub(super) fn identity_parts(
        &self,
        term: TermHandle,
    ) -> Option<(TermHandle, TermHandle, TermHandle)> {
        match *self.arena.get_ref(term) {
            Term::Id { ty, left, right } => Some((ty, left, right)),
            Term::Dummy
            | Term::Variable(_)
            | Term::Sort(_)
            | Term::Pi { .. }
            | Term::Lambda { .. }
            | Term::Apply { .. }
            | Term::Sigma { .. }
            | Term::Pair { .. }
            | Term::Fst { .. }
            | Term::Snd { .. }
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::CaseTwo { .. }
            | Term::Refl { .. }
            | Term::IdElim { .. }
            | Term::Empty
            | Term::EmptyElim { .. }
            | Term::Squash { .. }
            | Term::SquashIntro { .. }
            | Term::SquashElim { .. }
            | Term::Box { .. }
            | Term::BoxIntro { .. }
            | Term::BoxElim { .. }
            | Term::Constant { .. } => None,
        }
    }

    pub(super) fn integer_relation(&self, term: TermHandle) -> Option<IntegerRelation> {
        match *self.arena.get_ref(term) {
            Term::Id { ty, left, right } => match *self.arena.get_ref(ty) {
                Term::Constant { declaration, .. } if Some(declaration) == self.tables.integer => {
                    Some(IntegerRelation::Equality { left, right })
                }
                Term::Dummy
                | Term::Variable(_)
                | Term::Sort(_)
                | Term::Pi { .. }
                | Term::Lambda { .. }
                | Term::Apply { .. }
                | Term::Sigma { .. }
                | Term::Pair { .. }
                | Term::Fst { .. }
                | Term::Snd { .. }
                | Term::Two
                | Term::TwoZero
                | Term::TwoOne
                | Term::CaseTwo { .. }
                | Term::Id { .. }
                | Term::Refl { .. }
                | Term::IdElim { .. }
                | Term::Empty
                | Term::EmptyElim { .. }
                | Term::Squash { .. }
                | Term::SquashIntro { .. }
                | Term::SquashElim { .. }
                | Term::Box { .. }
                | Term::BoxIntro { .. }
                | Term::BoxElim { .. }
                | Term::Constant { .. } => None,
            },
            Term::Apply {
                function,
                argument: right,
            } => match *self.arena.get_ref(function) {
                Term::Apply {
                    function: rel,
                    argument: left,
                } => match *self.arena.get_ref(rel) {
                    Term::Constant { declaration, .. }
                        if Some(declaration) == self.tables.integer_less_than =>
                    {
                        Some(IntegerRelation::LessThan { left, right })
                    }
                    Term::Constant { declaration, .. }
                        if Some(declaration) == self.tables.integer_less_or_equal =>
                    {
                        Some(IntegerRelation::LessOrEqual { left, right })
                    }
                    Term::Dummy
                    | Term::Variable(_)
                    | Term::Sort(_)
                    | Term::Pi { .. }
                    | Term::Lambda { .. }
                    | Term::Apply { .. }
                    | Term::Sigma { .. }
                    | Term::Pair { .. }
                    | Term::Fst { .. }
                    | Term::Snd { .. }
                    | Term::Two
                    | Term::TwoZero
                    | Term::TwoOne
                    | Term::CaseTwo { .. }
                    | Term::Id { .. }
                    | Term::Refl { .. }
                    | Term::IdElim { .. }
                    | Term::Empty
                    | Term::EmptyElim { .. }
                    | Term::Squash { .. }
                    | Term::SquashIntro { .. }
                    | Term::SquashElim { .. }
                    | Term::Box { .. }
                    | Term::BoxIntro { .. }
                    | Term::BoxElim { .. }
                    | Term::Constant { .. } => None,
                },
                Term::Dummy
                | Term::Variable(_)
                | Term::Sort(_)
                | Term::Pi { .. }
                | Term::Lambda { .. }
                | Term::Sigma { .. }
                | Term::Pair { .. }
                | Term::Fst { .. }
                | Term::Snd { .. }
                | Term::Two
                | Term::TwoZero
                | Term::TwoOne
                | Term::CaseTwo { .. }
                | Term::Id { .. }
                | Term::Refl { .. }
                | Term::IdElim { .. }
                | Term::Empty
                | Term::EmptyElim { .. }
                | Term::Squash { .. }
                | Term::SquashIntro { .. }
                | Term::SquashElim { .. }
                | Term::Box { .. }
                | Term::BoxIntro { .. }
                | Term::BoxElim { .. }
                | Term::Constant { .. } => None,
            },
            Term::Dummy
            | Term::Variable(_)
            | Term::Sort(_)
            | Term::Pi { .. }
            | Term::Lambda { .. }
            | Term::Sigma { .. }
            | Term::Pair { .. }
            | Term::Fst { .. }
            | Term::Snd { .. }
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::CaseTwo { .. }
            | Term::Refl { .. }
            | Term::IdElim { .. }
            | Term::Empty
            | Term::EmptyElim { .. }
            | Term::Squash { .. }
            | Term::SquashIntro { .. }
            | Term::SquashElim { .. }
            | Term::Box { .. }
            | Term::BoxIntro { .. }
            | Term::BoxElim { .. }
            | Term::Constant { .. } => None,
        }
    }

    pub(super) fn occurs_free(&self, term: TermHandle, index: u32) -> bool {
        self.arena.contains_free_variable(term, index)
    }

    pub(super) fn atom(
        &mut self,
        prop: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let key = lift_fixed_integer_relation(prop).unwrap_or_else(|| prop.clone());
        let atom_pos = self.interned_keyed(
            |denotation| &mut denotation.tables.atoms,
            key,
            |denotation| Ok(denotation.type_zero),
        )?;
        Ok(self.constant(atom_pos))
    }

    pub(super) fn meaning_carrier(
        &mut self,
        format: IeeeFloatFormat,
    ) -> Result<TermHandle, BoundedDenotationError> {
        if let Some(&decl_pos) = self.tables.meaning_carriers.get(&format) {
            return Ok(self.constant(decl_pos));
        }
        let (_, ieee) = self.ensure_ieee_ops()?;
        let body = self.constant(ieee.ieee_meaning);
        let decl_pos = self.position()?;
        self.declarations
            .push(Declaration::definition(0, self.type_zero, body));
        self.tables.meaning_carriers.insert(format, decl_pos);
        Ok(self.constant(decl_pos))
    }

    pub(super) fn projected_float(
        &mut self,
        source: &ScalarTerm,
    ) -> Result<TermHandle, BoundedDenotationError> {
        if let Some(&term) = self.tables.projected_terms.get(source) {
            return Ok(term);
        }
        let format =
            source
                .scalar_type()
                .as_ieee_float()
                .ok_or(BoundedDenotationError::Unsupported(
                    "float meaning source type",
                ))?;
        let projection_declaration_index =
            if let Some(&declaration_index) = self.tables.projections.get(&format) {
                declaration_index
            } else {
                let source_carrier = self.carrier(source.scalar_type())?;
                let meaning_carrier = self.meaning_carrier(format)?;
                let projection_type = self.pi(source_carrier, meaning_carrier);
                let bound_source_value = self.var(0);
                let projected_meaning = self.snd(bound_source_value);
                let body = self.lam(source_carrier, projected_meaning);
                let declaration_index = self.position()?;
                self.declarations
                    .push(Declaration::definition(0, projection_type, body));
                self.tables.projections.insert(format, declaration_index);
                declaration_index
            };
        let projection_function = self.constant(projection_declaration_index);
        let source_term = self.scalar_term(source)?;
        let term = self
            .arena
            .apply_arguments(projection_function, &[source_term]);
        self.tables.projected_terms.insert(source.clone(), term);
        Ok(term)
    }

    /// Denotes one validated `FloatMeaning` application directly as its checked
    /// `mathematical-kernel` IEEE-754 definition (zero kernel assumptions).
    pub(super) fn denote_float_meaning_application(
        &mut self,
        contract: numerics::float_semantics::FloatSemanticContractIdentity,
        format: IeeeFloatFormat,
        meaning_arg_formats: &[IeeeFloatFormat],
        argument_terms: &[TermHandle],
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        use numerics::float_semantics::{FloatSemanticName, FloatSemanticOperation};
        let Some(operation) = FloatSemanticOperation::for_contract_identity(&contract) else {
            return Ok(None);
        };
        let fmt_const =
            |denotation: &mut Self, ia: mathematical_kernel::arithmetic::IeeeArithOps| {
                denotation.constant(match format {
                    IeeeFloatFormat::Binary32 => ia.fmt_32,
                    IeeeFloatFormat::Binary64 => ia.fmt_64,
                })
            };
        let Some(term) = (match (operation.name, argument_terms) {
            (FloatSemanticName::Fixed("negate"), &[first_arg]) => {
                let (_, _, _, basic) = self.ensure_ieee_basic_ops()?;
                let op_fn = self.constant(basic.ieee_negate);
                Some(self.app(op_fn, first_arg))
            }
            (FloatSemanticName::Fixed("minimum"), &[first_arg, second_arg]) => {
                let (_, _, _, basic) = self.ensure_ieee_basic_ops()?;
                let op_fn = self.constant(basic.ieee_min);
                Some(self.arena.apply_binary(op_fn, first_arg, second_arg))
            }
            (FloatSemanticName::Fixed("maximum"), &[first_arg, second_arg]) => {
                let (_, _, _, basic) = self.ensure_ieee_basic_ops()?;
                let op_fn = self.constant(basic.ieee_max);
                Some(self.arena.apply_binary(op_fn, first_arg, second_arg))
            }
            (FloatSemanticName::Fixed("convert"), &[first_arg]) => {
                let &[source_format] = meaning_arg_formats else {
                    return Ok(None);
                };
                match (source_format, format) {
                    (IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64) => {
                        let (_, _, _, basic) = self.ensure_ieee_basic_ops()?;
                        let op_fn = self.constant(basic.ieee_widen_32_to_64);
                        Some(self.app(op_fn, first_arg))
                    }
                    (IeeeFloatFormat::Binary64, IeeeFloatFormat::Binary32) => {
                        let (_, _, _, basic) = self.ensure_ieee_basic_ops()?;
                        let op_fn = self.constant(basic.ieee_narrow_64_to_32);
                        Some(self.app(op_fn, first_arg))
                    }
                    (IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary32)
                    | (IeeeFloatFormat::Binary64, IeeeFloatFormat::Binary64) => Some(first_arg),
                }
            }
            (
                FloatSemanticName::Fixed(
                    name @ ("add"
                    | "add_toward_zero"
                    | "add_toward_positive"
                    | "add_toward_negative"
                    | "subtract"
                    | "subtract_toward_zero"
                    | "subtract_toward_positive"
                    | "subtract_toward_negative"
                    | "multiply"
                    | "multiply_toward_zero"
                    | "multiply_toward_positive"
                    | "multiply_toward_negative"),
                ),
                &[first_arg, second_arg],
            ) => {
                let (_, _, _, _, ia) = self.ensure_ieee_arith_ops()?;
                let fmt_c = fmt_const(self, ia);
                let (op_decl, dir_decl) = match name {
                    "add" => (ia.ieee_add, ia.dir_rne),
                    "add_toward_zero" => (ia.ieee_add, ia.dir_rtz),
                    "add_toward_positive" => (ia.ieee_add, ia.dir_rtp),
                    "add_toward_negative" => (ia.ieee_add, ia.dir_rtn),
                    "subtract" => (ia.ieee_sub, ia.dir_rne),
                    "subtract_toward_zero" => (ia.ieee_sub, ia.dir_rtz),
                    "subtract_toward_positive" => (ia.ieee_sub, ia.dir_rtp),
                    "subtract_toward_negative" => (ia.ieee_sub, ia.dir_rtn),
                    "multiply" => (ia.ieee_mul, ia.dir_rne),
                    "multiply_toward_zero" => (ia.ieee_mul, ia.dir_rtz),
                    "multiply_toward_positive" => (ia.ieee_mul, ia.dir_rtp),
                    "multiply_toward_negative" => (ia.ieee_mul, ia.dir_rtn),
                    _ => unreachable!(),
                };
                let op_fn = self.constant(op_decl);
                let dir_c = self.constant(dir_decl);
                Some(
                    self.arena
                        .apply_arguments(op_fn, &[fmt_c, dir_c, first_arg, second_arg]),
                )
            }
            (
                FloatSemanticName::Fixed("multiply_then_add"),
                &[first_arg, second_arg, third_arg],
            ) => {
                // Definitional identity from numeric_values.md:
                // multiply_then_add(a, b, c) = add(multiply(a, b), c) with RNE.
                let (_, _, _, _, ia) = self.ensure_ieee_arith_ops()?;
                let fmt_c = fmt_const(self, ia);
                let rne = self.constant(ia.dir_rne);
                let mul_f = self.constant(ia.ieee_mul);
                let add_f = self.constant(ia.ieee_add);
                let prod = self
                    .arena
                    .apply_arguments(mul_f, &[fmt_c, rne, first_arg, second_arg]);
                Some(
                    self.arena
                        .apply_arguments(add_f, &[fmt_c, rne, prod, third_arg]),
                )
            }
            (
                FloatSemanticName::Fixed(
                    name @ ("fused_multiply_add"
                    | "fused_multiply_add_toward_zero"
                    | "fused_multiply_add_toward_positive"
                    | "fused_multiply_add_toward_negative"),
                ),
                &[first_arg, second_arg, third_arg],
            ) => {
                let (_, _, _, _, ia) = self.ensure_ieee_arith_ops()?;
                let fmt_c = fmt_const(self, ia);
                let dir_decl = match name {
                    "fused_multiply_add" => ia.dir_rne,
                    "fused_multiply_add_toward_zero" => ia.dir_rtz,
                    "fused_multiply_add_toward_positive" => ia.dir_rtp,
                    "fused_multiply_add_toward_negative" => ia.dir_rtn,
                    _ => unreachable!(),
                };
                let op_fn = self.constant(ia.ieee_fma);
                let dir_c = self.constant(dir_decl);
                Some(
                    self.arena
                        .apply_arguments(op_fn, &[fmt_c, dir_c, first_arg, second_arg, third_arg]),
                )
            }
            (FloatSemanticName::FromInteger, &[int_arg]) => {
                let (_, _, _, bridge) = self.ensure_binary_int_bridge()?;
                let (_, _, _, _, ia) = self.ensure_ieee_arith_ops()?;
                let fmt_c = fmt_const(self, ia);
                let rne = self.constant(ia.dir_rne);
                let to_bin = self.constant(bridge.int_to_bin);
                let n_bin = self.app(to_bin, int_arg);
                let op_fn = self.constant(ia.ieee_from_bin_int);
                Some(self.arena.apply_arguments(op_fn, &[fmt_c, rne, n_bin]))
            }
            (
                FloatSemanticName::Fixed(
                    name @ ("divide"
                    | "divide_toward_zero"
                    | "divide_toward_positive"
                    | "divide_toward_negative"),
                ),
                &[dividend, divisor],
            ) => {
                let (_, _, _, _, _, ia, ids) = self.ensure_ieee_div_sqrt_ops()?;
                let format_constant = fmt_const(self, ia);
                let direction_declaration = match name {
                    "divide" => ia.dir_rne,
                    "divide_toward_zero" => ia.dir_rtz,
                    "divide_toward_positive" => ia.dir_rtp,
                    "divide_toward_negative" => ia.dir_rtn,
                    _ => unreachable!(),
                };
                let divide_function = self.constant(ids.ieee_div);
                let direction_constant = self.constant(direction_declaration);
                Some(self.arena.apply_arguments(
                    divide_function,
                    &[format_constant, direction_constant, dividend, divisor],
                ))
            }
            (
                FloatSemanticName::Fixed(
                    name @ ("square_root"
                    | "square_root_toward_zero"
                    | "square_root_toward_positive"
                    | "square_root_toward_negative"),
                ),
                &[operand],
            ) => {
                let (_, _, _, _, _, ia, ids) = self.ensure_ieee_div_sqrt_ops()?;
                let format_constant = fmt_const(self, ia);
                let direction_declaration = match name {
                    "square_root" => ia.dir_rne,
                    "square_root_toward_zero" => ia.dir_rtz,
                    "square_root_toward_positive" => ia.dir_rtp,
                    "square_root_toward_negative" => ia.dir_rtn,
                    _ => unreachable!(),
                };
                let square_root_function = self.constant(ids.ieee_sqrt);
                let direction_constant = self.constant(direction_declaration);
                Some(self.arena.apply_arguments(
                    square_root_function,
                    &[format_constant, direction_constant, operand],
                ))
            }
            _ => None,
        }) else {
            return Ok(None);
        };
        Ok(Some(term))
    }

    fn float_meaning_identity(
        &mut self,
        clause: &semantic_vocabulary::ClauseIdentity,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        use semantic_vocabulary::{
            ClauseOperand, FloatMeaningClauseOperand as Operand, FloatMeaningClauseValue as Value,
        };
        if !clause.is_float_meaning() || clause.validate_float_meaning().is_err() {
            return Ok(None);
        }
        let mut rows: Vec<(IeeeFloatFormat, TermHandle)> = Vec::with_capacity(clause.values.len());
        for value in &clause.values {
            let ClauseOperand::FloatMeaning(row) = &value.operand else {
                return Ok(None);
            };
            let entry = match row {
                Value::Projection { source, .. } => {
                    let Some(format) = source.scalar_type().as_ieee_float() else {
                        return Ok(None);
                    };
                    (format, self.projected_float(source)?)
                }
                Value::Application {
                    contract,
                    format,
                    operands,
                } => {
                    let mut meaning_arg_formats = Vec::with_capacity(operands.len());
                    let mut argument_terms = Vec::with_capacity(operands.len());
                    for operand in operands {
                        match operand {
                            Operand::Format(_) => {}
                            Operand::Meaning(slot) => {
                                let Some(&(arg_format, arg_term)) = rows.get(slot.0 as usize)
                                else {
                                    return Ok(None);
                                };
                                meaning_arg_formats.push(arg_format);
                                argument_terms.push(arg_term);
                            }
                            Operand::Integer(term) => {
                                if term.scalar_type().as_integer().is_none() {
                                    return Ok(None);
                                }
                                argument_terms.push(self.fixed_scalar_term(term)?);
                            }
                        }
                    }
                    let Some(applied) = self.denote_float_meaning_application(
                        *contract,
                        *format,
                        &meaning_arg_formats,
                        &argument_terms,
                    )?
                    else {
                        return Ok(None);
                    };
                    (*format, applied)
                }
            };
            rows.push(entry);
        }
        let Some(&(left_format, left)) = rows.get(clause.left as usize) else {
            return Ok(None);
        };
        let Some(&(right_format, right)) = rows.get(clause.right as usize) else {
            return Ok(None);
        };
        if left_format != right_format {
            return Ok(None);
        }
        let value_type = self.meaning_carrier(left_format)?;
        Ok(Some(self.id(value_type, left, right)))
    }

    pub(super) fn ieee_equal_comparison_format(&self, declaration: u32) -> Option<IeeeFloatFormat> {
        [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64]
            .into_iter()
            .find(|&format| {
                self.tables
                    .comparisons
                    .get(&(format, IeeeFloatComparisonKind::Equal))
                    == Some(&declaration)
            })
    }

    pub(super) fn is_ieee_compare_bool(&self, declaration: u32) -> bool {
        self.tables
            .comparisons
            .values()
            .any(|&decl_pos| decl_pos == declaration)
    }

    fn ieee_comparison_decl(
        &mut self,
        format: IeeeFloatFormat,
        canonical_kind: IeeeFloatComparisonKind,
    ) -> Result<u32, BoundedDenotationError> {
        if let Some(&decl_pos) = self.tables.comparisons.get(&(format, canonical_kind)) {
            return Ok(decl_pos);
        }
        let (_, ieee) = self.ensure_ieee_ops()?;
        let rel_declaration = match canonical_kind {
            IeeeFloatComparisonKind::Equal => ieee.ieee_eq,
            IeeeFloatComparisonKind::LessThan => ieee.ieee_lt,
            IeeeFloatComparisonKind::LessOrEqual => ieee.ieee_le,
            IeeeFloatComparisonKind::NotEqual
            | IeeeFloatComparisonKind::NotLessThan
            | IeeeFloatComparisonKind::NotLessOrEqual => {
                return Err(BoundedDenotationError::Unsupported(
                    "non-canonical IEEE comparison kind",
                ));
            }
        };
        let value_type = self.meaning_carrier(format)?;
        let tail = self.pi(value_type, self.two);
        let comp_type = self.pi(value_type, tail);
        let body = self.constant(rel_declaration);
        let decl_pos = self.position()?;
        self.declarations
            .push(Declaration::definition(0, comp_type, body));
        self.tables
            .comparisons
            .insert((format, canonical_kind), decl_pos);
        Ok(decl_pos)
    }

    pub(super) fn ieee_equal_symmetry(
        &mut self,
        format: IeeeFloatFormat,
        left: TermHandle,
        right: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let _ = self.ieee_comparison_decl(format, IeeeFloatComparisonKind::Equal)?;
        let (_, _, ieee) = self.ensure_ieee_order_laws()?;
        let float_equality_symmetry = self.constant(ieee.ieee_eq_sym_eq);
        Ok(self
            .arena
            .apply_arguments(float_equality_symmetry, &[left, right]))
    }

    /// Derives `ProofRule::IeeeFloatOrderChain` directly from checked
    /// `IeeeOrderLaws` theorems in the mathematical kernel.
    pub(super) fn ieee_float_order_chain_evidence(
        &mut self,
        conclusion: &Proposition,
        premises: &[(&Proposition, TermHandle)],
    ) -> Result<TermHandle, BoundedDenotationError> {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum EdgeKind {
            Eq,
            Le,
            Lt,
        }
        fn parse_edge(
            prop: &Proposition,
        ) -> Option<(IeeeFloatFormat, EdgeKind, &ScalarTerm, &ScalarTerm)> {
            let Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left,
                right,
            } = prop
            else {
                return None;
            };
            let ek = match kind {
                IeeeFloatComparisonKind::Equal => EdgeKind::Eq,
                IeeeFloatComparisonKind::LessOrEqual => EdgeKind::Le,
                IeeeFloatComparisonKind::LessThan => EdgeKind::Lt,
                IeeeFloatComparisonKind::NotEqual
                | IeeeFloatComparisonKind::NotLessThan
                | IeeeFloatComparisonKind::NotLessOrEqual => return None,
            };
            Some((*format, ek, left, right))
        }
        let (goal_fmt, goal_kind, goal_left, goal_right) =
            parse_edge(conclusion).ok_or(BoundedDenotationError::Unsupported(
                "IEEE float order chain requires a positive IEEE comparison conclusion",
            ))?;
        let (_, _, ieee) = self.ensure_ieee_order_laws()?;
        let eq_sym = self.constant(ieee.ieee_eq_sym);
        let eq_trans = self.constant(ieee.ieee_eq_trans);
        let eq_to_le = self.constant(ieee.ieee_eq_to_le);
        let lt_to_le = self.constant(ieee.ieee_lt_to_le);
        let le_trans = self.constant(ieee.ieee_le_trans);
        let lt_trans = self.constant(ieee.ieee_lt_trans);
        let lt_le_trans = self.constant(ieee.ieee_lt_le_trans);
        let le_lt_trans = self.constant(ieee.ieee_le_lt_trans);

        let mut parsed = Vec::with_capacity(premises.len());
        for &(prop, ev) in premises {
            let (fmt, kind, left_term, right_term) =
                parse_edge(prop).ok_or(BoundedDenotationError::Unsupported(
                    "IEEE float order chain premise is not a positive IEEE comparison",
                ))?;
            if fmt != goal_fmt {
                return Err(BoundedDenotationError::Unsupported(
                    "IEEE float order chain format mismatch",
                ));
            }
            parsed.push((kind, left_term, right_term, ev));
        }

        let try_walk = |this: &mut Self,
                        start: &ScalarTerm,
                        end: &ScalarTerm|
         -> Result<Option<(EdgeKind, TermHandle)>, BoundedDenotationError> {
            let mut current = start;
            let mut accumulated: Option<(EdgeKind, TermHandle)> = None;
            let start_t = this.projected_float(start)?;
            for &(ek, left_term, right_term, ev) in &parsed {
                let (next, step_ev) = if left_term == current {
                    (right_term, ev)
                } else if ek == EdgeKind::Eq && right_term == current {
                    let lt = this.projected_float(left_term)?;
                    let rt = this.projected_float(right_term)?;
                    (left_term, this.arena.apply_arguments(eq_sym, &[lt, rt, ev]))
                } else {
                    return Ok(None);
                };
                accumulated = Some(match accumulated {
                    None => (ek, step_ev),
                    Some((ak, aev)) => {
                        let mid_t = this.projected_float(current)?;
                        let next_t = this.projected_float(next)?;
                        match (ak, ek) {
                            (EdgeKind::Eq, EdgeKind::Eq) => (
                                EdgeKind::Eq,
                                this.arena.apply_arguments(
                                    eq_trans,
                                    &[start_t, mid_t, next_t, aev, step_ev],
                                ),
                            ),
                            (EdgeKind::Eq, EdgeKind::Le) => {
                                let a_le =
                                    this.arena.apply_arguments(eq_to_le, &[start_t, mid_t, aev]);
                                (
                                    EdgeKind::Le,
                                    this.arena.apply_arguments(
                                        le_trans,
                                        &[start_t, mid_t, next_t, a_le, step_ev],
                                    ),
                                )
                            }
                            (EdgeKind::Eq, EdgeKind::Lt) => {
                                let a_le =
                                    this.arena.apply_arguments(eq_to_le, &[start_t, mid_t, aev]);
                                (
                                    EdgeKind::Lt,
                                    this.arena.apply_arguments(
                                        le_lt_trans,
                                        &[start_t, mid_t, next_t, a_le, step_ev],
                                    ),
                                )
                            }
                            (EdgeKind::Le, EdgeKind::Eq) => {
                                let s_le = this
                                    .arena
                                    .apply_arguments(eq_to_le, &[mid_t, next_t, step_ev]);
                                (
                                    EdgeKind::Le,
                                    this.arena.apply_arguments(
                                        le_trans,
                                        &[start_t, mid_t, next_t, aev, s_le],
                                    ),
                                )
                            }
                            (EdgeKind::Le, EdgeKind::Le) => (
                                EdgeKind::Le,
                                this.arena.apply_arguments(
                                    le_trans,
                                    &[start_t, mid_t, next_t, aev, step_ev],
                                ),
                            ),
                            (EdgeKind::Le, EdgeKind::Lt) => (
                                EdgeKind::Lt,
                                this.arena.apply_arguments(
                                    le_lt_trans,
                                    &[start_t, mid_t, next_t, aev, step_ev],
                                ),
                            ),
                            (EdgeKind::Lt, EdgeKind::Eq) => {
                                let s_le = this
                                    .arena
                                    .apply_arguments(eq_to_le, &[mid_t, next_t, step_ev]);
                                (
                                    EdgeKind::Lt,
                                    this.arena.apply_arguments(
                                        lt_le_trans,
                                        &[start_t, mid_t, next_t, aev, s_le],
                                    ),
                                )
                            }
                            (EdgeKind::Lt, EdgeKind::Le) => (
                                EdgeKind::Lt,
                                this.arena.apply_arguments(
                                    lt_le_trans,
                                    &[start_t, mid_t, next_t, aev, step_ev],
                                ),
                            ),
                            (EdgeKind::Lt, EdgeKind::Lt) => (
                                EdgeKind::Lt,
                                this.arena.apply_arguments(
                                    lt_trans,
                                    &[start_t, mid_t, next_t, aev, step_ev],
                                ),
                            ),
                        }
                    }
                });
                current = next;
            }
            Ok((current == end).then_some(accumulated).flatten())
        };

        let left_t = self.projected_float(goal_left)?;
        let right_t = self.projected_float(goal_right)?;
        let (final_kind, mut final_ev) =
            if let Some(walk_result) = try_walk(self, goal_left, goal_right)? {
                walk_result
            } else if goal_kind == EdgeKind::Eq
                && let Some((EdgeKind::Eq, rev_ev)) = try_walk(self, goal_right, goal_left)?
            {
                (
                    EdgeKind::Eq,
                    self.arena
                        .apply_arguments(eq_sym, &[right_t, left_t, rev_ev]),
                )
            } else {
                return Err(BoundedDenotationError::Unsupported(
                    "IEEE float order chain endpoints did not connect",
                ));
            };

        final_ev = match (final_kind, goal_kind) {
            (EdgeKind::Eq, EdgeKind::Eq)
            | (EdgeKind::Le, EdgeKind::Le)
            | (EdgeKind::Lt, EdgeKind::Lt) => final_ev,
            (EdgeKind::Eq, EdgeKind::Le) => self
                .arena
                .apply_arguments(eq_to_le, &[left_t, right_t, final_ev]),
            (EdgeKind::Lt, EdgeKind::Le) => self
                .arena
                .apply_arguments(lt_to_le, &[left_t, right_t, final_ev]),
            _ => {
                return Err(BoundedDenotationError::Unsupported(
                    "IEEE float order chain relation does not entail goal",
                ));
            }
        };
        Ok(final_ev)
    }
}

pub(super) mod carriers;
