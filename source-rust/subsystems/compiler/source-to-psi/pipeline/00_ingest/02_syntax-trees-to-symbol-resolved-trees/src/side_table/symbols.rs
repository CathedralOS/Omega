// Flat dense `NamePool`, open-addressed `(parent, name_id)` symbol index, per-body transient scope workspace, and qualified-path lookup for Stage 02.

use crate::source_symbols::builtin_function_symbols;
use source_text::{SourceId, SourceSpan};
use std::sync::Arc;
use symbol_resolved_trees::side_table::{
    CallRouteKind, FileAliasEntry, MachineOverloadEntry, ResolveRefusal, ResolveRefusalKind,
    ResolvedSideTable, SymbolId, TypeLookup,
};
use symbols::BuiltinTypeAtom;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::ItemHandle;
use syntax_trees::{SyntaxTableCounts, SyntaxTrees};

pub(crate) const NS_TYPE: u32 = 1 << 0;
pub(crate) const NS_VALUE: u32 = 1 << 1;
pub(crate) const NS_DOMAIN: u32 = 1 << 2;
pub(crate) const NS_MATHEMATICAL: u32 = 1 << 3;
pub(crate) const NS_BUILTIN_FUNCTION: u32 = 1 << 4;
pub(crate) const NS_CONFORMANCE: u32 = 1 << 5;
pub(crate) const NS_MEASURE: u32 = 1 << 6;
pub(crate) const NS_FIELD: u32 = 1 << 7;

const MAX_SCOPE_WALK_DEPTH: usize = 64;

// @Volatile: numeric `#[repr(u8)]` tags must stay in sync with `resolved_syntax_side_table.omg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum SideTableSymbolKind {
    Root = 0,
    Module = 1,
    Machine = 2,
    State = 3,
    Data = 4,
    Trait = 5,
    Domain = 7,
    BuiltinType = 8,
    TypeAlias = 9,
    Constant = 10,
    Capability = 11,
    GenericParam = 12,
    Parameter = 13,
    Local = 14,
    Variant = 15,
    Field = 16,
    LifetimeParam = 17,
    BlockScope = 18,
    PatternBinding = 19,
    MathematicalDefinition = 21,
    Proposition = 22,
    BuiltinFunction = 24,
    Conformance = 25,
    Measure = 26,
    GenericConstParam = 27,
    FixedCore = 28,
    Namespace = 29,
}

impl SideTableSymbolKind {
    #[inline]
    pub(crate) const fn is_runtime_binding(self) -> bool {
        matches!(self, Self::Local | Self::Parameter | Self::PatternBinding)
    }

    #[inline(always)]
    pub(crate) const fn in_namespace(self, namespace_mask: u32) -> bool {
        const T: u8 = NS_TYPE as u8;
        const V: u8 = NS_VALUE as u8;
        const D: u8 = NS_DOMAIN as u8;
        const M: u8 = NS_MATHEMATICAL as u8;
        const B: u8 = NS_BUILTIN_FUNCTION as u8;
        const C: u8 = NS_CONFORMANCE as u8;
        const E: u8 = NS_MEASURE as u8;
        const F: u8 = NS_FIELD as u8;
        // Indexed directly by `#[repr(u8)]` discriminant (0..=29).
        const TABLE: [u8; 30] = [
            0,         // 0: Root
            0,         // 1: Module
            V,         // 2: Machine
            V,         // 3: State
            T | V,     // 4: Data
            T | V,     // 5: Trait
            0,         // 6: (unused)
            D,         // 7: Domain
            T,         // 8: BuiltinType
            T | V,     // 9: TypeAlias
            V,         // 10: Constant
            T,         // 11: Capability
            T,         // 12: GenericParam
            V,         // 13: Parameter
            V,         // 14: Local
            V,         // 15: Variant
            F,         // 16: Field
            0,         // 17: LifetimeParam
            0,         // 18: BlockScope
            V,         // 19: PatternBinding
            0,         // 20: (unused)
            M,         // 21: MathematicalDefinition
            M,         // 22: Proposition
            0,         // 23: (unused)
            V | B,     // 24: BuiltinFunction
            C,         // 25: Conformance
            E,         // 26: Measure
            T | V,     // 27: GenericConstParam
            T | V | M, // 28: FixedCore
            T | V,     // 29: Namespace
        ];
        ((TABLE[self as usize] as u32) & namespace_mask) != 0
    }
}

#[inline(always)]
const fn mix_u64(mut value: u64) -> u64 {
    value ^= value >> 33;
    value = value.wrapping_mul(0xff51_afd7_ed55_8ccd);
    value ^ (value >> 33)
}

#[inline(always)]
fn hash_name_bytes(bytes: &[u8]) -> u64 {
    const K: u64 = 0x517c_c1b7_2722_0a95;
    let mut hash = (bytes.len() as u64).wrapping_mul(K);
    let mut rest = bytes;
    while rest.len() >= 8 {
        let word = u64::from_ne_bytes([
            rest[0], rest[1], rest[2], rest[3], rest[4], rest[5], rest[6], rest[7],
        ]);
        hash = (hash.rotate_left(5) ^ word).wrapping_mul(K);
        rest = &rest[8..];
    }
    if rest.len() >= 4 {
        let word = u32::from_ne_bytes([rest[0], rest[1], rest[2], rest[3]]) as u64;
        hash = (hash.rotate_left(5) ^ word).wrapping_mul(K);
        rest = &rest[4..];
    }
    if rest.len() >= 2 {
        let word = u16::from_ne_bytes([rest[0], rest[1]]) as u64;
        hash = (hash.rotate_left(5) ^ word).wrapping_mul(K);
        rest = &rest[2..];
    }
    if let Some(&tail) = rest.first() {
        hash = (hash.rotate_left(5) ^ u64::from(tail)).wrapping_mul(K);
    }
    mix_u64(hash)
}

/// Computes `hash_name_bytes(bytes) as u32` and detects any `':'` or `'|'` separator
/// in one 8-byte SWAR pass so single-component identifiers never rescan bytes.
#[inline(always)]
pub(crate) fn hash_and_check_sep(bytes: &[u8]) -> (u32, bool) {
    const K: u64 = 0x517c_c1b7_2722_0a95;
    const COLON_MASK: u64 = 0x3a3a_3a3a_3a3a_3a3a;
    const PIPE_MASK: u64 = 0x7c7c_7c7c_7c7c_7c7c;
    const LO_ONES: u64 = 0x0101_0101_0101_0101;
    const HI_BITS: u64 = 0x8080_8080_8080_8080;

    let mut hash = (bytes.len() as u64).wrapping_mul(K);
    let mut sep_bits = 0u64;
    let mut rest = bytes;
    while rest.len() >= 8 {
        let word = u64::from_ne_bytes([
            rest[0], rest[1], rest[2], rest[3], rest[4], rest[5], rest[6], rest[7],
        ]);
        let colons = word ^ COLON_MASK;
        let pipes = word ^ PIPE_MASK;
        sep_bits |=
            (colons.wrapping_sub(LO_ONES) & !colons) | (pipes.wrapping_sub(LO_ONES) & !pipes);
        hash = (hash.rotate_left(5) ^ word).wrapping_mul(K);
        rest = &rest[8..];
    }
    let mut has_sep = (sep_bits & HI_BITS) != 0;
    if rest.len() >= 4 {
        let b0 = rest[0];
        let b1 = rest[1];
        let b2 = rest[2];
        let b3 = rest[3];
        has_sep |= matches!(b0, b':' | b'|')
            | matches!(b1, b':' | b'|')
            | matches!(b2, b':' | b'|')
            | matches!(b3, b':' | b'|');
        let word = u32::from_ne_bytes([b0, b1, b2, b3]) as u64;
        hash = (hash.rotate_left(5) ^ word).wrapping_mul(K);
        rest = &rest[4..];
    }
    if rest.len() >= 2 {
        let b0 = rest[0];
        let b1 = rest[1];
        has_sep |= matches!(b0, b':' | b'|') | matches!(b1, b':' | b'|');
        let word = u16::from_ne_bytes([b0, b1]) as u64;
        hash = (hash.rotate_left(5) ^ word).wrapping_mul(K);
        rest = &rest[2..];
    }
    if let Some(&tail) = rest.first() {
        has_sep |= matches!(tail, b':' | b'|');
        hash = (hash.rotate_left(5) ^ u64::from(tail)).wrapping_mul(K);
    }
    (mix_u64(hash) as u32, has_sep)
}

#[inline(always)]
fn name_bytes_equal(left: &[u8], right: &[u8]) -> bool {
    let len = left.len();
    if len != right.len() {
        return false;
    }
    if len <= 8 {
        if len == 0 {
            return true;
        }
        if len >= 4 {
            let head = u32::from_ne_bytes([left[0], left[1], left[2], left[3]])
                == u32::from_ne_bytes([right[0], right[1], right[2], right[3]]);
            let tail =
                u32::from_ne_bytes([left[len - 4], left[len - 3], left[len - 2], left[len - 1]])
                    == u32::from_ne_bytes([
                        right[len - 4],
                        right[len - 3],
                        right[len - 2],
                        right[len - 1],
                    ]);
            return head & tail;
        }
        if left[0] != right[0] {
            return false;
        }
        if len >= 2 && left[1] != right[1] {
            return false;
        }
        return len < 3 || left[2] == right[2];
    }
    if len <= 16 {
        let head = u64::from_ne_bytes([
            left[0], left[1], left[2], left[3], left[4], left[5], left[6], left[7],
        ]) == u64::from_ne_bytes([
            right[0], right[1], right[2], right[3], right[4], right[5], right[6], right[7],
        ]);
        let tail = u64::from_ne_bytes([
            left[len - 8],
            left[len - 7],
            left[len - 6],
            left[len - 5],
            left[len - 4],
            left[len - 3],
            left[len - 2],
            left[len - 1],
        ]) == u64::from_ne_bytes([
            right[len - 8],
            right[len - 7],
            right[len - 6],
            right[len - 5],
            right[len - 4],
            right[len - 3],
            right[len - 2],
            right[len - 1],
        ]);
        return head & tail;
    }
    if len <= 64 {
        let mut offset = 0usize;
        while offset + 8 < len {
            let lw = u64::from_ne_bytes([
                left[offset],
                left[offset + 1],
                left[offset + 2],
                left[offset + 3],
                left[offset + 4],
                left[offset + 5],
                left[offset + 6],
                left[offset + 7],
            ]);
            let rw = u64::from_ne_bytes([
                right[offset],
                right[offset + 1],
                right[offset + 2],
                right[offset + 3],
                right[offset + 4],
                right[offset + 5],
                right[offset + 6],
                right[offset + 7],
            ]);
            if lw != rw {
                return false;
            }
            offset += 8;
        }
        let tail = len - 8;
        return u64::from_ne_bytes([
            left[tail],
            left[tail + 1],
            left[tail + 2],
            left[tail + 3],
            left[tail + 4],
            left[tail + 5],
            left[tail + 6],
            left[tail + 7],
        ]) == u64::from_ne_bytes([
            right[tail],
            right[tail + 1],
            right[tail + 2],
            right[tail + 3],
            right[tail + 4],
            right[tail + 5],
            right[tail + 6],
            right[tail + 7],
        ]);
    }
    left == right
}

#[inline(always)]
const fn hash_parent_name(parent: SymbolId, name_id: u32) -> u64 {
    let p = (parent.raw() as u64).wrapping_mul(0x9e37_79b1_85eb_ca87);
    let n = (name_id as u64).wrapping_mul(0xc2b2_ae3d_27d4_eb4f);
    let mixed = p ^ n;
    mixed ^ (mixed >> 32)
}

#[inline]
const fn name_bloom_mask(name_id: u32) -> u64 {
    let bit1 = name_id & 63;
    let bit2 = name_id.wrapping_mul(0x9e37_79b1) >> 26;
    (1u64 << bit1) | (1u64 << bit2)
}

#[derive(Debug, Clone, Copy, Default)]
struct NameBucket {
    hash_low: u32,
    /// 1-based name ID (`0` = empty slot).
    entry_id: u32,
    /// Inline byte span in `NamePool::bytes` so lookups skip `spans` indirection.
    offset: u32,
    length: u32,
}

/// Flat contiguous byte pool assigning deterministic 1-based `u32` name IDs
/// with an open-addressed lookup table and zero `HashMap`/`BTreeMap` usage.
#[derive(Debug, Default, Clone)]
pub(crate) struct NamePool {
    // Buckets and spans are local to each layer. Public IDs number the
    // installed names first, so references in frozen records stay valid.
    installed: Option<Arc<NamePool>>,
    bytes: Vec<u8>,
    spans: Vec<(u32, u32)>,
    /// Open-addressed hash table storing `(hash_low, 1-based entry_id)` (`0` = empty slot).
    buckets: Vec<NameBucket>,
}

impl NamePool {
    pub(crate) fn with_capacity(entries: usize) -> Self {
        let bucket_capacity = entries
            .saturating_mul(10)
            .div_ceil(7)
            .next_power_of_two()
            .max(64);
        Self {
            installed: None,
            bytes: Vec::with_capacity(entries.saturating_mul(10)),
            spans: Vec::with_capacity(entries),
            buckets: vec![NameBucket::default(); bucket_capacity],
        }
    }

    fn grow_buckets(&mut self, new_capacity: usize) {
        let capacity = new_capacity.next_power_of_two().max(64);
        let mask = capacity - 1;
        let mut buckets = vec![NameBucket::default(); capacity];
        for &entry in &self.buckets {
            if entry.entry_id == 0 {
                continue;
            }
            let mut bucket = (entry.hash_low as usize) & mask;
            while buckets[bucket].entry_id != 0 {
                bucket = (bucket + 1) & mask;
            }
            buckets[bucket] = entry;
        }
        self.buckets = buckets;
    }

    pub(super) fn spelling(&self, name_id: u32) -> Option<&str> {
        let name_id = if let Some(installed) = &self.installed {
            if name_id as usize <= installed.spans.len() {
                return installed.spelling(name_id);
            }
            name_id - installed.spans.len() as u32
        } else {
            name_id
        };
        let &(offset, length) = self.spans.get(name_id.checked_sub(1)? as usize)?;
        let start = offset as usize;
        std::str::from_utf8(self.bytes.get(start..start + length as usize)?).ok()
    }

    #[inline]
    pub(crate) fn lookup(&self, text: &str) -> Option<u32> {
        let needle = text.as_bytes();
        let hash_low = hash_name_bytes(needle) as u32;
        self.lookup_hashed(needle, hash_low)
    }

    #[inline]
    pub(crate) fn lookup_hashed(&self, needle: &[u8], hash_low: u32) -> Option<u32> {
        if let Some(installed) = &self.installed {
            if let Some(id) = installed.lookup_hashed(needle, hash_low) {
                return Some(id);
            }
            if self.buckets.is_empty() {
                return None;
            }
            return self
                .lookup_local_hashed(needle, hash_low)
                .map(|id| id + installed.spans.len() as u32);
        }
        self.lookup_local_hashed(needle, hash_low)
    }

    #[inline]
    fn lookup_local_hashed(&self, needle: &[u8], hash_low: u32) -> Option<u32> {
        if self.buckets.is_empty() {
            return None;
        }
        let needle_len = needle.len() as u32;
        let mask = self.buckets.len() - 1;
        let mut bucket = (hash_low as usize) & mask;
        loop {
            let entry = self.buckets[bucket];
            if entry.entry_id == 0 {
                return None;
            }
            if entry.hash_low == hash_low && entry.length == needle_len {
                let start_index = entry.offset as usize;
                let end_index = start_index + entry.length as usize;
                if name_bytes_equal(&self.bytes[start_index..end_index], needle) {
                    return Some(entry.entry_id);
                }
            }
            bucket = (bucket + 1) & mask;
        }
    }

    pub(crate) fn intern(&mut self, text: &str) -> u32 {
        let needle = text.as_bytes();
        let hash_low = hash_name_bytes(needle) as u32;
        let offset = if let Some(installed) = &self.installed {
            if let Some(id) = installed.lookup_hashed(needle, hash_low) {
                return id;
            }
            installed.spans.len() as u32
        } else {
            0
        };
        self.intern_local_hashed(needle, hash_low)
            .checked_add(offset)
            .expect("name pool entry count exceeds u32")
    }

    fn intern_local_hashed(&mut self, needle: &[u8], hash_low: u32) -> u32 {
        // Keep load factor strictly below 70% (`(count + 1) * 10 >= cap * 7`) using integer math instead of floating-point division.
        if self.buckets.is_empty() || (self.spans.len() + 1) * 10 >= self.buckets.len() * 7 {
            let next_capacity = self.buckets.len().saturating_mul(2).max(64);
            self.grow_buckets(next_capacity);
        }
        let needle_len = needle.len() as u32;
        let mask = self.buckets.len() - 1;
        let mut bucket = (hash_low as usize) & mask;
        loop {
            let entry = self.buckets[bucket];
            if entry.entry_id == 0 {
                let start =
                    u32::try_from(self.bytes.len()).expect("name pool byte offset exceeds u32");
                let length = u32::try_from(needle.len()).expect("identifier length exceeds u32");
                self.bytes.extend_from_slice(needle);
                self.spans.push((start, length));
                let new_id =
                    u32::try_from(self.spans.len()).expect("name pool entry count exceeds u32");
                self.buckets[bucket] = NameBucket {
                    hash_low,
                    entry_id: new_id,
                    offset: start,
                    length,
                };
                return new_id;
            }
            if entry.hash_low == hash_low && entry.length == needle_len {
                let start_index = entry.offset as usize;
                let end_index = start_index + entry.length as usize;
                if name_bytes_equal(&self.bytes[start_index..end_index], needle) {
                    return entry.entry_id;
                }
            }
            bucket = (bucket + 1) & mask;
        }
    }
}

const SYMBOL_FLAG_PUBLIC: u8 = 1 << 0;
const SYMBOL_FLAG_OVERLOAD_FREE: u8 = 1 << 1;
const SYMBOL_FLAG_HAS_OVERLOAD_GROUP: u8 = 1 << 2;
const SYMBOL_FLAG_NON_INHERITABLE_DATA_VALUE_PARAM: u8 = 1 << 3;

/// Hot 32-byte symbol record (2 records per 64B cache line, power-of-2 stride).
/// Cold declaration-only metadata (`item_handle`, overload group/arity, domain carrier)
/// lives in a parallel `DeclMeta` table indexed only for permanent declarations.
#[derive(Debug, Clone, Copy)]
pub(crate) struct SymbolRecord {
    /// Two-bit-per-name 64-bit Bloom filter over direct named children of this scope.
    pub(crate) child_name_bloom: u64,
    pub(crate) source_id: SourceId,
    parent_raw: u32,
    pub(crate) name_id: u32,
    alias_target_raw: u32,
    pub(crate) kind: SideTableSymbolKind,
    flags: u8,
}

impl SymbolRecord {
    #[inline(always)]
    pub(crate) const fn parent(&self) -> Option<SymbolId> {
        SymbolId::new(self.parent_raw)
    }

    #[inline(always)]
    pub(crate) const fn is_public(&self) -> bool {
        (self.flags & SYMBOL_FLAG_PUBLIC) != 0
    }

    #[inline(always)]
    pub(crate) const fn overload_free(&self) -> bool {
        (self.flags & SYMBOL_FLAG_OVERLOAD_FREE) != 0
    }

    #[inline(always)]
    pub(crate) const fn has_overload_group(&self) -> bool {
        (self.flags & SYMBOL_FLAG_HAS_OVERLOAD_GROUP) != 0
    }

    #[inline(always)]
    pub(crate) const fn is_non_inheritable_data_value_param(&self) -> bool {
        (self.flags & SYMBOL_FLAG_NON_INHERITABLE_DATA_VALUE_PARAM) != 0
    }

    #[inline(always)]
    pub(crate) const fn alias_target_symbol(&self) -> Option<SymbolId> {
        SymbolId::new(self.alias_target_raw)
    }

    #[inline(always)]
    pub(crate) fn set_alias_target_symbol(&mut self, target: Option<SymbolId>) {
        self.alias_target_raw = target.map_or(0, SymbolId::raw);
    }
}

/// Cold declaration-only metadata stored parallel to permanent `SymbolRecord`s
/// (never allocated for transient body-local symbols).
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct DeclMeta {
    pub(crate) item_handle: Option<ItemHandle>,
    pub(crate) overload_group: Option<SymbolId>,
    pub(crate) parameter_count: u32,
    pub(crate) first_parameter_slot: u32,
    /// For carrier-qualified domains (e.g. `Capacity::Available`), the interned
    /// carrier prefix name (`Capacity`); `0` for unqualified domains.
    pub(crate) domain_carrier_name_id: u32,
    /// A refinement is itself the qualified owner of its children (`0` => use `record.name_id`).
    pub(crate) domain_path_name_id: u32,
}

#[derive(Debug, Clone, Copy, Default)]
struct ParentNameBucket {
    /// Raw 1-based `SymbolId` of the parent scope.
    parent_raw: u32,
    /// 1-based interned name ID.
    name_id: u32,
    /// 1-based slot of the newest symbol for `(parent, name_id)` (`0` = empty bucket).
    last: u32,
}

const DENSE_SOURCE_MODULE_LIMIT: usize = 4096;

/// Flat dense resolver state paired with a target [`ResolvedSideTable`].
#[derive(Clone)]
pub(crate) struct SideTableSymbolIndex {
    pub(crate) names: NamePool,
    empty_name_id: u32,
    self_name_id: u32,
    nat_name_id: u32,
    installed: Option<Arc<InstalledDeclarations>>,
    records: Vec<SymbolRecord>,
    decl_meta: Vec<DeclMeta>,
    /// Open-addressed index keyed by `(parent, name_id)` storing inline keys and the
    /// 1-based slot of the newest symbol for that key (`0` = empty bucket).
    parent_name_buckets: Vec<ParentNameBucket>,
    parent_name_key_count: usize,
    /// 1-based slot of the previous older symbol with the same `(parent, name_id)` (`0` = oldest).
    parent_name_prev: Vec<u32>,
    /// When active, `insert_symbol` writes body-local symbols into the
    /// reusable transient workspace below and resets it in O(dirty) between
    /// root items instead of growing the permanent declaration hash table.
    transient_active: bool,
    /// Monotonically increasing zero-based slot index assigned to transient
    /// symbols so emitted `SymbolId`s stay globally unique and deterministic.
    next_transient_symbol_index: usize,
    /// Starting zero-based slot index of `transient_records` for the active body.
    transient_base_index: usize,
    transient_records: Vec<SymbolRecord>,
    transient_parent_name_prev: Vec<u32>,
    transient_buckets: Vec<ParentNameBucket>,
    transient_key_count: usize,
    /// Exact bucket indices written in `transient_buckets` during the active body.
    dirty_transient_buckets: Vec<usize>,
    /// Per-body widened bloom masks `(decl_slot, added_bloom)` for permanent
    /// declaration parents so `installed` stays strictly immutable during body resolution.
    transient_decl_blooms: Vec<(usize, u64)>,
    /// Bitwise OR of all active `transient_decl_blooms` masks so permanent-scope lookups
    /// skip `transient_decl_blooms` and `transient_buckets` in one register test.
    transient_decl_bloom_union: u64,
    /// Sorted `(overload_group, member_symbol)` pairs for O(log M + group_size) arity selection.
    overload_group_members: Vec<(SymbolId, SymbolId)>,
    /// Direct `(trait_symbol, parent_trait_symbol)` inheritance edges from `refines` and `parents`.
    trait_parents: Vec<(SymbolId, SymbolId)>,
    /// Direct O(1) lookup for dense `SourceId`s (`< DENSE_SOURCE_MODULE_LIMIT`); `0` = absent.
    source_modules_dense: Vec<u32>,
    /// Sorted by `SourceId.0` for O(log F) lookup of sparse `SourceId`s.
    source_modules: Vec<(SourceId, SymbolId)>,
    /// Sorted list of toolchain `SourceId`s (for compiler-supplied core namespaces).
    toolchain_sources: Vec<SourceId>,
    /// Module scope of `<build-prelude>` when admitted in `SourceMap`.
    build_prelude_module: Option<SymbolId>,
    /// Installed namespace name and source for each toolchain Build module.
    pub(super) build_prelude_namespaces: Vec<(u32, SourceId)>,
    pub(crate) build_members: Vec<(SymbolId, symbol_resolved_trees::side_table::BuildCall)>,
    /// Sorted list of `SourceId`s in `DependencyScope::Build` that can see `<build-prelude>` unqualified.
    build_scope_sources: Vec<SourceId>,
    /// Module scope of toolchain `core/math/nat.omg` when admitted in `SourceMap`
    /// (exposes core proof natural `Nat` unqualified).
    core_nat_module: Option<SymbolId>,
    /// Sorted `(build_source_id, group_index)` pairs mapping each `DependencyScope::Build`
    /// source to its package's slice inside `product_module_groups`.
    build_package_product_groups: Vec<(SourceId, u32)>,
    /// Per-package sorted, deduplicated lists of product module scopes visible to Build files
    /// in that `(package_identity, package_root)` group.
    product_module_groups: Vec<Vec<SymbolId>>,
    /// Admitted toolchain `core` authority/service module scopes (`authority/*.omg`,
    /// `memory/unsafe.omg`, `process/process_exit.omg`) for `reaches` service lookup.
    core_service_modules: Vec<SymbolId>,
    /// Selected modules whose complete source matches the installed core reflection library.
    pub(super) build_reflection_modules: Vec<SymbolId>,
    // Arbitrary-width builtins can first appear after the declaration pass.
    transient_builtin_types: Vec<SymbolId>,
    pub(super) builtin_modules: Vec<(SymbolId, language_core::bundled_files::BundledFile)>,
    /// Selected modules authenticated against the installed core layout library.
    pub(super) layout_modules: Vec<SymbolId>,
    /// Selected modules authenticated against the installed core code-layout library.
    pub(super) code_layout_modules: Vec<SymbolId>,
    /// Selected hardware modules authenticated against the installed core sources.
    pub(super) cpu_feature_modules: Vec<(SymbolId, language_core::bundled_files::BundledFile)>,
}

const STANDARD_BUILTIN_TYPES: &[&str] = &[
    "bool",
    "char",
    "str",
    "address",
    "u8",
    "u16",
    "u32",
    "u64",
    "u128",
    "i8",
    "i16",
    "i32",
    "i64",
    "i128",
    "f32",
    "f64",
    "Never",
    "Unit",
    "u",
    "i",
    "Atomic",
    "AtomicBool",
    "AtomicU8",
    "AtomicU16",
    "AtomicU32",
    "AtomicU64",
    "AtomicU128",
    "AtomicI8",
    "AtomicI16",
    "AtomicI32",
    "AtomicI64",
    "AtomicI128",
    "AtomicAddress",
    "AtomicUsize",
    "AtomicIsize",
    "MachineControl",
];

const STANDARD_BUILTIN_ORDERINGS: &[&str] = &[
    "GlobalOrder",
    "NoOrdering",
    "ReceivePublish",
    "Publish",
    "Receive",
];

const EXTRA_BUILTIN_FUNCTIONS: &[&str] = &["size_of", "align_of", "no_wrap"];

#[derive(Clone)]
struct InstalledDeclarations {
    records: Vec<SymbolRecord>,
    decl_meta: Vec<DeclMeta>,
    previous: Vec<u32>,
    buckets: Vec<ParentNameBucket>,
    parent_name_key_count: usize,
    overload_group_members: Vec<(SymbolId, SymbolId)>,
    trait_parents: Vec<(SymbolId, SymbolId)>,
    source_modules_dense: Vec<u32>,
    source_modules: Vec<(SourceId, SymbolId)>,
    toolchain_sources: Vec<SourceId>,
    build_prelude_namespaces: Vec<(u32, SourceId)>,
    build_members: Vec<(SymbolId, symbol_resolved_trees::side_table::BuildCall)>,
    build_scope_sources: Vec<SourceId>,
    build_package_product_groups: Vec<(SourceId, u32)>,
    product_module_groups: Vec<Vec<SymbolId>>,
    core_service_modules: Vec<SymbolId>,
    build_reflection_modules: Vec<SymbolId>,
    builtin_modules: Vec<(SymbolId, language_core::bundled_files::BundledFile)>,
    layout_modules: Vec<SymbolId>,
    code_layout_modules: Vec<SymbolId>,
    cpu_feature_modules: Vec<(SymbolId, language_core::bundled_files::BundledFile)>,
}

impl SideTableSymbolIndex {
    #[inline]
    pub(super) fn is_frozen(&self) -> bool {
        self.installed.is_some()
    }

    pub(super) fn freeze_for_parallel_bodies(&mut self) -> Vec<SymbolId> {
        if self.installed.is_none() {
            let saved_builtins = std::mem::take(&mut self.transient_builtin_types);
            self.freeze_declarations();
            saved_builtins
        } else {
            Vec::new()
        }
    }

    pub(super) fn unfreeze_after_parallel_bodies(&mut self, saved_builtins: Vec<SymbolId>) {
        debug_assert!(!self.transient_active && self.records.is_empty());
        if let Some(installed) = self.installed.take() {
            let prefix = Arc::unwrap_or_clone(installed);
            self.records = prefix.records;
            self.decl_meta = prefix.decl_meta;
            self.parent_name_prev = prefix.previous;
            self.parent_name_buckets = prefix.buckets;
            self.parent_name_key_count = prefix.parent_name_key_count;
            self.overload_group_members = prefix.overload_group_members;
            self.trait_parents = prefix.trait_parents;
            self.source_modules_dense = prefix.source_modules_dense;
            self.source_modules = prefix.source_modules;
            self.toolchain_sources = prefix.toolchain_sources;
            self.build_prelude_namespaces = prefix.build_prelude_namespaces;
            self.build_members = prefix.build_members;
            self.build_scope_sources = prefix.build_scope_sources;
            self.build_package_product_groups = prefix.build_package_product_groups;
            self.product_module_groups = prefix.product_module_groups;
            self.core_service_modules = prefix.core_service_modules;
            self.build_reflection_modules = prefix.build_reflection_modules;
            self.builtin_modules = prefix.builtin_modules;
            self.layout_modules = prefix.layout_modules;
            self.code_layout_modules = prefix.code_layout_modules;
            self.cpu_feature_modules = prefix.cpu_feature_modules;
        }
        if let Some(installed_names) = self.names.installed.take() {
            debug_assert!(self.names.spans.is_empty());
            self.names = Arc::unwrap_or_clone(installed_names);
        }
        if !saved_builtins.is_empty() {
            let mut combined = saved_builtins;
            combined.extend(std::mem::take(&mut self.transient_builtin_types));
            self.transient_builtin_types = combined;
        }
    }

    #[inline]
    pub(super) fn next_transient_symbol_index(&self) -> usize {
        self.next_transient_symbol_index
            .max(self.declaration_count())
    }

    #[inline]
    pub(super) fn set_transient_symbol_index(&mut self, next: usize) {
        self.next_transient_symbol_index = next;
        self.transient_base_index = next;
    }

    pub(super) fn take_transient_builtin_types(&mut self) -> Vec<SymbolId> {
        std::mem::take(&mut self.transient_builtin_types)
    }

    pub(super) fn adopt_parallel_body_transients(
        &mut self,
        next_transient_index: usize,
        builtins: Vec<SymbolId>,
    ) {
        self.next_transient_symbol_index = next_transient_index;
        self.transient_base_index = next_transient_index;
        self.transient_builtin_types.extend(builtins);
    }

    pub(super) fn freeze_declarations(&mut self) {
        assert!(self.installed.is_none() && !self.transient_active);
        self.reserve_body_ids();
        // Already published in the resolved prefix. Only subsequent body
        // scopes can contribute more builtin IDs when appending a script.
        self.transient_builtin_types.clear();
        self.installed = Some(Arc::new(InstalledDeclarations {
            records: std::mem::take(&mut self.records),
            decl_meta: std::mem::take(&mut self.decl_meta),
            previous: std::mem::take(&mut self.parent_name_prev),
            buckets: std::mem::take(&mut self.parent_name_buckets),
            parent_name_key_count: self.parent_name_key_count,
            overload_group_members: std::mem::take(&mut self.overload_group_members),
            trait_parents: std::mem::take(&mut self.trait_parents),
            source_modules_dense: std::mem::take(&mut self.source_modules_dense),
            source_modules: std::mem::take(&mut self.source_modules),
            toolchain_sources: std::mem::take(&mut self.toolchain_sources),
            build_prelude_namespaces: std::mem::take(&mut self.build_prelude_namespaces),
            build_members: std::mem::take(&mut self.build_members),
            build_scope_sources: std::mem::take(&mut self.build_scope_sources),
            build_package_product_groups: std::mem::take(&mut self.build_package_product_groups),
            product_module_groups: std::mem::take(&mut self.product_module_groups),
            core_service_modules: std::mem::take(&mut self.core_service_modules),
            build_reflection_modules: std::mem::take(&mut self.build_reflection_modules),
            builtin_modules: std::mem::take(&mut self.builtin_modules),
            layout_modules: std::mem::take(&mut self.layout_modules),
            code_layout_modules: std::mem::take(&mut self.code_layout_modules),
            cpu_feature_modules: std::mem::take(&mut self.cpu_feature_modules),
        }));
        self.parent_name_key_count = 0;
        let installed = Arc::new(std::mem::take(&mut self.names));
        self.names.installed = Some(installed);
        self.transient_buckets = Vec::new();
        self.transient_records = Vec::new();
        self.transient_parent_name_prev = Vec::new();
        self.dirty_transient_buckets = Vec::new();
        self.transient_decl_blooms = Vec::new();
        self.transient_decl_bloom_union = 0;
    }

    #[inline]
    fn installed_count(&self) -> usize {
        self.installed
            .as_ref()
            .map_or(0, |prefix| prefix.records.len())
    }

    #[inline]
    pub(super) fn declaration_count(&self) -> usize {
        self.installed_count() + self.records.len()
    }

    fn declarations(&self) -> impl Iterator<Item = &SymbolRecord> {
        self.installed
            .iter()
            .flat_map(|prefix| &prefix.records)
            .chain(&self.records)
    }

    #[cfg(test)]
    pub(crate) fn new() -> Self {
        Self::with_table_counts(SyntaxTableCounts::default())
    }

    pub(crate) fn with_table_counts(counts: SyntaxTableCounts) -> Self {
        let estimated_symbols = counts.item_count.saturating_mul(8).saturating_add(256);
        let estimated_pkeys = counts.item_count.saturating_mul(7).saturating_add(256);
        let estimated_names = counts.item_count.saturating_mul(2).saturating_add(256);
        let bucket_capacity = estimated_pkeys
            .saturating_mul(10)
            .div_ceil(7)
            .next_power_of_two()
            .max(128);
        let mut names = NamePool::with_capacity(estimated_names);
        let empty_name_id = names.intern("");
        let self_name_id = names.intern("self");
        let nat_name_id = names.intern("Nat");
        let mut index = Self {
            names,
            empty_name_id,
            self_name_id,
            nat_name_id,
            installed: None,
            records: Vec::with_capacity(estimated_symbols),
            decl_meta: Vec::with_capacity(estimated_symbols),
            parent_name_buckets: vec![ParentNameBucket::default(); bucket_capacity],
            parent_name_key_count: 0,
            parent_name_prev: Vec::with_capacity(estimated_symbols),
            transient_active: false,
            next_transient_symbol_index: 0,
            transient_base_index: 0,
            transient_records: Vec::new(),
            transient_parent_name_prev: Vec::new(),
            transient_buckets: Vec::new(),
            transient_key_count: 0,
            dirty_transient_buckets: Vec::new(),
            transient_decl_blooms: Vec::new(),
            transient_decl_bloom_union: 0,
            overload_group_members: Vec::new(),
            trait_parents: Vec::new(),
            source_modules_dense: Vec::new(),
            source_modules: Vec::new(),
            toolchain_sources: Vec::new(),
            build_prelude_module: None,
            build_prelude_namespaces: Vec::new(),
            build_members: Vec::new(),
            build_scope_sources: Vec::new(),
            core_nat_module: None,
            build_package_product_groups: Vec::new(),
            product_module_groups: Vec::new(),
            core_service_modules: Vec::new(),
            build_reflection_modules: Vec::new(),
            transient_builtin_types: Vec::new(),
            builtin_modules: Vec::new(),
            layout_modules: Vec::new(),
            code_layout_modules: Vec::new(),
            cpu_feature_modules: Vec::new(),
        };
        let root = index.insert_symbol(
            SideTableSymbolKind::Root,
            None,
            empty_name_id,
            SourceId(0),
            true,
            None,
        );
        debug_assert_eq!(root, SymbolId::ROOT);

        for &builtin_type_name in STANDARD_BUILTIN_TYPES {
            let name_id = index.names.intern(builtin_type_name);
            let builtin_sym = index.insert_symbol(
                SideTableSymbolKind::BuiltinType,
                Some(SymbolId::ROOT),
                name_id,
                SourceId(0),
                true,
                None,
            );
            if builtin_type_name == "address" {
                let bound_name = index.names.intern("Bound");
                index.insert_symbol(
                    SideTableSymbolKind::MathematicalDefinition,
                    Some(builtin_sym),
                    bound_name,
                    SourceId(0),
                    true,
                    None,
                );
            }
        }

        for (_, builtin_function_name) in builtin_function_symbols() {
            let raw_name = builtin_function_name.as_str();
            let name_id = index.names.intern(raw_name);
            index.insert_symbol(
                SideTableSymbolKind::BuiltinFunction,
                Some(SymbolId::ROOT),
                name_id,
                SourceId(0),
                true,
                None,
            );
            if let Some((owner, member)) = raw_name.split_once("::") {
                let owner_name_id = index.names.intern(owner);
                let owner_sym = index
                    .find_direct_child_in_namespace(
                        SymbolId::ROOT,
                        owner_name_id,
                        NS_TYPE | NS_VALUE,
                    )
                    .unwrap_or_else(|| {
                        index.insert_symbol(
                            SideTableSymbolKind::Namespace,
                            Some(SymbolId::ROOT),
                            owner_name_id,
                            SourceId(0),
                            true,
                            None,
                        )
                    });
                let member_name_id = index.names.intern(member);
                if index
                    .find_direct_child_in_namespace(owner_sym, member_name_id, NS_VALUE)
                    .is_none()
                {
                    index.insert_symbol(
                        SideTableSymbolKind::BuiltinFunction,
                        Some(owner_sym),
                        member_name_id,
                        SourceId(0),
                        true,
                        None,
                    );
                }
            }
        }

        for &extra_fn in EXTRA_BUILTIN_FUNCTIONS {
            let name_id = index.names.intern(extra_fn);
            if index
                .find_direct_child_by_name_and_kind(
                    SymbolId::ROOT,
                    name_id,
                    SideTableSymbolKind::BuiltinFunction,
                )
                .is_none()
            {
                index.insert_symbol(
                    SideTableSymbolKind::BuiltinFunction,
                    Some(SymbolId::ROOT),
                    name_id,
                    SourceId(0),
                    true,
                    None,
                );
            }
        }

        for &ordering in STANDARD_BUILTIN_ORDERINGS {
            let name_id = index.names.intern(ordering);
            index.insert_symbol(
                SideTableSymbolKind::Constant,
                Some(SymbolId::ROOT),
                name_id,
                SourceId(0),
                true,
                None,
            );
        }

        let quotient_name = index.names.intern("Quotient");
        let quotient_sym = index.insert_symbol(
            SideTableSymbolKind::BuiltinType,
            Some(SymbolId::ROOT),
            quotient_name,
            SourceId(0),
            true,
            None,
        );
        for member in ["lift", "define"] {
            let member_name = index.names.intern(member);
            index.insert_symbol(
                SideTableSymbolKind::BuiltinFunction,
                Some(quotient_sym),
                member_name,
                SourceId(0),
                true,
                None,
            );
        }

        index
    }

    #[inline]
    pub(crate) fn self_name_id(&self) -> u32 {
        self.self_name_id
    }

    #[inline]
    pub(crate) fn begin_body_scope(&mut self) {
        debug_assert!(!self.transient_active, "nested body scope is unsupported");
        if self.next_transient_symbol_index < self.declaration_count() {
            self.next_transient_symbol_index = self.declaration_count();
        }
        self.transient_base_index = self.next_transient_symbol_index;
        self.transient_active = true;
    }

    /// O(dirty) high-water-mark reset of the per-body transient symbol workspace:
    /// clears only the touched buckets in `transient_buckets` and restores only
    /// permanent declaration bloom filters widened during this body.
    #[inline]
    pub(crate) fn reset_body_scope(&mut self) {
        if !self.dirty_transient_buckets.is_empty() {
            for bucket in self.dirty_transient_buckets.drain(..) {
                self.transient_buckets[bucket] = ParentNameBucket::default();
            }
        }
        if self.transient_decl_bloom_union != 0 {
            self.transient_decl_blooms.clear();
            self.transient_decl_bloom_union = 0;
        }
        self.transient_records.clear();
        self.transient_parent_name_prev.clear();
        self.transient_key_count = 0;
        self.transient_base_index = self.next_transient_symbol_index;
        self.transient_active = false;
    }

    #[inline]
    fn record_by_slot(&self, slot: usize) -> Option<&SymbolRecord> {
        let installed = self.installed_count();
        if slot < installed {
            self.installed.as_ref()?.records.get(slot)
        } else if slot < installed + self.records.len() {
            self.records.get(slot - installed)
        } else {
            slot.checked_sub(self.transient_base_index)
                .and_then(|offset| self.transient_records.get(offset))
        }
    }

    #[inline]
    fn record_mut_by_slot(&mut self, slot: usize) -> Option<&mut SymbolRecord> {
        let installed = self.installed_count();
        if slot < installed {
            // Keep speculative mutations private, even for a prefix parent.
            Arc::make_mut(self.installed.as_mut()?)
                .records
                .get_mut(slot)
        } else if slot < installed + self.records.len() {
            self.records.get_mut(slot - installed)
        } else {
            slot.checked_sub(self.transient_base_index)
                .and_then(|offset| self.transient_records.get_mut(offset))
        }
    }

    #[inline]
    fn decl_meta_by_slot(&self, slot: usize) -> Option<&DeclMeta> {
        let installed = self.installed_count();
        if slot < installed {
            self.installed.as_ref()?.decl_meta.get(slot)
        } else if slot < installed + self.decl_meta.len() {
            self.decl_meta.get(slot - installed)
        } else {
            None
        }
    }

    #[inline]
    fn decl_meta_mut_by_slot(&mut self, slot: usize) -> Option<&mut DeclMeta> {
        let installed = self.installed_count();
        if slot < installed {
            Arc::make_mut(self.installed.as_mut()?)
                .decl_meta
                .get_mut(slot)
        } else if slot < installed + self.decl_meta.len() {
            self.decl_meta.get_mut(slot - installed)
        } else {
            None
        }
    }

    #[inline]
    pub(crate) fn item_handle(&self, symbol: SymbolId) -> Option<ItemHandle> {
        self.decl_meta_by_slot(symbol.zero_based_index())?
            .item_handle
    }

    #[inline]
    pub(crate) fn domain_path_name_id(&self, symbol: SymbolId) -> u32 {
        let slot = symbol.zero_based_index();
        if let Some(meta) = self.decl_meta_by_slot(slot)
            && meta.domain_path_name_id != 0
        {
            return meta.domain_path_name_id;
        }
        self.record_by_slot(slot).map_or(0, |record| record.name_id)
    }

    #[inline]
    pub(crate) fn mark_non_inheritable_data_value_param(&mut self, symbol: SymbolId) {
        if let Some(record) = self.record_mut(symbol) {
            record.flags |= SYMBOL_FLAG_NON_INHERITABLE_DATA_VALUE_PARAM;
        }
    }

    #[inline]
    pub(crate) fn set_machine_signature_metadata(
        &mut self,
        symbol: SymbolId,
        overload_free: bool,
        parameter_count: u32,
        first_parameter_slot: u32,
    ) {
        if let Some(record) = self.record_mut(symbol) {
            if overload_free {
                record.flags |= SYMBOL_FLAG_OVERLOAD_FREE;
            } else {
                record.flags &= !SYMBOL_FLAG_OVERLOAD_FREE;
            }
        }
        if let Some(meta) = self.decl_meta_mut_by_slot(symbol.zero_based_index()) {
            meta.parameter_count = parameter_count;
            meta.first_parameter_slot = first_parameter_slot;
        }
    }

    #[inline]
    fn parent_name_prev_slot(&self, slot: usize) -> u32 {
        let installed = self.installed_count();
        if slot < installed {
            self.installed.as_ref().unwrap().previous[slot]
        } else if slot < installed + self.records.len() {
            self.parent_name_prev[slot - installed]
        } else {
            self.transient_parent_name_prev[slot - self.transient_base_index]
        }
    }

    #[inline]
    fn transient_decl_bloom(&self, decl_slot: usize) -> u64 {
        if !self.transient_active || self.transient_decl_blooms.is_empty() {
            return 0;
        }
        for &(slot, mask) in &self.transient_decl_blooms {
            if slot == decl_slot {
                return mask;
            }
        }
        0
    }

    pub(crate) fn has_children(&self, symbol: SymbolId) -> bool {
        let Some(record) = self.record(symbol) else {
            return false;
        };
        if record.child_name_bloom != 0 {
            return true;
        }
        let slot = symbol.zero_based_index();
        slot < self.declaration_count() && self.transient_decl_bloom(slot) != 0
    }

    fn grow_parent_name_buckets(&mut self, new_capacity: usize) {
        let capacity = new_capacity.next_power_of_two().max(128);
        let mask = capacity - 1;
        let mut buckets = vec![ParentNameBucket::default(); capacity];
        for &entry in &self.parent_name_buckets {
            if entry.last == 0 {
                continue;
            }
            let Some(parent) = SymbolId::new(entry.parent_raw) else {
                continue;
            };
            let mut bucket = (hash_parent_name(parent, entry.name_id) as usize) & mask;
            while buckets[bucket].last != 0 {
                bucket = (bucket + 1) & mask;
            }
            buckets[bucket] = entry;
        }
        self.parent_name_buckets = buckets;
    }

    fn grow_transient_buckets(&mut self, new_capacity: usize) {
        let capacity = new_capacity.next_power_of_two().max(128);
        let mask = capacity - 1;
        let mut buckets = vec![ParentNameBucket::default(); capacity];
        self.dirty_transient_buckets.clear();
        for &entry in &self.transient_buckets {
            if entry.last == 0 {
                continue;
            }
            let Some(parent) = SymbolId::new(entry.parent_raw) else {
                continue;
            };
            let mut bucket = (hash_parent_name(parent, entry.name_id) as usize) & mask;
            while buckets[bucket].last != 0 {
                bucket = (bucket + 1) & mask;
            }
            buckets[bucket] = entry;
            self.dirty_transient_buckets.push(bucket);
        }
        self.transient_buckets = buckets;
    }

    #[inline(always)]
    fn lookup_decl_parent_name_last_hashed(
        &self,
        parent_raw: u32,
        name_id: u32,
        hash: usize,
    ) -> u32 {
        if !self.parent_name_buckets.is_empty() {
            let local =
                Self::lookup_bucket_hashed(&self.parent_name_buckets, parent_raw, name_id, hash);
            if local != 0 {
                return local;
            }
        }
        if let Some(prefix) = &self.installed {
            return Self::lookup_bucket_hashed(&prefix.buckets, parent_raw, name_id, hash);
        }
        0
    }

    #[inline(always)]
    fn lookup_decl_parent_name_last(&self, parent: SymbolId, name_id: u32) -> u32 {
        let hash = hash_parent_name(parent, name_id) as usize;
        self.lookup_decl_parent_name_last_hashed(parent.raw(), name_id, hash)
    }

    #[inline(always)]
    fn lookup_bucket_hashed(
        buckets: &[ParentNameBucket],
        parent_raw: u32,
        name_id: u32,
        hash: usize,
    ) -> u32 {
        if buckets.is_empty() {
            return 0;
        }
        let mask = buckets.len() - 1;
        let mut bucket = hash & mask;
        loop {
            let entry = buckets[bucket];
            if entry.last == 0 {
                return 0;
            }
            if entry.parent_raw == parent_raw && entry.name_id == name_id {
                return entry.last;
            }
            bucket = (bucket + 1) & mask;
        }
    }

    #[inline(always)]
    fn lookup_bucket(buckets: &[ParentNameBucket], parent: SymbolId, name_id: u32) -> u32 {
        Self::lookup_bucket_hashed(
            buckets,
            parent.raw(),
            name_id,
            hash_parent_name(parent, name_id) as usize,
        )
    }

    #[inline(always)]
    fn lookup_parent_name_last(&self, parent: SymbolId, name_id: u32) -> u32 {
        if name_id == 0 {
            return 0;
        }
        self.lookup_parent_name_last_with_bloom(parent, name_id, name_bloom_mask(name_id))
    }

    #[inline(always)]
    fn lookup_parent_name_last_for_record(
        &self,
        parent: SymbolId,
        parent_slot: usize,
        parent_bloom: u64,
        decl_count: usize,
        name_id: u32,
        bloom_mask: u64,
    ) -> u32 {
        if parent_slot >= decl_count {
            if (parent_bloom & bloom_mask) != bloom_mask || self.transient_key_count == 0 {
                return 0;
            }
            let hash = hash_parent_name(parent, name_id) as usize;
            return Self::lookup_bucket_hashed(
                &self.transient_buckets,
                parent.raw(),
                name_id,
                hash,
            );
        }
        let mut hash: usize = 0;
        let mut hashed = false;
        if (self.transient_decl_bloom_union & bloom_mask) == bloom_mask
            && (self.transient_decl_bloom(parent_slot) & bloom_mask) == bloom_mask
        {
            hash = hash_parent_name(parent, name_id) as usize;
            hashed = true;
            let found =
                Self::lookup_bucket_hashed(&self.transient_buckets, parent.raw(), name_id, hash);
            if found != 0 {
                return found;
            }
        }
        if (parent_bloom & bloom_mask) != bloom_mask {
            return 0;
        }
        if !hashed {
            hash = hash_parent_name(parent, name_id) as usize;
        }
        self.lookup_decl_parent_name_last_hashed(parent.raw(), name_id, hash)
    }

    #[inline(always)]
    fn lookup_parent_name_last_with_bloom(
        &self,
        parent: SymbolId,
        name_id: u32,
        bloom_mask: u64,
    ) -> u32 {
        let parent_slot = parent.zero_based_index();
        let Some(parent_record) = self.record_by_slot(parent_slot) else {
            return 0;
        };
        self.lookup_parent_name_last_for_record(
            parent,
            parent_slot,
            parent_record.child_name_bloom,
            self.declaration_count(),
            name_id,
            bloom_mask,
        )
    }

    pub(crate) fn insert_symbol(
        &mut self,
        kind: SideTableSymbolKind,
        parent: Option<SymbolId>,
        name_id: u32,
        source_id: SourceId,
        is_public: bool,
        item_handle: Option<ItemHandle>,
    ) -> SymbolId {
        let record = SymbolRecord {
            child_name_bloom: 0,
            source_id,
            parent_raw: parent.map_or(0, SymbolId::raw),
            name_id,
            alias_target_raw: 0,
            kind,
            flags: if is_public { SYMBOL_FLAG_PUBLIC } else { 0 },
        };
        if !self.transient_active {
            let local_slot = self.records.len();
            let slot_index = self.declaration_count();
            self.records.push(record);
            self.decl_meta.push(DeclMeta {
                item_handle,
                overload_group: None,
                parameter_count: 0,
                first_parameter_slot: 0,
                domain_carrier_name_id: 0,
                domain_path_name_id: name_id,
            });
            self.parent_name_prev.push(0);
            if let Some(parent_id) = parent
                && name_id != 0
            {
                if let Some(parent_record) = self.record_mut_by_slot(parent_id.zero_based_index()) {
                    parent_record.child_name_bloom |= name_bloom_mask(name_id);
                }
                if self.parent_name_buckets.is_empty()
                    || (self.parent_name_key_count + 1) * 10 >= self.parent_name_buckets.len() * 7
                {
                    let next_capacity = self.parent_name_buckets.len().saturating_mul(2).max(128);
                    self.grow_parent_name_buckets(next_capacity);
                }
                if let Some(prefix) = &self.installed {
                    self.parent_name_prev[local_slot] =
                        Self::lookup_bucket(&prefix.buckets, parent_id, name_id);
                }
                let parent_raw = parent_id.raw();
                let one_based =
                    u32::try_from(slot_index + 1).expect("side-table symbol count exceeds u32");
                let mask = self.parent_name_buckets.len() - 1;
                let mut bucket = (hash_parent_name(parent_id, name_id) as usize) & mask;
                loop {
                    let entry = &mut self.parent_name_buckets[bucket];
                    if entry.last == 0 {
                        *entry = ParentNameBucket {
                            parent_raw,
                            name_id,
                            last: one_based,
                        };
                        self.parent_name_key_count += 1;
                        break;
                    }
                    if entry.parent_raw == parent_raw && entry.name_id == name_id {
                        self.parent_name_prev[local_slot] = entry.last;
                        entry.last = one_based;
                        break;
                    }
                    bucket = (bucket + 1) & mask;
                }
            }
            return SymbolId::from_zero_based(slot_index);
        }

        let slot_index = self.next_transient_symbol_index;
        self.next_transient_symbol_index += 1;
        let local_offset = slot_index - self.transient_base_index;
        if kind == SideTableSymbolKind::BuiltinType {
            self.transient_builtin_types
                .push(SymbolId::from_zero_based(slot_index));
        }
        self.transient_records.push(record);
        self.transient_parent_name_prev.push(0);
        if let Some(parent_id) = parent
            && name_id != 0
        {
            let parent_slot = parent_id.zero_based_index();
            let bloom_mask = name_bloom_mask(name_id);
            if parent_slot < self.declaration_count() {
                self.transient_decl_bloom_union |= bloom_mask;
                if let Some((_, added)) = self
                    .transient_decl_blooms
                    .iter_mut()
                    .find(|(slot, _)| *slot == parent_slot)
                {
                    *added |= bloom_mask;
                } else {
                    self.transient_decl_blooms.push((parent_slot, bloom_mask));
                }
            } else if let Some(parent_record) = self.record_mut_by_slot(parent_slot) {
                parent_record.child_name_bloom |= bloom_mask;
            }
            if self.transient_buckets.is_empty()
                || (self.transient_key_count + 1) * 10 >= self.transient_buckets.len() * 7
            {
                let next_capacity = self.transient_buckets.len().saturating_mul(2).max(256);
                self.grow_transient_buckets(next_capacity);
            }
            let parent_raw = parent_id.raw();
            let one_based =
                u32::try_from(slot_index + 1).expect("side-table symbol count exceeds u32");
            let mask = self.transient_buckets.len() - 1;
            let mut bucket = (hash_parent_name(parent_id, name_id) as usize) & mask;
            loop {
                let entry_last = self.transient_buckets[bucket].last;
                if entry_last == 0 {
                    let decl_prev = if parent_slot < self.declaration_count() {
                        self.lookup_decl_parent_name_last(parent_id, name_id)
                    } else {
                        0
                    };
                    self.transient_parent_name_prev[local_offset] = decl_prev;
                    self.transient_buckets[bucket] = ParentNameBucket {
                        parent_raw,
                        name_id,
                        last: one_based,
                    };
                    self.dirty_transient_buckets.push(bucket);
                    self.transient_key_count += 1;
                    break;
                }
                if self.transient_buckets[bucket].parent_raw == parent_raw
                    && self.transient_buckets[bucket].name_id == name_id
                {
                    self.transient_parent_name_prev[local_offset] = entry_last;
                    self.transient_buckets[bucket].last = one_based;
                    break;
                }
                bucket = (bucket + 1) & mask;
            }
        }
        SymbolId::from_zero_based(slot_index)
    }

    #[inline]
    fn reserve_body_ids(&mut self) {
        // Body scratch was discarded, but its IDs still occur in the frozen
        // bindings. Keep these slots nameless and out of the lookup buckets.
        debug_assert!(!self.transient_active);
        if self.next_transient_symbol_index > self.declaration_count() {
            self.records
                .resize(self.next_transient_symbol_index, self.records[0]);
            self.decl_meta
                .resize(self.next_transient_symbol_index, DeclMeta::default());
            self.parent_name_prev
                .resize(self.next_transient_symbol_index, 0);
        }
    }

    pub(crate) fn publish_intrinsics(
        &self,
        resolved: &mut symbol_resolved_trees::side_table::ResolvedSideTable,
    ) {
        self.publish_intrinsics_from(resolved, 0);
    }

    pub(super) fn publish_intrinsics_from(&self, resolved: &mut ResolvedSideTable, first: usize) {
        use symbol_resolved_trees::side_table::IntrinsicDeclaration as Intrinsic;
        let total_decls = self.declaration_count();
        if first >= total_decls {
            resolved
                .builtin_types
                .extend_from_slice(&self.transient_builtin_types);
            return;
        }
        // Module symbols are allocated before declarations. Limit the
        // lookup table to that prefix and preserve the first owner match.
        let installed_builtins = self
            .installed
            .as_ref()
            .map_or(&[][..], |prefix| prefix.builtin_modules.as_slice());
        let mut modules = Vec::new();
        if first == 0 || !self.builtin_modules.is_empty() {
            for &(owner, file) in installed_builtins.iter().chain(&self.builtin_modules) {
                let slot = owner.zero_based_index();
                if slot >= modules.len() {
                    modules.resize(slot + 1, None);
                }
                modules[slot].get_or_insert(file);
            }
        }
        for (slot, record) in self.declarations().enumerate().skip(first) {
            let symbol = SymbolId::from_zero_based(slot);
            if matches!(
                record.kind,
                SideTableSymbolKind::BuiltinType | SideTableSymbolKind::FixedCore
            ) {
                resolved.builtin_types.push(symbol);
            }
            let Some(name) = self.names.spelling(record.name_id) else {
                continue;
            };
            use language_core::bundled_files::BundledFile;
            let module = record
                .parent()
                .and_then(|parent| modules.get(parent.zero_based_index()).copied().flatten());
            if record.kind == SideTableSymbolKind::Machine
                && let Some(lemma_kind) =
                    symbol_resolved_trees::side_table::NaturalOrderLemmaKind::from_name(name)
            {
                resolved.natural_order_lemmas.push((lemma_kind, symbol));
            }
            if record.kind == SideTableSymbolKind::Machine
                && self
                    .decl_meta_by_slot(symbol.zero_based_index())
                    .is_some_and(|meta| meta.parameter_count == 2)
                && record
                    .parent()
                    .and_then(|parent| self.record(parent))
                    .is_some_and(|owner| owner.kind == SideTableSymbolKind::Module)
            {
                resolved.binary_machines.push(symbol);
            }
            let intrinsic = match record.kind {
                SideTableSymbolKind::Trait if module == Some(BundledFile::CoreUnsafe) => {
                    let Some(atom) = language_core::core_vocabulary::UnsafeAtom::ALL
                        .into_iter()
                        .find(|atom| atom.name() == name)
                    else {
                        continue;
                    };
                    Intrinsic::UnsafeAtom(atom)
                }
                SideTableSymbolKind::Trait
                    if module == Some(BundledFile::CoreRelation) && name == "MereEquivalence" =>
                {
                    Intrinsic::MereEquivalence
                }
                SideTableSymbolKind::MathematicalDefinition
                    if module == Some(BundledFile::CoreRelation) && name == "IsMere" =>
                {
                    Intrinsic::IsMere
                }
                SideTableSymbolKind::BuiltinFunction
                    if name == "lift"
                        && record
                            .parent()
                            .and_then(|parent| self.record(parent))
                            .is_some_and(|owner| {
                                owner.kind == SideTableSymbolKind::BuiltinType
                                    && self.names.spelling(owner.name_id) == Some("Quotient")
                            }) =>
                {
                    Intrinsic::QuotientLift
                }
                SideTableSymbolKind::MathematicalDefinition
                    if name == "Bound"
                        && record
                            .parent()
                            .and_then(|parent| self.record(parent))
                            .is_some_and(|owner| {
                                owner.kind == SideTableSymbolKind::BuiltinType
                                    && self.names.spelling(owner.name_id) == Some("address")
                            }) =>
                {
                    Intrinsic::AddressBound
                }
                SideTableSymbolKind::Data
                    if record.parent().is_some()
                        && record.parent() == self.build_prelude_module
                        && self.is_toolchain_source(record.source_id) =>
                {
                    if name == "CompositionMode" {
                        Intrinsic::CompositionMode
                    } else {
                        Intrinsic::BuildFacet(
                            match language_core::build_operations::BuildFacet::installed(name) {
                                Some(facet) => facet,
                                None => continue,
                            },
                        )
                    }
                }
                SideTableSymbolKind::Machine
                    if module == Some(BundledFile::CoreAtomic) && name == "fence" =>
                {
                    Intrinsic::AtomicFence
                }
                SideTableSymbolKind::Machine
                    if record.is_public()
                        && self.is_toolchain_source(record.source_id)
                        && record
                            .parent()
                            .and_then(|parent| self.record(parent))
                            .is_some_and(|owner| owner.kind == SideTableSymbolKind::Module)
                        && let Some(namespace) = self
                            .build_prelude_namespaces
                            .iter()
                            .find_map(|&(namespace_name, source_id)| {
                                (source_id == record.source_id).then_some(namespace_name)
                            })
                            .and_then(|namespace_name| self.names.spelling(namespace_name))
                        && let Some(method) = match namespace {
                            "TestGroup" => {
                                Some(language_core::build_operations::BuildFacet::TestGroupSettings)
                            }
                            other => language_core::build_operations::BuildFacet::installed(other),
                        }
                        .and_then(|facet| facet.method(name)) =>
                {
                    Intrinsic::BuildFacetMethod(method)
                }
                SideTableSymbolKind::Domain if module == Some(BundledFile::CoreNumericPolicy) => {
                    match name {
                        "Wrapping" => Intrinsic::Wrapping,
                        "Saturating" => Intrinsic::Saturating,
                        "Trapping" => Intrinsic::Trapping,
                        _ => continue,
                    }
                }
                SideTableSymbolKind::Machine if module == Some(BundledFile::CoreInteger) => {
                    match name {
                        "bounds" => Intrinsic::IntegerBounds,
                        "carrier" => Intrinsic::IntegerCarrier,
                        "is_fixed_width_integer" => Intrinsic::FixedWidthInteger,
                        "quotient" => Intrinsic::IntegerQuotient,
                        "remainder" => Intrinsic::IntegerRemainder,
                        "embed" => Intrinsic::Embed,
                        _ => continue,
                    }
                }
                SideTableSymbolKind::Data
                    if record.parent().is_some()
                        && record.parent() == self.core_nat_module
                        && name == "Nat" =>
                {
                    Intrinsic::Natural
                }
                SideTableSymbolKind::Machine if module == Some(BundledFile::CoreReflect) => {
                    match name {
                        "inspect_record_fields" => Intrinsic::InspectRecordFields,
                        "visit_runtime_fields" => Intrinsic::VisitRuntimeFields,
                        "visit_runtime_fields_mut" => Intrinsic::VisitRuntimeFieldsMut,
                        "visit_active_fields" => Intrinsic::VisitActiveFields,
                        "visit_active_fields_mut" => Intrinsic::VisitActiveFieldsMut,
                        "callable" | "field" | "parameter" | "case_of" => Intrinsic::Reflection,
                        _ => continue,
                    }
                }
                SideTableSymbolKind::Data if module == Some(BundledFile::CoreReflect) => match name
                {
                    "FieldInfo" => Intrinsic::FieldInfo,
                    "CaseInfo" => Intrinsic::CaseInfo,
                    _ => continue,
                },
                SideTableSymbolKind::Data if module == Some(BundledFile::CoreMeasure) => match name
                {
                    "Quantity" => Intrinsic::Quantity,
                    "IntervalSet" => Intrinsic::IntervalSet,
                    _ => continue,
                },
                SideTableSymbolKind::Data
                    if module == Some(BundledFile::CoreResident) && name == "Resident" =>
                {
                    Intrinsic::Resident
                }
                SideTableSymbolKind::Data if module == Some(BundledFile::CoreEach) => match name {
                    "EachQuantity" => Intrinsic::EachQuantity,
                    "Each" => Intrinsic::Each,
                    "EachAt" => Intrinsic::EachAt,
                    "SparseEach" => Intrinsic::SparseEach,
                    "SparseEachAt" => Intrinsic::SparseEachAt,
                    _ => continue,
                },
                SideTableSymbolKind::Data if module == Some(BundledFile::CoreActivation) => {
                    match name {
                        "ActivationClaim" => Intrinsic::ActivationClaim,
                        "ReadyActivation" | "SuspendedActivation" | "SuspensionLease" => {
                            Intrinsic::BorrowingOpaqueActivation
                        }
                        _ => continue,
                    }
                }
                SideTableSymbolKind::Variant
                    if record
                        .parent()
                        .and_then(|parent| self.record(parent))
                        .is_some_and(|data| {
                            data.kind == SideTableSymbolKind::Data
                                && data.parent().is_some()
                                && data.parent() == self.core_nat_module
                                && self.names.spelling(data.name_id) == Some("Nat")
                        }) =>
                {
                    match name {
                        "Zero" => Intrinsic::NaturalZero,
                        "Succ" => Intrinsic::NaturalSuccessor,
                        _ => continue,
                    }
                }
                SideTableSymbolKind::Data
                    if name == "FloatMeaning"
                        && resolved
                            .core_float_meaning_sources
                            .contains(&record.source_id) =>
                {
                    Intrinsic::FloatMeaning
                }
                SideTableSymbolKind::Data
                    if name == "FloatClass"
                        && resolved
                            .core_float_operation_sources
                            .contains(&record.source_id) =>
                {
                    Intrinsic::FloatClass
                }
                SideTableSymbolKind::Machine
                    if resolved
                        .core_float_operation_sources
                        .contains(&record.source_id) =>
                {
                    let owner = record
                        .parent()
                        .and_then(|parent| self.record(parent))
                        .and_then(|parent| self.names.spelling(parent.name_id));
                    match (owner, name) {
                        (Some("F32"), "meaning") | (Some("Float"), "meaning32") => {
                            Intrinsic::FloatProjection32
                        }
                        (Some("F64"), "meaning") | (Some("Float"), "meaning64") => {
                            Intrinsic::FloatProjection64
                        }
                        (
                            Some("FloatSemantics"),
                            "to_i8" | "to_i16" | "to_i32" | "to_i64" | "to_u8" | "to_u16"
                            | "to_u32" | "to_u64" | "to_i8_saturating" | "to_i16_saturating"
                            | "to_i32_saturating" | "to_i64_saturating" | "to_u8_saturating"
                            | "to_u16_saturating" | "to_u32_saturating" | "to_u64_saturating"
                            | "equal" | "not_equal" | "less" | "less_or_equal" | "greater"
                            | "greater_or_equal" | "is_finite" | "is_nan" | "is_infinite"
                            | "is_normal" | "is_subnormal",
                        ) => Intrinsic::FloatComparison,
                        (Some("FloatSemantics"), _) => Intrinsic::FloatSemantics,
                        _ => continue,
                    }
                }
                SideTableSymbolKind::Data if resolved.layout_storage_symbols.contains(&symbol) => {
                    Intrinsic::LayoutStorage
                }
                SideTableSymbolKind::Data
                    if record
                        .parent()
                        .is_some_and(|scope| self.layout_modules.contains(&scope)) =>
                {
                    let Some(kind) = Intrinsic::layout_data(name) else {
                        continue;
                    };
                    kind
                }
                SideTableSymbolKind::Data
                    if record
                        .parent()
                        .is_some_and(|scope| self.code_layout_modules.contains(&scope))
                        && name == "CodeLayout" =>
                {
                    Intrinsic::CodeLayoutRecord
                }
                SideTableSymbolKind::BuiltinType if name == "MachineControl" => {
                    Intrinsic::MachineControl
                }
                SideTableSymbolKind::BuiltinType | SideTableSymbolKind::FixedCore => match name {
                    "Type" => Intrinsic::TypeWitness,
                    "Int" => Intrinsic::MathematicalInteger,
                    "f32" => Intrinsic::Binary32,
                    "f64" => Intrinsic::Binary64,
                    "Strict" => Intrinsic::Strict,
                    "Squash" | "Box" | "Level" | "Prop" | "Proposition" | "Truth" => {
                        Intrinsic::Proposition
                    }
                    "Identity" => Intrinsic::Identity,
                    "Atomic" => Intrinsic::Atomic,
                    "bool" => Intrinsic::Boolean,
                    "u" => Intrinsic::Unsigned,
                    "i" => Intrinsic::Signed,
                    _ => continue,
                },
                SideTableSymbolKind::BuiltinFunction | SideTableSymbolKind::Machine
                    if record.kind == SideTableSymbolKind::BuiltinFunction
                        || self.is_toolchain_source(record.source_id) =>
                {
                    match name {
                        "code_layout" => Intrinsic::CodeLayout,
                        "Identity" => Intrinsic::Identity,
                        "ensures" | "requires" | "holds" => Intrinsic::Predicate,
                        "old" => Intrinsic::Old,
                        "separate" => Intrinsic::Snapshot,
                        "remainder" => Intrinsic::Remainder,
                        "embed" => Intrinsic::Embed,
                        "size_of" | "align_of" => Intrinsic::Extent,
                        "address_of" => Intrinsic::Address,
                        _ => continue,
                    }
                }
                SideTableSymbolKind::Root
                | SideTableSymbolKind::Module
                | SideTableSymbolKind::Machine
                | SideTableSymbolKind::State
                | SideTableSymbolKind::Data
                | SideTableSymbolKind::Trait
                | SideTableSymbolKind::Domain
                | SideTableSymbolKind::TypeAlias
                | SideTableSymbolKind::Constant
                | SideTableSymbolKind::Capability
                | SideTableSymbolKind::GenericParam
                | SideTableSymbolKind::Parameter
                | SideTableSymbolKind::Local
                | SideTableSymbolKind::Variant
                | SideTableSymbolKind::Field
                | SideTableSymbolKind::LifetimeParam
                | SideTableSymbolKind::BlockScope
                | SideTableSymbolKind::PatternBinding
                | SideTableSymbolKind::MathematicalDefinition
                | SideTableSymbolKind::Proposition
                | SideTableSymbolKind::BuiltinFunction
                | SideTableSymbolKind::Conformance
                | SideTableSymbolKind::Measure
                | SideTableSymbolKind::GenericConstParam
                | SideTableSymbolKind::Namespace => continue,
            };
            resolved.intrinsics.push((symbol, intrinsic));
        }
        resolved.intrinsics.sort_unstable_by_key(|row| row.0.raw());
        resolved
            .builtin_types
            .extend_from_slice(&self.transient_builtin_types);
    }

    #[inline]
    pub(crate) fn record(&self, symbol: SymbolId) -> Option<&SymbolRecord> {
        self.record_by_slot(symbol.zero_based_index())
    }

    #[inline]
    pub(crate) fn record_mut(&mut self, symbol: SymbolId) -> Option<&mut SymbolRecord> {
        self.record_mut_by_slot(symbol.zero_based_index())
    }

    /// A generated state owns parameters and locals but introduces no lexical
    /// name. Zero keeps its scope out of the parent-name index.
    pub(super) fn state_scope(
        &mut self,
        syntax: &SyntaxTrees,
        machine: SymbolId,
        name: &Identifier,
        source: SourceId,
    ) -> SymbolId {
        let name_id = if name.is_source_backed() {
            let name_id = self.intern_identifier(syntax, name);
            if let Some(scope) = self.find_direct_child_by_name_and_kind(
                machine,
                name_id,
                SideTableSymbolKind::State,
            ) {
                return scope;
            }
            name_id
        } else {
            0
        };
        self.insert_symbol(
            SideTableSymbolKind::State,
            Some(machine),
            name_id,
            source,
            false,
            None,
        )
    }

    pub(crate) fn intern_identifier(
        &mut self,
        syntax: &SyntaxTrees,
        identifier: &Identifier,
    ) -> u32 {
        self.names.intern(identifier.as_str(syntax))
    }

    pub(crate) fn intern_str(&mut self, text: &str) -> u32 {
        self.names.intern(text)
    }

    pub(crate) fn mark_toolchain_source(&mut self, source_id: SourceId) {
        if let Err(position) = self
            .toolchain_sources
            .binary_search_by_key(&source_id.0, |existing| existing.0)
        {
            self.toolchain_sources.insert(position, source_id);
        }
    }

    pub(crate) fn is_toolchain_source(&self, source_id: SourceId) -> bool {
        if let Some(prefix) = &self.installed
            && prefix
                .toolchain_sources
                .binary_search_by_key(&source_id.0, |existing| existing.0)
                .is_ok()
        {
            return true;
        }
        self.toolchain_sources
            .binary_search_by_key(&source_id.0, |existing| existing.0)
            .is_ok()
    }

    #[inline]
    pub(crate) fn has_build_members(&self) -> bool {
        !self.build_members.is_empty()
            || self
                .installed
                .as_ref()
                .is_some_and(|prefix| !prefix.build_members.is_empty())
    }

    #[inline]
    pub(crate) fn find_build_member(
        &self,
        selected: SymbolId,
    ) -> Option<symbol_resolved_trees::side_table::BuildCall> {
        if let Some(op) = self
            .build_members
            .iter()
            .find_map(|&(symbol, operation)| (symbol == selected).then_some(operation))
        {
            return Some(op);
        }
        self.installed.as_ref().and_then(|prefix| {
            prefix
                .build_members
                .iter()
                .find_map(|&(symbol, operation)| (symbol == selected).then_some(operation))
        })
    }

    #[inline]
    pub(crate) fn find_build_member_for_owner(
        &self,
        owner: SymbolId,
        name: u32,
    ) -> Option<symbol_resolved_trees::side_table::BuildCall> {
        let lookup = |entries: &[(SymbolId, symbol_resolved_trees::side_table::BuildCall)]| {
            entries.iter().find_map(|&(member, operation)| {
                let declaration = self.record(member)?;
                (declaration.parent() == Some(owner) && declaration.name_id == name)
                    .then_some(operation)
            })
        };
        lookup(&self.build_members).or_else(|| {
            self.installed
                .as_ref()
                .and_then(|prefix| lookup(&prefix.build_members))
        })
    }

    #[inline]
    pub(crate) fn has_build_reflection_modules(&self) -> bool {
        !self.build_reflection_modules.is_empty()
            || self
                .installed
                .as_ref()
                .is_some_and(|prefix| !prefix.build_reflection_modules.is_empty())
    }

    #[inline]
    pub(crate) fn is_build_reflection_module(&self, module: SymbolId) -> bool {
        self.build_reflection_modules.contains(&module)
            || self
                .installed
                .as_ref()
                .is_some_and(|prefix| prefix.build_reflection_modules.contains(&module))
    }

    #[inline]
    pub(crate) fn has_cpu_feature_modules(&self) -> bool {
        !self.cpu_feature_modules.is_empty()
            || self
                .installed
                .as_ref()
                .is_some_and(|prefix| !prefix.cpu_feature_modules.is_empty())
    }

    #[inline]
    pub(crate) fn cpu_feature_module_for(
        &self,
        module: SymbolId,
    ) -> Option<language_core::bundled_files::BundledFile> {
        if let Some(&(_, hardware)) = self
            .cpu_feature_modules
            .iter()
            .find(|(registered, _)| *registered == module)
        {
            return Some(hardware);
        }
        self.installed.as_ref().and_then(|prefix| {
            prefix
                .cpu_feature_modules
                .iter()
                .find(|(registered, _)| *registered == module)
                .map(|&(_, hardware)| hardware)
        })
    }

    #[inline]
    pub(crate) fn is_layout_module(&self, module: SymbolId) -> bool {
        self.layout_modules.contains(&module)
            || self
                .installed
                .as_ref()
                .is_some_and(|prefix| prefix.layout_modules.contains(&module))
    }

    pub(crate) fn insert_build_member(
        &mut self,
        owner: SymbolId,
        name_id: u32,
        source: SourceId,
        name: &str,
    ) {
        let member = self.insert_symbol(
            SideTableSymbolKind::FixedCore,
            Some(owner),
            name_id,
            source,
            true,
            None,
        );
        if let Some(operation) = symbol_resolved_trees::side_table::BuildCall::from_member(name) {
            self.build_members.push((member, operation));
        }
    }

    pub(crate) fn set_build_prelude_module(&mut self, module_scope: SymbolId) {
        self.build_prelude_module = Some(module_scope);
    }

    pub(crate) fn build_prelude_module(&self) -> Option<SymbolId> {
        self.build_prelude_module
    }

    pub(super) fn build_namespace_source(&self, name: u32) -> Option<SourceId> {
        if let Some(source) = self
            .build_prelude_namespaces
            .iter()
            .find_map(|&(namespace, source)| (namespace == name).then_some(source))
        {
            return Some(source);
        }
        self.installed.as_ref().and_then(|prefix| {
            prefix
                .build_prelude_namespaces
                .iter()
                .find_map(|&(namespace, source)| (namespace == name).then_some(source))
        })
    }

    pub(crate) fn mark_build_scope_source(&mut self, source_id: SourceId) {
        if let Err(position) = self
            .build_scope_sources
            .binary_search_by_key(&source_id.0, |existing| existing.0)
        {
            self.build_scope_sources.insert(position, source_id);
        }
    }

    #[inline]
    pub(crate) fn has_build_scope_sources(&self) -> bool {
        !self.build_scope_sources.is_empty()
            || self
                .installed
                .as_ref()
                .is_some_and(|prefix| !prefix.build_scope_sources.is_empty())
    }

    pub(crate) fn is_build_scope_source(&self, source_id: SourceId) -> bool {
        if !self.build_scope_sources.is_empty()
            && self
                .build_scope_sources
                .binary_search_by_key(&source_id.0, |existing| existing.0)
                .is_ok()
        {
            return true;
        }
        self.installed.as_ref().is_some_and(|prefix| {
            !prefix.build_scope_sources.is_empty()
                && prefix
                    .build_scope_sources
                    .binary_search_by_key(&source_id.0, |existing| existing.0)
                    .is_ok()
        })
    }

    pub(crate) fn set_core_nat_module(&mut self, module_scope: SymbolId) {
        self.core_nat_module = Some(module_scope);
    }

    pub(crate) fn add_build_package_product_groups(
        &mut self,
        groups: impl IntoIterator<Item = (Vec<SourceId>, Vec<SymbolId>)>,
    ) {
        let mut added = false;
        for (build_sources, mut product_modules) in groups {
            if build_sources.is_empty() || product_modules.is_empty() {
                continue;
            }
            product_modules.sort_unstable_by_key(|scope| scope.raw());
            product_modules.dedup();
            let group_index = u32::try_from(self.product_module_groups.len())
                .expect("product module group count fits in u32");
            self.product_module_groups.push(product_modules);
            self.build_package_product_groups
                .reserve(build_sources.len());
            for build_source_id in build_sources {
                self.build_package_product_groups
                    .push((build_source_id, group_index));
            }
            added = true;
        }
        if added {
            self.build_package_product_groups
                .sort_unstable_by_key(|&(source_id, group_index)| (source_id.0, group_index));
            self.build_package_product_groups.dedup();
        }
    }

    pub(crate) fn add_core_service_module(&mut self, module_scope: SymbolId) {
        if !self.core_service_modules.contains(&module_scope) {
            self.core_service_modules.push(module_scope);
        }
    }

    pub(crate) fn lookup_core_service_in_reaches(&self, name: &str) -> Option<SymbolId> {
        let name_id = self.names.lookup(name)?;
        if let Some(prefix) = &self.installed {
            for &module_scope in &prefix.core_service_modules {
                if let Some(found) =
                    self.find_public_direct_child_in_namespace(module_scope, name_id, NS_TYPE)
                {
                    return Some(found);
                }
            }
        }
        for &module_scope in &self.core_service_modules {
            if let Some(found) =
                self.find_public_direct_child_in_namespace(module_scope, name_id, NS_TYPE)
            {
                return Some(found);
            }
        }
        None
    }

    fn find_public_direct_child_in_namespace(
        &self,
        parent: SymbolId,
        name_id: u32,
        namespace_mask: u32,
    ) -> Option<SymbolId> {
        let mut cursor = self.lookup_parent_name_last(parent, name_id);
        let mut found = None;
        while cursor != 0 {
            let slot = (cursor - 1) as usize;
            let Some(record) = self.record_by_slot(slot) else {
                break;
            };
            if record.is_public() && record.kind.in_namespace(namespace_mask) {
                found = Some(SymbolId::from_zero_based(slot));
            }
            cursor = self.parent_name_prev_slot(slot);
        }
        found
    }

    // A domain owns the qualified member, but its declaring file supplies
    // the lexical scope for the member's signature and body.
    fn lexical_parent(&self, record: &SymbolRecord) -> Option<SymbolId> {
        let parent = record.parent()?;
        if record.kind == SideTableSymbolKind::Machine
            && self.record(parent)?.kind == SideTableSymbolKind::Domain
        {
            return self.source_module(record.source_id);
        }
        Some(parent)
    }

    fn source_module(&self, source_id: SourceId) -> Option<SymbolId> {
        let dense_slot = source_id.0;
        if let Some(prefix) = &self.installed {
            if dense_slot < DENSE_SOURCE_MODULE_LIMIT {
                if let Some(&raw) = prefix.source_modules_dense.get(dense_slot)
                    && let Some(existing) = SymbolId::new(raw)
                {
                    return Some(existing);
                }
            } else if let Ok(position) = prefix
                .source_modules
                .binary_search_by_key(&source_id.0, |(existing, _)| existing.0)
            {
                return Some(prefix.source_modules[position].1);
            }
            if !self.source_modules.is_empty()
                && let Ok(position) = self
                    .source_modules
                    .binary_search_by_key(&source_id.0, |(existing, _)| existing.0)
            {
                return Some(self.source_modules[position].1);
            }
            return None;
        }
        if dense_slot < DENSE_SOURCE_MODULE_LIMIT {
            return SymbolId::new(*self.source_modules_dense.get(dense_slot)?);
        }
        let position = self
            .source_modules
            .binary_search_by_key(&source_id.0, |(existing, _)| existing.0)
            .ok()?;
        Some(self.source_modules[position].1)
    }

    pub(crate) fn ensure_source_module(&mut self, source_id: SourceId) -> SymbolId {
        let dense_slot = source_id.0;
        if let Some(prefix) = &self.installed {
            if dense_slot < DENSE_SOURCE_MODULE_LIMIT {
                if let Some(&raw) = prefix.source_modules_dense.get(dense_slot)
                    && let Some(existing) = SymbolId::new(raw)
                {
                    return existing;
                }
            } else if let Ok(position) = prefix
                .source_modules
                .binary_search_by_key(&source_id.0, |(existing, _)| existing.0)
            {
                return prefix.source_modules[position].1;
            }
            return match self
                .source_modules
                .binary_search_by_key(&source_id.0, |(existing, _)| existing.0)
            {
                Ok(position) => self.source_modules[position].1,
                Err(position) => {
                    let module_symbol = self.insert_symbol(
                        SideTableSymbolKind::Module,
                        Some(SymbolId::ROOT),
                        self.empty_name_id,
                        source_id,
                        true,
                        None,
                    );
                    self.source_modules
                        .insert(position, (source_id, module_symbol));
                    module_symbol
                }
            };
        }
        if dense_slot < DENSE_SOURCE_MODULE_LIMIT {
            if let Some(&raw) = self.source_modules_dense.get(dense_slot)
                && let Some(existing) = SymbolId::new(raw)
            {
                return existing;
            }
            let module_symbol = self.insert_symbol(
                SideTableSymbolKind::Module,
                Some(SymbolId::ROOT),
                self.empty_name_id,
                source_id,
                true,
                None,
            );
            if dense_slot >= self.source_modules_dense.len() {
                self.source_modules_dense.resize(dense_slot + 1, 0);
            }
            self.source_modules_dense[dense_slot] = module_symbol.raw();
            return module_symbol;
        }
        match self
            .source_modules
            .binary_search_by_key(&source_id.0, |(existing, _)| existing.0)
        {
            Ok(position) => self.source_modules[position].1,
            Err(position) => {
                let module_symbol = self.insert_symbol(
                    SideTableSymbolKind::Module,
                    Some(SymbolId::ROOT),
                    self.empty_name_id,
                    source_id,
                    true,
                    None,
                );
                self.source_modules
                    .insert(position, (source_id, module_symbol));
                module_symbol
            }
        }
    }

    pub(crate) fn find_direct_child_in_namespace(
        &self,
        parent: SymbolId,
        name_id: u32,
        namespace_mask: u32,
    ) -> Option<SymbolId> {
        let mut cursor = self.lookup_parent_name_last(parent, name_id);
        let mut found = None;
        while cursor != 0 {
            let slot = (cursor - 1) as usize;
            let Some(record) = self.record_by_slot(slot) else {
                break;
            };
            if record.kind.in_namespace(namespace_mask) {
                found = Some(SymbolId::from_zero_based(slot));
            }
            cursor = self.parent_name_prev_slot(slot);
        }
        found
    }

    pub(crate) fn set_domain_carrier_name(
        &mut self,
        symbol: SymbolId,
        carrier_name_id: u32,
        path_name_id: u32,
    ) {
        if let Some(meta) = self.decl_meta_mut_by_slot(symbol.zero_based_index()) {
            meta.domain_carrier_name_id = carrier_name_id;
            meta.domain_path_name_id = path_name_id;
        }
    }

    pub(crate) fn find_direct_domain_for_carrier(
        &self,
        parent: SymbolId,
        leaf_name_id: u32,
        carrier_name_id: u32,
        alias_carrier_name_id: Option<u32>,
    ) -> Option<SymbolId> {
        let mut cursor = self.lookup_parent_name_last(parent, leaf_name_id);
        let mut matched = None;
        let mut matched_count = 0usize;
        let mut unqualified = None;
        let mut total_domains = 0usize;
        while cursor != 0 {
            let slot = (cursor - 1) as usize;
            let Some(record) = self.record_by_slot(slot) else {
                break;
            };
            if record.kind == SideTableSymbolKind::Domain {
                let symbol = SymbolId::from_zero_based(slot);
                let domain_carrier_name_id = self
                    .decl_meta_by_slot(slot)
                    .map_or(0, |meta| meta.domain_carrier_name_id);
                total_domains += 1;
                if domain_carrier_name_id == carrier_name_id
                    || alias_carrier_name_id.is_some_and(|id| domain_carrier_name_id == id)
                {
                    matched = Some(symbol);
                    matched_count += 1;
                } else if domain_carrier_name_id == 0 {
                    unqualified = Some(symbol);
                }
            }
            cursor = self.parent_name_prev_slot(slot);
        }
        if matched_count == 1 {
            return matched;
        }
        if matched_count == 0 && total_domains == 1 {
            return unqualified;
        }
        None
    }

    pub(crate) fn lexical_domain_for_carrier(
        &self,
        scope: SymbolId,
        leaf_name: &str,
        carrier_name_id: u32,
        raw_carrier_name: Option<&str>,
    ) -> Option<SymbolId> {
        let leaf_name_id = self.names.lookup(leaf_name)?;
        let raw_carrier_name_id = raw_carrier_name.and_then(|name| self.names.lookup(name));
        let mut current_scope = Some(scope);
        let mut depth = 0usize;
        while let Some(scope_symbol) = current_scope {
            if depth >= MAX_SCOPE_WALK_DEPTH {
                break;
            }
            depth += 1;
            if let Some(found) = self.find_direct_domain_for_carrier(
                scope_symbol,
                leaf_name_id,
                carrier_name_id,
                raw_carrier_name_id,
            ) {
                return Some(found);
            }
            let Some(record) = self.record(scope_symbol) else {
                break;
            };
            if record.kind == SideTableSymbolKind::Module {
                if self.is_build_scope_source(record.source_id)
                    && let Some(prelude_module) = self.build_prelude_module
                    && prelude_module != scope_symbol
                    && let Some(found) = self.find_direct_domain_for_carrier(
                        prelude_module,
                        leaf_name_id,
                        carrier_name_id,
                        raw_carrier_name_id,
                    )
                    && self.record(found).is_some_and(|row| row.is_public())
                {
                    return Some(found);
                }
                break;
            }
            current_scope = self.lexical_parent(record);
        }
        None
    }

    /// Carrier-qualified domains may share a leaf in one file. Namespace lookup
    /// alone cannot distinguish them, so never publish an arbitrary sibling.
    pub(super) fn unique_domain_declaration(&self, symbol: SymbolId) -> bool {
        let Some(domain) = self.record(symbol) else {
            return false;
        };
        if domain.kind != SideTableSymbolKind::Domain || self.item_handle(symbol).is_none() {
            return false;
        }
        let Some(parent) = domain.parent() else {
            return false;
        };
        let mut cursor = self.lookup_parent_name_last(parent, domain.name_id);
        if cursor == 0 {
            return false;
        }
        while cursor != 0 {
            let slot = (cursor - 1) as usize;
            if slot != symbol.zero_based_index()
                && self
                    .record_by_slot(slot)
                    .is_some_and(|record| record.kind == SideTableSymbolKind::Domain)
            {
                return false;
            }
            cursor = self.parent_name_prev_slot(slot);
        }
        true
    }

    pub(crate) fn find_direct_child_by_name_and_kind(
        &self,
        parent: SymbolId,
        name_id: u32,
        kind: SideTableSymbolKind,
    ) -> Option<SymbolId> {
        let mut cursor = self.lookup_parent_name_last(parent, name_id);
        let mut found = None;
        while cursor != 0 {
            let slot = (cursor - 1) as usize;
            if self
                .record_by_slot(slot)
                .is_some_and(|record| record.kind == kind)
            {
                found = Some(SymbolId::from_zero_based(slot));
            }
            cursor = self.parent_name_prev_slot(slot);
        }
        found
    }

    pub(crate) fn find_visible_runtime_binding(
        &self,
        scope: SymbolId,
        name_id: u32,
    ) -> Option<SymbolId> {
        if name_id == 0 {
            return None;
        }
        let mut current_scope = Some(scope);
        let mut depth = 0usize;
        while let Some(scope_symbol) = current_scope {
            if depth >= MAX_SCOPE_WALK_DEPTH {
                break;
            }
            depth += 1;
            let mut cursor = self.lookup_parent_name_last(scope_symbol, name_id);
            while cursor != 0 {
                let slot = (cursor - 1) as usize;
                if self
                    .record_by_slot(slot)
                    .is_some_and(|record| record.kind.is_runtime_binding())
                {
                    return Some(SymbolId::from_zero_based(slot));
                }
                cursor = self.parent_name_prev_slot(slot);
            }
            let Some(record) = self.record(scope_symbol) else {
                break;
            };
            if matches!(
                record.kind,
                SideTableSymbolKind::Machine | SideTableSymbolKind::State
            ) {
                break;
            }
            current_scope = self.lexical_parent(record);
        }
        None
    }

    pub(crate) fn find_lexical_child(
        &self,
        parent: SymbolId,
        name_id: u32,
        namespace_mask: u32,
        allow_runtime: bool,
    ) -> Option<SymbolId> {
        self.find_lexical_child_in_scope(parent, name_id, namespace_mask, allow_runtime, false)
    }

    #[inline(always)]
    fn find_lexical_child_in_scope_with_bloom(
        &self,
        parent: SymbolId,
        name_id: u32,
        bloom_mask: u64,
        namespace_mask: u32,
        allow_runtime: bool,
        crossed_data_boundary: bool,
    ) -> Option<SymbolId> {
        let mut cursor = self.lookup_parent_name_last_with_bloom(parent, name_id, bloom_mask);
        while cursor != 0 {
            let slot = (cursor - 1) as usize;
            let Some(record) = self.record_by_slot(slot) else {
                break;
            };
            let blocked_by_data_boundary =
                crossed_data_boundary && record.is_non_inheritable_data_value_param();
            if !blocked_by_data_boundary
                && (allow_runtime || !record.kind.is_runtime_binding())
                && record.kind.in_namespace(namespace_mask)
            {
                return Some(SymbolId::from_zero_based(slot));
            }
            cursor = self.parent_name_prev_slot(slot);
        }
        None
    }

    fn find_lexical_child_in_scope(
        &self,
        parent: SymbolId,
        name_id: u32,
        namespace_mask: u32,
        allow_runtime: bool,
        crossed_data_boundary: bool,
    ) -> Option<SymbolId> {
        if name_id == 0 {
            return None;
        }
        self.find_lexical_child_in_scope_with_bloom(
            parent,
            name_id,
            name_bloom_mask(name_id),
            namespace_mask,
            allow_runtime,
            crossed_data_boundary,
        )
    }

    #[inline]
    fn lexical_candidate_by_id(
        &self,
        scope: SymbolId,
        name_id: u32,
        namespace_mask: u32,
    ) -> Option<SymbolId> {
        let bloom_mask = name_bloom_mask(name_id);
        let decl_count = self.declaration_count();
        let has_build_scopes = self.has_build_scope_sources();
        let mut current_scope = Some(scope);
        let mut allow_runtime = true;
        let mut crossed_data_boundary = false;
        let mut depth = 0usize;
        while let Some(scope_symbol) = current_scope {
            if depth >= MAX_SCOPE_WALK_DEPTH {
                break;
            }
            depth += 1;
            let scope_slot = scope_symbol.zero_based_index();
            let Some(record) = self.record_by_slot(scope_slot) else {
                break;
            };
            let mut cursor = self.lookup_parent_name_last_for_record(
                scope_symbol,
                scope_slot,
                record.child_name_bloom,
                decl_count,
                name_id,
                bloom_mask,
            );
            while cursor != 0 {
                let slot = (cursor - 1) as usize;
                let Some(child) = self.record_by_slot(slot) else {
                    break;
                };
                let blocked_by_data_boundary =
                    crossed_data_boundary && child.is_non_inheritable_data_value_param();
                if !blocked_by_data_boundary
                    && (allow_runtime || !child.kind.is_runtime_binding())
                    && child.kind.in_namespace(namespace_mask)
                {
                    return Some(SymbolId::from_zero_based(slot));
                }
                cursor = self.parent_name_prev_slot(slot);
            }
            let kind = record.kind;
            if kind == SideTableSymbolKind::Trait
                && let Some(found) =
                    self.find_inherited_trait_member(scope_symbol, name_id, namespace_mask)
            {
                return Some(found);
            }
            if kind == SideTableSymbolKind::Module {
                if has_build_scopes && self.is_build_scope_source(record.source_id) {
                    if let Some(prelude_module) = self.build_prelude_module
                        && prelude_module != scope_symbol
                        && let Some(found) = self.find_public_direct_child_in_namespace(
                            prelude_module,
                            name_id,
                            namespace_mask,
                        )
                    {
                        return Some(found);
                    }
                    let scan_product_modules =
                        |entries: &[(SourceId, u32)], groups: &[Vec<SymbolId>]| {
                            let start =
                                entries.partition_point(|&(src, _)| src.0 < record.source_id.0);
                            for &(src, group_index) in &entries[start..] {
                                if src.0 != record.source_id.0 {
                                    break;
                                }
                                let Some(product_modules) = groups.get(group_index as usize) else {
                                    continue;
                                };
                                for &product_module in product_modules {
                                    if product_module != scope_symbol
                                        && let Some(found) = self.find_direct_child_in_namespace(
                                            product_module,
                                            name_id,
                                            namespace_mask,
                                        )
                                    {
                                        return Some(found);
                                    }
                                }
                            }
                            None
                        };
                    if let Some(found) = scan_product_modules(
                        &self.build_package_product_groups,
                        &self.product_module_groups,
                    ) {
                        return Some(found);
                    }
                    if let Some(prefix) = &self.installed
                        && !prefix.build_package_product_groups.is_empty()
                        && let Some(found) = scan_product_modules(
                            &prefix.build_package_product_groups,
                            &prefix.product_module_groups,
                        )
                    {
                        return Some(found);
                    }
                }
                if name_id == self.nat_name_id
                    && let Some(nat_module) = self.core_nat_module
                    && nat_module != scope_symbol
                    && let Some(found) = self.find_public_direct_child_in_namespace(
                        nat_module,
                        name_id,
                        namespace_mask,
                    )
                {
                    return Some(found);
                }
            }
            if matches!(
                kind,
                SideTableSymbolKind::Machine | SideTableSymbolKind::State
            ) {
                allow_runtime = false;
            }
            if kind == SideTableSymbolKind::Data {
                crossed_data_boundary = true;
            }
            current_scope = self.lexical_parent(record);
        }
        None
    }

    #[cold]
    #[inline(never)]
    fn resolve_dynamic_builtin_type(&mut self, name: &str) -> Option<SymbolId> {
        if !BuiltinTypeAtom::is_resolvable_type_spelling(name) {
            return None;
        }
        let interned = self.names.intern(name);
        if let Some(existing) =
            self.find_direct_child_in_namespace(SymbolId::ROOT, interned, NS_TYPE)
        {
            return Some(existing);
        }
        Some(self.insert_symbol(
            SideTableSymbolKind::BuiltinType,
            Some(SymbolId::ROOT),
            interned,
            SourceId(0),
            true,
            None,
        ))
    }

    pub(crate) fn lexical_candidate(
        &mut self,
        scope: SymbolId,
        name: &str,
        namespace_mask: u32,
    ) -> Option<SymbolId> {
        if let Some(name_id) = self.names.lookup(name)
            && let Some(found) = self.lexical_candidate_by_id(scope, name_id, namespace_mask)
        {
            return Some(found);
        }
        // Invalid decimal widths are reserved at declarations but cannot
        // acquire a symbol here and reach typing as ordinary data.
        if (namespace_mask & NS_TYPE) != 0 {
            return self.resolve_dynamic_builtin_type(name);
        }
        None
    }

    /// Checks whether `name` refers to a runtime binding (`Parameter`, `Local`, or
    /// `PatternBinding`) in an enclosing scope past a `Machine`/`State` boundary.
    pub(crate) fn enclosing_runtime_binding(
        &self,
        scope: SymbolId,
        name: &str,
    ) -> Option<SymbolId> {
        let name_id = self.names.lookup(name)?;
        let mut current_scope = Some(scope);
        let mut crossed_machine = false;
        let mut depth = 0usize;
        while let Some(scope_symbol) = current_scope {
            if depth >= MAX_SCOPE_WALK_DEPTH {
                break;
            }
            depth += 1;
            if crossed_machine
                && let Some(found) = self.find_lexical_child(scope_symbol, name_id, NS_VALUE, true)
                && self.record(found).is_some_and(|record| {
                    matches!(
                        record.kind,
                        SideTableSymbolKind::Parameter
                            | SideTableSymbolKind::Local
                            | SideTableSymbolKind::PatternBinding
                    )
                })
            {
                return Some(found);
            }
            let record = self.record(scope_symbol)?;
            if matches!(
                record.kind,
                SideTableSymbolKind::Machine | SideTableSymbolKind::State
            ) {
                crossed_machine = true;
            }
            current_scope = self.lexical_parent(record);
        }
        None
    }

    #[inline(always)]
    pub(crate) fn is_overloaded_machine(&self, symbol: SymbolId) -> bool {
        self.record(symbol)
            .is_some_and(|record| record.has_overload_group())
    }

    pub(crate) fn select_overload_by_arity(
        &self,
        candidate: SymbolId,
        argument_count: usize,
    ) -> Option<SymbolId> {
        let group = self
            .decl_meta_by_slot(candidate.zero_based_index())?
            .overload_group?;
        let mut matched: Option<SymbolId> = None;
        let mut scan = |entries: &[(SymbolId, SymbolId)]| -> bool {
            let start = entries.partition_point(|&(existing_group, _)| existing_group < group);
            for &(existing_group, member) in &entries[start..] {
                if existing_group != group {
                    break;
                }
                if let Some(meta) = self.decl_meta_by_slot(member.zero_based_index())
                    && meta.parameter_count as usize == argument_count
                {
                    if let Some(prev) = matched {
                        if prev != member {
                            return false;
                        }
                    } else {
                        matched = Some(member);
                    }
                }
            }
            true
        };
        if let Some(prefix) = &self.installed
            && !prefix.overload_group_members.is_empty()
            && !scan(&prefix.overload_group_members)
        {
            return None;
        }
        if !self.overload_group_members.is_empty() && !scan(&self.overload_group_members) {
            return None;
        }
        matched
    }

    fn record_overload_group_member(&mut self, group: SymbolId, member: SymbolId) {
        let key = (group, member);
        if let Err(position) = self.overload_group_members.binary_search(&key) {
            self.overload_group_members.insert(position, key);
        }
    }

    pub(crate) fn record_overload_pair(
        &mut self,
        side_table: &mut ResolvedSideTable,
        prior_symbol: SymbolId,
        new_symbol: SymbolId,
        new_parameter_count: u32,
        new_first_parameter_slot: u32,
    ) {
        let group = self
            .decl_meta_by_slot(prior_symbol.zero_based_index())
            .and_then(|meta| meta.overload_group)
            .unwrap_or(prior_symbol);

        if let Some(prior_record) = self.record_mut(prior_symbol) {
            prior_record.flags |= SYMBOL_FLAG_HAS_OVERLOAD_GROUP;
        }
        if let Some(prior_meta) = self.decl_meta_mut_by_slot(prior_symbol.zero_based_index()) {
            prior_meta.overload_group = Some(group);
            let prior_first_slot = prior_meta.first_parameter_slot;
            side_table.record_machine_overload(MachineOverloadEntry {
                machine_symbol: prior_symbol,
                free: true,
                group,
                first_parameter_slot: prior_first_slot,
            });
            self.record_overload_group_member(group, prior_symbol);
        }

        if let Some(new_record) = self.record_mut(new_symbol) {
            new_record.flags |= SYMBOL_FLAG_OVERLOAD_FREE | SYMBOL_FLAG_HAS_OVERLOAD_GROUP;
        }
        if let Some(new_meta) = self.decl_meta_mut_by_slot(new_symbol.zero_based_index()) {
            new_meta.overload_group = Some(group);
            new_meta.parameter_count = new_parameter_count;
            new_meta.first_parameter_slot = new_first_parameter_slot;
            self.record_overload_group_member(group, new_symbol);
        }
        side_table.record_machine_overload(MachineOverloadEntry {
            machine_symbol: new_symbol,
            free: true,
            group,
            first_parameter_slot: new_first_parameter_slot,
        });
    }

    pub(crate) fn lookup_file_alias(
        &self,
        side_table: &ResolvedSideTable,
        importer_source: SourceId,
        alias_text: &str,
    ) -> Option<FileAliasEntry> {
        let alias_name = self.names.lookup(alias_text)?;
        side_table.file_alias(importer_source, alias_name)
    }

    /// Resolve a bare service-reach authority name against top-level `public` traits
    /// across all loaded modules (mirroring legacy `service_for_name`), returning
    /// `None` if absent or ambiguous.
    pub(crate) fn find_unique_public_top_level_trait(&self, name: &str) -> Option<SymbolId> {
        let name_id = self.names.lookup(name)?;
        let mut found: Option<SymbolId> = None;
        for (slot, record) in self.declarations().enumerate() {
            if record.kind == SideTableSymbolKind::Trait
                && record.name_id == name_id
                && record.is_public()
                && record
                    .parent()
                    .and_then(|parent| self.record(parent))
                    .is_some_and(|parent| parent.kind == SideTableSymbolKind::Module)
            {
                if found.is_some() {
                    return None;
                }
                found = Some(SymbolId::from_zero_based(slot));
            }
        }
        found
    }

    /// Resolves a qualified path `head::member1::member2...`, handling pipe-delimited
    /// file aliases (`|alias|::Member`) as well as nominal type/variant/state paths.
    pub(crate) fn resolve_qualified_path(
        &mut self,
        side_table: &ResolvedSideTable,
        scope: SymbolId,
        source_id: SourceId,
        segments: &[&str],
        final_namespace_mask: u32,
    ) -> QualifiedNameLookup {
        if segments.is_empty() {
            return QualifiedNameLookup::NotFound;
        }
        let raw_head = segments[0];
        // The parser can supply one qualified identifier or a sequence of
        // identifiers. In both forms resolve the file alias in the importer's
        // scope before traversing any of its members.
        if names_file_alias(raw_head)
            && let Some(locator) = semantic_vocabulary::SourceLocator::parse(raw_head)
            && let Some(alias) = locator.alias
        {
            let mut stack = [""; 8];
            let mut length = 0usize;
            let mut overflow = None;
            push_segment(&mut stack, &mut length, &mut overflow, alias);
            for member in locator.components() {
                push_segment(&mut stack, &mut length, &mut overflow, member);
            }
            for &member in &segments[1..] {
                push_segment(&mut stack, &mut length, &mut overflow, member);
            }
            return self.resolve_alias_qualified_path(
                side_table,
                source_id,
                overflow.as_deref().unwrap_or(&stack[..length]),
                final_namespace_mask,
            );
        }
        if segments.len() == 1 {
            let seg = segments[0];
            let hash_low = hash_name_bytes(seg.as_bytes()) as u32;
            return self.resolve_single_segment_hashed(
                side_table,
                scope,
                source_id,
                seg,
                hash_low,
                final_namespace_mask,
            );
        }

        // Multi-segment path: first check if segment 0 is a pipe-delimited file alias.
        if names_file_alias(raw_head)
            && let Some(alias_name) = semantic_vocabulary::SourceLocator::alias_component(raw_head)
        {
            let mut stack = [""; 8];
            let mut len = 0usize;
            let mut overflow: Option<Vec<&str>> = None;
            push_segment(&mut stack, &mut len, &mut overflow, alias_name);
            for &tail in &segments[1..] {
                push_segment(&mut stack, &mut len, &mut overflow, tail);
            }
            let alias_segments = overflow.as_deref().unwrap_or(&stack[..len]);
            return self.resolve_alias_qualified_path(
                side_table,
                source_id,
                alias_segments,
                final_namespace_mask,
            );
        }
        // Source declarations own bare paths such as `cell::Stored` even
        // when a same-named import is visible through `|cell|::Stored`.
        let head_name_id = self.names.lookup(raw_head);
        let lexical_head = if let Some(name_id) = head_name_id {
            self.lexical_candidate_by_id(scope, name_id, NS_TYPE | NS_DOMAIN | NS_CONFORMANCE)
                .or_else(|| self.lexical_candidate_by_id(scope, name_id, NS_VALUE))
        } else {
            None
        }
        .or_else(|| self.resolve_dynamic_builtin_type(raw_head));
        let mut current = if let Some(found) = lexical_head {
            found
        } else if let Some(name_id) = head_name_id
            && side_table.file_alias(source_id, name_id).is_some()
        {
            return self.resolve_alias_qualified_path(
                side_table,
                source_id,
                segments,
                final_namespace_mask,
            );
        } else {
            return QualifiedNameLookup::NotFound;
        };
        let parameter = (segments.len() == 2
            && self.record(current).is_some_and(|record| {
                matches!(
                    record.kind,
                    SideTableSymbolKind::GenericConstParam | SideTableSymbolKind::GenericParam
                )
            }))
        .then_some(current);

        // Follow type alias / const-parameter target if walking into a variant/member
        // (e.g. `SumAlias::Present`, `Implementation::read`).
        for (segment_index, &segment) in segments[1..].iter().enumerate() {
            let is_last = segment_index + 1 == segments.len() - 1;
            let lookup_parent = self.follow_alias_target(current);
            let mask =
                self.member_lookup_namespace_mask(lookup_parent, is_last, final_namespace_mask);
            let resolved_member = self.names.lookup(segment).and_then(|segment_name_id| {
                self.find_direct_child_in_namespace(lookup_parent, segment_name_id, mask)
                    .or_else(|| {
                        self.find_inherited_trait_member(lookup_parent, segment_name_id, mask)
                    })
            });
            let Some(member) = resolved_member else {
                // The Build prelude splits a data declaration and its
                // operations across source units. Only the installed module
                // can supply the missing member of that same prelude owner.
                if segment_index == 0
                    && self.build_prelude_module.is_some()
                    && self.record(current).is_some_and(|owner| {
                        matches!(
                            owner.kind,
                            SideTableSymbolKind::Data | SideTableSymbolKind::TypeAlias
                        ) && owner.parent() == self.build_prelude_module
                    })
                    && let Some(alias) = self.lookup_file_alias(side_table, source_id, raw_head)
                    && let Some(installed) = self.build_namespace_source(alias.alias_name)
                    && self
                        .record(alias.target_scope)
                        .is_some_and(|module| module.source_id == installed)
                {
                    return self.resolve_alias_qualified_path(
                        side_table,
                        source_id,
                        segments,
                        final_namespace_mask,
                    );
                }
                // Callable-contract and proof predicates (`F::ensures(...)`, `F::requires(...)`,
                // `Proof::holds(...)`) project a contract predicate from a callable/proof binder.
                if is_last
                    && matches!(segment, "ensures" | "requires" | "holds")
                    && self.record(current).is_some_and(|record| {
                        matches!(
                            record.kind,
                            SideTableSymbolKind::GenericConstParam
                                | SideTableSymbolKind::GenericParam
                                | SideTableSymbolKind::Parameter
                                | SideTableSymbolKind::Local
                                | SideTableSymbolKind::Machine
                                | SideTableSymbolKind::State
                                | SideTableSymbolKind::TypeAlias
                                | SideTableSymbolKind::Trait
                                | SideTableSymbolKind::Conformance
                        )
                    })
                {
                    return QualifiedNameLookup::Resolved {
                        symbol: current,
                        call_route: Some(match segment {
                            "requires" => CallRouteKind::Requires,
                            "ensures" => CallRouteKind::Ensures,
                            _ => CallRouteKind::Holds,
                        }),
                        public_only: false,
                    };
                }
                // Carrier-qualified domain names such as `u16::Small` or `f64::Marked` index
                // `Small`/`Marked` in the module's `NS_DOMAIN` namespace; allow resolving them
                // through the carrier prefix when looking up a domain.
                if (final_namespace_mask & NS_DOMAIN) != 0
                    && let Some(owner) = self.record(lookup_parent)
                    && let Some(domain) = self.lexical_domain_for_carrier(
                        scope,
                        segment,
                        self.domain_path_name_id(lookup_parent),
                        (owner.kind != SideTableSymbolKind::Domain)
                            .then_some(segments[segment_index]),
                    )
                {
                    current = domain;
                    continue;
                }
                return QualifiedNameLookup::UnknownMember {
                    parent: lookup_parent,
                };
            };
            current = member;
        }

        QualifiedNameLookup::Resolved {
            symbol: current,
            call_route: parameter.map(CallRouteKind::ParameterMember),
            public_only: false,
        }
    }

    fn member_lookup_namespace_mask(
        &self,
        lookup_parent: SymbolId,
        is_last: bool,
        final_namespace_mask: u32,
    ) -> u32 {
        if !is_last {
            return NS_TYPE | NS_VALUE | NS_CONFORMANCE | NS_DOMAIN;
        }
        if final_namespace_mask == NS_TYPE
            && self.record(lookup_parent).is_some_and(|record| {
                matches!(
                    record.kind,
                    SideTableSymbolKind::Trait | SideTableSymbolKind::Conformance
                )
            })
        {
            NS_TYPE | NS_VALUE
        } else {
            final_namespace_mask
        }
    }

    fn resolve_alias_qualified_path(
        &self,
        side_table: &ResolvedSideTable,
        importer_source: SourceId,
        segments: &[&str],
        final_namespace_mask: u32,
    ) -> QualifiedNameLookup {
        let Some(&alias_name) = segments.first() else {
            return QualifiedNameLookup::NotFound;
        };
        let Some(alias_entry) = self.lookup_file_alias(side_table, importer_source, alias_name)
        else {
            return QualifiedNameLookup::NotFound;
        };
        let mut current = alias_entry.target_scope;
        let require_public = !alias_entry.same_instance;

        if (final_namespace_mask & NS_DOMAIN) != 0 && segments.len() >= 3 {
            let leaf = segments[segments.len() - 1];
            let carrier_segments = &segments[1..segments.len() - 1];
            let carrier_name = if carrier_segments.len() == 1 {
                std::borrow::Cow::Borrowed(carrier_segments[0])
            } else {
                std::borrow::Cow::Owned(carrier_segments.join("::"))
            };
            if let (Some(leaf_name_id), Some(carrier_name_id)) = (
                self.names.lookup(leaf),
                self.names.lookup(carrier_name.as_ref()),
            ) && let Some(domain) = self.find_direct_domain_for_carrier(
                alias_entry.target_scope,
                leaf_name_id,
                carrier_name_id,
                None,
            ) {
                if require_public && !self.record(domain).is_some_and(|record| record.is_public()) {
                    return QualifiedNameLookup::NotFound;
                }
                return QualifiedNameLookup::Resolved {
                    symbol: domain,
                    call_route: None,
                    public_only: require_public,
                };
            }
        }

        for (segment_index, &segment) in segments[1..].iter().enumerate() {
            let is_last = segment_index + 1 == segments.len() - 1;
            let lookup_parent = self.follow_alias_target(current);
            let mask =
                self.member_lookup_namespace_mask(lookup_parent, is_last, final_namespace_mask);
            let Some(segment_name_id) = self.names.lookup(segment) else {
                return QualifiedNameLookup::UnknownMember {
                    parent: lookup_parent,
                };
            };
            let resolved_member = self
                .find_direct_child_in_namespace(lookup_parent, segment_name_id, mask)
                .or_else(|| self.find_inherited_trait_member(lookup_parent, segment_name_id, mask))
                .or_else(|| {
                    // Carrier-qualified domain names declared in the imported module
                    // (e.g. `|extent|::Extent::Granted`, `|numeric_policy|::i32::Wrapping`)
                    // are indexed directly in the module's `NS_DOMAIN` namespace.
                    if segment_index > 0 && (final_namespace_mask & NS_DOMAIN) != 0 {
                        let owner = self.record(lookup_parent)?;
                        let carrier_name_id = self.domain_path_name_id(lookup_parent);
                        let raw_carrier_name_id = (owner.kind != SideTableSymbolKind::Domain)
                            .then(|| self.names.lookup(segments[segment_index]))
                            .flatten();
                        let domain_sym = self.find_direct_domain_for_carrier(
                            alias_entry.target_scope,
                            segment_name_id,
                            carrier_name_id,
                            raw_carrier_name_id,
                        )?;
                        if require_public
                            && !self
                                .record(domain_sym)
                                .is_some_and(|record| record.is_public())
                        {
                            return None;
                        }
                        Some(domain_sym)
                    } else {
                        None
                    }
                });
            let Some(member) = resolved_member else {
                return QualifiedNameLookup::UnknownMember {
                    parent: lookup_parent,
                };
            };
            if segment_index == 0
                && require_public
                && !self.record(member).is_some_and(|record| record.is_public())
            {
                return QualifiedNameLookup::NotFound;
            }
            current = member;
        }

        QualifiedNameLookup::Resolved {
            symbol: current,
            call_route: None,
            public_only: require_public,
        }
    }

    pub(crate) fn record_trait_parent(&mut self, trait_symbol: SymbolId, parent_symbol: SymbolId) {
        if trait_symbol == parent_symbol {
            return;
        }
        let edge = (trait_symbol, parent_symbol);
        if !self.trait_parents.contains(&edge) {
            self.trait_parents.push(edge);
        }
    }

    fn find_inherited_trait_member(
        &self,
        lookup_parent: SymbolId,
        segment_name_id: u32,
        mask: u32,
    ) -> Option<SymbolId> {
        let parent_record = self.record(lookup_parent)?;
        if !matches!(
            parent_record.kind,
            SideTableSymbolKind::Conformance | SideTableSymbolKind::Trait
        ) {
            return None;
        }
        let mut queue = [SymbolId::ROOT; 32];
        let mut visited = [SymbolId::ROOT; 32];
        let mut head = 0usize;
        let mut tail = 0usize;
        let mut visited_count = 0usize;
        fn enqueue_parent(
            queue: &mut [SymbolId; 32],
            visited: &mut [SymbolId; 32],
            tail: &mut usize,
            visited_count: &mut usize,
            root_parent: SymbolId,
            candidate: SymbolId,
        ) {
            if candidate == root_parent
                || *tail >= queue.len()
                || visited[..*visited_count].contains(&candidate)
            {
                return;
            }
            visited[*visited_count] = candidate;
            *visited_count += 1;
            queue[*tail] = candidate;
            *tail += 1;
        }
        if let Some(target) = parent_record.alias_target_symbol() {
            enqueue_parent(
                &mut queue,
                &mut visited,
                &mut tail,
                &mut visited_count,
                lookup_parent,
                self.follow_alias_target(target),
            );
        }
        let installed_trait_parents = self
            .installed
            .as_ref()
            .map_or(&[][..], |prefix| prefix.trait_parents.as_slice());
        if parent_record.kind == SideTableSymbolKind::Trait {
            for &(child_trait, parent_trait) in
                installed_trait_parents.iter().chain(&self.trait_parents)
            {
                if child_trait == lookup_parent {
                    enqueue_parent(
                        &mut queue,
                        &mut visited,
                        &mut tail,
                        &mut visited_count,
                        lookup_parent,
                        self.follow_alias_target(parent_trait),
                    );
                }
            }
        }
        while head < tail {
            let trait_target = queue[head];
            head += 1;
            if let Some(found) =
                self.find_direct_child_in_namespace(trait_target, segment_name_id, mask)
            {
                return Some(found);
            }
            if let Some(record) = self.record(trait_target)
                && record.kind == SideTableSymbolKind::Trait
            {
                if let Some(next_target) = record.alias_target_symbol() {
                    enqueue_parent(
                        &mut queue,
                        &mut visited,
                        &mut tail,
                        &mut visited_count,
                        lookup_parent,
                        self.follow_alias_target(next_target),
                    );
                }
                for &(child_trait, parent_trait) in
                    installed_trait_parents.iter().chain(&self.trait_parents)
                {
                    if child_trait == trait_target {
                        enqueue_parent(
                            &mut queue,
                            &mut visited,
                            &mut tail,
                            &mut visited_count,
                            lookup_parent,
                            self.follow_alias_target(parent_trait),
                        );
                    }
                }
            }
        }
        None
    }

    pub(crate) fn follow_alias_target(&self, mut symbol: SymbolId) -> SymbolId {
        let mut steps = 0usize;
        while steps < 16 {
            steps += 1;
            let Some(record) = self.record(symbol) else {
                break;
            };
            if matches!(
                record.kind,
                SideTableSymbolKind::TypeAlias | SideTableSymbolKind::GenericConstParam
            ) && let Some(target) = record.alias_target_symbol()
            {
                symbol = target;
                continue;
            }
            break;
        }
        symbol
    }

    #[inline]
    pub(crate) fn resolve_single_segment_hashed(
        &mut self,
        side_table: &ResolvedSideTable,
        scope: SymbolId,
        source_id: SourceId,
        segment: &str,
        hash_low: u32,
        final_namespace_mask: u32,
    ) -> QualifiedNameLookup {
        if let Some(name_id) = self.names.lookup_hashed(segment.as_bytes(), hash_low) {
            if let Some(symbol) = self.lexical_candidate_by_id(scope, name_id, final_namespace_mask)
            {
                return QualifiedNameLookup::Resolved {
                    symbol,
                    call_route: None,
                    public_only: false,
                };
            }
            if (final_namespace_mask & NS_TYPE) != 0
                && let Some(symbol) = self.resolve_dynamic_builtin_type(segment)
            {
                return QualifiedNameLookup::Resolved {
                    symbol,
                    call_route: None,
                    public_only: false,
                };
            }
            if let Some(alias_entry) = side_table.file_alias(source_id, name_id) {
                return QualifiedNameLookup::Resolved {
                    symbol: alias_entry.target_scope,
                    call_route: None,
                    public_only: !alias_entry.same_instance,
                };
            }
            return QualifiedNameLookup::NotFound;
        }
        if (final_namespace_mask & NS_TYPE) != 0
            && let Some(symbol) = self.resolve_dynamic_builtin_type(segment)
        {
            return QualifiedNameLookup::Resolved {
                symbol,
                call_route: None,
                public_only: false,
            };
        }
        QualifiedNameLookup::NotFound
    }

    #[inline]
    pub(crate) fn resolve_path_str(
        &mut self,
        side_table: &ResolvedSideTable,
        scope: SymbolId,
        source_id: SourceId,
        text: &str,
        final_namespace_mask: u32,
    ) -> QualifiedNameLookup {
        let bytes = text.as_bytes();
        if bytes.is_empty() {
            return QualifiedNameLookup::NotFound;
        }
        let (hash_low, has_sep) = hash_and_check_sep(bytes);
        if !has_sep {
            return self.resolve_single_segment_hashed(
                side_table,
                scope,
                source_id,
                text,
                hash_low,
                final_namespace_mask,
            );
        }
        with_str_path_segments(text, |segments| {
            self.resolve_qualified_path(
                side_table,
                scope,
                source_id,
                segments,
                final_namespace_mask,
            )
        })
    }

    fn enclosing_declaration(&self, mut scope: SymbolId) -> Option<ItemHandle> {
        for _ in 0..(self.declaration_count() + self.transient_records.len()) {
            let row = self.record(scope)?;
            if matches!(
                row.kind,
                SideTableSymbolKind::Machine
                    | SideTableSymbolKind::Trait
                    | SideTableSymbolKind::Data
                    | SideTableSymbolKind::TypeAlias
            ) {
                return self.item_handle(scope);
            }
            scope = row.parent()?;
        }
        None
    }

    pub(super) fn missing_type(
        &self,
        side_table: &mut ResolvedSideTable,
        scope: SymbolId,
        reference: syntax_trees::types::TypeReferenceHandle,
        span: SourceSpan,
        related_symbol: Option<SymbolId>,
    ) {
        side_table.record_refusal(ResolveRefusal {
            kind: ResolveRefusalKind::UndeclaredType,
            span,
            existing_symbol: None,
            related_symbol,
            type_lookup: self.enclosing_declaration(scope).map(|declaration| {
                TypeLookup::Reference {
                    reference,
                    declaration,
                }
            }),
        });
    }

    pub(crate) fn record_refusal(
        side_table: &mut ResolvedSideTable,
        kind: ResolveRefusalKind,
        span: SourceSpan,
        existing_symbol: Option<SymbolId>,
        related_symbol: Option<SymbolId>,
    ) {
        side_table.record_refusal(ResolveRefusal {
            kind,
            span,
            existing_symbol,
            related_symbol,
            type_lookup: None,
        });
    }
}

#[inline]
fn push_segment<'a>(
    stack: &mut [&'a str; 8],
    len: &mut usize,
    overflow: &mut Option<Vec<&'a str>>,
    segment: &'a str,
) {
    if let Some(vec) = overflow.as_mut() {
        vec.push(segment);
    } else if *len < stack.len() {
        stack[*len] = segment;
        *len += 1;
    } else {
        let mut vec = Vec::with_capacity(16);
        vec.extend_from_slice(stack);
        vec.push(segment);
        *overflow = Some(vec);
    }
}

/// Only a spelling that opens with `|` can carry a file alias, so other names
/// need no locator validation when the caller asks solely about the alias.
#[inline]
pub(crate) fn names_file_alias(text: &str) -> bool {
    text.as_bytes().first() == Some(&b'|')
}

/// A nonempty spelling without separators is its own single locator component.
#[inline(always)]
fn is_single_component(text: &str) -> bool {
    let bytes = text.as_bytes();
    !bytes.is_empty() && !semantic_vocabulary::SourceLocator::has_colon_or_pipe(bytes)
}

#[inline]
pub(crate) fn contains_double_colon(text: &str) -> bool {
    !is_single_component(text)
        && semantic_vocabulary::SourceLocator::parse(text)
            .is_some_and(|locator| locator.alias.is_some() || locator.member().is_some())
}

fn with_source_components<'source, R>(
    parts: impl IntoIterator<Item = &'source str>,
    f: impl FnOnce(&[&str]) -> R,
) -> R {
    use semantic_vocabulary::SourceLocator;
    let mut stack = [""; 8];
    let mut length = 0;
    let mut overflow = None;
    for text in parts {
        if is_single_component(text) {
            push_segment(&mut stack, &mut length, &mut overflow, text);
            continue;
        }
        if SourceLocator::alias_component(text).is_some() && length == 0 {
            push_segment(&mut stack, &mut length, &mut overflow, text);
            continue;
        }
        let Some(locator) = SourceLocator::parse(text) else {
            return f(&[]);
        };
        if let Some(alias) = locator.alias {
            if length != 0 {
                return f(&[]);
            }
            push_segment(
                &mut stack,
                &mut length,
                &mut overflow,
                &text[..alias.len() + 2],
            );
        }
        for member in locator.components() {
            push_segment(&mut stack, &mut length, &mut overflow, member);
        }
    }
    f(overflow.as_deref().unwrap_or(&stack[..length]))
}

pub(crate) fn with_str_path_segments<R>(text: &str, f: impl FnOnce(&[&str]) -> R) -> R {
    with_source_components([text], f)
}
pub(crate) fn with_prefix_and_str_path_segments<R>(
    prefix: &str,
    text: &str,
    f: impl FnOnce(&[&str]) -> R,
) -> R {
    with_source_components([prefix, text], f)
}
pub(crate) fn with_identifier_path_segments<R>(
    syntax: &SyntaxTrees,
    idents: &[Identifier],
    f: impl FnOnce(&[&str]) -> R,
) -> R {
    with_source_components(idents.iter().map(|identifier| identifier.as_str(syntax)), f)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum QualifiedNameLookup {
    Resolved {
        symbol: SymbolId,
        public_only: bool,
        call_route: Option<CallRouteKind>,
    },
    UnknownMember {
        parent: SymbolId,
    },
    NotFound,
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The byte checks that skip locator parsing must agree with the parser on
    /// every spelling, including malformed ones.
    #[test]
    fn locator_shortcuts_agree_with_the_parser() {
        use semantic_vocabulary::SourceLocator;
        for text in [
            "",
            "name",
            ":",
            "|",
            "a:b",
            "a::b",
            "a::",
            "::a",
            "a|b",
            "|a|",
            "||",
            "|a|::b",
            "|a|::",
            "||::b",
            "|a|::b::c",
            "|a::b",
            "a::|b|",
            "\u{e9}",
            "a::::b",
        ] {
            let parsed = SourceLocator::parse(text);
            let has_alias = parsed.is_some_and(|locator| locator.alias.is_some());
            assert!(!has_alias || names_file_alias(text), "{text}");
            assert_eq!(
                contains_double_colon(text),
                parsed.is_some_and(|locator| {
                    locator.alias.is_some() || locator.member().is_some()
                }),
                "{text}"
            );
            if is_single_component(text) {
                assert_eq!(SourceLocator::alias_component(text), None, "{text}");
                let components: Vec<_> =
                    parsed.expect("one valid component").components().collect();
                assert_eq!(components, [text]);
            }
        }
    }

    #[test]
    fn appending_a_script_publishes_each_builtin_once_in_symbol_order() {
        let mut installed = SideTableSymbolIndex::new();
        let source = SourceId(1);
        let parent = installed.ensure_source_module(source);
        let width = installed.names.intern("u137");
        installed.begin_body_scope();
        let transient = installed.insert_symbol(
            SideTableSymbolKind::BuiltinType,
            Some(parent),
            width,
            source,
            true,
            None,
        );
        installed.reset_body_scope();
        let mut resolved = ResolvedSideTable::from_counts(Default::default());
        installed.publish_intrinsics(&mut resolved);
        let prefix_count = resolved.builtin_types.len();
        installed.freeze_declarations();
        let mut script = installed.clone();
        let next_width = script.names.intern("u139");
        let appended = script.insert_symbol(
            SideTableSymbolKind::BuiltinType,
            Some(parent),
            next_width,
            source,
            true,
            None,
        );
        script.publish_intrinsics_from(&mut resolved, installed.declaration_count());
        assert_eq!(
            &resolved.builtin_types[prefix_count - 1..],
            &[transient, appended]
        );
    }

    #[test]
    fn installed_lookups_keep_symbol_order_and_isolate_sibling_scripts() {
        let mut installed = SideTableSymbolIndex::new();
        let source = SourceId(1);
        let parent = installed.ensure_source_module(source);
        let name = installed.names.intern("shared");
        let original = installed.insert_symbol(
            SideTableSymbolKind::Machine,
            Some(parent),
            name,
            source,
            true,
            None,
        );
        installed.freeze_declarations();
        let mut script = installed.clone();
        assert_eq!(script.names.intern("shared"), name);
        let local = script.names.intern("local");
        assert_eq!(script.names.lookup("local"), Some(local));
        assert_eq!(script.names.spelling(local), Some("local"));
        let overload = script.insert_symbol(
            SideTableSymbolKind::Machine,
            Some(parent),
            name,
            source,
            true,
            None,
        );
        assert_eq!(script.lookup_parent_name_last(parent, name), overload.raw());
        assert_eq!(
            script.parent_name_prev_slot(overload.zero_based_index()),
            original.raw()
        );
        assert_eq!(
            installed.lookup_parent_name_last(parent, name),
            original.raw()
        );
        assert_eq!(installed.names.lookup("local"), None);
    }

    #[test]
    fn name_pool_and_parent_name_index_preserve_forward_reverse_and_overload_order() {
        let mut index = SideTableSymbolIndex::new();
        // Force multiple rehashes of both NamePool and parent_name_buckets.
        let module = index.ensure_source_module(SourceId(1));
        for i in 0..200 {
            let name = format!("ident_{i}");
            let name_id = index.names.intern(&name);
            assert_eq!(index.names.lookup(&name), Some(name_id));
            assert_eq!(index.names.intern(&name), name_id);
            let sym = index.insert_symbol(
                SideTableSymbolKind::Data,
                Some(module),
                name_id,
                SourceId(1),
                i % 2 == 0,
                None,
            );
            assert_eq!(
                index.find_direct_child_in_namespace(module, name_id, NS_TYPE),
                Some(sym)
            );
            assert_eq!(
                index.find_public_direct_child_in_namespace(module, name_id, NS_TYPE),
                (i % 2 == 0).then_some(sym)
            );
        }

        // Duplicate `(parent, name_id)` entries must return oldest for forward lookup
        // and newest for reverse lexical / runtime lookup.
        let shadow_name = index.names.intern("x");
        let older_local = index.insert_symbol(
            SideTableSymbolKind::Local,
            Some(module),
            shadow_name,
            SourceId(1),
            false,
            None,
        );
        let newer_local = index.insert_symbol(
            SideTableSymbolKind::Local,
            Some(module),
            shadow_name,
            SourceId(1),
            true,
            None,
        );
        assert_eq!(
            index.find_direct_child_in_namespace(module, shadow_name, NS_VALUE),
            Some(older_local)
        );
        assert_eq!(
            index.find_public_direct_child_in_namespace(module, shadow_name, NS_VALUE),
            Some(newer_local)
        );
        assert_eq!(
            index.find_lexical_child(module, shadow_name, NS_VALUE, true),
            Some(newer_local)
        );
        assert_eq!(
            index.find_visible_runtime_binding(module, shadow_name),
            Some(newer_local)
        );
        assert_eq!(
            index.find_lexical_child(module, shadow_name, NS_VALUE, false),
            None
        );

        // Overload selection by arity must resolve unique match and reject ties.
        let fn_name = index.names.intern("overloaded");
        let m1 = index.insert_symbol(
            SideTableSymbolKind::Machine,
            Some(module),
            fn_name,
            SourceId(1),
            true,
            None,
        );
        index.set_machine_signature_metadata(m1, true, 1, 0);
        let m2 = index.insert_symbol(
            SideTableSymbolKind::Machine,
            Some(module),
            fn_name,
            SourceId(1),
            true,
            None,
        );
        let mut side_table = ResolvedSideTable::default();
        index.record_overload_pair(&mut side_table, m1, m2, 2, 0);
        assert_eq!(index.select_overload_by_arity(m1, 1), Some(m1));
        assert_eq!(index.select_overload_by_arity(m1, 2), Some(m2));
        assert_eq!(index.select_overload_by_arity(m1, 3), None);
    }

    #[test]
    fn build_operations_use_only_the_installed_companion_of_a_prelude_type() {
        let mut index = SideTableSymbolIndex::new();
        let mut table = ResolvedSideTable::default();
        let build = SourceId(1);
        let prelude = SourceId(2);
        let operations = SourceId(3);
        let lookalike = SourceId(4);
        let scope = index.ensure_source_module(build);
        let root = index.ensure_source_module(prelude);
        let installed = index.ensure_source_module(operations);
        let imported = index.ensure_source_module(lookalike);
        index.mark_build_scope_source(build);
        index.set_build_prelude_module(root);
        let name = index.names.intern("Optimizations");
        let enable = index.names.intern("enable");
        let data = index.insert_symbol(
            SideTableSymbolKind::Data,
            Some(root),
            name,
            prelude,
            true,
            None,
        );
        let operation = index.insert_symbol(
            SideTableSymbolKind::Machine,
            Some(installed),
            enable,
            operations,
            true,
            None,
        );
        index.insert_symbol(
            SideTableSymbolKind::Machine,
            Some(imported),
            enable,
            lookalike,
            true,
            None,
        );
        index.build_prelude_namespaces.push((name, operations));
        let binding = |target_scope| FileAliasEntry {
            importer_source: build,
            alias_name: name,
            target_scope,
            same_instance: false,
        };
        let lookup = |index: &mut SideTableSymbolIndex, table: &ResolvedSideTable, path| {
            index.resolve_path_str(table, scope, build, path, NS_VALUE)
        };
        let resolved = QualifiedNameLookup::Resolved {
            symbol: operation,
            call_route: None,
            public_only: true,
        };
        table.record_file_alias(binding(imported));
        assert_eq!(
            lookup(&mut index, &table, "Optimizations::enable"),
            QualifiedNameLookup::UnknownMember { parent: data }
        );
        table.record_file_alias(binding(installed));
        assert_eq!(
            lookup(&mut index, &table, "Optimizations::enable"),
            resolved
        );
        assert_eq!(
            index.lexical_candidate(scope, "Optimizations", NS_TYPE),
            Some(data)
        );

        // A source declaration still owns its bare members. Explicit file
        // qualification continues to select the imported operation.
        let local = index.insert_symbol(
            SideTableSymbolKind::Data,
            Some(scope),
            name,
            build,
            false,
            None,
        );
        let stored = index.names.intern("Stored");
        let variant = index.insert_symbol(
            SideTableSymbolKind::Variant,
            Some(local),
            stored,
            build,
            true,
            None,
        );
        assert_eq!(
            lookup(&mut index, &table, "Optimizations::Stored"),
            QualifiedNameLookup::Resolved {
                symbol: variant,
                call_route: None,
                public_only: false,
            }
        );
        assert_eq!(
            lookup(&mut index, &table, "Optimizations::enable"),
            QualifiedNameLookup::UnknownMember { parent: local }
        );
        assert_eq!(
            lookup(&mut index, &table, "|Optimizations|::enable"),
            resolved
        );

        // Prelude type aliases (`public data TestGroup = @mutable TestGroupSettings;`)
        // also delegate missing members to their installed companion module only.
        let group_ops = SourceId(5);
        let group_installed = index.ensure_source_module(group_ops);
        let group_name = index.names.intern("TestGroup");
        let tag_name = index.names.intern("tag");
        let group_alias = index.insert_symbol(
            SideTableSymbolKind::TypeAlias,
            Some(root),
            group_name,
            prelude,
            true,
            None,
        );
        let tag_operation = index.insert_symbol(
            SideTableSymbolKind::Machine,
            Some(group_installed),
            tag_name,
            group_ops,
            true,
            None,
        );
        index.build_prelude_namespaces.push((group_name, group_ops));
        table.record_file_alias(FileAliasEntry {
            importer_source: build,
            alias_name: group_name,
            target_scope: imported,
            same_instance: false,
        });
        assert_eq!(
            lookup(&mut index, &table, "TestGroup::tag"),
            QualifiedNameLookup::UnknownMember {
                parent: group_alias
            }
        );
        table.record_file_alias(FileAliasEntry {
            importer_source: build,
            alias_name: group_name,
            target_scope: group_installed,
            same_instance: false,
        });
        assert_eq!(
            lookup(&mut index, &table, "TestGroup::tag"),
            QualifiedNameLookup::Resolved {
                symbol: tag_operation,
                call_route: None,
                public_only: true,
            }
        );
    }

    #[test]
    fn build_package_product_and_core_service_visibility_stay_isolated() {
        let mut index = SideTableSymbolIndex::new();
        let build_pkg_a = SourceId(10);
        let build_pkg_b = SourceId(11);
        let product_pkg_a = SourceId(12);
        let core_auth = SourceId(13);

        let build_scope_a = index.ensure_source_module(build_pkg_a);
        let build_scope_b = index.ensure_source_module(build_pkg_b);
        let product_scope_a = index.ensure_source_module(product_pkg_a);
        let core_auth_scope = index.ensure_source_module(core_auth);

        index.mark_build_scope_source(build_pkg_a);
        index.mark_build_scope_source(build_pkg_b);
        index.add_build_package_product_groups([(vec![build_pkg_a], vec![product_scope_a])]);
        index.add_core_service_module(core_auth_scope);

        let entry_name = index.names.intern("plugin_init");
        let entry_sym = index.insert_symbol(
            SideTableSymbolKind::Machine,
            Some(product_scope_a),
            entry_name,
            product_pkg_a,
            true,
            None,
        );
        let service_name = index.names.intern("WindowManagement");
        let service_sym = index.insert_symbol(
            SideTableSymbolKind::Trait,
            Some(core_auth_scope),
            service_name,
            core_auth,
            true,
            None,
        );
        let private_name = index.names.intern("InternalHelper");
        index.insert_symbol(
            SideTableSymbolKind::Trait,
            Some(core_auth_scope),
            private_name,
            core_auth,
            false,
            None,
        );

        // Positive: same-package build.omg sees sibling product declaration.
        assert_eq!(
            index.lexical_candidate(build_scope_a, "plugin_init", NS_VALUE),
            Some(entry_sym)
        );
        // Negative twin: foreign-package build.omg must NOT see another package's product symbol.
        assert_eq!(
            index.lexical_candidate(build_scope_b, "plugin_init", NS_VALUE),
            None
        );
        // Positive: public core authority service resolves in `reaches`.
        assert_eq!(
            index.lookup_core_service_in_reaches("WindowManagement"),
            Some(service_sym)
        );
        // Negative twins: private or undeclared names must stay refused in `reaches`.
        assert_eq!(index.lookup_core_service_in_reaches("InternalHelper"), None);
        assert_eq!(
            index.lookup_core_service_in_reaches("UndeclaredService"),
            None
        );
    }

    #[test]
    fn bloom_filter_inlined_buckets_and_stack_path_splitters_match_exact_semantics() {
        let mut index = SideTableSymbolIndex::with_table_counts(SyntaxTableCounts {
            item_count: 64,
            expression_count: 256,
            statement_count: 128,
            type_reference_count: 64,
        });
        let module = index.ensure_source_module(SourceId(2));
        let empty_block = index.insert_symbol(
            SideTableSymbolKind::BlockScope,
            Some(module),
            0,
            SourceId(2),
            false,
            None,
        );
        assert_eq!(index.record(empty_block).unwrap().child_name_bloom, 0);

        // Positive & negative lookups through an empty nested block scope into the parent module.
        let alpha_id = index.names.intern("Alpha");
        let missing_id = index.names.intern("Missing");
        let alpha_sym = index.insert_symbol(
            SideTableSymbolKind::Data,
            Some(module),
            alpha_id,
            SourceId(2),
            true,
            None,
        );
        let child_id = index.names.intern("Leaf");
        let child_sym = index.insert_symbol(
            SideTableSymbolKind::Variant,
            Some(alpha_sym),
            child_id,
            SourceId(2),
            true,
            None,
        );
        assert_eq!(
            index.find_direct_child_in_namespace(empty_block, alpha_id, NS_TYPE),
            None
        );
        assert_eq!(
            index.find_direct_child_in_namespace(module, missing_id, NS_TYPE),
            None
        );
        assert_eq!(
            index.lexical_candidate(empty_block, "Alpha", NS_TYPE),
            Some(alpha_sym)
        );
        assert_eq!(
            index.lexical_candidate(empty_block, "Missing", NS_TYPE),
            None
        );

        let mut side_table = ResolvedSideTable::default();
        let alias_name = index.names.intern("dep");
        side_table.record_file_alias(FileAliasEntry {
            importer_source: SourceId(3),
            alias_name,
            target_scope: module,
            same_instance: false,
        });
        assert_eq!(
            index.resolve_path_str(
                &side_table,
                empty_block,
                SourceId(2),
                "Alpha::Leaf",
                NS_VALUE
            ),
            QualifiedNameLookup::Resolved {
                symbol: child_sym,
                call_route: None,
                public_only: false,
            }
        );
        assert_eq!(
            index.resolve_path_str(
                &side_table,
                empty_block,
                SourceId(3),
                "|dep|::Alpha::Leaf",
                NS_VALUE,
            ),
            QualifiedNameLookup::Resolved {
                symbol: child_sym,
                call_route: None,
                public_only: true,
            }
        );
        assert_eq!(
            index.resolve_path_str(
                &side_table,
                empty_block,
                SourceId(3),
                "|dep|::Alpha::Unknown",
                NS_VALUE,
            ),
            QualifiedNameLookup::UnknownMember { parent: alpha_sym }
        );

        // Stack-buffered and >8-segment overflow paths preserve exact segment slices.
        with_str_path_segments("Single", |segs| assert_eq!(segs, &["Single"]));
        with_prefix_and_str_path_segments("Build", "bind", |segs| {
            assert_eq!(segs, &["Build", "bind"]);
        });
        let deep = "s1::s2::s3::s4::s5::s6::s7::s8::s9::s10";
        with_str_path_segments(deep, |segs| {
            assert_eq!(
                segs,
                &["s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10"]
            );
        });
        with_prefix_and_str_path_segments("p0", deep, |segs| {
            assert_eq!(
                segs,
                &[
                    "p0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10"
                ]
            );
        });

        with_str_path_segments("|dep|::Alpha::method", |parts| {
            assert_eq!(parts, &["|dep|", "Alpha", "method"])
        });
        with_str_path_segments("Alpha::::method", |parts| assert!(parts.is_empty()));
        with_prefix_and_str_path_segments("Alpha", "|other|::method", |parts| {
            assert!(parts.is_empty())
        });
        assert!(!contains_double_colon(""));
        assert!(!contains_double_colon("a:b"));
        assert!(contains_double_colon("a::b"));

        // Dense and sparse source modules return stable SymbolIds.
        let sparse_mod = index.ensure_source_module(SourceId(DENSE_SOURCE_MODULE_LIMIT + 7));
        assert_eq!(
            index.ensure_source_module(SourceId(DENSE_SOURCE_MODULE_LIMIT + 7)),
            sparse_mod
        );
        assert_eq!(index.ensure_source_module(SourceId(2)), module);

        // NamePool rehashes cleanly using bucket hash_low without a side hash table.
        let mut small_pool = NamePool::with_capacity(4);
        let ids: Vec<u32> = (0..120)
            .map(|i| small_pool.intern(&format!("ident_{i:03}")))
            .collect();
        for (i, &id) in ids.iter().enumerate() {
            let name = format!("ident_{i:03}");
            assert_eq!(small_pool.lookup(&name), Some(id));
            assert_eq!(small_pool.spelling(id), Some(name.as_str()));
        }
        assert_eq!(small_pool.lookup("ident_999"), None);
    }

    #[test]
    fn symbol_record_stays_compact_and_swar_separator_scan_matches_scalar() {
        assert_eq!(std::mem::size_of::<SymbolRecord>(), 32);
        // Verify exact parity for all 256 byte values across lengths 0..=24.
        for length in 0..=24usize {
            let plain = vec![b'a'; length];
            let (hash_swar, has_sep) = hash_and_check_sep(&plain);
            assert_eq!(hash_swar, hash_name_bytes(&plain) as u32);
            assert!(!has_sep);
            assert!(!semantic_vocabulary::SourceLocator::has_colon_or_pipe(
                &plain
            ));
            for pos in 0..length {
                for sep in *b":|" {
                    let mut buf = plain.clone();
                    buf[pos] = sep;
                    let (h, s) = hash_and_check_sep(&buf);
                    assert_eq!(h, hash_name_bytes(&buf) as u32);
                    assert!(s, "missed separator {sep} at pos {pos} in len {length}");
                    assert!(semantic_vocabulary::SourceLocator::has_colon_or_pipe(&buf));
                }
            }
        }
        for byte in 0u8..=255 {
            let expected = matches!(byte, b':' | b'|');
            for pos in 0..10 {
                let mut buf = vec![b'x'; 10];
                buf[pos] = byte;
                let (h, s) = hash_and_check_sep(&buf);
                assert_eq!(h, hash_name_bytes(&buf) as u32);
                assert_eq!(s, expected);
                assert_eq!(
                    semantic_vocabulary::SourceLocator::has_colon_or_pipe(&buf),
                    expected
                );
            }
        }
    }

    #[test]
    fn generic_intrinsics_retain_one_identity_across_body_scopes() {
        use symbol_resolved_trees::side_table::IntrinsicDeclaration;
        let mut index = SideTableSymbolIndex::new();
        for (name, intrinsic) in [
            ("bool", IntrinsicDeclaration::Boolean),
            ("u", IntrinsicDeclaration::Unsigned),
            ("i", IntrinsicDeclaration::Signed),
            ("Atomic", IntrinsicDeclaration::Atomic),
        ] {
            index.begin_body_scope();
            let first = index
                .lexical_candidate(SymbolId::ROOT, name, NS_TYPE)
                .unwrap();
            index.reset_body_scope();
            index.begin_body_scope();
            assert_eq!(
                index.lexical_candidate(SymbolId::ROOT, name, NS_TYPE),
                Some(first)
            );
            index.reset_body_scope();
            let mut resolved = ResolvedSideTable::default();
            index.publish_intrinsics(&mut resolved);
            assert_eq!(resolved.intrinsic(first.raw()), Some(intrinsic));
        }
    }

    #[test]
    fn transient_body_scope_resets_dirty_buckets_and_bloom_across_machines() {
        let mut index = SideTableSymbolIndex::new();
        let source = SourceId(1);
        let module_scope = index.ensure_source_module(source);
        let machine_name_a = index.names.intern("machine_a");
        let machine_name_b = index.names.intern("machine_b");
        let shared_local_name = index.names.intern("temp_value");
        let shadowed_name = index.names.intern("shared_decl");

        let machine_a = index.insert_symbol(
            SideTableSymbolKind::Machine,
            Some(module_scope),
            machine_name_a,
            source,
            true,
            None,
        );
        let machine_b = index.insert_symbol(
            SideTableSymbolKind::Machine,
            Some(module_scope),
            machine_name_b,
            source,
            true,
            None,
        );
        let permanent_child = index.insert_symbol(
            SideTableSymbolKind::Constant,
            Some(machine_a),
            shadowed_name,
            source,
            false,
            None,
        );
        let initial_decl_count = index.records.len();
        let initial_machine_a_bloom = index.record(machine_a).unwrap().child_name_bloom;

        // Machine A body: insert enough locals to grow transient_buckets, plus a child
        // shadowing `permanent_child` directly under `machine_a`.
        index.begin_body_scope();
        let block_a = index.insert_symbol(
            SideTableSymbolKind::BlockScope,
            Some(machine_a),
            0,
            source,
            false,
            None,
        );
        let local_a = index.insert_symbol(
            SideTableSymbolKind::Local,
            Some(block_a),
            shared_local_name,
            source,
            false,
            None,
        );
        let transient_shadow = index.insert_symbol(
            SideTableSymbolKind::Parameter,
            Some(machine_a),
            shadowed_name,
            source,
            false,
            None,
        );
        for ordinal in 0..320usize {
            let name_id = index.names.intern(&format!("local_{ordinal}"));
            index.insert_symbol(
                SideTableSymbolKind::Local,
                Some(block_a),
                name_id,
                source,
                false,
                None,
            );
        }
        assert_eq!(
            index.find_visible_runtime_binding(block_a, shared_local_name),
            Some(local_a)
        );
        assert_eq!(
            index.find_lexical_child(machine_a, shadowed_name, NS_VALUE, true),
            Some(transient_shadow)
        );
        assert_eq!(
            index.find_direct_child_by_name_and_kind(
                machine_a,
                shadowed_name,
                SideTableSymbolKind::Constant
            ),
            Some(permanent_child)
        );
        let warm_bucket_capacity = index.transient_buckets.len();
        assert!(warm_bucket_capacity >= 512);
        index.reset_body_scope();

        // After reset: permanent table size and bloom are untouched, transient buckets are
        // completely empty while keeping capacity warm, and stale symbols are unreachable.
        assert_eq!(index.records.len(), initial_decl_count);
        assert_eq!(
            index.record(machine_a).unwrap().child_name_bloom,
            initial_machine_a_bloom
        );
        assert_eq!(index.transient_buckets.len(), warm_bucket_capacity);
        assert!(index.dirty_transient_buckets.is_empty());
        assert!(
            index
                .transient_buckets
                .iter()
                .all(|bucket| bucket.last == 0)
        );
        assert!(index.record(block_a).is_none());
        assert!(index.record(local_a).is_none());
        assert_eq!(
            index.find_lexical_child(machine_a, shadowed_name, NS_VALUE, true),
            Some(permanent_child)
        );

        // Machine B body: reuses the warm transient table with strictly monotonic SymbolIds
        // and zero leakage from Machine A.
        index.begin_body_scope();
        let block_b = index.insert_symbol(
            SideTableSymbolKind::BlockScope,
            Some(machine_b),
            0,
            source,
            false,
            None,
        );
        assert!(block_b.raw() > local_a.raw());
        assert_eq!(
            index.find_visible_runtime_binding(block_b, shared_local_name),
            None
        );
        let local_b = index.insert_symbol(
            SideTableSymbolKind::Local,
            Some(block_b),
            shared_local_name,
            source,
            false,
            None,
        );
        assert_eq!(
            index.find_visible_runtime_binding(block_b, shared_local_name),
            Some(local_b)
        );
        assert_eq!(index.dirty_transient_buckets.len(), 1);
        index.reset_body_scope();
        assert!(
            index
                .transient_buckets
                .iter()
                .all(|bucket| bucket.last == 0)
        );
    }
}
