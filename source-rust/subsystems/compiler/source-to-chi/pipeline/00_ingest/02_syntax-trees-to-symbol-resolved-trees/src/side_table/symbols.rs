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
            0,         // 11: (unused)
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
    let left_count = left.len();
    if left_count != right.len() {
        return false;
    }
    if left_count <= 8 {
        if left_count == 0 {
            return true;
        }
        if left_count >= 4 {
            let head = u32::from_ne_bytes([left[0], left[1], left[2], left[3]])
                == u32::from_ne_bytes([right[0], right[1], right[2], right[3]]);
            let tail = u32::from_ne_bytes([
                left[left_count - 4],
                left[left_count - 3],
                left[left_count - 2],
                left[left_count - 1],
            ]) == u32::from_ne_bytes([
                right[left_count - 4],
                right[left_count - 3],
                right[left_count - 2],
                right[left_count - 1],
            ]);
            return head & tail;
        }
        if left[0] != right[0] {
            return false;
        }
        if left_count >= 2 && left[1] != right[1] {
            return false;
        }
        return left_count < 3 || left[2] == right[2];
    }
    if left_count <= 16 {
        let head = u64::from_ne_bytes([
            left[0], left[1], left[2], left[3], left[4], left[5], left[6], left[7],
        ]) == u64::from_ne_bytes([
            right[0], right[1], right[2], right[3], right[4], right[5], right[6], right[7],
        ]);
        let tail = u64::from_ne_bytes([
            left[left_count - 8],
            left[left_count - 7],
            left[left_count - 6],
            left[left_count - 5],
            left[left_count - 4],
            left[left_count - 3],
            left[left_count - 2],
            left[left_count - 1],
        ]) == u64::from_ne_bytes([
            right[left_count - 8],
            right[left_count - 7],
            right[left_count - 6],
            right[left_count - 5],
            right[left_count - 4],
            right[left_count - 3],
            right[left_count - 2],
            right[left_count - 1],
        ]);
        return head & tail;
    }
    if left_count <= 64 {
        let mut offset = 0usize;
        while offset + 8 < left_count {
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
        let tail = left_count - 8;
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
    let parent_hash = (parent.raw() as u64).wrapping_mul(0x9e37_79b1_85eb_ca87);
    let name_hash = (name_id as u64).wrapping_mul(0xc2b2_ae3d_27d4_eb4f);
    let mixed = parent_hash ^ name_hash;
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
        std::str::from_utf8(self.spelling_bytes(name_id)?).ok()
    }

    #[inline]
    fn spelling_bytes(&self, name_id: u32) -> Option<&[u8]> {
        let name_id = if let Some(installed) = &self.installed {
            if name_id as usize <= installed.spans.len() {
                return installed.spelling_bytes(name_id);
            }
            name_id - installed.spans.len() as u32
        } else {
            name_id
        };
        let &(offset, length) = self.spans.get(name_id.checked_sub(1)? as usize)?;
        let start = offset as usize;
        self.bytes.get(start..start + length as usize)
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.spans.len()
    }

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
    source_id_raw: u32,
    parent_raw: u32,
    pub(crate) name_id: u32,
    alias_target_raw: u32,
    /// 1-based slot of the previous older symbol with the same `(parent, name_id)` (`0` = oldest).
    pub(super) parent_name_prev: u32,
    pub(crate) kind: SideTableSymbolKind,
    flags: u8,
}

const _: () = assert!(std::mem::size_of::<SymbolRecord>() == 32);

impl SymbolRecord {
    #[inline(always)]
    pub(crate) const fn source_id(&self) -> SourceId {
        SourceId(self.source_id_raw as usize)
    }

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

/// Permanent declaration tables shared between an immutable installed prefix
/// (`Arc<DeclarationTables>`) and the active mutable local layer.
#[derive(Clone, Default)]
pub(super) struct DeclarationTables {
    pub(super) records: Vec<SymbolRecord>,
    pub(super) decl_meta: Vec<DeclMeta>,
    /// Open-addressed index keyed by `(parent, name_id)` storing inline keys and the
    /// 1-based slot of the newest symbol for that key (`0` = empty bucket).
    parent_name_buckets: Vec<ParentNameBucket>,
    /// Sorted `(overload_group, member_symbol)` pairs for O(log M + group_size) arity selection.
    pub(super) overload_group_members: Vec<(SymbolId, SymbolId)>,
    /// Direct `(trait_symbol, parent_trait_symbol)` inheritance edges from `refines` and `parents`.
    pub(super) trait_parents: Vec<(SymbolId, SymbolId)>,
    /// Direct O(1) lookup for dense `SourceId`s (`< DENSE_SOURCE_MODULE_LIMIT`); `0` = absent.
    pub(super) source_modules_dense: Vec<u32>,
    /// Sorted by `SourceId.0` for O(log F) lookup of sparse `SourceId`s.
    pub(super) source_modules: Vec<(SourceId, SymbolId)>,
    /// Sorted list of toolchain `SourceId`s (for compiler-supplied core namespaces).
    pub(super) toolchain_sources: Vec<SourceId>,
    /// Installed namespace name and source for each toolchain Build module.
    pub(super) build_prelude_namespaces: Vec<(u32, SourceId)>,
    pub(super) build_members: Vec<(SymbolId, symbol_resolved_trees::side_table::BuildCall)>,
    /// Sorted list of `SourceId`s in `DependencyScope::Build` that can see `<build-prelude>` unqualified.
    pub(super) build_scope_sources: Vec<SourceId>,
    /// Sorted `(build_source_id, group_index)` pairs mapping each `DependencyScope::Build`
    /// source to its package's slice inside `product_module_group_items`.
    pub(super) build_package_product_groups: Vec<(SourceId, u32)>,
    /// Flat CSR ranges into `product_module_group_items` for per-package product module scopes.
    pub(super) product_module_group_ranges: Vec<(u32, u32)>,
    /// Concatenated sorted, deduplicated product module scopes visible to Build files.
    pub(super) product_module_group_items: Vec<SymbolId>,
    /// Admitted toolchain `core` authority/service module scopes (`authority/*.omg`,
    /// `memory/unsafe.omg`, `process/process_exit.omg`) for `reaches` service lookup.
    pub(super) core_service_modules: Vec<SymbolId>,
    /// Selected modules whose complete source matches the installed core reflection library.
    pub(super) build_reflection_modules: Vec<SymbolId>,
    pub(super) builtin_modules: Vec<(SymbolId, language_core::bundled_files::BundledFile)>,
    /// Selected modules authenticated against the installed core layout library.
    pub(super) layout_modules: Vec<SymbolId>,
    /// Selected modules authenticated against the installed core proof foundation.
    pub(super) proof_foundation_modules: Vec<SymbolId>,
    /// Selected hardware modules authenticated against the installed core sources.
    pub(super) cpu_feature_modules: Vec<(SymbolId, language_core::bundled_files::BundledFile)>,
}

impl DeclarationTables {
    #[inline]
    pub(super) fn product_module_group(&self, group_index: usize) -> Option<&[SymbolId]> {
        let &(start, end) = self.product_module_group_ranges.get(group_index)?;
        Some(&self.product_module_group_items[start as usize..end as usize])
    }
}

/// A successful lexical runtime lookup remains valid in the same scope
/// until another binding of that spelling is installed or the body ends.
#[derive(Clone, Copy)]
struct RuntimeLookup {
    scope: SymbolId,
    name_id: u32,
    namespace: u32,
    symbol: SymbolId,
}

/// Flat dense resolver state paired with a target [`ResolvedSideTable`].
#[derive(Clone)]
pub(crate) struct SideTableSymbolIndex {
    pub(crate) names: NamePool,
    empty_name_id: u32,
    self_name_id: u32,
    nat_name_id: u32,
    installed: Option<Arc<DeclarationTables>>,
    pub(super) local: DeclarationTables,
    parent_name_key_count: usize,
    /// When active, `insert_symbol` writes body-local symbols into the
    /// reusable transient workspace below and resets it in O(1) between
    /// root items instead of growing the permanent declaration hash table.
    transient_active: bool,
    last_runtime: Option<RuntimeLookup>,
    /// Monotonically increasing zero-based slot index assigned to transient
    /// symbols so emitted `SymbolId`s stay globally unique and deterministic.
    next_transient_symbol_index: usize,
    /// Starting zero-based slot index of `transient_records` for the active body.
    transient_base_index: usize,
    transient_records: Vec<SymbolRecord>,
    /// One-based global symbol slots double as epoch stamps. A slot at or
    /// below transient_base_index belongs to an earlier body (or is zero).
    /// The active records themselves hold the full key for collision checks.
    transient_buckets: Vec<u32>,
    transient_key_count: usize,
    /// Interned field names staged until the proof scope can expose them.
    pub(super) pending_fields: Vec<u32>,
    /// Per-body widened bloom masks `(decl_slot, added_bloom)` for permanent
    /// declaration parents so `installed` stays strictly immutable during body resolution.
    transient_decl_blooms: Vec<(usize, u64)>,
    /// Bitwise OR of all active `transient_decl_blooms` masks so permanent-scope lookups
    /// skip `transient_decl_blooms` and `transient_buckets` in one register test.
    transient_decl_bloom_union: u64,
    /// Module scope of `<build-prelude>` when admitted in `SourceMap`.
    build_prelude_module: Option<SymbolId>,
    /// Module scope of toolchain `core/math/nat.omg` when admitted in `SourceMap`
    /// (exposes core proof natural `Nat` unqualified).
    core_nat_module: Option<SymbolId>,
    // Arbitrary-width builtins can first appear after the declaration pass.
    transient_builtin_types: Vec<SymbolId>,
    /// Selected modules authenticated against the installed core code-layout library.
    pub(super) code_layout_modules: Vec<SymbolId>,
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

impl SideTableSymbolIndex {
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

    pub(super) fn share_body_declarations(&mut self) -> bool {
        if self.installed.is_some() {
            return false;
        }
        self.installed = Some(Arc::new(std::mem::take(&mut self.local)));
        self.names.installed = Some(Arc::new(std::mem::take(&mut self.names)));
        true
    }
    pub(super) fn restore_body_declarations(&mut self) {
        self.local = Arc::unwrap_or_clone(self.installed.take().expect("shared declarations"));
        self.names = Arc::unwrap_or_clone(self.names.installed.take().expect("shared names"));
    }
    pub(super) fn freeze_declarations(&mut self) {
        assert!(self.installed.is_none() && !self.transient_active);
        self.reserve_body_ids();
        // Already published in the resolved prefix. Only subsequent body
        // scopes can contribute more builtin IDs when appending a script.
        self.transient_builtin_types.clear();
        self.installed = Some(Arc::new(std::mem::take(&mut self.local)));
        self.parent_name_key_count = 0;
        self.code_layout_modules.clear();
        let installed = Arc::new(std::mem::take(&mut self.names));
        self.names.installed = Some(installed);
        self.pending_fields = Vec::new();
        self.transient_buckets = Vec::new();
        self.transient_records = Vec::new();
        self.transient_decl_blooms = Vec::new();
        self.transient_decl_bloom_union = 0;
    }

    #[inline]
    pub(super) fn installed_count(&self) -> usize {
        self.installed
            .as_ref()
            .map_or(0, |prefix| prefix.records.len())
    }

    #[inline]
    pub(super) fn declaration_count(&self) -> usize {
        self.installed_count() + self.local.records.len()
    }

    pub(super) fn declarations(&self) -> impl Iterator<Item = &SymbolRecord> {
        self.installed
            .iter()
            .flat_map(|prefix| &prefix.records)
            .chain(&self.local.records)
    }

    #[cfg(test)]
    pub(crate) fn new() -> Self {
        Self::with_table_counts(SyntaxTableCounts::default())
    }

    pub(crate) fn with_table_counts(counts: SyntaxTableCounts) -> Self {
        // Reserve for the declaration, signature and parameter. Body-local
        // bindings now live entirely in the reusable transient workspace.
        let estimated_symbols = counts.item_count.saturating_mul(3).saturating_add(256);
        let estimated_names = counts.item_count.saturating_mul(2).saturating_add(256);
        let bucket_capacity = estimated_symbols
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
            local: DeclarationTables {
                records: Vec::with_capacity(estimated_symbols),
                decl_meta: Vec::with_capacity(estimated_symbols),
                parent_name_buckets: vec![ParentNameBucket::default(); bucket_capacity],
                ..DeclarationTables::default()
            },
            parent_name_key_count: 0,
            transient_active: false,
            last_runtime: None,
            next_transient_symbol_index: 0,
            transient_base_index: 0,
            transient_records: Vec::new(),
            transient_buckets: Vec::new(),
            transient_key_count: 0,
            pending_fields: Vec::new(),
            transient_decl_blooms: Vec::new(),
            transient_decl_bloom_union: 0,
            build_prelude_module: None,
            core_nat_module: None,
            transient_builtin_types: Vec::new(),
            code_layout_modules: Vec::new(),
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
        for member in [
            "lift",
            "define",
            "sound",
            "effective",
            "set_proof",
            "eliminate",
            "beta",
            "induct",
        ] {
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

    /// Reuse record offset zero while retiring every old bucket at once.
    /// Symbol slots are checked on insertion and never wrap or get recycled.
    #[inline]
    pub(crate) fn reset_body_scope(
        &mut self,
        pending: &mut Vec<(syntax_trees::expression::ExpressionHandle, u16)>,
    ) {
        debug_assert!(pending.is_empty() && self.pending_fields.is_empty());
        // Limit retained scratch, never the set of legal programs. A large
        // body can grow its working set without pinning it for later units.
        let retained = self.transient_records.capacity() * size_of::<SymbolRecord>()
            + self.transient_buckets.capacity() * size_of::<u32>()
            + self.transient_decl_blooms.capacity() * size_of::<(usize, u64)>()
            + self.pending_fields.capacity() * size_of::<u32>()
            + pending.capacity() * size_of::<(syntax_trees::expression::ExpressionHandle, u16)>();
        if retained > 256 * 1024 {
            self.transient_records = Vec::new();
            self.transient_buckets = Vec::new();
            self.transient_decl_blooms = Vec::new();
            self.pending_fields = Vec::new();
            *pending = Vec::new();
        }
        if self.transient_decl_bloom_union != 0 {
            self.transient_decl_blooms.clear();
            self.transient_decl_bloom_union = 0;
        }
        self.transient_records.clear();
        self.transient_key_count = 0;
        self.transient_base_index = self.next_transient_symbol_index;
        self.last_runtime = None;
        self.transient_active = false;
    }

    #[inline]
    pub(super) fn record_by_slot(&self, slot: usize) -> Option<&SymbolRecord> {
        let installed = self.installed_count();
        if slot < installed {
            self.installed.as_ref()?.records.get(slot)
        } else if slot < installed + self.local.records.len() {
            self.local.records.get(slot - installed)
        } else {
            slot.checked_sub(self.transient_base_index)
                .and_then(|offset| self.transient_records.get(offset))
        }
    }

    #[inline]
    pub(super) fn record_mut_by_slot(&mut self, slot: usize) -> Option<&mut SymbolRecord> {
        let installed = self.installed_count();
        if slot < installed {
            // Keep speculative mutations private, even for a prefix parent.
            Arc::make_mut(self.installed.as_mut()?)
                .records
                .get_mut(slot)
        } else if slot < installed + self.local.records.len() {
            self.local.records.get_mut(slot - installed)
        } else {
            slot.checked_sub(self.transient_base_index)
                .and_then(|offset| self.transient_records.get_mut(offset))
        }
    }

    #[inline]
    pub(super) fn decl_meta_by_slot(&self, slot: usize) -> Option<&DeclMeta> {
        let installed = self.installed_count();
        if slot < installed {
            self.installed.as_ref()?.decl_meta.get(slot)
        } else if slot < installed + self.local.decl_meta.len() {
            self.local.decl_meta.get(slot - installed)
        } else {
            None
        }
    }

    #[inline]
    pub(super) fn decl_meta_mut_by_slot(&mut self, slot: usize) -> Option<&mut DeclMeta> {
        let installed = self.installed_count();
        if slot < installed {
            Arc::make_mut(self.installed.as_mut()?)
                .decl_meta
                .get_mut(slot)
        } else if slot < installed + self.local.decl_meta.len() {
            self.local.decl_meta.get_mut(slot - installed)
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
    pub(super) fn transient_decl_bloom(&self, declaration_slot: usize) -> u64 {
        if !self.transient_active || self.transient_decl_blooms.is_empty() {
            return 0;
        }
        for &(slot, mask) in &self.transient_decl_blooms {
            if slot == declaration_slot {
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

    pub(super) fn grow_parent_name_buckets(&mut self, new_capacity: usize) {
        let capacity = new_capacity.next_power_of_two().max(128);
        let mask = capacity - 1;
        let mut buckets = vec![ParentNameBucket::default(); capacity];
        for &entry in &self.local.parent_name_buckets {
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
        self.local.parent_name_buckets = buckets;
    }

    fn grow_transient_buckets(&mut self, capacity: usize) {
        let mask = capacity - 1;
        let mut buckets = vec![0; capacity];
        for &last in &self.transient_buckets {
            if last as usize <= self.transient_base_index {
                continue;
            }
            let record = &self.transient_records[last as usize - self.transient_base_index - 1];
            let parent = record.parent().expect("named child has a parent");
            let mut bucket = hash_parent_name(parent, record.name_id) as usize & mask;
            while buckets[bucket] != 0 {
                bucket = (bucket + 1) & mask;
            }
            buckets[bucket] = last;
        }
        self.transient_buckets = buckets;
    }

    /// Return the matching bucket and chain head, or the first free bucket
    /// and zero. Growth keeps at least one bucket free in the current epoch.
    #[inline(always)]
    fn probe_transient(&self, parent_raw: u32, name_id: u32, hash: usize) -> (usize, u32) {
        let mask = self.transient_buckets.len() - 1;
        let mut bucket = hash & mask;
        loop {
            let last = self.transient_buckets[bucket];
            if last as usize <= self.transient_base_index {
                return (bucket, 0);
            }
            let record = &self.transient_records[last as usize - self.transient_base_index - 1];
            if record.parent_raw == parent_raw && record.name_id == name_id {
                return (bucket, last);
            }
            bucket = (bucket + 1) & mask;
        }
    }

    #[inline(always)]
    pub(super) fn lookup_decl_parent_name_last_hashed(
        &self,
        parent_raw: u32,
        name_id: u32,
        hash: usize,
    ) -> u32 {
        if !self.local.parent_name_buckets.is_empty() {
            let local = Self::lookup_bucket_hashed(
                &self.local.parent_name_buckets,
                parent_raw,
                name_id,
                hash,
            );
            if local != 0 {
                return local;
            }
        }
        if let Some(prefix) = &self.installed {
            return Self::lookup_bucket_hashed(
                &prefix.parent_name_buckets,
                parent_raw,
                name_id,
                hash,
            );
        }
        0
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
    pub(super) fn for_each_overload_sibling(
        &self,
        symbol: SymbolId,
        mut visit: impl FnMut(SymbolId),
    ) {
        let group = self
            .decl_meta_by_slot(symbol.zero_based_index())
            .and_then(|meta| meta.overload_group);
        let target_group = group.unwrap_or(symbol);
        let mut scan = |members: &[(SymbolId, SymbolId)]| {
            if members.is_empty() {
                return;
            }
            let start =
                members.partition_point(|&(candidate_group, _)| candidate_group < target_group);
            for &(candidate_group, member) in &members[start..] {
                if candidate_group != target_group {
                    break;
                }
                visit(member);
            }
        };
        if let Some(prefix) = &self.installed {
            scan(&prefix.overload_group_members);
        }
        scan(&self.local.overload_group_members);
        if target_group != symbol {
            visit(target_group);
        }
    }

    pub(super) fn lookup_parent_name_last(&self, parent: SymbolId, name_id: u32) -> u32 {
        if name_id == 0 {
            return 0;
        }
        self.lookup_parent_name_last_with_bloom(parent, name_id, name_bloom_mask(name_id))
    }

    #[inline(always)]
    pub(super) fn lookup_parent_name_last_for_record(
        &self,
        parent: SymbolId,
        parent_slot: usize,
        parent_bloom: u64,
        declaration_count: usize,
        name_id: u32,
        bloom_mask: u64,
    ) -> u32 {
        if parent_slot >= declaration_count {
            if (parent_bloom & bloom_mask) != bloom_mask || self.transient_key_count == 0 {
                return 0;
            }
            let hash = hash_parent_name(parent, name_id) as usize;
            return self.probe_transient(parent.raw(), name_id, hash).1;
        }
        let mut hash: usize = 0;
        let mut hashed = false;
        if (self.transient_decl_bloom_union & bloom_mask) == bloom_mask
            && (self.transient_decl_bloom(parent_slot) & bloom_mask) == bloom_mask
        {
            hash = hash_parent_name(parent, name_id) as usize;
            hashed = true;
            let found = self.probe_transient(parent.raw(), name_id, hash).1;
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
    pub(super) fn lookup_parent_name_last_with_bloom(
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

    /// A plain runtime reference needs neither overload selection nor
    /// static arguments. Check the full interned spelling before bypassing
    /// the general expression and qualified-path walkers.
    #[inline]
    pub(super) fn repeated_runtime_binding(
        &self,
        scope: SymbolId,
        namespace: u32,
        text: &str,
    ) -> Option<SymbolId> {
        let binding = self.last_runtime?;
        if binding.scope == scope
            && binding.namespace == namespace
            && self.names.spelling_bytes(binding.name_id)? == text.as_bytes()
        {
            Some(binding.symbol)
        } else {
            None
        }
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
        if self
            .last_runtime
            .is_some_and(|binding| binding.name_id == name_id)
        {
            self.last_runtime = None;
        }
        let source_id_raw = u32::try_from(source_id.0).expect("source ID fits in u32");
        let record = SymbolRecord {
            child_name_bloom: 0,
            source_id_raw,
            parent_raw: parent.map_or(0, SymbolId::raw),
            name_id,
            alias_target_raw: 0,
            parent_name_prev: 0,
            kind,
            flags: if is_public { SYMBOL_FLAG_PUBLIC } else { 0 },
        };
        if !self.transient_active {
            let local_slot = self.local.records.len();
            let slot_index = self.declaration_count();
            self.local.records.push(record);
            self.local.decl_meta.push(DeclMeta {
                item_handle,
                overload_group: None,
                parameter_count: 0,
                first_parameter_slot: 0,
                domain_carrier_name_id: 0,
                domain_path_name_id: name_id,
            });
            if let Some(parent_id) = parent
                && name_id != 0
            {
                // Writing an installed parent copies the whole shared prefix, so
                // write only a name its filter does not already admit. The
                // prelude's own modules leave a script's module name admitted.
                let parent_slot = parent_id.zero_based_index();
                let bloom_mask = name_bloom_mask(name_id);
                if self
                    .record_by_slot(parent_slot)
                    .is_some_and(|parent| parent.child_name_bloom & bloom_mask != bloom_mask)
                    && let Some(parent_record) = self.record_mut_by_slot(parent_slot)
                {
                    parent_record.child_name_bloom |= bloom_mask;
                }
                if self.local.parent_name_buckets.is_empty()
                    || (self.parent_name_key_count + 1) * 10
                        >= self.local.parent_name_buckets.len() * 7
                {
                    let next_capacity = self
                        .local
                        .parent_name_buckets
                        .len()
                        .saturating_mul(2)
                        .max(128);
                    self.grow_parent_name_buckets(next_capacity);
                }
                if let Some(prefix) = &self.installed {
                    self.local.records[local_slot].parent_name_prev =
                        Self::lookup_bucket(&prefix.parent_name_buckets, parent_id, name_id);
                }
                let parent_raw = parent_id.raw();
                let one_based =
                    u32::try_from(slot_index + 1).expect("side-table symbol count exceeds u32");
                let mask = self.local.parent_name_buckets.len() - 1;
                let mut bucket = (hash_parent_name(parent_id, name_id) as usize) & mask;
                loop {
                    let entry = &mut self.local.parent_name_buckets[bucket];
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
                        self.local.records[local_slot].parent_name_prev = entry.last;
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
            let hash = hash_parent_name(parent_id, name_id) as usize;
            let (bucket, previous) = self.probe_transient(parent_raw, name_id, hash);
            let predecessor = if previous == 0 {
                self.transient_key_count += 1;
                if parent_slot < self.declaration_count() {
                    self.lookup_decl_parent_name_last_hashed(parent_raw, name_id, hash)
                } else {
                    0
                }
            } else {
                previous
            };
            self.transient_records[local_offset].parent_name_prev = predecessor;
            self.transient_buckets[bucket] = one_based;
        }
        SymbolId::from_zero_based(slot_index)
    }

    #[inline]
    pub(super) fn reserve_body_ids(&mut self) {
        // Body scratch was discarded, but its IDs still occur in the frozen
        // bindings. Keep these slots nameless and out of the lookup buckets.
        debug_assert!(!self.transient_active);
        if self.next_transient_symbol_index > self.declaration_count() {
            let mut filler = self.local.records[0];
            filler.parent_name_prev = 0;
            self.local
                .records
                .resize(self.next_transient_symbol_index, filler);
            self.local
                .decl_meta
                .resize(self.next_transient_symbol_index, DeclMeta::default());
        }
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
    consumer: impl FnOnce(&[&str]) -> R,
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
            return consumer(&[]);
        };
        if let Some(alias) = locator.alias {
            if length != 0 {
                return consumer(&[]);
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
    consumer(overflow.as_deref().unwrap_or(&stack[..length]))
}

pub(crate) fn with_str_path_segments<R>(text: &str, consumer: impl FnOnce(&[&str]) -> R) -> R {
    with_source_components([text], consumer)
}
pub(crate) fn with_prefix_and_str_path_segments<R>(
    prefix: &str,
    text: &str,
    consumer: impl FnOnce(&[&str]) -> R,
) -> R {
    with_source_components([prefix, text], consumer)
}
pub(crate) fn with_identifier_path_segments<R>(
    syntax: &SyntaxTrees,
    idents: &[Identifier],
    consumer: impl FnOnce(&[&str]) -> R,
) -> R {
    with_source_components(
        idents.iter().map(|identifier| identifier.as_str(syntax)),
        consumer,
    )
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

mod build_and_intrinsics;
mod lookup_and_paths;
#[cfg(test)]
mod tests;
