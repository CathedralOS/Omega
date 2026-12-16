//! Flat dense symbol table, interned name pool, and lexical lookup for Stage 02's
//! additive [`ResolvedSideTable`] resolver over frozen [`SyntaxTrees`].

use crate::source_symbols::{builtin_function_symbols, is_builtin_type_spelling};
use source_text::{SourceId, SourceSpan};
use symbol_resolved_trees::side_table::{
    FileAliasEntry, MachineOverloadEntry, ResolveRefusal, ResolveRefusalKind, ResolvedSideTable,
    SymbolId,
};
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::ItemHandle;

pub(crate) const NS_TYPE: u32 = 1 << 0;
pub(crate) const NS_VALUE: u32 = 1 << 1;
pub(crate) const NS_DOMAIN: u32 = 1 << 2;
pub(crate) const NS_MATHEMATICAL: u32 = 1 << 3;
pub(crate) const NS_BUILTIN_FUNCTION: u32 = 1 << 4;
pub(crate) const NS_CONFORMANCE: u32 = 1 << 5;
pub(crate) const NS_MEASURE: u32 = 1 << 6;
pub(crate) const NS_FIELD: u32 = 1 << 7;

const MAX_SCOPE_WALK_DEPTH: usize = 64;

/// Symbol kind tags mirroring `resolved_syntax_side_table.omg`.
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

    #[inline]
    pub(crate) const fn in_namespace(self, namespace_mask: u32) -> bool {
        let is_type = matches!(
            self,
            Self::Data
                | Self::Trait
                | Self::BuiltinType
                | Self::TypeAlias
                | Self::Capability
                | Self::GenericParam
                | Self::GenericConstParam
                | Self::FixedCore
                | Self::Namespace
        );
        let is_value = matches!(
            self,
            Self::Machine
                | Self::State
                | Self::Constant
                | Self::Parameter
                | Self::Local
                | Self::PatternBinding
                | Self::Variant
                | Self::GenericConstParam
                | Self::Data
                | Self::TypeAlias
                | Self::Trait
                | Self::BuiltinFunction
                | Self::FixedCore
                | Self::Namespace
        );
        let is_domain = matches!(self, Self::Domain);
        let is_mathematical = matches!(
            self,
            Self::MathematicalDefinition | Self::Proposition | Self::FixedCore
        );

        ((namespace_mask & NS_TYPE) != 0 && is_type)
            || ((namespace_mask & NS_VALUE) != 0 && is_value)
            || ((namespace_mask & NS_DOMAIN) != 0 && is_domain)
            || ((namespace_mask & NS_MATHEMATICAL) != 0 && is_mathematical)
            || ((namespace_mask & NS_BUILTIN_FUNCTION) != 0
                && matches!(self, Self::BuiltinFunction))
            || ((namespace_mask & NS_CONFORMANCE) != 0 && matches!(self, Self::Conformance))
            || ((namespace_mask & NS_MEASURE) != 0 && matches!(self, Self::Measure))
            || ((namespace_mask & NS_FIELD) != 0 && matches!(self, Self::Field))
    }
}

/// Flat contiguous byte pool assigning deterministic 1-based `u32` name IDs
/// with zero `HashMap`/`BTreeMap` usage.
#[derive(Debug, Default)]
pub(crate) struct NamePool {
    bytes: Vec<u8>,
    spans: Vec<(u32, u32)>,
}

impl NamePool {
    pub(crate) fn lookup(&self, text: &str) -> Option<u32> {
        let needle = text.as_bytes();
        for (slot, &(start, length)) in self.spans.iter().enumerate() {
            if length as usize == needle.len() {
                let start_index = start as usize;
                let end_index = start_index + length as usize;
                if &self.bytes[start_index..end_index] == needle {
                    return Some((slot as u32) + 1);
                }
            }
        }
        None
    }

    pub(crate) fn intern(&mut self, text: &str) -> u32 {
        if let Some(existing) = self.lookup(text) {
            return existing;
        }
        let start = u32::try_from(self.bytes.len()).expect("name pool byte offset exceeds u32");
        let length = u32::try_from(text.len()).expect("identifier length exceeds u32");
        self.bytes.extend_from_slice(text.as_bytes());
        self.spans.push((start, length));
        u32::try_from(self.spans.len()).expect("name pool entry count exceeds u32")
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct SymbolRecord {
    pub(crate) kind: SideTableSymbolKind,
    pub(crate) parent: Option<SymbolId>,
    pub(crate) name_id: u32,
    pub(crate) source_id: SourceId,
    pub(crate) is_public: bool,
    pub(crate) overload_free: bool,
    pub(crate) overload_group: Option<SymbolId>,
    pub(crate) parameter_count: u32,
    pub(crate) first_parameter_slot: u32,
    pub(crate) alias_target_symbol: Option<SymbolId>,
    pub(crate) item_handle: Option<ItemHandle>,
}

/// Flat dense resolver state paired with a target [`ResolvedSideTable`].
pub(crate) struct SideTableSymbolIndex {
    pub(crate) names: NamePool,
    pub(crate) records: Vec<SymbolRecord>,
    /// Sorted by `SourceId.0` for O(log F) lookup of each file's module scope.
    source_modules: Vec<(SourceId, SymbolId)>,
    /// Sorted list of toolchain `SourceId`s (for compiler-supplied core namespaces).
    toolchain_sources: Vec<SourceId>,
    /// Module scope of `<build-prelude>` when admitted in `SourceMap`.
    build_prelude_module: Option<SymbolId>,
    /// Sorted list of `SourceId`s in `DependencyScope::Build` that can see `<build-prelude>` unqualified.
    build_scope_sources: Vec<SourceId>,
    /// Module scope of toolchain `core/math/nat.omg` when admitted in `SourceMap`
    /// (exposes core proof natural `Nat` unqualified).
    core_nat_module: Option<SymbolId>,
}

const STANDARD_BUILTIN_TYPES: &[&str] = &[
    "bool",
    "char",
    "str",
    "address",
    "usize",
    "isize",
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

const EXTRA_BUILTIN_FUNCTIONS: &[&str] = &["size_of", "align_of"];

impl SideTableSymbolIndex {
    pub(crate) fn new() -> Self {
        let mut index = Self {
            names: NamePool::default(),
            records: Vec::with_capacity(128),
            source_modules: Vec::new(),
            toolchain_sources: Vec::new(),
            build_prelude_module: None,
            build_scope_sources: Vec::new(),
            core_nat_module: None,
        };
        let root_name = index.names.intern("");
        let root = index.insert_symbol(
            SideTableSymbolKind::Root,
            None,
            root_name,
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
            let name_id = index.names.intern(builtin_function_name.as_str());
            index.insert_symbol(
                SideTableSymbolKind::BuiltinFunction,
                Some(SymbolId::ROOT),
                name_id,
                SourceId(0),
                true,
                None,
            );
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

        index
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
        let slot_index = self.records.len();
        self.records.push(SymbolRecord {
            kind,
            parent,
            name_id,
            source_id,
            is_public,
            overload_free: false,
            overload_group: None,
            parameter_count: 0,
            first_parameter_slot: 0,
            alias_target_symbol: None,
            item_handle,
        });
        SymbolId::from_zero_based(slot_index)
    }

    #[inline]
    pub(crate) fn record(&self, symbol: SymbolId) -> Option<&SymbolRecord> {
        self.records.get(symbol.zero_based_index())
    }

    #[inline]
    pub(crate) fn record_mut(&mut self, symbol: SymbolId) -> Option<&mut SymbolRecord> {
        self.records.get_mut(symbol.zero_based_index())
    }

    pub(crate) fn intern_identifier(
        &mut self,
        syntax: &SyntaxTrees,
        identifier: &Identifier,
    ) -> u32 {
        self.names.intern(identifier.as_str(syntax))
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
        self.toolchain_sources
            .binary_search_by_key(&source_id.0, |existing| existing.0)
            .is_ok()
    }

    pub(crate) fn set_build_prelude_module(&mut self, module_scope: SymbolId) {
        self.build_prelude_module = Some(module_scope);
    }

    pub(crate) fn build_prelude_module(&self) -> Option<SymbolId> {
        self.build_prelude_module
    }

    pub(crate) fn mark_build_scope_source(&mut self, source_id: SourceId) {
        if let Err(position) = self
            .build_scope_sources
            .binary_search_by_key(&source_id.0, |existing| existing.0)
        {
            self.build_scope_sources.insert(position, source_id);
        }
    }

    pub(crate) fn is_build_scope_source(&self, source_id: SourceId) -> bool {
        self.build_scope_sources
            .binary_search_by_key(&source_id.0, |existing| existing.0)
            .is_ok()
    }

    pub(crate) fn set_core_nat_module(&mut self, module_scope: SymbolId) {
        self.core_nat_module = Some(module_scope);
    }

    fn find_public_direct_child_in_namespace(
        &self,
        parent: SymbolId,
        name_id: u32,
        namespace_mask: u32,
    ) -> Option<SymbolId> {
        if name_id == 0 {
            return None;
        }
        for (slot, record) in self.records.iter().enumerate() {
            if record.parent == Some(parent)
                && record.name_id == name_id
                && record.is_public
                && record.kind.in_namespace(namespace_mask)
            {
                return Some(SymbolId::from_zero_based(slot));
            }
        }
        None
    }

    pub(crate) fn ensure_source_module(&mut self, source_id: SourceId) -> SymbolId {
        match self
            .source_modules
            .binary_search_by_key(&source_id.0, |(existing, _)| existing.0)
        {
            Ok(position) => self.source_modules[position].1,
            Err(position) => {
                let module_name = self.names.intern("");
                let module_symbol = self.insert_symbol(
                    SideTableSymbolKind::Module,
                    Some(SymbolId::ROOT),
                    module_name,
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
        if name_id == 0 {
            return None;
        }
        for (slot, record) in self.records.iter().enumerate() {
            if record.parent == Some(parent)
                && record.name_id == name_id
                && record.kind.in_namespace(namespace_mask)
            {
                return Some(SymbolId::from_zero_based(slot));
            }
        }
        None
    }

    pub(crate) fn find_direct_child_by_name_and_kind(
        &self,
        parent: SymbolId,
        name_id: u32,
        kind: SideTableSymbolKind,
    ) -> Option<SymbolId> {
        if name_id == 0 {
            return None;
        }
        for (slot, record) in self.records.iter().enumerate() {
            if record.parent == Some(parent) && record.name_id == name_id && record.kind == kind {
                return Some(SymbolId::from_zero_based(slot));
            }
        }
        None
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
            for (slot, record) in self.records.iter().enumerate().rev() {
                if record.parent == Some(scope_symbol)
                    && record.name_id == name_id
                    && record.kind.is_runtime_binding()
                {
                    return Some(SymbolId::from_zero_based(slot));
                }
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
            current_scope = record.parent;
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
        if name_id == 0 {
            return None;
        }
        for (slot, record) in self.records.iter().enumerate().rev() {
            if record.parent == Some(parent)
                && record.name_id == name_id
                && (allow_runtime || !record.kind.is_runtime_binding())
                && record.kind.in_namespace(namespace_mask)
            {
                return Some(SymbolId::from_zero_based(slot));
            }
        }
        None
    }

    pub(crate) fn lexical_candidate(
        &mut self,
        scope: SymbolId,
        name: &str,
        namespace_mask: u32,
    ) -> Option<SymbolId> {
        let name_id = self.names.lookup(name);
        if let Some(name_id) = name_id {
            let mut current_scope = Some(scope);
            let mut allow_runtime = true;
            let mut depth = 0usize;
            while let Some(scope_symbol) = current_scope {
                if depth >= MAX_SCOPE_WALK_DEPTH {
                    break;
                }
                depth += 1;
                if let Some(found) =
                    self.find_lexical_child(scope_symbol, name_id, namespace_mask, allow_runtime)
                {
                    return Some(found);
                }
                let Some(record) = self.record(scope_symbol) else {
                    break;
                };
                if record.kind == SideTableSymbolKind::Module {
                    if self.is_build_scope_source(record.source_id)
                        && let Some(prelude_module) = self.build_prelude_module
                        && prelude_module != scope_symbol
                        && let Some(found) = self.find_public_direct_child_in_namespace(
                            prelude_module,
                            name_id,
                            namespace_mask,
                        )
                    {
                        return Some(found);
                    }
                    if name == "Nat"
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
                    record.kind,
                    SideTableSymbolKind::Machine | SideTableSymbolKind::State
                ) {
                    allow_runtime = false;
                }
                current_scope = record.parent;
            }
        }

        // Dynamic arbitrary-width integer builtin types (`u1`..`u128`, `i1`..`i128`).
        if (namespace_mask & NS_TYPE) != 0 && is_builtin_type_spelling(name) {
            let interned = self.names.intern(name);
            if let Some(existing) =
                self.find_direct_child_in_namespace(SymbolId::ROOT, interned, NS_TYPE)
            {
                return Some(existing);
            }
            return Some(self.insert_symbol(
                SideTableSymbolKind::BuiltinType,
                Some(SymbolId::ROOT),
                interned,
                SourceId(0),
                true,
                None,
            ));
        }

        None
    }

    pub(crate) fn is_overloaded_machine(&self, symbol: SymbolId) -> bool {
        self.record(symbol)
            .is_some_and(|record| record.overload_group.is_some())
    }

    pub(crate) fn select_overload_by_arity(
        &self,
        candidate: SymbolId,
        argument_count: usize,
    ) -> Option<SymbolId> {
        let group = self.record(candidate)?.overload_group?;
        let mut matched: Option<SymbolId> = None;
        for (slot, record) in self.records.iter().enumerate() {
            if record.overload_group == Some(group)
                && record.parameter_count as usize == argument_count
            {
                if matched.is_some() {
                    return None;
                }
                matched = Some(SymbolId::from_zero_based(slot));
            }
        }
        matched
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
            .record(prior_symbol)
            .and_then(|record| record.overload_group)
            .unwrap_or(prior_symbol);

        if let Some(prior_record) = self.record_mut(prior_symbol) {
            prior_record.overload_group = Some(group);
            let prior_first_slot = prior_record.first_parameter_slot;
            side_table.record_machine_overload(MachineOverloadEntry {
                machine_symbol: prior_symbol,
                free: true,
                group,
                first_parameter_slot: prior_first_slot,
            });
        }

        if let Some(new_record) = self.record_mut(new_symbol) {
            new_record.overload_free = true;
            new_record.overload_group = Some(group);
            new_record.parameter_count = new_parameter_count;
            new_record.first_parameter_slot = new_first_parameter_slot;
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
        if segments.len() == 1 {
            // Check inline `|alias|::Member` spelling if parser kept it joined.
            if let Some((alias, rest)) = segments[0]
                .strip_prefix('|')
                .and_then(|stripped| stripped.split_once("|::"))
            {
                let mut split_segments = Vec::with_capacity(4);
                split_segments.push(alias);
                split_segments.extend(rest.split("::"));
                return self.resolve_alias_qualified_path(
                    side_table,
                    source_id,
                    &split_segments,
                    final_namespace_mask,
                );
            }
            if let Some(symbol) = self.lexical_candidate(scope, segments[0], final_namespace_mask) {
                return QualifiedNameLookup::Resolved {
                    symbol,
                    public_only: false,
                };
            }
            if let Some(alias_entry) = self.lookup_file_alias(side_table, source_id, segments[0]) {
                return QualifiedNameLookup::Resolved {
                    symbol: alias_entry.target_scope,
                    public_only: !alias_entry.same_instance,
                };
            }
            return QualifiedNameLookup::NotFound;
        }

        // Multi-segment path: first check if segment 0 is an inline `|alias|::Member`
        // prefix (e.g. `["|nat|::Nat", "Zero"]`), or a pipe-delimited / bare file alias.
        let raw_head = segments[0];
        if let Some((alias, rest)) = raw_head
            .strip_prefix('|')
            .and_then(|stripped| stripped.split_once("|::"))
        {
            let mut split_segments = Vec::with_capacity(segments.len() + 2);
            split_segments.push(alias);
            split_segments.extend(rest.split("::"));
            split_segments.extend_from_slice(&segments[1..]);
            return self.resolve_alias_qualified_path(
                side_table,
                source_id,
                &split_segments,
                final_namespace_mask,
            );
        }
        let trimmed_alias = raw_head
            .strip_prefix('|')
            .and_then(|stripped| stripped.strip_suffix('|'));
        if let Some(alias_name) = trimmed_alias {
            let mut alias_segments = Vec::with_capacity(segments.len());
            alias_segments.push(alias_name);
            alias_segments.extend_from_slice(&segments[1..]);
            return self.resolve_alias_qualified_path(
                side_table,
                source_id,
                &alias_segments,
                final_namespace_mask,
            );
        }
        if self
            .lookup_file_alias(side_table, source_id, raw_head)
            .is_some()
        {
            return self.resolve_alias_qualified_path(
                side_table,
                source_id,
                segments,
                final_namespace_mask,
            );
        }

        // Otherwise resolve head in type/value/module/conformance scope, then walk members.
        let Some(mut current) = self.lexical_candidate(
            scope,
            raw_head,
            NS_TYPE | NS_VALUE | NS_DOMAIN | NS_CONFORMANCE,
        ) else {
            return QualifiedNameLookup::NotFound;
        };

        // Follow type alias / const-parameter target if walking into a variant/member
        // (e.g. `SumAlias::Present`, `Implementation::read`).
        for (segment_index, &segment) in segments[1..].iter().enumerate() {
            let is_last = segment_index + 1 == segments.len() - 1;
            let lookup_parent = self.follow_alias_target(current);
            let mask = if is_last {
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
            } else {
                NS_TYPE | NS_VALUE | NS_CONFORMANCE
            };
            let resolved_member = self.names.lookup(segment).and_then(|segment_name_id| {
                self.find_direct_child_in_namespace(lookup_parent, segment_name_id, mask)
                    .or_else(|| {
                        // Inherited trait default methods on a Conformance (`Chosen::floor`
                        // when `Chosen satisfies Carrier<...> {}` inherits `Carrier::floor`).
                        let parent_record = self.record(lookup_parent)?;
                        if parent_record.kind == SideTableSymbolKind::Conformance {
                            let trait_target = parent_record.alias_target_symbol?;
                            self.find_direct_child_in_namespace(trait_target, segment_name_id, mask)
                        } else {
                            None
                        }
                    })
            });
            let Some(member) = resolved_member else {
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
                        public_only: false,
                    };
                }
                // Carrier-qualified domain names such as `u16::Small` or `f64::Marked` index
                // `Small`/`Marked` in the module's `NS_DOMAIN` namespace; allow resolving them
                // through the carrier prefix when looking up a domain.
                if is_last
                    && segments.len() == 2
                    && (final_namespace_mask & NS_DOMAIN) != 0
                    && let Some(domain_sym) = self.lexical_candidate(scope, segment, NS_DOMAIN)
                {
                    return QualifiedNameLookup::Resolved {
                        symbol: domain_sym,
                        public_only: false,
                    };
                }
                return QualifiedNameLookup::UnknownMember {
                    parent: lookup_parent,
                };
            };
            current = member;
        }

        QualifiedNameLookup::Resolved {
            symbol: current,
            public_only: false,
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

        for (segment_index, &segment) in segments[1..].iter().enumerate() {
            let is_last = segment_index + 1 == segments.len() - 1;
            let mask = if is_last {
                final_namespace_mask
            } else {
                NS_TYPE | NS_VALUE | NS_CONFORMANCE
            };
            let lookup_parent = self.follow_alias_target(current);
            let Some(segment_name_id) = self.names.lookup(segment) else {
                return QualifiedNameLookup::UnknownMember {
                    parent: lookup_parent,
                };
            };
            let resolved_member = self
                .find_direct_child_in_namespace(lookup_parent, segment_name_id, mask)
                .or_else(|| {
                    // Inherited trait default methods on an imported Conformance
                    // (e.g. `|buffers|::Selected::forward`).
                    let parent_record = self.record(lookup_parent)?;
                    if parent_record.kind == SideTableSymbolKind::Conformance {
                        let trait_target = parent_record.alias_target_symbol?;
                        self.find_direct_child_in_namespace(trait_target, segment_name_id, mask)
                    } else {
                        None
                    }
                })
                .or_else(|| {
                    // Carrier-qualified domain names declared in the imported module
                    // (e.g. `|extent|::Extent::Granted`, `|numeric_policy|::i32::Wrapping`)
                    // are indexed directly in the module's `NS_DOMAIN` namespace.
                    if is_last && segments.len() >= 3 && (final_namespace_mask & NS_DOMAIN) != 0 {
                        let domain_sym = self.find_direct_child_in_namespace(
                            alias_entry.target_scope,
                            segment_name_id,
                            NS_DOMAIN,
                        )?;
                        if require_public
                            && !self
                                .record(domain_sym)
                                .is_some_and(|record| record.is_public)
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
                && !self.record(member).is_some_and(|record| record.is_public)
            {
                return QualifiedNameLookup::NotFound;
            }
            current = member;
        }

        QualifiedNameLookup::Resolved {
            symbol: current,
            public_only: require_public,
        }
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
            ) && let Some(target) = record.alias_target_symbol
            {
                symbol = target;
                continue;
            }
            break;
        }
        symbol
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
        });
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum QualifiedNameLookup {
    Resolved { symbol: SymbolId, public_only: bool },
    UnknownMember { parent: SymbolId },
    NotFound,
}
