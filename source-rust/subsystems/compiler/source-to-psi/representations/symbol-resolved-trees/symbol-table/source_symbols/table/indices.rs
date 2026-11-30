/*
    Deferred lookup indices: root-name, binding-source, module-path and
    module-scope maps built on first lookup and cleared by mutation. The
    caches ignore themselves for equality so a warmed table still compares
    equal to a cold one.
*/

use super::{SourceScopedTopLevelBinding, SymbolHandle};
use source_text::SourceId;
use std::sync::Arc;

/*
    Two views of the root roster, each built on its first use and both
    cleared together: name lookups need not build the module rosters,
    and a module member lookup need not hash every root name.
*/
#[derive(Clone, Default)]
pub(super) struct RootNameIndex {
    pub(super) names: std::sync::OnceLock<RootNameRows>,
    /*
        The members of every module namespace, before source selection.
        A member lookup through a module used to rescan every root child.
    */
    pub(super) module_children: std::sync::OnceLock<ModuleChildRoster>,
}

#[derive(Clone, Default)]
pub(super) struct RootNameRows {
    pub(super) by_name: arena::HandleKeyMap<Box<str>, Vec<(u32, SymbolHandle)>>,
    pub(super) by_leaf: arena::HandleKeyMap<Box<str>, Vec<(u32, SymbolHandle)>>,
    /* Root children of kind `Domain`, in root roster order. */
    pub(super) domains: Vec<SymbolHandle>,
}

/*
    Each module's members in `module_children` order: nested module
    symbols in `module_symbols` order, then the root children whose
    authored file declares that module, in root roster order. `modules`
    is sorted by module handle and names each module's run in `children`.
    A module without a run has no members.
*/
#[derive(Clone, Default)]
pub(super) struct ModuleChildRoster {
    pub(super) modules: Vec<((u32, u32), usize, usize)>,
    pub(super) children: Vec<SymbolHandle>,
}

impl ModuleChildRoster {
    /* Group `(module, member)` pairs given in roster order. */
    pub(super) fn from_members(
        members: impl IntoIterator<Item = (SymbolHandle, SymbolHandle)>,
    ) -> Self {
        let key = |module: SymbolHandle| (module.arena_index(), module.generation());
        let mut members = members
            .into_iter()
            .map(|(module, member)| (key(module), member))
            .collect::<Vec<_>>();
        // Stable, so each module keeps its members in roster order.
        members.sort_by_key(|(module, _)| *module);
        let mut roster = Self {
            modules: Vec::new(),
            children: Vec::with_capacity(members.len()),
        };
        for (module, member) in members {
            let start = roster.children.len();
            roster.children.push(member);
            match roster.modules.last_mut() {
                Some((last, _, end)) if *last == module => *end = start + 1,
                _ => roster.modules.push((module, start, start + 1)),
            }
        }
        roster
    }

    pub(super) fn members(&self, module: SymbolHandle) -> &[SymbolHandle] {
        let key = (module.arena_index(), module.generation());
        match self
            .modules
            .binary_search_by_key(&key, |(module, _, _)| *module)
        {
            Ok(position) => {
                let (_, start, end) = self.modules[position];
                &self.children[start..end]
            }
            Err(_) => &[],
        }
    }
}

/*
    Selected bindings and their derived namespace environment belong to one
    immutable table frontier. Queries borrow these rows without rebuilding paths.
*/
#[derive(Clone, Default)]
pub(super) struct BindingSourceIndex {
    pub(super) by_source: arena::HandleKeyMap<SourceId, SourceLookupScope>,
    pub(super) has_selected_module: bool,
}

#[derive(Clone, Default)]
pub(super) struct SourceLookupScope {
    pub(super) bindings: Vec<SourceScopedTopLevelBinding>,
    pub(super) imports: Vec<PreparedModuleImport>,
    pub(super) has_exact_import: bool,
}

/*
    `binding_position` addresses this scope's ordered binding batch. Derived
    spellings describe lookup only; visibility and package authority remain queries.
*/
#[derive(Clone)]
pub(super) struct PreparedModuleImport {
    pub(super) binding_position: usize,
    pub(super) logical: String,
    pub(super) module_leaf: Option<String>,
}

#[derive(Clone, Default)]
pub(super) struct ModulePathIndex {
    pub(super) paths: arena::HandleKeyMap<SymbolHandle, Arc<str>>,
}

/*
    Candidates for a module-qualified lookup, keyed by how the match arms
    select them. `order` is the position in the original roster walk —
    root children then module symbols — so gathering buckets and sorting
    reproduces the scan's candidate order exactly, including a handle that
    appears in both halves (its two positions stay distinct).
*/
#[derive(Clone, Default)]
pub(super) struct ModuleScopeIndex {
    /* `name` → (order, handle). */
    pub(super) by_name: arena::HandleKeyMap<Box<str>, Vec<(u32, SymbolHandle)>>,
    /* `display_path("::")` → (order, handle). */
    pub(super) by_path: arena::HandleKeyMap<Box<str>, Vec<(u32, SymbolHandle)>>,
    /*
        Declared leaf name → (order, handle), for Domain-kind candidates
        only: the carrier-qualified arm is the sole leaf-shaped selector.
    */
    pub(super) domain_leaves: arena::HandleKeyMap<Box<str>, Vec<(u32, SymbolHandle)>>,
}

/*
    Clones share one immutable lookup frontier, including its deferred work.
    A mutation detaches a shared cell; clearing a unique cell needs no new
    allocation. The cache is invisible to semantic equality and debug output.
*/
macro_rules! index_cache {
    ($(#[$cache_meta:meta])* $cache:ident, $index:ty, $label:literal) => {
        $(#[$cache_meta])*
        #[derive(Clone, Default)]
        pub(super) struct $cache(pub(super) Arc<std::sync::OnceLock<$index>>);

        /*
            Lookup is derived from the owning symbol/source tables, including
            inactive selection. A restored graph starts with a cold local index.
        */
        impl record_storage::Record for $cache {
            fn write(&self, _: &mut record_storage::RecordWriter) -> Result<(), record_storage::RecordError> { Ok(()) }
            fn read<Context>(_: &mut record_storage::RecordReader<'_, Context>) -> Result<Self, record_storage::RecordError> { Ok(Self::default()) }
        }


        impl $cache {
            pub(super) fn clear(&mut self) {
                if let Some(cell) = Arc::get_mut(&mut self.0) {
                    cell.take();
                } else {
                    self.0 = Arc::default();
                }
            }
        }

        impl PartialEq for $cache {
            fn eq(&self, _: &Self) -> bool {
                true
            }
        }

        impl Eq for $cache {}

        impl std::fmt::Debug for $cache {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                formatter.write_str($label)
            }
        }
    };
}

index_cache!(
    /*
        The table's root children bucketed by full name and by leaf, built on the
        first top-level lookup. Every mutation that can change the root roster
        clears it, so it always describes this table; equality ignores it.
    */
    RootNameIndexCache,
    RootNameIndex,
    "RootNameIndexCache"
);

index_cache!(
    /*
        `source_scoped_top_level_bindings` bucketed by `reference_source`, built on
        the first scoped lookup. A finished table still gains bindings when an
        extension begins or a syntax-only import is registered, and both clear
        the index; equality ignores it.
    */
    BindingSourceIndexCache,
    BindingSourceIndex,
    "BindingSourceIndexCache"
);

index_cache!(
    /*
        `display_path("::")` per root child and module symbol, snapshotted on the
        first module-qualified or imported-path lookup. Handles minted after the
        snapshot miss the map and fall back to a walk. Every roster mutation
        clears it alongside `root_names`; equality ignores it.
    */
    ModulePathIndexCache,
    ModulePathIndex,
    "ModulePathIndexCache"
);

index_cache!(
    /*
        The module-qualified roster index is built on the first
        `find_module_qualified_reference` and cleared wherever `module_path_index`
        or `root_names` clears; equality ignores it.
    */
    ModuleScopeIndexCache,
    ModuleScopeIndex,
    "ModuleScopeIndexCache"
);
