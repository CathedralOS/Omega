/*
    Eager lookup indices: root-name, module-child, binding-source, module-path,
    and module-scope maps maintained directly by `SymbolTable` on construction,
    decode, and root/module/binding mutations. Equality and wire encoding ignore
    them because they are derived from the logical symbol and binding tables.
*/

use super::{SourceScopedTopLevelBinding, SymbolHandle};
use source_text::SourceId;
use std::sync::Arc;

pub(super) const MODULE_ORDER_BIT: u32 = 1 << 31;

#[derive(Clone, Default)]
pub(super) struct RootNameRows {
    pub(super) root_count: u32,
    pub(super) by_name: arena::HandleKeyMap<Arc<str>, Vec<(u32, SymbolHandle)>>,
    pub(super) by_leaf: arena::HandleKeyMap<Arc<str>, Vec<(u32, SymbolHandle)>>,
    /* Root children of kind `Domain`, in root roster order. */
    pub(super) domains: Vec<SymbolHandle>,
    /* Root children of kind `Domain` bucketed by leaf segment, in root roster order. */
    pub(super) domains_by_leaf: arena::HandleKeyMap<Arc<str>, Vec<SymbolHandle>>,
}

impl RootNameRows {
    pub(super) fn with_capacity(root_count: usize) -> Self {
        Self {
            root_count: 0,
            by_name: arena::HandleKeyMap::with_capacity_and_hasher(root_count, Default::default()),
            by_leaf: arena::HandleKeyMap::default(),
            domains: Vec::new(),
            domains_by_leaf: arena::HandleKeyMap::default(),
        }
    }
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
        if !members.windows(2).all(|pair| pair[0].0 <= pair[1].0) {
            // Stable, so each module keeps its members in roster order.
            members.sort_by_key(|(module, _)| *module);
        }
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
    select them. Root children use ordinal `0..MODULE_ORDER_BIT` and module
    symbols use `MODULE_ORDER_BIT | module_position`, so gathering buckets
    and sorting reproduces the original root-then-module walk order exactly,
    even as new root children are appended incrementally.
*/
#[derive(Clone, Default)]
pub(super) struct ModuleScopeIndex {
    /* `name` → (order, handle). */
    pub(super) by_name: arena::HandleKeyMap<Arc<str>, Vec<(u32, SymbolHandle)>>,
    /* `display_path("::")` → (order, handle). */
    pub(super) by_path: arena::HandleKeyMap<Arc<str>, Vec<(u32, SymbolHandle)>>,
    /*
        Declared leaf name → (order, handle), for Domain-kind candidates
        only: the carrier-qualified arm is the sole leaf-shaped selector.
    */
    pub(super) domain_leaves: arena::HandleKeyMap<Arc<str>, Vec<(u32, SymbolHandle)>>,
}

impl ModuleScopeIndex {
    pub(super) fn with_capacity(entry_count: usize) -> Self {
        Self {
            by_name: arena::HandleKeyMap::with_capacity_and_hasher(entry_count, Default::default()),
            by_path: arena::HandleKeyMap::with_capacity_and_hasher(entry_count, Default::default()),
            domain_leaves: arena::HandleKeyMap::default(),
        }
    }
}

pub(super) fn push_str_entry<V>(
    map: &mut arena::HandleKeyMap<Arc<str>, Vec<V>>,
    key: &str,
    entry: V,
) {
    if let Some(entries) = map.get_mut(key) {
        entries.push(entry);
    } else {
        map.insert(Arc::<str>::from(key), vec![entry]);
    }
}

pub(super) fn push_arc_entry<V>(
    map: &mut arena::HandleKeyMap<Arc<str>, Vec<V>>,
    key: &Arc<str>,
    entry: V,
) {
    if let Some(entries) = map.get_mut(key.as_ref()) {
        entries.push(entry);
    } else {
        map.insert(Arc::clone(key), vec![entry]);
    }
}
