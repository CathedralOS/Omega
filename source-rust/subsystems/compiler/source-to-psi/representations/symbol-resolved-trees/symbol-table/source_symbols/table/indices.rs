/*
    Eager lookup indices: root-name, module-child, binding-source, module-path,
    and module-scope maps maintained directly by `SymbolTable` on construction,
    decode, and root/module/binding mutations. Equality and wire encoding ignore
    them because they are derived from the logical symbol and binding tables.
*/

use super::{SourceScopedTopLevelBinding, SymbolHandle};
use source_text::SourceId;
use std::borrow::Borrow;
use std::hash::{BuildHasher, Hash};
use std::sync::Arc;

pub(super) const MODULE_ORDER_BIT: u32 = 1 << 31;

#[derive(Clone)]
pub(super) struct FlatIndexMap<K, V> {
    slots: Vec<Option<(K, V)>>,
    len: usize,
}

impl<K, V> Default for FlatIndexMap<K, V> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }
}

pub(super) struct FlatIndexEntry<'a, K, V> {
    map: &'a mut FlatIndexMap<K, V>,
    key: K,
}

impl<'a, K: Hash + Eq, V: Default> FlatIndexEntry<'a, K, V> {
    pub(super) fn or_default(self) -> &'a mut V {
        self.map.get_or_default_mut(self.key)
    }
}

impl<K, V> FlatIndexMap<K, V> {
    pub(super) fn with_capacity(expected: usize) -> Self {
        if expected == 0 {
            return Self::default();
        }
        let capacity = (expected.saturating_mul(2)).next_power_of_two().max(4);
        let mut slots = Vec::with_capacity(capacity);
        slots.resize_with(capacity, || None);
        Self { slots, len: 0 }
    }

    pub(super) fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.get_key_value(key).map(|(_, value)| value)
    }

    pub(super) fn get_key_value<Q>(&self, key: &Q) -> Option<(&K, &V)>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut slot = (arena::BuildIndexHasher.hash_one(key) as usize) & mask;
        loop {
            match &self.slots[slot] {
                Some((existing_key, value)) if existing_key.borrow() == key => {
                    return Some((existing_key, value));
                }
                Some(_) => slot = (slot + 1) & mask,
                None => return None,
            }
        }
    }

    pub(super) fn get_mut<Q>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut slot = (arena::BuildIndexHasher.hash_one(key) as usize) & mask;
        loop {
            match &self.slots[slot] {
                Some((existing_key, _)) if existing_key.borrow() == key => {
                    return self.slots[slot].as_mut().map(|(_, value)| value);
                }
                Some(_) => slot = (slot + 1) & mask,
                None => return None,
            }
        }
    }

    pub(super) fn insert(&mut self, key: K, value: V) -> Option<V>
    where
        K: Hash + Eq,
    {
        if (self.len + 1) * 10 > self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot = (arena::BuildIndexHasher.hash_one(&key) as usize) & mask;
        loop {
            match &mut self.slots[slot] {
                Some((existing_key, existing_value)) if *existing_key == key => {
                    return Some(std::mem::replace(existing_value, value));
                }
                Some(_) => slot = (slot + 1) & mask,
                None => {
                    self.slots[slot] = Some((key, value));
                    self.len += 1;
                    return None;
                }
            }
        }
    }

    pub(super) fn entry(&mut self, key: K) -> FlatIndexEntry<'_, K, V>
    where
        K: Hash + Eq,
    {
        FlatIndexEntry { map: self, key }
    }

    fn get_or_default_mut(&mut self, key: K) -> &mut V
    where
        K: Hash + Eq,
        V: Default,
    {
        if (self.len + 1) * 10 > self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot = (arena::BuildIndexHasher.hash_one(&key) as usize) & mask;
        loop {
            match &self.slots[slot] {
                Some((existing_key, _)) if *existing_key == key => {
                    return &mut self.slots[slot].as_mut().expect("occupied slot").1;
                }
                Some(_) => slot = (slot + 1) & mask,
                None => {
                    self.slots[slot] = Some((key, V::default()));
                    self.len += 1;
                    return &mut self.slots[slot].as_mut().expect("inserted slot").1;
                }
            }
        }
    }

    fn grow(&mut self)
    where
        K: Hash + Eq,
    {
        let new_capacity = (self.slots.len() * 2).max(4);
        let mut new_slots: Vec<Option<(K, V)>> = Vec::with_capacity(new_capacity);
        new_slots.resize_with(new_capacity, || None);
        let mask = new_capacity - 1;
        for entry in self.slots.drain(..).flatten() {
            let mut slot = (arena::BuildIndexHasher.hash_one(&entry.0) as usize) & mask;
            while new_slots[slot].is_some() {
                slot = (slot + 1) & mask;
            }
            new_slots[slot] = Some(entry);
        }
        self.slots = new_slots;
    }
}

#[derive(Clone, Default)]
pub(super) struct RootNameRows {
    pub(super) root_count: u32,
    pub(super) by_name: FlatIndexMap<Arc<str>, Vec<(u32, SymbolHandle)>>,
    pub(super) by_leaf: FlatIndexMap<Arc<str>, Vec<(u32, SymbolHandle)>>,
    /* Root children of kind `Domain`, in root roster order. */
    pub(super) domains: Vec<SymbolHandle>,
    /* Root children of kind `Domain` bucketed by leaf segment, in root roster order. */
    pub(super) domains_by_leaf: FlatIndexMap<Arc<str>, Vec<SymbolHandle>>,
}

impl RootNameRows {
    pub(super) fn with_capacity(root_count: usize) -> Self {
        Self {
            root_count: 0,
            by_name: FlatIndexMap::with_capacity(root_count),
            by_leaf: FlatIndexMap::default(),
            domains: Vec::new(),
            domains_by_leaf: FlatIndexMap::default(),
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
    pub(super) by_source: FlatIndexMap<SourceId, SourceLookupScope>,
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
    pub(super) by_name: FlatIndexMap<Arc<str>, Vec<(u32, SymbolHandle)>>,
    /* `display_path("::")` → (order, handle). */
    pub(super) by_path: FlatIndexMap<Arc<str>, Vec<(u32, SymbolHandle)>>,
    /*
        Declared leaf name → (order, handle), for Domain-kind candidates
        only: the carrier-qualified arm is the sole leaf-shaped selector.
    */
    pub(super) domain_leaves: FlatIndexMap<Arc<str>, Vec<(u32, SymbolHandle)>>,
}

impl ModuleScopeIndex {
    pub(super) fn with_capacity(entry_count: usize) -> Self {
        Self {
            by_name: FlatIndexMap::with_capacity(entry_count),
            by_path: FlatIndexMap::with_capacity(entry_count),
            domain_leaves: FlatIndexMap::default(),
        }
    }
}

pub(super) fn push_str_entry<V>(map: &mut FlatIndexMap<Arc<str>, Vec<V>>, key: &str, entry: V) {
    if let Some(entries) = map.get_mut(key) {
        entries.push(entry);
    } else {
        map.insert(Arc::<str>::from(key), vec![entry]);
    }
}

pub(super) fn push_arc_entry<V>(
    map: &mut FlatIndexMap<Arc<str>, Vec<V>>,
    key: &Arc<str>,
    entry: V,
) {
    if let Some(entries) = map.get_mut(key.as_ref()) {
        entries.push(entry);
    } else {
        map.insert(Arc::clone(key), vec![entry]);
    }
}
