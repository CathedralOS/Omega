// Eager derived lookup indices (`FlatIndexMap`, `RootNameRows`,
// `ModuleChildRoster`, `BindingSourceIndex`, `ModulePathIndex`,
// `ModuleScopeIndex`) maintained by `SymbolTable` and omitted from equality
// and wire encoding.

use super::{SourceScopedTopLevelBinding, SymbolHandle};
use source_text::SourceId;
use std::borrow::Borrow;
use std::hash::{BuildHasher, Hash};
use std::sync::Arc;

// High bit distinguishes module symbols (`MODULE_ORDER_BIT | module_position`)
// from root children (`0..MODULE_ORDER_BIT`) so sorting gathered buckets
// reproduces root-then-module walk order even across incremental appends.
pub(super) const MODULE_ORDER_BIT: u32 = 1 << 31;

#[derive(Clone)]
pub(super) struct FlatIndexMap<K, V> {
    slots: Vec<Option<(K, V)>>, // Power-of-two open-addressed table, kept <= 70% load.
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
    pub(super) fn is_empty(&self) -> bool {
        self.len == 0
    }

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
        // Integer 70% load-factor check avoids floating-point division on insert.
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
        // Integer 70% load-factor check avoids floating-point division on insert.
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
    pub(super) base: Option<Arc<RootNameRows>>, // Frozen base layer (overlay depth is at most 1).
    pub(super) root_count: u32,                 // Total root children across `base` + this layer.
    pub(super) by_name: FlatIndexMap<Arc<str>, Vec<(u32, SymbolHandle)>>, // Full name -> `(root_ordinal, handle)`.
    pub(super) by_leaf: FlatIndexMap<Arc<str>, Vec<(u32, SymbolHandle)>>, // Requirement leaf -> `(root_ordinal, handle)`.
    pub(super) domains: Vec<SymbolHandle>, // Root `Domain` children added in this layer, in root roster order.
    pub(super) domains_by_leaf: Arc<FlatIndexMap<Arc<str>, Vec<SymbolHandle>>>, // Complete root `Domain` children bucketed by leaf.
}

impl RootNameRows {
    pub(super) fn with_capacity(root_count: usize) -> Self {
        Self {
            base: None,
            root_count: 0,
            by_name: FlatIndexMap::with_capacity(root_count),
            by_leaf: FlatIndexMap::default(),
            domains: Vec::new(),
            domains_by_leaf: Arc::default(),
        }
    }

    /// Return a mutable overlay of `current` that keeps any large base map
    /// frozen behind `base: Some(...)` at depth at most 1.
    pub(super) fn make_overlay(current: &mut Arc<Self>, expected_appended: usize) -> &mut Self {
        if current.base.is_none() && current.root_count > 0 {
            let base = Arc::clone(current);
            let root_count = base.root_count;
            let domains_by_leaf = Arc::clone(&base.domains_by_leaf);
            *current = Arc::new(Self {
                base: Some(base),
                root_count,
                by_name: FlatIndexMap::with_capacity(expected_appended),
                by_leaf: FlatIndexMap::default(),
                domains: Vec::new(),
                domains_by_leaf,
            });
            Arc::get_mut(current).expect("fresh root-name overlay has unique owner")
        } else {
            Arc::make_mut(current)
        }
    }

    pub(super) fn interned_name_key(&self, name: &str) -> Option<Arc<str>> {
        self.by_name
            .get_key_value(name)
            .or_else(|| {
                self.base
                    .as_deref()
                    .and_then(|bucket| bucket.by_name.get_key_value(name))
            })
            .map(|(key, _)| Arc::clone(key))
    }

    pub(super) fn interned_leaf_key(&self, leaf: &str) -> Option<Arc<str>> {
        self.by_leaf
            .get_key_value(leaf)
            .or_else(|| {
                self.base
                    .as_deref()
                    .and_then(|bucket| bucket.by_leaf.get_key_value(leaf))
            })
            .map(|(key, _)| Arc::clone(key))
    }

    pub(super) fn by_name_entries<'a>(
        &'a self,
        name: &str,
    ) -> impl Iterator<Item = (u32, SymbolHandle)> + 'a {
        let base_slice = self
            .base
            .as_deref()
            .and_then(|base| base.by_name.get(name))
            .map_or(&[][..], Vec::as_slice);
        let local_slice = self.by_name.get(name).map_or(&[][..], Vec::as_slice);
        base_slice
            .iter()
            .copied()
            .chain(local_slice.iter().copied())
    }

    pub(super) fn domains_iter(&self) -> impl Iterator<Item = SymbolHandle> + '_ {
        let base_slice = self
            .base
            .as_deref()
            .map_or(&[][..], |base| base.domains.as_slice());
        base_slice
            .iter()
            .copied()
            .chain(self.domains.iter().copied())
    }

    pub(super) fn domains_with_leaf(&self, leaf: &str) -> &[SymbolHandle] {
        self.domains_by_leaf.get(leaf).map_or(&[], Vec::as_slice)
    }

    fn visit_layer_matching_name(
        &self,
        name: &str,
        include_leaf: bool,
        visit: &mut impl FnMut(SymbolHandle),
    ) {
        let exact = self.by_name.get(name).map(Vec::as_slice);
        let leaves = if include_leaf {
            self.by_leaf.get(name).map(Vec::as_slice)
        } else {
            None
        };
        match (exact, leaves) {
            (None, None) => {}
            (Some(rows), None) | (None, Some(rows)) => {
                for &(_, symbol) in rows {
                    visit(symbol);
                }
            }
            (Some(exact), Some(leaves)) => {
                let (mut left, mut right) = (0usize, 0usize);
                while left < exact.len() && right < leaves.len() {
                    let (left_pos, left_sym) = exact[left];
                    let (right_pos, right_sym) = leaves[right];
                    match left_pos.cmp(&right_pos) {
                        std::cmp::Ordering::Less => {
                            visit(left_sym);
                            left += 1;
                        }
                        std::cmp::Ordering::Greater => {
                            visit(right_sym);
                            right += 1;
                        }
                        std::cmp::Ordering::Equal => {
                            visit(left_sym);
                            if right_sym != left_sym {
                                visit(right_sym);
                            }
                            left += 1;
                            right += 1;
                        }
                    }
                }
                for &(_, symbol) in &exact[left..] {
                    visit(symbol);
                }
                for &(_, symbol) in &leaves[right..] {
                    visit(symbol);
                }
            }
        }
    }

    pub(super) fn visit_matching_name(
        &self,
        name: &str,
        include_leaf: bool,
        mut visit: impl FnMut(SymbolHandle),
    ) {
        // Base ordinals are strictly smaller than overlay ordinals, so visiting
        // `base` then `self` preserves exact ascending root roster order.
        if let Some(base) = self.base.as_deref() {
            base.visit_layer_matching_name(name, include_leaf, &mut visit);
        }
        self.visit_layer_matching_name(name, include_leaf, &mut visit);
    }
}

// Each module's members in `module_children` order: nested module symbols in
// `module_symbols` order, then root children whose authored file declares that
// module, in root roster order.
#[derive(Clone, Default)]
pub(super) struct ModuleChildRoster {
    pub(super) modules: Vec<((u32, u32), usize, usize)>, // Sorted by `(arena_index, generation)`; names `start..end` in `children`.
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
    pub(super) logical: Box<str>,
    pub(super) short_name: Box<str>,
}

#[derive(Clone, Default)]
pub(super) struct ModulePathIndex {
    pub(super) base: Option<Arc<ModulePathIndex>>,
    pub(super) paths: FlatIndexMap<SymbolHandle, Arc<str>>,
}

impl ModulePathIndex {
    pub(super) fn get(&self, symbol: &SymbolHandle) -> Option<&Arc<str>> {
        self.paths
            .get(symbol)
            .or_else(|| self.base.as_deref().and_then(|base| base.paths.get(symbol)))
    }

    pub(super) fn make_overlay(current: &mut Arc<Self>, expected_appended: usize) -> &mut Self {
        if current.base.is_none() && !current.paths.is_empty() {
            let base = Arc::clone(current);
            *current = Arc::new(Self {
                base: Some(base),
                paths: FlatIndexMap::with_capacity(expected_appended),
            });
            Arc::get_mut(current).expect("fresh module-path overlay has unique owner")
        } else {
            Arc::make_mut(current)
        }
    }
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
    pub(super) base: Option<Arc<ModuleScopeIndex>>,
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
            base: None,
            by_name: FlatIndexMap::with_capacity(entry_count),
            by_path: FlatIndexMap::with_capacity(entry_count),
            domain_leaves: FlatIndexMap::default(),
        }
    }

    pub(super) fn make_overlay(current: &mut Arc<Self>, expected_appended: usize) -> &mut Self {
        if current.base.is_none() && !current.by_name.is_empty() {
            let base = Arc::clone(current);
            *current = Arc::new(Self {
                base: Some(base),
                by_name: FlatIndexMap::with_capacity(expected_appended),
                by_path: FlatIndexMap::with_capacity(expected_appended),
                domain_leaves: FlatIndexMap::default(),
            });
            Arc::get_mut(current).expect("fresh module-scope overlay has unique owner")
        } else {
            Arc::make_mut(current)
        }
    }

    pub(super) fn extend_by_name(&self, name: &str, out: &mut Vec<(u32, SymbolHandle)>) {
        if let Some(base) = self.base.as_deref()
            && let Some(entries) = base.by_name.get(name)
        {
            out.extend_from_slice(entries);
        }
        if let Some(entries) = self.by_name.get(name) {
            out.extend_from_slice(entries);
        }
    }

    pub(super) fn extend_by_path(&self, path: &str, out: &mut Vec<(u32, SymbolHandle)>) {
        if let Some(base) = self.base.as_deref()
            && let Some(entries) = base.by_path.get(path)
        {
            out.extend_from_slice(entries);
        }
        if let Some(entries) = self.by_path.get(path) {
            out.extend_from_slice(entries);
        }
    }

    pub(super) fn extend_domain_leaves(&self, leaf: &str, out: &mut Vec<(u32, SymbolHandle)>) {
        if let Some(base) = self.base.as_deref()
            && let Some(entries) = base.domain_leaves.get(leaf)
        {
            out.extend_from_slice(entries);
        }
        if let Some(entries) = self.domain_leaves.get(leaf) {
            out.extend_from_slice(entries);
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
