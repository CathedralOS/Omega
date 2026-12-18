// Construction, append-only extension, source activation, renaming, and
// compiler-generated child insertion on `SymbolTable`.

use super::*;
use std::hash::BuildHasher;

// Above 16 total bindings, switch from linear `contains` to a temporary
// open-addressed `u32` slot table so large loader rosters avoid O(N^2) dedup.
const INLINE_SOURCE_BINDING_DEDUP_LIMIT: usize = 16;

impl SymbolTable {
    pub fn new() -> Self {
        Self::default()
    }

    /*
        Whether this table retains `base` exactly and appends only generated
        declarations with earlier derivation origins. A later frontend may
        adopt this allocation frontier before minting authored body symbols;
        this does not turn generated declarations into authored source roots.
    */
    pub fn is_generated_extension_of(&self, base: &Self) -> bool {
        if self.symbols.len() == base.symbols.len()
            && self.names.len() == base.names.len()
            && self == base
        {
            return true;
        }
        let Self {
            symbols,
            names,
            sources,
            source_scoped_top_level_bindings,
            root,
            supplemental_children,
            module_symbols,
            source_module_index,
            inherited_symbols,
            root_names: _,
            module_children: _,
            binding_source_index: _,
            module_path_index: _,
            module_scope_index: _,
            namespace_indexes_current: _,
        } = self;
        let sources_eq = match (sources, &base.sources) {
            (Some(left), Some(right)) => Arc::ptr_eq(left, right) || left == right,
            (None, None) => true,
            _ => false,
        };
        if symbols.len() < base.symbols.len()
            || names.len() < base.names.len()
            || root != &base.root
            || !sources_eq
            || !(Arc::ptr_eq(
                source_scoped_top_level_bindings,
                &base.source_scoped_top_level_bindings,
            ) || source_scoped_top_level_bindings == &base.source_scoped_top_level_bindings)
            || !module_symbols.eq_shared(&base.module_symbols)
            || !(Arc::ptr_eq(source_module_index, &base.source_module_index)
                || source_module_index == &base.source_module_index)
            || !(Arc::ptr_eq(inherited_symbols, &base.inherited_symbols)
                || inherited_symbols == &base.inherited_symbols)
            || !symbols
                .nodes()
                .iter()
                .take(base.symbols.len())
                .eq(base.symbols.nodes().iter())
            || !names.iter().take(base.names.len()).eq(base.names.iter())
        {
            return false;
        }
        if supplemental_children != &base.supplemental_children {
            for (parent, _) in symbols.nodes().iter() {
                let mut children = supplemental_children.children(parent);
                if base
                    .supplemental_children
                    .children(parent)
                    .any(|retained| children.next() != Some(retained))
                    || children.any(|child| {
                        child.arena_index() as usize <= base.symbols.len()
                            || symbols.get(child).parent != parent
                    })
                {
                    return false;
                }
            }
        }
        for (handle, symbol) in symbols.nodes().iter().skip(base.symbols.len()) {
            let origin = symbol.generated_from;
            if !origin.is_valid()
                || symbol.declaration_owner.is_valid()
                || origin.generation() != handle.generation()
                || origin.arena_index() >= handle.arena_index()
                || symbols.get(origin).kind == SymbolKind::Unknown
                || symbol.kind == SymbolKind::Unknown
                || !names.is_valid(symbol.name)
                || names.get(symbol.name).source_span().is_some()
            {
                return false;
            }
            if symbol.parent.is_valid() {
                if symbol.parent.generation() != handle.generation()
                    || symbol.parent.arena_index() >= handle.arena_index()
                {
                    return false;
                }
                let siblings = symbols.get(symbol.parent).children;
                let in_primary = siblings.start().generation() == handle.generation()
                    && handle
                        .arena_index()
                        .checked_sub(siblings.start().arena_index())
                        .is_some_and(|offset| offset < siblings.count());
                let supplemental_count = supplemental_children
                    .children(symbol.parent)
                    .filter(|&child| child == handle)
                    .count();
                if usize::from(in_primary) + supplemental_count != 1 {
                    return false;
                }
            }
            let Some(mut children) = self.child_handles(handle) else {
                return false;
            };
            if children.any(|child| {
                child.arena_index() <= handle.arena_index() || symbols.get(child).parent != handle
            }) {
                return false;
            }
        }
        true
    }

    /*
        Append an authored child batch without replacing the parent's original
        children or rebinding any existing handle. Lookup visits the original
        declaration children first, then appended batches in insertion order.
        This is also the route for body locals and synthesized state headers.
    */
    pub fn append_children<'name>(
        &mut self,
        parent: SymbolHandle,
        children: impl IntoIterator<Item = (SymbolKind, SymbolNameRef<'name>)>,
    ) -> HandleSpan<Symbol> {
        self.append_children_from(
            parent,
            children
                .into_iter()
                .map(|(kind, name)| (SymbolHandle::invalid(), kind, name)),
        )
    }

    /*
        Append generated locals to an existing lexical scope while preserving
        both its frozen child span and each new child's derivation origin.
    */
    pub fn append_generated_children_from<'name>(
        &mut self,
        parent: SymbolHandle,
        children: impl IntoIterator<Item = (SymbolHandle, SymbolKind, &'name str)>,
    ) -> HandleSpan<Symbol> {
        let children = children.into_iter().collect::<Vec<_>>();
        assert!(
            children.iter().all(|(origin, _, _)| origin.is_valid()
                && self.symbols.get(*origin).kind != SymbolKind::Unknown),
            "compiler-generated symbols require existing derivation origins"
        );
        self.append_children_from(
            parent,
            children
                .into_iter()
                .map(|(origin, kind, name)| (origin, kind, SymbolNameRef::Borrowed(name))),
        )
    }

    pub(super) fn append_children_raw<'name>(
        &mut self,
        parent: SymbolHandle,
        children: impl IntoIterator<Item = (SymbolHandle, SymbolKind, SymbolNameRef<'name>)>,
    ) -> HandleSpan<Symbol> {
        let _ = self.get(parent);
        let mut appended = HandleSpan::empty();
        for (generated_from, kind, name) in children {
            let name = self
                .names
                .insert(name_from_source(name, self.sources.as_deref()));
            let child = self.symbols.insert_supplemental_child(
                parent,
                Symbol {
                    parent,
                    declaration_owner: SymbolHandle::invalid(),
                    children: HandleSpan::empty(),
                    kind,
                    name,
                    generated_from,
                },
            );
            appended.push_contiguous(child);
        }
        if !appended.is_empty() {
            self.supplemental_children.append(parent, appended);
        }
        appended
    }

    fn append_children_from<'name>(
        &mut self,
        parent: SymbolHandle,
        children: impl IntoIterator<Item = (SymbolHandle, SymbolKind, SymbolNameRef<'name>)>,
    ) -> HandleSpan<Symbol> {
        let appended = self.append_children_raw(parent, children);
        if parent == self.root && !appended.is_empty() {
            self.record_root_children(appended);
        }
        appended
    }

    #[inline]
    pub fn get(&self, symbol: SymbolHandle) -> &Symbol {
        self.symbols.get(symbol)
    }

    #[inline]
    pub fn try_get(&self, symbol: SymbolHandle) -> Option<&Symbol> {
        self.symbols.nodes().try_get(symbol)
    }

    /*
        Record the inverse of an owning declaration row. Resolution establishes
        uniqueness before publication; a retained frontier may rejoin the same
        relationship, but another owner cannot replace it.
    */
    pub fn record_declaration_owner(
        &mut self,
        declaration: SymbolHandle,
        owner: SymbolHandle,
    ) -> Result<(), &'static str> {
        if !self.symbols.nodes().is_valid(declaration)
            || !self.symbols.nodes().is_valid(owner)
            || self.get(declaration).kind != SymbolKind::Machine
            || self.get(owner).kind != SymbolKind::Conformance
        {
            return Err("owned realization lost its declaration or enclosing capture scope");
        }
        let previous = self.get(declaration).declaration_owner;
        if previous == owner {
            return Ok(());
        }
        if previous.is_valid() {
            return Err("owned conformance realization has ambiguous enclosing capture scope");
        }
        self.symbols.get_mut(declaration).declaration_owner = owner;
        Ok(())
    }

    /* A discarded synthesized declaration cannot lend its old capture scope. */
    pub fn clear_declaration_owner(&mut self, declaration: SymbolHandle) {
        if self.get(declaration).declaration_owner.is_valid() {
            self.symbols.get_mut(declaration).declaration_owner = SymbolHandle::invalid();
        }
    }

    /*
        Give one symbol a new spelling. Target-family selection promotes the
        realized target's body to the family path and demotes the body it
        replaces to its `<path>::<target>` spelling; handles are unchanged.
        The declaration's source span stays attached to the new spelling, so
        provenance and diagnostics are unchanged.
    */
    pub fn rename(&mut self, symbol: SymbolHandle, name: &str) {
        if self.name(symbol) == name {
            return;
        }
        let name = match self.names.get(self.get(symbol).name).source_span() {
            Some(source_span) => {
                self.names
                    .insert(SymbolName::from_ref(SymbolNameRef::OwnedSource {
                        value: name,
                        source_span,
                    }))
            }
            None => self
                .names
                .insert(SymbolName::from_ref(SymbolNameRef::Borrowed(name))),
        };
        self.symbols.get_mut(symbol).name = name;
        self.rebuild_all_indexes();
    }

    pub fn replace_sources(&mut self, sources: Arc<SourceMap>) {
        self.namespace_indexes_current = false;
        self.sources = Some(sources);
    }

    /*
        Start an append-only extension of an already resolved symbol table.
        Existing symbol handles and child ranges remain unchanged.
    */
    pub fn begin_extension(
        mut self,
        sources: Option<Arc<SourceMap>>,
        additional_source_scoped_top_level_bindings: Vec<SourceScopedTopLevelBinding>,
    ) -> SymbolTableExtension {
        let same_sources = match (&self.sources, &sources) {
            (Some(previous), Some(current)) => Arc::ptr_eq(previous, current),
            (None, None) => true,
            _ => false,
        };
        self.namespace_indexes_current &= same_sources;
        self.sources = sources;
        let bindings_len_before = self.source_scoped_top_level_bindings.len();
        // A resolution pass that re-supplies its loader roster after an
        // earlier pass already bound it must not add a second copy: two equal
        // file-alias rows make every `|alias|::Name` lookup ambiguous.
        if !additional_source_scoped_top_level_bindings.is_empty() {
            let total_possible = self.source_scoped_top_level_bindings.len()
                + additional_source_scoped_top_level_bindings.len();
            if total_possible <= INLINE_SOURCE_BINDING_DEDUP_LIMIT {
                for binding in additional_source_scoped_top_level_bindings {
                    if !self.source_scoped_top_level_bindings.contains(&binding) {
                        Arc::make_mut(&mut self.source_scoped_top_level_bindings).push(binding);
                    }
                }
            } else {
                const EMPTY_BINDING_SLOT: u32 = u32::MAX;
                let encode_slot = |index: usize| -> u32 {
                    u32::try_from(index)
                        .ok()
                        .filter(|&slot| slot != EMPTY_BINDING_SLOT)
                        .expect("source_scoped_top_level_bindings index fits in u32 slot")
                };
                let slot_count = total_possible.saturating_mul(2).next_power_of_two().max(64);
                let mut slots: Vec<u32> = vec![EMPTY_BINDING_SLOT; slot_count];
                let mask = slot_count - 1;
                for (binding_index, existing) in
                    self.source_scoped_top_level_bindings.iter().enumerate()
                {
                    let mut slot_index =
                        (arena::BuildIndexHasher.hash_one(existing) as usize) & mask;
                    let mut already_indexed = false;
                    while slots[slot_index] != EMPTY_BINDING_SLOT {
                        let existing_index = slots[slot_index] as usize;
                        if self.source_scoped_top_level_bindings[existing_index] == *existing {
                            already_indexed = true;
                            break;
                        }
                        slot_index = (slot_index + 1) & mask;
                    }
                    if !already_indexed {
                        slots[slot_index] = encode_slot(binding_index);
                    }
                }
                for binding in additional_source_scoped_top_level_bindings {
                    let mut slot_index =
                        (arena::BuildIndexHasher.hash_one(&binding) as usize) & mask;
                    let mut duplicate = false;
                    while slots[slot_index] != EMPTY_BINDING_SLOT {
                        let existing_index = slots[slot_index] as usize;
                        if self.source_scoped_top_level_bindings[existing_index] == binding {
                            duplicate = true;
                            break;
                        }
                        slot_index = (slot_index + 1) & mask;
                    }
                    if !duplicate {
                        let bindings = Arc::make_mut(&mut self.source_scoped_top_level_bindings);
                        let inserted_index = bindings.len();
                        bindings.push(binding);
                        slots[slot_index] = encode_slot(inserted_index);
                    }
                }
            }
        }
        let bindings_changed = self.source_scoped_top_level_bindings.len() != bindings_len_before;
        SymbolTableExtension {
            table: self,
            appended_roots: Vec::new(),
            bindings_or_sources_changed: !same_sources || bindings_changed,
        }
    }

    /*
        Start a new compilation view over retained declaration coordinates.
        Unlike an extension within one activation, its complete loader-supplied
        loader import roster replaces historical loader bindings, even when both
        endpoints remain selected for unrelated imports. Selected declarations
        retain their own authored imports; backing is not loader authority.
    */
    pub fn begin_source_activation(
        mut self,
        sources: Arc<SourceMap>,
        source_scoped_top_level_bindings: Vec<SourceScopedTopLevelBinding>,
    ) -> Result<SymbolTableExtension, String> {
        if self
            .sources
            .as_deref()
            .is_some_and(|previous| !sources.retains_source_storage(previous))
        {
            return Err(String::from(
                "source activation changed retained source coordinates",
            ));
        }
        // Retained source storage preserves the bytes used by indexed names.
        // A first attachment has no previous storage to compare.
        self.namespace_indexes_current &= self.sources.is_some();
        let mut inherited = vec![false; self.symbols.len() + 1];
        for (handle, symbol) in self.symbols.nodes().iter() {
            inherited[handle.arena_index() as usize] = if symbol.kind == SymbolKind::Module {
                self.symbol_source_is_selected(handle)
                    && self
                        .provenance_source_span(handle)
                        .is_none_or(|span| sources.source_is_selected(span.source_id))
            } else if !self.inherited_symbol_is_selected_raw(handle) {
                false
            } else {
                match self.provenance_source_span(handle) {
                    None => true,
                    Some(span) => {
                        self.sources
                            .as_deref()
                            .is_none_or(|prev| prev.source_is_selected(span.source_id))
                            && sources.source_is_selected(span.source_id)
                    }
                }
            };
        }
        if let Some(previous) = self.sources.as_deref()
            && self
                .source_module_index
                .iter()
                .enumerate()
                .any(|(position, module)| {
                    let source = SourceId(position);
                    module.is_valid()
                        && sources.source_is_selected(source)
                        && !previous.source_is_selected(source)
                })
        {
            self.namespace_indexes_current = false;
            for (position, module) in Arc::make_mut(&mut self.source_module_index)
                .iter_mut()
                .enumerate()
            {
                let source = SourceId(position);
                if sources.source_is_selected(source) && !previous.source_is_selected(source) {
                    *module = SymbolHandle::invalid();
                }
            }
        }
        let authored_imports = self
            .source_scoped_top_level_bindings
            .iter()
            .filter(|binding| {
                matches!(binding.producer, BindingProducer::AuthoredFile { .. })
                    && sources.source_is_selected(binding.reference_source)
            })
            .cloned()
            .collect::<Vec<_>>();
        self.inherited_symbols = Arc::new(inherited);
        self.sources = Some(sources);
        self.source_scoped_top_level_bindings = Arc::new(source_scoped_top_level_bindings);
        for binding in authored_imports {
            if let (BindingProducer::AuthoredFile { root, path }, BindingTarget::FileAlias(alias)) =
                (&binding.producer, &binding.target)
            {
                self.register_source_file_import_raw(
                    binding.reference_source,
                    root.as_deref(),
                    path,
                    alias,
                );
            }
        }
        Ok(SymbolTableExtension {
            table: self,
            appended_roots: Vec::new(),
            bindings_or_sources_changed: true,
        })
    }

    /// Activate a projected base whose selected files match `retained_sources`
    /// onto `current_sources` and `source_scoped_top_level_bindings` in one
    /// pass without invalidating retained namespace indexes.
    pub fn begin_projected_source_activation(
        self,
        retained_sources: Arc<SourceMap>,
        current_sources: Arc<SourceMap>,
        source_scoped_top_level_bindings: Vec<SourceScopedTopLevelBinding>,
    ) -> Result<SymbolTableExtension, String> {
        if self.sources.as_deref().is_none_or(|previous| {
            !previous
                .selected_files()
                .eq(retained_sources.selected_files())
        }) {
            return Err(String::from(
                "projected base activation changed its selected source coordinates",
            ));
        }
        if !current_sources.retains_source_storage(&retained_sources) {
            return Err(String::from(
                "source activation changed retained source coordinates",
            ));
        }
        self.activate_selected_pair(
            &retained_sources,
            current_sources,
            source_scoped_top_level_bindings,
            false,
        )
    }

    /// Activate a retained table narrowed to `retained_sources` and then
    /// extended to `current_sources` in a single pass.
    pub fn begin_two_step_source_activation(
        self,
        retained_sources: Arc<SourceMap>,
        current_sources: Arc<SourceMap>,
        source_scoped_top_level_bindings: Vec<SourceScopedTopLevelBinding>,
    ) -> Result<SymbolTableExtension, String> {
        if self
            .sources
            .as_deref()
            .is_some_and(|previous| !retained_sources.retains_source_storage(previous))
            || !current_sources.retains_source_storage(&retained_sources)
        {
            return Err(String::from(
                "source activation changed retained source coordinates",
            ));
        }
        self.activate_selected_pair(
            &retained_sources,
            current_sources,
            source_scoped_top_level_bindings,
            true,
        )
    }

    fn activate_selected_pair(
        mut self,
        retained_sources: &SourceMap,
        current_sources: Arc<SourceMap>,
        source_scoped_top_level_bindings: Vec<SourceScopedTopLevelBinding>,
        check_first_reselection: bool,
    ) -> Result<SymbolTableExtension, String> {
        self.namespace_indexes_current &= self.sources.is_some();
        let mut inherited = vec![false; self.symbols.len() + 1];
        for (handle, symbol) in self.symbols.nodes().iter() {
            inherited[handle.arena_index() as usize] = if symbol.kind == SymbolKind::Module {
                // `symbol_source_is_selected` never reads `inherited_symbols`
                // for modules, so keep the exact provenance predicate.
                self.provenance_source_span(handle).is_none_or(|span| {
                    retained_sources.source_is_selected(span.source_id)
                        && current_sources.source_is_selected(span.source_id)
                })
            } else if !self.inherited_symbol_is_selected_raw(handle) {
                false
            } else {
                match self.provenance_source_span(handle) {
                    None => true,
                    Some(span) => {
                        self.sources
                            .as_deref()
                            .is_none_or(|prev| prev.source_is_selected(span.source_id))
                            && retained_sources.source_is_selected(span.source_id)
                            && current_sources.source_is_selected(span.source_id)
                    }
                }
            };
        }
        let clears_source = |source: SourceId| -> bool {
            let first_reselected = check_first_reselection
                && self.sources.as_deref().is_some_and(|previous| {
                    retained_sources.source_is_selected(source)
                        && !previous.source_is_selected(source)
                });
            let second_reselected = current_sources.source_is_selected(source)
                && !retained_sources.source_is_selected(source);
            first_reselected || second_reselected
        };
        if self
            .source_module_index
            .iter()
            .enumerate()
            .any(|(position, module)| module.is_valid() && clears_source(SourceId(position)))
        {
            self.namespace_indexes_current = false;
            let clear_flags: Vec<bool> = (0..self.source_module_index.len())
                .map(|position| clears_source(SourceId(position)))
                .collect();
            for (module, clear) in Arc::make_mut(&mut self.source_module_index)
                .iter_mut()
                .zip(clear_flags)
            {
                if clear {
                    *module = SymbolHandle::invalid();
                }
            }
        }
        let authored_imports = self
            .source_scoped_top_level_bindings
            .iter()
            .filter(|binding| {
                matches!(binding.producer, BindingProducer::AuthoredFile { .. })
                    && retained_sources.source_is_selected(binding.reference_source)
                    && current_sources.source_is_selected(binding.reference_source)
            })
            .cloned()
            .collect::<Vec<_>>();
        self.inherited_symbols = Arc::new(inherited);
        self.sources = Some(current_sources);
        self.source_scoped_top_level_bindings = Arc::new(source_scoped_top_level_bindings);
        for binding in authored_imports {
            if let (BindingProducer::AuthoredFile { root, path }, BindingTarget::FileAlias(alias)) =
                (&binding.producer, &binding.target)
            {
                self.register_source_file_import_raw(
                    binding.reference_source,
                    root.as_deref(),
                    path,
                    alias,
                );
            }
        }
        Ok(SymbolTableExtension {
            table: self,
            appended_roots: Vec::new(),
            bindings_or_sources_changed: true,
        })
    }

    #[inline]
    fn inherited_symbol_is_selected_raw(&self, symbol: SymbolHandle) -> bool {
        self.inherited_symbols
            .get(symbol.arena_index() as usize)
            .copied()
            .unwrap_or(true)
    }

    /*
        Mint a compiler-generated root declaration after symbol resolution.
        The generated name is owned by the table and authored symbol handles
        remain unchanged. Children must be installed once, as one batch, via
        [`Self::insert_generated_children`].
    */
    pub fn insert_generated_root_from(
        &mut self,
        generated_from: SymbolHandle,
        kind: SymbolKind,
        name: &str,
    ) -> SymbolHandle {
        assert!(
            generated_from.is_valid()
                && self.symbols.get(generated_from).kind != SymbolKind::Unknown,
            "compiler-generated symbols require one existing derivation origin"
        );
        let name = self
            .names
            .insert(SymbolName::from_ref(SymbolNameRef::Borrowed(name)));
        self.symbols.insert_root(Symbol {
            parent: SymbolHandle::invalid(),
            declaration_owner: SymbolHandle::invalid(),
            children: HandleSpan::empty(),
            kind,
            name,
            generated_from,
        })
    }

    /*
        Mint the complete child range of a freshly generated symbol. Keeping
        the batch contiguous preserves the hierarchy arena's compact child-span
        representation without allowing late mutation of authored parents.
    */
    pub fn insert_generated_children<'name>(
        &mut self,
        parent: SymbolHandle,
        children: impl IntoIterator<Item = (SymbolKind, &'name str)>,
    ) -> HandleSpan<Symbol> {
        self.insert_generated_children_from(
            parent,
            children
                .into_iter()
                .map(|(kind, name)| (parent, kind, name)),
        )
    }

    /*
        Mint one contiguous child range while retaining each child's exact
        existing derivation origin. Lexical parentage still belongs to `parent`;
        specialization provenance belongs to the corresponding source child.
    */
    pub fn insert_generated_children_from<'name>(
        &mut self,
        parent: SymbolHandle,
        children: impl IntoIterator<Item = (SymbolHandle, SymbolKind, &'name str)>,
    ) -> HandleSpan<Symbol> {
        let children = children.into_iter().collect::<Vec<_>>();
        assert!(
            children.iter().all(|(origin, _, _)| origin.is_valid()
                && self.symbols.get(*origin).kind != SymbolKind::Unknown),
            "compiler-generated symbols require existing derivation origins"
        );
        let names = &mut self.names;
        let span = self.symbols.insert_children(
            parent,
            children
                .into_iter()
                .map(|(generated_from, kind, name)| Symbol {
                    parent,
                    declaration_owner: SymbolHandle::invalid(),
                    children: HandleSpan::empty(),
                    kind,
                    name: names.insert(SymbolName::from_ref(SymbolNameRef::Borrowed(name))),
                    generated_from,
                }),
        );
        if parent == self.root && !span.is_empty() {
            self.rebuild_all_indexes();
        }
        span
    }

    #[inline]
    pub fn name(&self, symbol: SymbolHandle) -> &str {
        let symbol = self.get(symbol);

        {
            let name = self.names.get(symbol.name);
            name.spelling().unwrap_or_else(|| {
                name.source_span()
                    .and_then(|span| self.sources.as_deref().map(|sources| sources.text_at(span)))
                    .unwrap_or("")
            })
        }
    }

    #[inline]
    pub fn root(&self) -> SymbolHandle {
        self.root
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn begin_extension_deduplicates_large_binding_rosters_preserving_order() {
        let existing = (0usize..20)
            .map(|binding_index| {
                SourceScopedTopLevelBinding::file_import(
                    SourceId(0),
                    SourceId(binding_index + 1),
                    format!("alias_{binding_index}"),
                )
            })
            .collect::<Vec<_>>();
        let builder = SymbolTableBuilder::with_sources_and_top_level_bindings(None, existing);
        let table = builder.finish();

        let mut incoming = Vec::new();
        for binding_index in 0usize..25 {
            let binding = SourceScopedTopLevelBinding::file_import(
                SourceId(0),
                SourceId(binding_index + 1),
                format!("alias_{binding_index}"),
            );
            incoming.push(binding.clone());
            // Repeat incoming entries to ensure intra-batch duplicates are also dropped.
            if binding_index >= 18 {
                incoming.push(binding);
            }
        }

        let extended = table.begin_extension(None, incoming).finish();
        assert_eq!(extended.source_scoped_top_level_bindings.len(), 25);
        for binding_index in 0usize..25 {
            assert_eq!(
                extended.source_scoped_top_level_bindings[binding_index],
                SourceScopedTopLevelBinding::file_import(
                    SourceId(0),
                    SourceId(binding_index + 1),
                    format!("alias_{binding_index}"),
                )
            );
        }
    }
}
