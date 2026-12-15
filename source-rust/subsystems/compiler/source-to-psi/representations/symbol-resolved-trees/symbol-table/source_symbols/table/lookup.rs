//! Lexical, top-level, file-import, and source-visibility symbol lookup on
//! `SymbolTable`.

use super::*;

impl SymbolTable {
    /// The owner must be the current declaration or one of its lexical
    /// parents. Compare the full handle at each live row.
    ///
    /// A valid path can visit at most one row per live symbol. A longer
    /// walk must have repeated a parent, so it needs no visited set.
    pub fn has_lexical_inheritance_path(
        &self,
        mut current: SymbolHandle,
        declared_owner: SymbolHandle,
    ) -> bool {
        let nodes = self.symbols.nodes();
        for _ in 0..nodes.len() {
            let Some(symbol) = nodes.try_get(current) else {
                return false;
            };
            if current == declared_owner {
                return true;
            }
            if symbol.parent == current {
                return false;
            }
            current = symbol.parent;
        }
        false
    }

    #[inline]
    pub fn child_handles(&self, parent: SymbolHandle) -> Option<SymbolChildHandles<'_>> {
        if self.get(parent).kind == SymbolKind::Module {
            return Some(SymbolChildHandles {
                contiguous: None,
                supplemental: self.supplemental_children.children(parent),
                namespace: self.module_child_roster().members(parent).iter(),
                table: self.sources.is_some().then_some(self),
            });
        }
        Some(SymbolChildHandles {
            contiguous: Some(self.symbols.child_handles(parent)?),
            supplemental: self.supplemental_children.children(parent),
            namespace: [].iter(),
            table: None,
        })
    }

    /*
        Root-level children of kind `Domain`, in the order `child_handles(root())`
        yields them. Domain selection asks which families an authored spelling
        reaches; reading this roster skips every declaration that cannot be one.
        Like `child_handles`, it applies no source-activation filter.
    */
    pub fn root_domain_children(&self) -> impl Iterator<Item = SymbolHandle> + '_ {
        self.root_name_rows().domains.iter().copied()
    }

    /*
        Root-level children of kind `Domain` whose leaf segment equals `leaf`,
        in root roster order. Reuses the eager root index so domain lookups
        touch only declarations that can match the authored leaf.
    */
    pub fn root_domain_children_with_leaf(&self, leaf: &str) -> &[SymbolHandle] {
        self.root_name_rows()
            .domains_by_leaf
            .get(leaf)
            .map_or(&[], Vec::as_slice)
    }

    /*
        Root-level children whose full name is exactly `name`, in the order
        `child_handles(root())` yields them, probed through the root name
        index rather than a scan of the whole root roster.
    */
    pub fn root_children_named(&self, name: &str) -> impl Iterator<Item = SymbolHandle> + '_ {
        self.root_name_rows()
            .by_name
            .get(name)
            .into_iter()
            .flatten()
            .map(|&(_, symbol)| symbol)
            .filter(|symbol| self.symbol_source_is_selected(*symbol))
    }

    /// The complete nearest lexical declaration cohort, without crossing into
    /// root/module lookup. Locals and invocation arguments are not declarations
    /// in this namespace. An ambiguous inner cohort shadows every outer one.
    pub fn lexical_declaration_candidates(
        &self,
        scope: SymbolHandle,
        name: &str,
        kinds: &[SymbolKind],
    ) -> Vec<SymbolHandle> {
        let mut candidates = Vec::new();
        self.visit_lexical_declarations(scope, name, kinds, |symbol| {
            candidates.push(symbol);
            true
        });
        candidates
    }

    /// A unique/ambiguous answer uses the same cohort without allocating its
    /// complete roster for ordinary single-declaration binding.
    pub fn lexical_declaration_lookup(
        &self,
        scope: SymbolHandle,
        name: &str,
        kinds: &[SymbolKind],
    ) -> SymbolLookup {
        let mut answer = SymbolLookup::NotFound;
        self.visit_lexical_declarations(scope, name, kinds, |symbol| {
            answer = match answer {
                SymbolLookup::NotFound => SymbolLookup::Unique(symbol),
                SymbolLookup::Unique(first) => SymbolLookup::Ambiguous {
                    first,
                    second: symbol,
                },
                ambiguous => ambiguous,
            };
            !matches!(answer, SymbolLookup::Ambiguous { .. })
        });
        answer
    }

    fn visit_lexical_declarations(
        &self,
        mut scope: SymbolHandle,
        name: &str,
        kinds: &[SymbolKind],
        mut visit: impl FnMut(SymbolHandle) -> bool,
    ) {
        for _ in 0..self.symbols.nodes().len() {
            if !self.symbols.nodes().is_valid(scope) || self.get(scope).kind != SymbolKind::Machine
            {
                return;
            }
            let mut found = false;
            for child in self.child_handles(scope).into_iter().flatten() {
                if kinds.contains(&self.get(child).kind)
                    && self.name(child) == name
                    && self.symbol_source_is_selected(child)
                {
                    found = true;
                    if !visit(child) {
                        return;
                    }
                }
            }
            if found {
                return;
            }
            scope = self.get(scope).parent;
        }
    }

    pub fn find_child_by_name(&self, parent: SymbolHandle, name: &str) -> Option<SymbolHandle> {
        if !parent.is_valid() {
            return None;
        }
        if parent == self.root {
            let mut candidates = self.root_children_named(name);
            let first = candidates.next()?;
            if self.get(parent).kind == SymbolKind::Module && candidates.next().is_some() {
                return None;
            }
            return Some(first);
        }

        let mut candidates = self
            .child_handles(parent)?
            .filter(|symbol| self.name(*symbol) == name && self.symbol_source_is_selected(*symbol));
        let first = candidates.next()?;
        if self.get(parent).kind == SymbolKind::Module && candidates.next().is_some() {
            return None;
        }
        Some(first)
    }

    pub fn find_child_by_name_and_kind(
        &self,
        parent: SymbolHandle,
        name: &str,
        kind: SymbolKind,
    ) -> Option<SymbolHandle> {
        if !parent.is_valid() {
            return None;
        }
        if parent == self.root {
            let mut candidates = self
                .root_children_named(name)
                .filter(|symbol| self.get(*symbol).kind == kind);
            let first = candidates.next()?;
            if self.get(parent).kind == SymbolKind::Module && candidates.next().is_some() {
                return None;
            }
            return Some(first);
        }

        let mut candidates = self.child_handles(parent)?.filter(|symbol| {
            self.get(*symbol).kind == kind
                && self.name(*symbol) == name
                && self.symbol_source_is_selected(*symbol)
        });
        let first = candidates.next()?;
        if self.get(parent).kind == SymbolKind::Module && candidates.next().is_some() {
            return None;
        }
        Some(first)
    }

    /*
        Resolve one source-backed top-level reference without turning a
        presentation spelling into global authority.
    */
    pub fn lookup_source_type(&self, name: &str, reference: SourceSpan) -> SymbolLookup {
        let builtin = crate::source_symbols::is_builtin_type_spelling(name);
        let kinds: &[SymbolKind] = if builtin {
            &[SymbolKind::BuiltinType]
        } else {
            &[
                SymbolKind::BuiltinType,
                SymbolKind::Data,
                SymbolKind::TypeAlias,
                SymbolKind::Machine,
                SymbolKind::Trait,
                SymbolKind::MathematicalDefinition,
            ]
        };
        let lookup = self.lookup_top_level_by_name_and_kinds_from_source_matching(
            name,
            kinds,
            reference,
            |symbol| {
                self.get(symbol).kind != SymbolKind::MathematicalDefinition
                    || self.fixed_core_declaration_for_symbol(symbol).is_some()
            },
        );
        let requirement = if !builtin && let Some((owner, member)) = name.rsplit_once("::") {
            // Only the requirements of a visible trait can name callable types.
            // A same-spelled nested machine is executable code, not a type.
            match self.lookup_top_level_by_name_and_kinds_from_source_matching(
                owner,
                &[SymbolKind::Trait],
                reference,
                |_| true,
            ) {
                SymbolLookup::Unique(owner) => SymbolLookup::from_candidates(
                    self.child_handles(owner)
                        .into_iter()
                        .flatten()
                        .filter(|child| {
                            self.get(*child).kind == SymbolKind::State
                                && self.name(*child) == member
                                && self.symbol_source_is_selected(*child)
                        }),
                ),
                other => other,
            }
        } else {
            SymbolLookup::NotFound
        };
        let lookup = match (lookup, requirement) {
            (SymbolLookup::NotFound, found) | (found, SymbolLookup::NotFound) => found,
            (SymbolLookup::Unique(first), SymbolLookup::Unique(second)) if first != second => {
                SymbolLookup::Ambiguous { first, second }
            }
            (_, ambiguous @ SymbolLookup::Ambiguous { .. }) => ambiguous,
            (found, _) => found,
        };
        match lookup {
            SymbolLookup::NotFound if !builtin => self
                .lookup_top_level_by_name_and_kinds_from_source_matching(
                    name,
                    &[SymbolKind::Conformance],
                    reference,
                    |_| true,
                ),
            other => other,
        }
    }

    pub fn find_top_level_by_name_and_kinds_from_source(
        &self,
        name: &str,
        kinds: &[SymbolKind],
        reference: SourceSpan,
    ) -> Option<SymbolHandle> {
        self.find_top_level_by_name_and_kinds_from_source_matching(name, kinds, reference, |_| true)
    }

    /*
        Apply declaration eligibility before source-scoped binding and lookup
        precedence. In particular, a receiver's nominal owner can exclude a
        same-spelled method without hiding another eligible declaration.
    */
    pub fn find_top_level_by_name_and_kinds_from_source_matching(
        &self,
        name: &str,
        kinds: &[SymbolKind],
        reference: SourceSpan,
        matches_candidate: impl FnMut(SymbolHandle) -> bool,
    ) -> Option<SymbolHandle> {
        self.lookup_top_level_by_name_and_kinds_from_source_matching(
            name,
            kinds,
            reference,
            matches_candidate,
        )
        .unique()
    }

    /*
        Retain ambiguity when a caller composes multiple declaration meanings.
        Eligibility still precedes the ordinary source and namespace precedence.
    */
    pub fn lookup_top_level_by_name_and_kinds_from_source_matching(
        &self,
        name: &str,
        kinds: &[SymbolKind],
        reference: SourceSpan,
        matches_candidate: impl FnMut(SymbolHandle) -> bool,
    ) -> SymbolLookup {
        self.lookup_top_level(
            name,
            kinds,
            reference,
            matches_candidate,
            TopLevelSelection::Ordinary,
        )
    }

    /*
        Apply ordinary namespace selection without choosing among declarations
        that require a call signature to distinguish. Flat source forests retain
        the occurrence's package scope, and synthetic references retain the whole
        eligible pool; neither may silently select its first declaration.
    */
    pub fn lookup_signature_free_top_level_from_source_matching(
        &self,
        name: &str,
        kinds: &[SymbolKind],
        reference: SourceSpan,
        matches_candidate: impl FnMut(SymbolHandle) -> bool,
    ) -> SymbolLookup {
        self.lookup_top_level(
            name,
            kinds,
            reference,
            matches_candidate,
            TopLevelSelection::SignatureFree,
        )
    }

    /*
        Root-level children whose full name or leaf name selects `name`,
        in declaration order. The whole-roster filter behind every top-level
        lookup is O(children) per call; bucketing once per table keeps the
        same candidate pool without rescanning.
    */
    fn visit_top_level_children_matching_name(
        &self,
        name: &str,
        include_leaf: bool,
        mut visit: impl FnMut(SymbolHandle),
    ) {
        let index = self.root_name_rows();
        let exact = index.by_name.get(name).map(Vec::as_slice);
        let leaves = if include_leaf {
            index.by_leaf.get(name).map(Vec::as_slice)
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

    /*
        The bindings visible to `reference_source`, in binding order, via the
        per-source index instead of a whole-list scan per lookup. Activation
        is projected once here: lookup and collision consumers cannot recover
        authority from a historical row by forgetting their own filter.
    */
    pub(in crate::source_symbols) fn source_scoped_bindings_for(
        &self,
        reference_source: SourceId,
    ) -> &[SourceScopedTopLevelBinding] {
        const EMPTY: &[SourceScopedTopLevelBinding] = &[];
        self.source_binding_index()
            .by_source
            .get(&reference_source)
            .map_or(EMPTY, |scope| scope.bindings.as_slice())
    }

    /* The root children bucketed by name, maintained eagerly. */
    pub(super) fn root_name_rows(&self) -> &RootNameRows {
        &self.root_names
    }

    pub(super) fn module_child_roster(&self) -> &ModuleChildRoster {
        &self.module_children
    }

    pub(super) fn module_scope_index(&self) -> &ModuleScopeIndex {
        &self.module_scope_index
    }

    pub(super) fn rebuild_root_names(&mut self) {
        let root_count = self
            .child_handles(self.root)
            .map_or(0, |children| children.size_hint().0)
            .max(self.root_names.root_count as usize);
        let mut index = RootNameRows::with_capacity(root_count);
        if let Some(children) = self.child_handles(self.root) {
            for (position, symbol) in children.enumerate() {
                let full_name = self.name(symbol);
                let position = position as u32;
                index.root_count = position + 1;
                super::indices::push_str_entry(&mut index.by_name, full_name, (position, symbol));
                if let Some((_, leaf)) = full_name.rsplit_once("::") {
                    super::indices::push_str_entry(&mut index.by_leaf, leaf, (position, symbol));
                }
                if self.get(symbol).kind == SymbolKind::Domain {
                    index.domains.push(symbol);
                    let domain_leaf = full_name
                        .rsplit_once("::")
                        .map_or(full_name, |(_, leaf)| leaf);
                    if let Some((key, _)) = index
                        .by_leaf
                        .get_key_value(domain_leaf)
                        .or_else(|| index.by_name.get_key_value(domain_leaf))
                    {
                        super::indices::push_arc_entry(&mut index.domains_by_leaf, key, symbol);
                    } else {
                        super::indices::push_str_entry(
                            &mut index.domains_by_leaf,
                            domain_leaf,
                            symbol,
                        );
                    }
                }
            }
        }
        self.root_names = Arc::new(index);
    }

    pub(super) fn rebuild_module_children(&mut self) {
        let nested = self
            .module_symbols
            .iter()
            .map(|(_, module)| (self.get(*module).parent, *module));
        let declared = self
            .child_handles(self.root)
            .into_iter()
            .flatten()
            .map(|symbol| (self.symbol_module(symbol), symbol))
            .filter(|(module, _)| module.is_valid());
        self.module_children = Arc::new(ModuleChildRoster::from_members(nested.chain(declared)));
    }

    pub(super) fn rebuild_module_indexes(&mut self) {
        self.rebuild_module_children();
        let root_count = self
            .child_handles(self.root)
            .map_or(0, |children| children.size_hint().0)
            .max(self.root_names.root_count as usize);
        let total = root_count + self.module_symbols.len();
        let mut paths = super::indices::FlatIndexMap::with_capacity(total);
        for candidate in self
            .child_handles(self.root)
            .into_iter()
            .flatten()
            .chain(self.module_symbols.iter().map(|(_, handle)| *handle))
        {
            let parent = self.namespace_parent(candidate);
            let path = if !parent.is_valid() || parent == self.root {
                let name = self.name(candidate);
                self.root_names
                    .by_name
                    .get_key_value(name)
                    .map(|(key, _)| Arc::clone(key))
                    .unwrap_or_else(|| Arc::<str>::from(name))
            } else {
                Arc::<str>::from(self.display_path(candidate, "::"))
            };
            paths.insert(candidate, path);
        }
        self.module_path_index = Arc::new(ModulePathIndex { paths });

        let mut scope = ModuleScopeIndex::with_capacity(total);
        for (order, candidate) in (0u32..).zip(self.child_handles(self.root).into_iter().flatten())
        {
            self.insert_module_scope_entry(&mut scope, order, candidate);
        }
        for (offset, (_, candidate)) in self.module_symbols.iter().enumerate() {
            let order = MODULE_ORDER_BIT | (offset as u32);
            self.insert_module_scope_entry(&mut scope, order, *candidate);
        }
        self.module_scope_index = Arc::new(scope);
        self.rebuild_binding_source_index();
    }

    pub(super) fn rebuild_all_indexes(&mut self) {
        self.rebuild_root_names();
        self.rebuild_module_indexes();
        self.namespace_indexes_current = true;
    }

    pub(super) fn record_root_children(&mut self, appended: HandleSpan<Symbol>) {
        if appended.is_empty() {
            return;
        }
        let mut rows: Vec<(
            u32,
            SymbolHandle,
            Arc<str>,
            Option<Arc<str>>,
            Arc<str>,
            bool,
        )> = Vec::with_capacity(appended.count() as usize);
        let base = self.root_names.root_count;
        let mut has_module_member = false;
        for (offset, symbol) in appended.handles().enumerate() {
            let order = base + offset as u32;
            let full_name = self.name(symbol);
            let full_name_key = self
                .root_names
                .by_name
                .get_key_value(full_name)
                .map(|(key, _)| Arc::clone(key))
                .unwrap_or_else(|| Arc::<str>::from(full_name));
            let leaf = full_name.rsplit_once("::").map(|(_, leaf)| {
                self.root_names
                    .by_leaf
                    .get_key_value(leaf)
                    .map(|(key, _)| Arc::clone(key))
                    .unwrap_or_else(|| Arc::<str>::from(leaf))
            });
            let parent = self.namespace_parent(symbol);
            let path = if !parent.is_valid() || parent == self.root {
                Arc::clone(&full_name_key)
            } else {
                Arc::<str>::from(self.display_path(symbol, "::"))
            };
            let is_domain = self.get(symbol).kind == SymbolKind::Domain;
            has_module_member |= self.symbol_module(symbol).is_valid();
            rows.push((order, symbol, full_name_key, leaf, path, is_domain));
        }
        {
            let root_names = Arc::make_mut(&mut self.root_names);
            let module_paths = Arc::make_mut(&mut self.module_path_index);
            let module_scope = Arc::make_mut(&mut self.module_scope_index);
            root_names.root_count = base + rows.len() as u32;
            for (order, symbol, full_name, leaf, path, is_domain) in rows {
                super::indices::push_arc_entry(
                    &mut root_names.by_name,
                    &full_name,
                    (order, symbol),
                );
                if let Some(leaf) = &leaf {
                    super::indices::push_arc_entry(&mut root_names.by_leaf, leaf, (order, symbol));
                    if is_domain {
                        super::indices::push_arc_entry(
                            &mut module_scope.domain_leaves,
                            leaf,
                            (order, symbol),
                        );
                    }
                }
                if is_domain {
                    root_names.domains.push(symbol);
                    let domain_leaf_key = leaf.as_ref().unwrap_or(&full_name);
                    super::indices::push_arc_entry(
                        &mut root_names.domains_by_leaf,
                        domain_leaf_key,
                        symbol,
                    );
                }
                module_paths.paths.insert(symbol, Arc::clone(&path));
                super::indices::push_arc_entry(
                    &mut module_scope.by_name,
                    &full_name,
                    (order, symbol),
                );
                super::indices::push_arc_entry(&mut module_scope.by_path, &path, (order, symbol));
            }
        }
        if has_module_member {
            self.rebuild_module_children();
        }
    }

    fn insert_module_scope_entry(
        &self,
        index: &mut ModuleScopeIndex,
        order: u32,
        candidate: SymbolHandle,
    ) {
        let name = self.name(candidate);
        if let Some(entries) = index.by_name.get_mut(name) {
            entries.push((order, candidate));
        } else {
            let key = self
                .root_names
                .by_name
                .get_key_value(name)
                .map(|(key, _)| Arc::clone(key))
                .unwrap_or_else(|| Arc::<str>::from(name));
            index.by_name.insert(key, vec![(order, candidate)]);
        }
        if let Some(path) = self.module_path_index.paths.get(&candidate) {
            super::indices::push_arc_entry(&mut index.by_path, path, (order, candidate));
        } else {
            let path = self.display_path(candidate, "::");
            super::indices::push_str_entry(&mut index.by_path, &path, (order, candidate));
        }
        if self.get(candidate).kind == SymbolKind::Domain
            && let Some((_, leaf)) = name.rsplit_once("::")
        {
            if let Some(entries) = index.domain_leaves.get_mut(leaf) {
                entries.push((order, candidate));
            } else {
                let key = self
                    .root_names
                    .by_leaf
                    .get_key_value(leaf)
                    .map(|(key, _)| Arc::clone(key))
                    .unwrap_or_else(|| Arc::<str>::from(leaf));
                index.domain_leaves.insert(key, vec![(order, candidate)]);
            }
        }
    }

    /*
        Preserve the complete declaration roster after namespace and import
        precedence. Typed call selection consumes this roster; a signature-free
        reference still requires the existing unique/ambiguous lookup verdict.
    */
    pub fn top_level_candidates_from_source(
        &self,
        name: &str,
        kinds: &[SymbolKind],
        reference: SourceSpan,
    ) -> Vec<SymbolHandle> {
        self.lookup_top_level_candidates(
            name,
            kinds,
            reference,
            |_| true,
            TopLevelSelection::SignatureFree,
        )
    }

    fn lookup_top_level(
        &self,
        name: &str,
        kinds: &[SymbolKind],
        reference: SourceSpan,
        matches_candidate: impl FnMut(SymbolHandle) -> bool,
        selection: TopLevelSelection,
    ) -> SymbolLookup {
        SymbolLookup::from_candidates(
            self.lookup_top_level_candidates(name, kinds, reference, matches_candidate, selection)
                .into_iter(),
        )
    }

    /// Retrieve the dependency edge of this file-qualified declaration use.
    pub fn dependency_file_use(
        &self,
        source: SourceId,
        path: &str,
    ) -> Option<(&str, PackageKeyIdentity)> {
        let (alias, _) = path.strip_prefix('|')?.split_once("|::")?;
        let mut candidates = self.source_scoped_bindings_for(source).iter().filter(|binding| {
            matches!(&binding.target, BindingTarget::FileAlias(file) if file.as_ref() == alias)
        });
        let binding = candidates.next()?;
        if candidates.next().is_some() {
            return None;
        }
        binding
            .dependency
            .as_ref()
            .map(|(alias, package)| (alias.as_ref(), *package))
    }

    fn file_alias_source(
        &self,
        reference: SourceId,
        alias: &str,
        product_operand: bool,
    ) -> Option<SourceId> {
        let mut sources = self
            .source_scoped_bindings_for(reference)
            .iter()
            .filter_map(|binding| {
                let name = match (&binding.target, product_operand) {
                    (BindingTarget::ProductFileAlias(name), true)
                    | (BindingTarget::FileAlias(name), false) => name,
                    _ => return None,
                };
                (name.as_ref() == alias).then_some(binding.declaration_source)
            });
        let source = sources.next()?;
        sources.next().is_none().then_some(source)
    }

    /// An explicit alias on a Build operand names only the admitted Product
    /// instance. A missing alias leaves an empty selection in that scope.
    pub fn product_file_selection<'a>(
        &self,
        path: &'a str,
        occurrence: SourceSpan,
    ) -> Option<ImportedProductMember<'a>> {
        let (alias, member) = path.strip_prefix('|')?.split_once("|::")?;
        let is_build = self
            .source_file(occurrence)
            .is_some_and(|file| file.dependency_scope == source_provenance::DependencyScope::Build);
        Some(ImportedProductMember {
            source: self.file_alias_source(occurrence.source_id, alias, is_build),
            member,
        })
    }

    /// Spell a retained declaration through each exact-file alias visible at the reference.
    pub fn file_import_names(
        &self,
        reference: SourceId,
        declaration: SourceId,
        selected: SymbolHandle,
    ) -> impl Iterator<Item = String> + '_ {
        let displayed = self.indexed_display_path(selected);
        let member = self
            .file_member_path(selected, displayed.as_ref())
            .to_owned();
        self.source_scoped_bindings_for(reference)
            .iter()
            .filter_map(move |binding| {
                if let BindingTarget::FileAlias(alias) = &binding.target
                    && binding.declaration_source == declaration
                {
                    Some(format!("|{alias}|::{member}"))
                } else {
                    None
                }
            })
    }

    /// Return a declaration's path within its owning file.
    pub fn file_member_path<'a>(&self, symbol: SymbolHandle, displayed: &'a str) -> &'a str {
        fn strip_namespace<'a>(
            table: &SymbolTable,
            current: SymbolHandle,
            displayed: &'a str,
        ) -> Option<&'a str> {
            let parent = table.namespace_parent(current);
            let rest = if parent.is_valid() && parent != table.root {
                strip_namespace(table, parent, displayed)?.strip_prefix("::")?
            } else {
                displayed
            };
            rest.strip_prefix(table.name(current))
        }

        let module = self.symbol_module(symbol);
        if !module.is_valid() || module == self.root {
            return displayed.strip_prefix("::").unwrap_or(displayed);
        }
        strip_namespace(self, module, displayed)
            .and_then(|name| name.strip_prefix("::"))
            .unwrap_or(displayed)
    }

    fn lookup_top_level_candidates(
        &self,
        name: &str,
        kinds: &[SymbolKind],
        reference: SourceSpan,
        mut matches_candidate: impl FnMut(SymbolHandle) -> bool,
        selection: TopLevelSelection,
    ) -> Vec<SymbolHandle> {
        let reference_is_source_backed = reference.span.start != reference.span.end;
        if reference_is_source_backed
            && self
                .sources
                .as_deref()
                .is_some_and(|sources| !sources.source_is_selected(reference.source_id))
        {
            return Vec::new();
        }
        if let Some((alias, declaration)) = name
            .strip_prefix('|')
            .and_then(|path| path.split_once("|::"))
        {
            let Some(source) = self.file_alias_source(reference.source_id, alias, false) else {
                return Vec::new();
            };
            if !reference_is_source_backed {
                return Vec::new();
            }
            // The kernel supplies the declarations in the installed foundation file.
            // Its alias has already selected one exact source in this scope.
            if kinds.contains(&SymbolKind::MathematicalDefinition)
                && self
                    .sources
                    .as_deref()
                    .and_then(|sources| sources.bundled_core_file(source))
                    == Some(language_core::bundled_files::BundledFile::CoreFoundation)
            {
                return FixedCoreDeclaration::from_foundation_member(declaration)
                    .and_then(|fixed| self.fixed_core_declaration_symbol(fixed))
                    .filter(|symbol| matches_candidate(*symbol))
                    .into_iter()
                    .collect();
            }
            // A cast or qualification already supplies the carrier. Within the
            // selected file its domain may be named by its declared leaf.
            let domain_leaf = kinds.contains(&SymbolKind::Domain) && !declaration.contains("::");
            let mut results = Vec::new();
            self.visit_top_level_children_matching_name(declaration, domain_leaf, |symbol| {
                if self
                    .symbol_provenance_source_span(symbol)
                    .is_some_and(|span| span.source_id == source)
                    && kinds.contains(&self.get(symbol).kind)
                    && (self.name(symbol) == declaration
                        || (domain_leaf && self.get(symbol).kind == SymbolKind::Domain))
                    && self.source_reference_can_see_symbol(reference, symbol)
                    && matches_candidate(symbol)
                {
                    results.push(symbol);
                }
            });
            return results;
        }
        // Only the foundation file exports kernel slots. Their internal labels
        // have no source namespace of their own.
        let mut matches_candidate = |symbol| {
            self.fixed_core_declaration_for_symbol(symbol).is_none() && matches_candidate(symbol)
        };
        if (reference_is_source_backed || selection == TopLevelSelection::Ordinary)
            && let Some(result) = self.find_module_qualified_candidates(
                name,
                kinds,
                reference,
                &mut matches_candidate,
            )
        {
            return result;
        }
        if self.child_handles(self.root).is_none() {
            return Vec::new();
        }
        let has_namespace_context =
            reference_is_source_backed && self.has_namespace_context(reference);
        let mut candidates = Vec::new();
        self.visit_top_level_children_matching_name(name, has_namespace_context, |symbol| {
            if kinds.contains(&self.get(symbol).kind)
                && matches_candidate(symbol)
                && self.source_reference_can_see_symbol(reference, symbol)
            {
                candidates.push(symbol);
            }
        });
        if candidates.is_empty() {
            return candidates;
        }

        if !reference_is_source_backed {
            if selection == TopLevelSelection::SignatureFree {
                return candidates;
            }
            candidates.truncate(1);
            return candidates;
        }

        if let Some(binding) = self
            .source_scoped_bindings_for(reference.source_id)
            .iter()
            .find(|binding| binding.binds_declaration(name))
        {
            candidates.retain(|&symbol| {
                self.name(symbol) == name
                    && self
                        .symbol_source_span(symbol)
                        .is_some_and(|span| span.source_id == binding.declaration_source)
            });
            return candidates;
        }

        if has_namespace_context {
            return self.select_namespace_candidates(&candidates, name, reference);
        }
        if candidates.len() == 1 {
            return candidates;
        }
        if selection == TopLevelSelection::SignatureFree {
            let same_package: Vec<SymbolHandle> = candidates
                .iter()
                .copied()
                .filter(|&symbol| {
                    self.symbol_provenance_source_span(symbol)
                        .is_some_and(|declaration| self.same_source_package(reference, declaration))
                })
                .collect();
            return if same_package.is_empty() {
                candidates
            } else {
                same_package
            };
        }
        let chosen = candidates
            .iter()
            .copied()
            .find(|symbol| {
                self.symbol_source_span(*symbol)
                    .is_some_and(|span| span.source_id == reference.source_id)
            })
            .or_else(|| {
                self.sources.as_deref().and_then(|sources| {
                    candidates.iter().copied().find(|symbol| {
                        self.symbol_source_span(*symbol).is_some_and(|declaration| {
                            sources.same_checked_instance(reference, declaration)
                        })
                    })
                })
            })
            .or_else(|| candidates.first().copied());
        candidates.clear();
        if let Some(chosen) = chosen {
            candidates.push(chosen);
        }
        candidates
    }

    /*
        Resolve either one exact declaration or one source-scoped overloaded
        operator family. The returned operator is only a representative;
        typed consumers must reconstruct and validate the complete same-path
        family before granting it authority.
    */
    pub fn find_top_level_declaration_or_operator_family_from_source(
        &self,
        name: &str,
        kinds: &[SymbolKind],
        reference: SourceSpan,
    ) -> Option<SymbolHandle> {
        if let Some(exact) =
            self.find_top_level_by_name_and_kinds_from_source(name, kinds, reference)
        {
            return Some(exact);
        }
        if reference.span.start == reference.span.end || !kinds.contains(&SymbolKind::Operator) {
            return None;
        }
        let binding = self
            .source_scoped_bindings_for(reference.source_id)
            .iter()
            .find(|binding| binding.binds_declaration(name))?;
        let mut family = self
            .root_name_rows()
            .by_name
            .get(name)?
            .iter()
            .map(|&(_, symbol)| symbol)
            .filter(|symbol| {
                self.get(*symbol).kind == SymbolKind::Operator
                    && self.source_reference_can_see_symbol(reference, *symbol)
                    && self
                        .symbol_source_span(*symbol)
                        .is_some_and(|span| span.source_id == binding.declaration_source)
            });
        let representative = family.next()?;
        family.next().map(|_| representative)
    }

    /*
        Whether two declarations occupy separate source-resolution contexts
        through the activation stratum or an explicit same-name binding.
    */
    pub fn source_scopes_separate(&self, left: SymbolHandle, right: SymbolHandle) -> bool {
        let left = self.authored_origin(left);
        let right = self.authored_origin(right);
        let left_parent = self.get(left).parent;
        let right_parent = self.get(right).parent;
        if left_parent != right_parent
            && (self.get(left_parent).kind == SymbolKind::Machine
                || self.get(right_parent).kind == SymbolKind::Machine)
        {
            return true;
        }
        let (Some(left_span), Some(right_span)) = (
            self.symbol_source_span(left),
            self.symbol_source_span(right),
        ) else {
            return false;
        };
        if left_span.source_id == right_span.source_id {
            return false;
        }
        let Some(sources) = self.sources.as_deref() else {
            return true;
        };
        if !sources.same_package(left_span, right_span)
            && sources.file_at(left_span).is_some()
            && sources.file_at(right_span).is_some()
        {
            return !(self.prelude_exposes_symbol(left_span.source_id, right)
                || self.prelude_exposes_symbol(right_span.source_id, left));
        }
        true
    }

    /*
        Whether a source-backed reference may use this exact declaration under
        checked-purpose and current activation resolution-stratum boundaries.

        Source-free consumers retain their existing behavior. Compiler-generated
        symbols inherit the visibility of their exact authored derivation.
    */
    pub fn source_reference_can_see_symbol(
        &self,
        reference: SourceSpan,
        symbol: SymbolHandle,
    ) -> bool {
        let Some(sources) = self.sources.as_deref() else {
            return true;
        };
        let is_module = self.get(symbol).kind == SymbolKind::Module;
        if !is_module && !self.inherited_symbol_is_selected(symbol) {
            return false;
        }
        let Some(declaration) = self.provenance_source_span(symbol) else {
            return true;
        };
        if is_module {
            return self.module_source_ids(symbol).any(|source| {
                sources.reference_can_see_declaration(
                    reference,
                    SourceSpan::new(source, source_text::Span::default()),
                )
            });
        }
        sources.reference_can_see_declaration(reference, declaration)
    }

    /*
        Current declaration membership; source-free vocabulary remains present.
        Logical modules are present while any selected source contributes to them.
    */
    pub fn symbol_source_is_selected(&self, symbol: SymbolHandle) -> bool {
        let Some(sources) = self.sources.as_deref() else {
            return true;
        };
        if self.get(symbol).kind == SymbolKind::Module {
            return self.provenance_source_span(symbol).is_none()
                || self.module_source_ids(symbol).next().is_some();
        }
        if !self.inherited_symbol_is_selected(symbol) {
            return false;
        }
        let Some(declaration) = self.provenance_source_span(symbol) else {
            return true;
        };
        sources.source_is_selected(declaration.source_id)
    }

    fn inherited_symbol_is_selected(&self, symbol: SymbolHandle) -> bool {
        self.inherited_symbols
            .get(symbol.arena_index() as usize)
            .copied()
            .unwrap_or(true)
    }

    /*
        Whether a source-backed reference may select this declaration as a
        candidate: the declaration is authored in the reference's own source,
        or in a source the reference's file imported. A declaration is never a candidate
        merely because its source was loaded (modules spec, "Import scope and
        exposure"): every target's entry contract joins every compilation, and
        the bundled spellings and names it pulls in must not change the
        resolution of a program that never imported them. Source-free
        references and symbols without authored provenance keep the whole
        program, as `source_reference_can_see_symbol` does.
    */
    pub fn source_reference_may_select_symbol(
        &self,
        reference: SourceSpan,
        symbol: SymbolHandle,
    ) -> bool {
        if !self.source_reference_can_see_symbol(reference, symbol) {
            return false;
        }
        let Some(declaration) = self.provenance_source_span(symbol) else {
            return true;
        };
        declaration.source_id == reference.source_id
            || self
                .source_scoped_bindings_for(reference.source_id)
                .iter()
                .any(|binding| match &binding.target {
                    BindingTarget::PreludeModule(_) => self.binding_exposes_member(binding, symbol),
                    BindingTarget::Declaration(_) => {
                        binding.declaration_source == declaration.source_id
                    }
                    BindingTarget::FileAlias(_) => {
                        binding.declaration_source == declaration.source_id
                    }
                    BindingTarget::ProductFileAlias(_) => false,
                })
    }

    pub fn find_descendant_by_path<'name>(
        &self,
        root: SymbolHandle,
        names: impl IntoIterator<Item = &'name str>,
    ) -> Option<SymbolHandle> {
        if !root.is_valid() {
            return None;
        }

        let mut current = root;

        for name in names {
            current = self.find_child_by_name(current, name)?;
        }

        Some(current)
    }
}
