/*
    Static declaration owners keep their source identities. The Build prelude
    supplies its admitted namespaces directly. Authored file aliases select
    members of their exact source through the file-qualified lookup.
*/

use std::sync::Arc;

use arena::HandleSpan;
use source_text::{SourceId, SourceSpan};

use super::indices::{BindingSourceIndex, PreparedModuleImport, SourceLookupScope};
use super::name_from_source;
use super::{SourceScopedTopLevelBinding, SymbolLookup, SymbolTable};
use crate::source_symbols::{Symbol, SymbolHandle, SymbolKind, SymbolNameRef};

impl SourceScopedTopLevelBinding {
    /// Supply an admitted Build protocol namespace to this stage.
    pub fn prelude_module(
        reference_source: SourceId,
        declaration_source: SourceId,
        namespace: &str,
    ) -> Self {
        Self {
            reference_source,
            declaration_source,
            target: super::BindingTarget::PreludeModule(Arc::from(namespace)),
            producer: super::BindingProducer::Loader,
            dependency: None,
        }
    }
}

impl SymbolTable {
    /// File aliases available for source lookup diagnostics.
    pub fn source_file_aliases(&self, source: SourceId) -> impl Iterator<Item = &str> {
        self.source_scoped_bindings_for(source)
            .iter()
            .filter_map(|binding| match &binding.target {
                super::BindingTarget::FileAlias(alias) => Some(alias.as_ref()),
                _ => None,
            })
    }

    /// Designated product-file aliases bound by the loader for Build sources.
    pub fn product_file_aliases(&self, source: SourceId) -> impl Iterator<Item = (&str, SourceId)> {
        self.source_scoped_bindings_for(source)
            .iter()
            .filter_map(|binding| match &binding.target {
                super::BindingTarget::ProductFileAlias(alias) => {
                    Some((alias.as_ref(), binding.declaration_source))
                }
                _ => None,
            })
    }

    /// Compiler-supplied namespace paths visible in a Build source.
    pub fn prelude_module_paths(&self, source: SourceId) -> impl Iterator<Item = &str> {
        self.source_scoped_bindings_for(source)
            .iter()
            .filter_map(SourceScopedTopLevelBinding::prelude_namespace)
    }

    /*
        Publish the logical namespace of one source without relocating any
        existing declaration or builtin slot in the symbol hierarchy.
    */
    pub fn register_source_module<'name>(
        &mut self,
        source: SourceId,
        members: impl IntoIterator<Item = (&'name str, SourceSpan)>,
    ) -> Result<(), &'static str> {
        self.register_source_module_raw(source, members)?;
        self.rebuild_module_indexes();
        Ok(())
    }

    pub fn register_source_modules<'name, M>(
        &mut self,
        modules: impl IntoIterator<Item = (SourceId, M)>,
    ) -> Result<(), &'static str>
    where
        M: IntoIterator<Item = (&'name str, SourceSpan)>,
    {
        let mut changed = false;
        for (source, members) in modules {
            self.register_source_module_raw(source, members)
                .inspect_err(|_| {
                    // An earlier row in this batch may already have installed a module.
                    self.namespace_indexes_current &= !changed;
                })?;
            changed = true;
        }
        if changed {
            self.rebuild_module_indexes();
        }
        Ok(())
    }

    fn register_source_module_raw<'name>(
        &mut self,
        source: SourceId,
        members: impl IntoIterator<Item = (&'name str, SourceSpan)>,
    ) -> Result<(), &'static str> {
        if self.source_module(source).is_valid() {
            return Err("a source file may declare only one module");
        }
        let mut parent = self.root;
        for (name, span) in members {
            let existing = self
                .module_symbols
                .iter()
                .map(|(_, handle)| *handle)
                .find(|handle| {
                    self.get(*handle).parent == parent
                        && self.name(*handle) == name
                        && self
                            .symbol_provenance_source_span(*handle)
                            .is_some_and(|previous| self.same_source_package(previous, span))
                });
            parent = if let Some(existing) = existing {
                existing
            } else {
                let symbol_name = self.names.insert(name_from_source(
                    SymbolNameRef::OwnedSource {
                        value: name,
                        source_span: span,
                    },
                    self.sources.as_deref(),
                ));
                let handle = self.symbols.insert_supplemental_child(
                    parent,
                    Symbol {
                        parent,
                        declaration_owner: SymbolHandle::invalid(),
                        children: HandleSpan::empty(),
                        kind: SymbolKind::Module,
                        name: symbol_name,
                        generated_from: SymbolHandle::invalid(),
                    },
                );
                self.module_symbols.insert(handle);
                handle
            };
        }
        if parent == self.root {
            return Err("module declaration requires a nonempty logical path");
        }
        if source.0 >= self.source_module_index.len() {
            Arc::make_mut(&mut self.source_module_index)
                .resize(source.0 + 1, SymbolHandle::invalid());
        }
        Arc::make_mut(&mut self.source_module_index)[source.0] = parent;
        Ok(())
    }

    /*
        Bind `use path.omg as alias;` for syntax-only callers, against the
        sources this table was given (`wiki/spec/language/modules.md`,
        "Names and imports"). An unrooted path names a file of the
        importer's own package, `{omega}/language/core/...` a toolchain
        Core file, and `{dep}/...` a file of the package the importer's
        direct dependency `dep` names. The importer's own dependency scope
        breaks a tie between instances of one file. A compiler-loaded alias
        already carries exact custody and takes precedence. A path that
        selects no one file binds nothing, so its uses stay unresolved.
    */
    pub fn register_source_file_import(
        &mut self,
        reference_source: SourceId,
        root: Option<&str>,
        path: &str,
        alias: &str,
    ) {
        if let Some(binding) =
            self.register_source_file_import_raw(reference_source, root, path, alias)
            && self.source_binding_is_selected(&binding)
        {
            Arc::make_mut(&mut self.binding_source_index)
                .by_source
                .entry(binding.reference_source)
                .or_default()
                .bindings
                .push(binding);
        }
    }

    pub(super) fn register_source_file_import_raw(
        &mut self,
        reference_source: SourceId,
        root: Option<&str>,
        path: &str,
        alias: &str,
    ) -> Option<SourceScopedTopLevelBinding> {
        enum Owner {
            Package,
            Core,
            Dependency(source_provenance::PackageKeyIdentity),
        }
        if self.source_scoped_top_level_bindings.iter().any(|binding| {
            binding.reference_source == reference_source
                && matches!(&binding.target, super::BindingTarget::FileAlias(bound) if bound.as_ref() == alias)
        }) {
            return None;
        }
        let sources = self.sources.as_deref()?;
        let importer = sources.get(reference_source)?;
        let (owner, relative) = match root {
            None => (Owner::Package, path),
            Some("omega") => (Owner::Core, path.strip_prefix("language/core/")?),
            Some(dependency) => {
                let target = importer.package_identity.and_then(|requester| {
                    sources.product_dependency_target(requester, dependency)
                })?;
                (Owner::Dependency(target), path)
            }
        };
        // `None` = 0 matches, `Some(Some(id))` = 1 match, `Some(None)` = 2+ matches.
        let mut any_match: Option<Option<SourceId>> = None;
        let mut same_scope: Option<Option<SourceId>> = None;
        for file in sources.selected_files() {
            let owned = match owner {
                Owner::Package => {
                    file.package_root == importer.package_root
                        && file.package_identity == importer.package_identity
                }
                Owner::Core => {
                    file.origin == source_admission::SourceOrigin::Toolchain
                        && file.path != file.package_root
                }
                Owner::Dependency(target) => file.package_identity == Some(target),
            };
            if !owned
                || !sources
                    .logical_filename(file.source_id)
                    .is_some_and(|name| name.is_ok_and(|name| name == relative))
            {
                continue;
            }
            any_match = match any_match {
                None => Some(Some(file.source_id)),
                Some(_) => Some(None),
            };
            if file.dependency_scope == importer.dependency_scope {
                same_scope = match same_scope {
                    None => Some(Some(file.source_id)),
                    Some(_) => Some(None),
                };
            }
        }
        let target = match (same_scope, any_match) {
            (Some(Some(source_id)), _) | (None, Some(Some(source_id))) => source_id,
            _ => return None,
        };
        let mut binding = SourceScopedTopLevelBinding::file_import(reference_source, target, alias);
        binding.producer = super::BindingProducer::AuthoredFile {
            root: root.map(Arc::from),
            path: Arc::from(path),
        };
        Arc::make_mut(&mut self.source_scoped_top_level_bindings).push(binding.clone());
        Some(binding)
    }

    /// Find the declaration named by a supplied Build namespace.
    pub fn prelude_module_target(
        &self,
        reference_source: SourceId,
        path: &str,
    ) -> Option<SymbolHandle> {
        for binding in self.source_scoped_bindings_for(reference_source) {
            let Some(import) = binding.prelude_namespace() else {
                continue;
            };
            if import != path {
                continue;
            }
            if !self.source_module(binding.declaration_source).is_valid() {
                return None;
            }
            let candidates = self
                .module_scope_index()
                .by_path
                .get(import)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            return unique(
                candidates
                    .iter()
                    .map(|&(_, candidate)| candidate)
                    .filter(|candidate| self.import_owner_matches(binding, *candidate)),
            );
        }
        None
    }

    pub fn source_module(&self, source: SourceId) -> SymbolHandle {
        self.source_module_index
            .get(source.0)
            .copied()
            .unwrap_or_else(SymbolHandle::invalid)
    }

    pub(super) fn source_binding_is_selected(&self, binding: &SourceScopedTopLevelBinding) -> bool {
        match self.sources.as_deref() {
            Some(sources) => {
                sources.source_is_selected(binding.reference_source)
                    && sources.source_is_selected(binding.declaration_source)
            }
            None => true,
        }
    }

    /*
        Selected files contributing to this namespace or any nested namespace.
        The module's original spelling owner is not its activation membership.
    */
    pub(super) fn module_source_ids(
        &self,
        module: SymbolHandle,
    ) -> impl Iterator<Item = SourceId> + '_ {
        self.source_module_index
            .iter()
            .enumerate()
            .filter_map(move |(position, leaf)| {
                let source = SourceId(position);
                if self
                    .sources
                    .as_deref()
                    .is_some_and(|sources| !sources.source_is_selected(source))
                {
                    return None;
                }
                let mut ancestor = *leaf;
                while ancestor.is_valid() {
                    if ancestor == module {
                        return Some(source);
                    }
                    ancestor = self.get(ancestor).parent;
                }
                None
            })
    }

    /// Resolve a domain in the importing file or against the carrier named at the use.
    pub fn domain_name_reaches(
        &self,
        domain: SymbolHandle,
        authored: &str,
        reference: SourceSpan,
    ) -> bool {
        if authored.starts_with('|') {
            return self
                .top_level_candidates_from_source(authored, &[SymbolKind::Domain], reference)
                .contains(&domain);
        }
        if !domain.is_valid() || domain == self.root {
            return false;
        }
        // Every non-file-alias branch below matches either the full display
        // path, a refinement suffix, `same_semantic_name`, or a carrier-qualified
        // leaf, all of which require equal leaf segments. Rejecting non-matching
        // leaves here avoids `indexed_display_path` and visibility work on misses.
        let domain_name = self.name(domain);
        let domain_leaf = domain_name
            .rsplit_once("::")
            .map_or(domain_name, |(_, leaf)| leaf);
        let authored_leaf = authored
            .rsplit_once("::")
            .map_or(authored, |(_, leaf)| leaf);
        if domain_leaf != authored_leaf {
            return false;
        }
        let qualified = self.indexed_display_path(domain);
        if qualified.as_ref() == authored {
            return if authored.contains("::") {
                self.find_top_level_by_name_and_kinds_from_source(
                    authored,
                    &[SymbolKind::Domain],
                    reference,
                ) == Some(domain)
            } else {
                self.source_domain_is_exposed(reference, domain)
            };
        }
        if self.exposed_refinement_path(domain, authored, reference) {
            return true;
        }
        let domain_source = self
            .symbol_provenance_source_span(domain)
            .map(|span| span.source_id);
        let domain_module = domain_source
            .map(|source| self.source_module(source))
            .unwrap_or_else(SymbolHandle::invalid);
        if !domain_name.contains("::")
            && let Some((carrier, leaf)) = authored.rsplit_once("::")
        {
            if leaf != domain_name {
                return false;
            }
            let carrier_symbol = self.find_top_level_by_name_and_kinds_from_source(
                carrier,
                &[
                    SymbolKind::BuiltinType,
                    SymbolKind::Data,
                    SymbolKind::Machine,
                    SymbolKind::Trait,
                ],
                reference,
            );
            let Some(carrier_symbol) = carrier_symbol else {
                return false;
            };
            if self.get(carrier_symbol).kind != SymbolKind::BuiltinType {
                let carrier_source = self
                    .symbol_provenance_source_span(carrier_symbol)
                    .map(|span| span.source_id);
                if domain_source.is_none() || domain_source != carrier_source {
                    return false;
                }
            }
        }
        if !domain_module.is_valid() {
            return same_semantic_name(domain_name, authored)
                && self.source_domain_is_exposed(reference, domain);
        }
        if reference.span.start == reference.span.end {
            return false;
        }
        if self.source_module(reference.source_id) == domain_module {
            return same_semantic_name(domain_name, authored);
        }
        if !authored.contains("::") {
            return same_semantic_name(domain_name, authored)
                && self.source_domain_is_exposed(reference, domain);
        }
        self.carrier_qualified_domain_reaches(domain, authored, reference)
    }

    /// A carrier-relative refinement keeps the complete chain of parent
    /// names: `Positive::Small` abbreviates `i32::Positive::Small`.
    fn exposed_refinement_path(
        &self,
        domain: SymbolHandle,
        authored: &str,
        reference: SourceSpan,
    ) -> bool {
        authored.contains("::")
            && self
                .name(domain)
                .split_once("::")
                .is_some_and(|(_, members)| members == authored)
            && reference.span.start != reference.span.end
            && self.source_domain_is_exposed(reference, domain)
    }

    /*
        Whether a carrier-qualified spelling (`Carrier::Leaf`) selects an
        exposed module-owned domain. The authored carrier must resolve to the
        same exact carrier the declaring source attached the domain to -- a
        caller's same-spelled type cannot redirect the attachment -- and an
        import must expose the domain: either a narrow import of the exact
        declaration or a broad import of its declaring module, which exposes
        only the domains that module directly declares.
    */
    pub fn carrier_qualified_domain_reaches(
        &self,
        domain: SymbolHandle,
        authored: &str,
        reference: SourceSpan,
    ) -> bool {
        if reference.span.start == reference.span.end {
            return false;
        }
        if self.exposed_refinement_path(domain, authored, reference) {
            return true;
        }
        let Some((declared_carrier, declared_leaf)) = self.name(domain).rsplit_once("::") else {
            return false;
        };
        let Some((authored_carrier, authored_leaf)) = authored.rsplit_once("::") else {
            return false;
        };
        if authored_leaf != declared_leaf {
            return false;
        }
        const CARRIER_KINDS: [SymbolKind; 4] = [
            SymbolKind::BuiltinType,
            SymbolKind::Data,
            SymbolKind::Machine,
            SymbolKind::Trait,
        ];
        let Some(authored_carrier_symbol) = self.find_top_level_by_name_and_kinds_from_source(
            authored_carrier,
            &CARRIER_KINDS,
            reference,
        ) else {
            return false;
        };
        let declared_carrier_symbol = self.symbol_provenance_source_span(domain).and_then(|span| {
            self.find_top_level_by_name_and_kinds_from_source(
                declared_carrier,
                &CARRIER_KINDS,
                span,
            )
        });
        if authored_carrier_symbol != declared_carrier_symbol.unwrap_or_else(SymbolHandle::invalid)
        {
            return false;
        }
        self.source_domain_is_exposed(reference, domain)
    }

    /// Whether a compiler-supplied prelude binding exposes this declaration.
    pub(super) fn prelude_exposes_symbol(&self, reference: SourceId, symbol: SymbolHandle) -> bool {
        let Some(declaration) = self.symbol_source_span(symbol) else {
            return false;
        };
        self.source_scoped_bindings_for(reference)
            .iter()
            .any(|binding| {
                let Some(import) = binding.prelude_namespace() else {
                    return false;
                };
                (self.import_owner_matches(binding, symbol)
                    && self.indexed_display_path(symbol) == import)
                    || (!self.source_module(declaration.source_id).is_valid()
                        && (binding.declaration_source == declaration.source_id))
            })
    }

    /*
        Loading a package unit does not expose its domains. This shared
        predicate follows the importing file's exact selection: a domain,
        its declaring module, or the module-less package root. Visibility
        and the attached carrier's authority remain checked at the use site.
    */
    pub fn prelude_module_exposes_domain(
        &self,
        reference: SourceSpan,
        path: &str,
        domain: SymbolHandle,
    ) -> bool {
        self.get(domain).kind == SymbolKind::Domain
            && self.source_reference_can_see_symbol(reference, domain)
            && self
                .source_scoped_bindings_for(reference.source_id)
                .iter()
                .any(|binding| {
                    binding
                        .prelude_namespace()
                        .is_some_and(|import| import == path)
                        && self.binding_exposes_member(binding, domain)
                })
    }

    pub fn source_domain_is_exposed(&self, reference: SourceSpan, domain: SymbolHandle) -> bool {
        if !self.source_reference_can_see_symbol(reference, domain) {
            return false;
        }
        let domain_source = self
            .symbol_provenance_source_span(domain)
            .map(|span| span.source_id);
        let local = domain_source == Some(reference.source_id);
        let module = domain_source
            .map(|source| self.source_module(source))
            .unwrap_or_else(SymbolHandle::invalid);
        local
            || (!module.is_valid() && self.is_ambient_toolchain_symbol(domain))
            || (self.get(domain).kind == SymbolKind::Domain
                && self
                    .source_scoped_bindings_for(reference.source_id)
                    .iter()
                    .any(|binding| self.binding_exposes_member(binding, domain)))
    }

    pub(super) fn binding_exposes_member(
        &self,
        binding: &SourceScopedTopLevelBinding,
        symbol: SymbolHandle,
    ) -> bool {
        let Some(import) = binding.prelude_namespace() else {
            return false;
        };
        if !self.import_owner_matches(binding, symbol) {
            return false;
        }
        let module = self.source_module(binding.declaration_source);
        if !module.is_valid() {
            return true;
        }
        if self.indexed_display_path(symbol) == import {
            return true;
        }
        let symbol_module = self.symbol_module(symbol);
        symbol_module.is_valid() && self.indexed_display_path(symbol_module) == import
    }

    pub fn symbol_module(&self, symbol: SymbolHandle) -> SymbolHandle {
        self.symbol_provenance_source_span(symbol)
            .map(|span| self.source_module(span.source_id))
            .unwrap_or_else(SymbolHandle::invalid)
    }

    /*
        Semantic path ownership includes the authored module while physical
        declaration storage preserves its original root child range.
    */
    pub fn namespace_parent(&self, symbol: SymbolHandle) -> SymbolHandle {
        let parent = self.get(symbol).parent;
        if (parent == self.root || !parent.is_valid())
            && self.get(symbol).kind != SymbolKind::Module
        {
            let module = self.symbol_module(symbol);
            if module.is_valid() {
                return module;
            }
        }
        parent
    }

    /*
        Nested module symbols, then the root children declared in this
        module's files, read from the root name index rather than a scan
        of every root child per lookup. Source selection applies here
        because activation does not rebuild that index.
    */
    #[cfg(test)]
    pub(super) fn module_children(&self, module: SymbolHandle) -> Vec<SymbolHandle> {
        self.module_child_roster()
            .members(module)
            .iter()
            .copied()
            .filter(|symbol| self.symbol_source_is_selected(*symbol))
            .collect()
    }

    /*
        Materialize the selected import environment once for this table frontier.
        It owns no authority: all candidate-specific admission remains below.
    */
    pub(super) fn source_binding_index(&self) -> &BindingSourceIndex {
        &self.binding_source_index
    }

    pub(super) fn rebuild_binding_source_index(&mut self) {
        let mut index = BindingSourceIndex {
            has_selected_module: self
                .module_symbols
                .iter()
                .any(|(_, symbol)| self.symbol_source_is_selected(*symbol)),
            ..Default::default()
        };
        for binding in self.source_scoped_top_level_bindings.iter() {
            if !self.source_binding_is_selected(binding) {
                continue;
            }
            let scope = index.by_source.entry(binding.reference_source).or_default();
            if let Some(import) = binding.prelude_namespace() {
                let logical = import.to_owned();
                let module = self.source_module(binding.declaration_source);
                let module_leaf = (module.is_valid()
                    && self.indexed_display_path(module) == logical.as_str())
                .then(|| self.name(module).to_string());
                scope.has_exact_import = true;
                scope.imports.push(PreparedModuleImport {
                    binding_position: scope.bindings.len(),
                    logical,
                    module_leaf,
                });
            }
            scope.bindings.push(binding.clone());
        }
        self.binding_source_index = Arc::new(index);
    }

    fn source_lookup_scope(&self, reference_source: SourceId) -> &SourceLookupScope {
        static EMPTY: SourceLookupScope = SourceLookupScope {
            bindings: Vec::new(),
            imports: Vec::new(),
            has_exact_import: false,
        };
        self.source_binding_index()
            .by_source
            .get(&reference_source)
            .unwrap_or(&EMPTY)
    }

    pub(super) fn has_namespace_context(&self, reference: SourceSpan) -> bool {
        self.source_file(reference).is_some()
            || self.source_binding_index().has_selected_module
            || self
                .source_lookup_scope(reference.source_id)
                .has_exact_import
    }

    pub(super) fn select_namespace_candidates(
        &self,
        candidates: &[SymbolHandle],
        name: &str,
        reference: SourceSpan,
    ) -> Vec<SymbolHandle> {
        if candidates.is_empty() {
            return Vec::new();
        }
        let mut local = Vec::new();
        let mut local_domains = false;
        for &candidate in candidates {
            if self.name(candidate) == name
                && self
                    .symbol_provenance_source_span(candidate)
                    .is_some_and(|span| span.source_id == reference.source_id)
            {
                local_domains |= self.get(candidate).kind == SymbolKind::Domain;
                local.push(candidate);
            }
        }
        /*
            A module's own declaration outranks an import, except for
            domains: distinct visible domains competing for one spelling
            reject, and declaring one in this module wins nothing
            (`wiki/spec/language/modules.md#resolution`). Both stay
            candidates so the lookup reports the ambiguity.
        */
        if !local.is_empty() && !local_domains {
            return local;
        }
        let source_scope = self.source_lookup_scope(reference.source_id);
        let imported = if source_scope.imports.is_empty() {
            Vec::new()
        } else {
            candidates
                .iter()
                .copied()
                .filter(|&candidate| {
                    source_scope.imports.iter().any(|scope| {
                        let binding = &source_scope.bindings[scope.binding_position];
                        let logical = &scope.logical;
                        if !self.import_owner_matches(binding, candidate) {
                            return false;
                        }
                        self.indexed_display_path(candidate) == logical.as_str()
                            || (self.name(candidate) == name
                                && !self.source_module(binding.declaration_source).is_valid()
                                && self.symbol_provenance_source_span(candidate).is_some_and(
                                    |span| binding.declaration_source == span.source_id,
                                ))
                    })
                })
                .collect::<Vec<_>>()
        };
        if local_domains {
            for candidate in imported {
                if self.get(candidate).kind == SymbolKind::Domain && !local.contains(&candidate) {
                    local.push(candidate);
                }
            }
            return local;
        }
        if !imported.is_empty() {
            return imported;
        }
        candidates
            .iter()
            .copied()
            .filter(|&candidate| {
                self.name(candidate) == name
                    && !self.symbol_module(candidate).is_valid()
                    && self.is_ambient_toolchain_symbol(candidate)
            })
            .collect()
    }

    fn import_owner_matches(
        &self,
        binding: &SourceScopedTopLevelBinding,
        candidate: SymbolHandle,
    ) -> bool {
        if binding.prelude_namespace().is_none() {
            return false;
        }
        self.symbol_provenance_source_span(candidate)
            .is_some_and(|span| {
                if self.get(candidate).kind == SymbolKind::Module {
                    self.same_source_package(
                        span,
                        SourceSpan::new(binding.declaration_source, span.span),
                    )
                } else {
                    binding.declaration_source == span.source_id
                }
            })
    }

    /*
        An empty roster is an authoritative failed logical lookup. `None`
        leaves an unqualified lookup to its ordinary source-scope precedence.
    */
    pub(super) fn find_module_qualified_candidates(
        &self,
        name: &str,
        kinds: &[SymbolKind],
        reference: SourceSpan,
        matches_candidate: &mut impl FnMut(SymbolHandle) -> bool,
    ) -> Option<Vec<SymbolHandle>> {
        if self.module_symbols.is_empty() && !self.has_namespace_context(reference) {
            return None;
        }
        let qualified = name.contains("::");
        if !qualified && !kinds.contains(&SymbolKind::Module) {
            return None;
        }
        let current_module = self.source_module(reference.source_id);
        let source_scope = self.source_lookup_scope(reference.source_id);
        let import_bindings = &source_scope.imports;
        let needs_candidate_path = qualified || !import_bindings.is_empty();
        let index = self.module_scope_index();
        let mut candidate_pool: Vec<(u32, SymbolHandle)> = Vec::new();
        index.extend_by_name(name, &mut candidate_pool);
        if qualified {
            index.extend_by_path(name, &mut candidate_pool);
            if let Some((_, authored_leaf)) = name.rsplit_once("::") {
                index.extend_domain_leaves(authored_leaf, &mut candidate_pool);
            }
            if !import_bindings.is_empty() {
                let mut key = String::new();
                for scope in import_bindings {
                    let logical = scope.logical.as_str();
                    let short = logical.rsplit("::").next();
                    if let Some(short) = short
                        && let Some(suffix) = name
                            .strip_prefix(short)
                            .and_then(|rest| rest.strip_prefix("::"))
                    {
                        key.clear();
                        key.reserve(logical.len() + 2 + suffix.len());
                        key.push_str(logical);
                        key.push_str("::");
                        key.push_str(suffix);
                        index.extend_by_path(key.as_str(), &mut candidate_pool);
                    }
                    if let Some(module_leaf) = scope
                        .module_leaf
                        .as_deref()
                        .filter(|&leaf| Some(leaf) != short)
                        && let Some(suffix) = name
                            .strip_prefix(module_leaf)
                            .and_then(|rest| rest.strip_prefix("::"))
                    {
                        key.clear();
                        key.reserve(logical.len() + 2 + suffix.len());
                        key.push_str(logical);
                        key.push_str("::");
                        key.push_str(suffix);
                        index.extend_by_path(key.as_str(), &mut candidate_pool);
                    }
                }
            }
        }
        if candidate_pool.is_empty() {
            return if qualified { Some(Vec::new()) } else { None };
        }
        if candidate_pool.len() > 1 && !candidate_pool.windows(2).all(|pair| pair[0].0 < pair[1].0)
        {
            candidate_pool.sort_unstable_by_key(|(order, _)| *order);
            candidate_pool.dedup_by_key(|(order, _)| *order);
        }
        let reference_is_source_backed = reference.span.start != reference.span.end;
        let mut matches = Vec::new();
        let mut module_local_matches = Vec::new();
        let mut carrier_domain_matches = Vec::new();
        for (_, candidate) in candidate_pool {
            let candidate_kind = self.get(candidate).kind;
            let is_module = candidate_kind == SymbolKind::Module;
            if !kinds.contains(&candidate_kind)
                || !matches_candidate(candidate)
                || !self.source_reference_can_see_symbol(reference, candidate)
            {
                continue;
            }
            let candidate_path = needs_candidate_path.then(|| self.indexed_display_path(candidate));
            let provenance_span = self.symbol_provenance_source_span(candidate);
            let candidate_module = provenance_span
                .map(|span| self.source_module(span.source_id))
                .unwrap_or_else(SymbolHandle::invalid);
            let same_file =
                provenance_span.is_some_and(|span| span.source_id == reference.source_id);
            let candidate_name = self.name(candidate);
            if qualified
                && same_file
                && reference_is_source_backed
                && current_module.is_valid()
                && candidate_module == current_module
                && candidate_name == name
            {
                module_local_matches.push(candidate);
            }
            let direct_path = qualified
                && (candidate_path.as_deref() == Some(name)
                    || (current_module.is_valid()
                        && candidate_module == current_module
                        && candidate_name == name));
            let installed_path = qualified
                && !is_module
                && !candidate_module.is_valid()
                && candidate_name == name
                && self.is_ambient_toolchain_symbol(candidate);
            let imported_path = import_bindings.iter().any(|scope| {
                let binding = &source_scope.bindings[scope.binding_position];
                let logical = scope.logical.as_str();
                if !self.import_owner_matches(binding, candidate) {
                    return false;
                }
                if !qualified {
                    return is_module
                        && candidate_path.as_deref() == Some(logical)
                        && candidate_name == name;
                }
                if candidate_path.as_deref() == Some(name) {
                    return true;
                }
                if let Some(short) = logical.rsplit("::").next()
                    && name
                        .strip_prefix(short)
                        .and_then(|suffix| suffix.strip_prefix("::"))
                        .is_some_and(|suffix| {
                            candidate_path
                                .as_deref()
                                .and_then(|path| path.strip_prefix(logical))
                                .and_then(|rest| rest.strip_prefix("::"))
                                == Some(suffix)
                        })
                {
                    return true;
                }
                if is_module {
                    return false;
                }
                if let Some(module_leaf) = scope.module_leaf.as_deref() {
                    return name
                        .strip_prefix(module_leaf)
                        .and_then(|suffix| suffix.strip_prefix("::"))
                        .is_some_and(|suffix| {
                            candidate_path
                                .as_deref()
                                .and_then(|path| path.strip_prefix(logical))
                                .and_then(|rest| rest.strip_prefix("::"))
                                == Some(suffix)
                        });
                }
                false
            });
            if qualified
                && candidate_kind == SymbolKind::Domain
                && self.carrier_qualified_domain_reaches(candidate, name, reference)
            {
                carrier_domain_matches.push(candidate);
            }
            let same_package =
                || provenance_span.is_some_and(|span| self.same_source_package(reference, span));
            if installed_path
                || (qualified && same_file && candidate_name == name)
                || (direct_path && !reference_is_source_backed && same_package())
                || imported_path
                || (!qualified
                    && is_module
                    && self.get(candidate).parent == self.root
                    && candidate_name == name
                    && same_package())
            {
                matches.push(candidate);
            }
        }
        if !module_local_matches.is_empty() {
            /*
                A module's own domain does not outrank a visible imported
                domain of the same spelling; both stay candidates so the
                lookup reports the ambiguity
                (`wiki/spec/language/modules.md#resolution`).
            */
            if module_local_matches
                .iter()
                .any(|candidate| self.get(*candidate).kind == SymbolKind::Domain)
            {
                for candidate in matches.into_iter().chain(carrier_domain_matches) {
                    if self.get(candidate).kind == SymbolKind::Domain
                        && !module_local_matches.contains(&candidate)
                    {
                        module_local_matches.push(candidate);
                    }
                }
            }
            Some(module_local_matches)
        } else if qualified {
            if matches.is_empty() && carrier_domain_matches.len() == 1 {
                return Some(carrier_domain_matches);
            }
            Some(matches)
        } else if matches.is_empty() {
            None
        } else {
            Some(matches)
        }
    }
}

/*
    The `a::b::c` spelling of a displayable member path, shared by the path
    member rosters that previously spelled the iter/map/collect chain inline.
*/
pub trait JoinedPath {
    /* Members joined with `::`. */
    fn joined_path(&self) -> String;
    /* Members joined with a caller-chosen separator. */
    fn joined_path_with(&self, separator: &str) -> String;
}

impl<T: std::fmt::Display> JoinedPath for [T] {
    fn joined_path(&self) -> String {
        self.joined_path_with("::")
    }

    fn joined_path_with(&self, separator: &str) -> String {
        joined_members(self.iter(), separator)
    }
}

impl<T: std::fmt::Display> JoinedPath for arena::RootRows<'_, T> {
    fn joined_path(&self) -> String {
        self.joined_path_with("::")
    }

    fn joined_path_with(&self, separator: &str) -> String {
        joined_members(self.iter(), separator)
    }
}

fn joined_members<T: std::fmt::Display>(
    members: impl Iterator<Item = T>,
    separator: &str,
) -> String {
    use std::fmt::Write as _;

    let mut joined = String::new();
    for (index, member) in members.enumerate() {
        if index > 0 {
            joined.push_str(separator);
        }
        let _ = write!(&mut joined, "{member}");
    }
    joined
}

/*
    A relative domain spelling matches its declared name either exactly or by
    leaf, mirroring the semantic-name rule the resolved-lookup exposure pool
    shares with this table law.
*/
pub fn same_semantic_name(left: &str, right: &str) -> bool {
    left == right
        || (!left.contains("::")
            && right
                .strip_suffix(left)
                .is_some_and(|prefix| prefix.ends_with("::")))
        || (!right.contains("::")
            && left
                .strip_suffix(right)
                .is_some_and(|prefix| prefix.ends_with("::")))
}

fn unique(candidates: impl Iterator<Item = SymbolHandle>) -> Option<SymbolHandle> {
    SymbolLookup::from_candidates(candidates).unique()
}
#[cfg(test)]
mod retained_path_tests {
    use super::JoinedPath;

    #[test]
    fn logical_and_contiguous_paths_have_identical_spelling() {
        let mut paths = arena::RootedArena::new();
        let span = paths.insert_many(["root".to_owned(), "member".to_owned()]);
        let retained = paths.clone();
        paths.get_mut(span.handle_at(1)).push_str("_changed");
        let old = retained.span_or_empty(span);
        let current = paths.span_or_empty(span);
        assert_eq!(old.joined_path(), ["root", "member"].joined_path());
        assert_eq!(current.joined_path_with("."), "root.member_changed");
        let (last, prefix) = current.split_last().unwrap();
        assert_eq!(last, "member_changed");
        assert_eq!(prefix.joined_path(), "root");
        assert!(prefix.slice(0..0).split_last().is_none());
        assert_eq!(prefix.slice(0..0).joined_path(), "");
    }
}
