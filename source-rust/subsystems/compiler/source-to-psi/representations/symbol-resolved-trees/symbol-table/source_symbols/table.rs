/*
    Start here. The symbol table: the hierarchy arena scoped lookup walks,
    its builder, appender and extension.
*/

use std::sync::Arc;

use crate::source_inputs::SourceMap;
use crate::source_symbols::storage::{SymbolHierarchy, SymbolRows};
use arena::{HandleSpan, SpanHandles};
use source_admission::SourceFile;
use source_admission::SourceOrigin;
use source_provenance::PackageKeyIdentity;
use source_text::{SourceId, SourceSpan};

use numerics::integer_carrier::{FixedInteger, IntegerSign};
use symbols::BUILTIN_TYPE_COUNT;

/* The spelling of the head of an integer family application, `u<N>` or `i<N>`. */
fn integer_family_name(sign: IntegerSign) -> &'static str {
    match sign {
        IntegerSign::Unsigned => "u",
        IntegerSign::Signed => "i",
    }
}
mod child_batches;
mod indices;
use indices::{
    BindingSourceIndexCache, ModuleChildRoster, ModulePathIndex, ModulePathIndexCache,
    ModuleScopeIndex, ModuleScopeIndexCache, RootNameIndexCache, RootNameRows,
};
mod modules;

pub use modules::{JoinedPath, same_semantic_name};
mod source_queries;
#[cfg(test)]
mod tests;
use super::{
    BuiltinFunction, BuiltinTypeAtom, BuiltinTypeMember, FixedCoreDeclaration, Symbol,
    SymbolHandle, SymbolKind, SymbolName, SymbolNameRef,
};
use child_batches::{SupplementalChildHandles, SupplementalChildren};

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct SymbolTable {
    symbols: SymbolHierarchy,
    names: SymbolRows<SymbolName>,
    sources: Option<Arc<SourceMap>>,
    source_scoped_top_level_bindings: Arc<Vec<SourceScopedTopLevelBinding>>,
    root: SymbolHandle,
    supplemental_children: SupplementalChildren,
    module_symbols: SymbolRows<SymbolHandle>,
    /*
        Dense `SourceId`-indexed map from a source to its declared module:
        a linear scan per lookup would cost `O(#sources)` on every
        module-qualified name walk.
    */
    source_module_index: Arc<Vec<SymbolHandle>>,
    /*
        Declaration membership at the last activation frontier. Later allocations
        belong to the new cohort. Selecting a source again does not resurrect
        an older declaration that already left its predecessor's view.
    */
    inherited_symbols: Arc<Vec<bool>>,
    root_names: RootNameIndexCache,
    /*
        `source_scoped_top_level_bindings` bucketed by reference source,
        because three lookup paths scanned the whole binding list per query.
        Cleared wherever bindings are appended after `finish`.
    */
    binding_source_index: BindingSourceIndexCache,
    /*
        `display_path("::")` snapshot for the top-level and module roster,
        because module-qualified lookups walked every candidate's parent
        chain -- allocating a `String` per candidate per reference. Cleared
        alongside the other roster indexes.
    */
    module_path_index: ModulePathIndexCache,
    /*
        The top-level + module roster bucketed by full name, display path,
        and (for Domain kinds) declared leaf, so `find_module_qualified_reference`
        consults only name- or path-bearing candidates instead of walking the
        roster per reference. Cleared alongside `module_path_index`.
    */
    module_scope_index: ModuleScopeIndexCache,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SymbolTableBuilder {
    symbols: SymbolHierarchy,
    names: SymbolRows<SymbolName>,
    sources: Option<Arc<SourceMap>>,
    source_scoped_top_level_bindings: Vec<SourceScopedTopLevelBinding>,
    root: SymbolHandle,
}

/*
    One compiler-owned top-level vocabulary binding for an exact source.

    The authored spelling remains unchanged. Only references originating in
    `reference_source` select the same-spelled declaration authored in
    `declaration_source`; every other source retains ordinary lookup.
*/
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct SourceScopedTopLevelBinding {
    reference_source: SourceId,
    declaration_source: SourceId,
    target: BindingTarget,
    producer: BindingProducer,
    dependency: Option<(Arc<str>, PackageKeyIdentity)>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
enum BindingTarget {
    Declaration(Arc<str>),
    PreludeModule(Arc<str>),
    FileAlias(Arc<str>),
    ProductFileAlias(Arc<str>),
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
enum BindingProducer {
    Loader,
    AuthoredFile {
        root: Option<Arc<str>>,
        path: Arc<str>,
    },
}

impl SourceScopedTopLevelBinding {
    pub fn remap_sources(&mut self, remap: impl Fn(SourceId) -> SourceId) {
        self.reference_source = remap(self.reference_source);
        self.declaration_source = remap(self.declaration_source);
    }

    pub fn new(
        reference_source: SourceId,
        declaration_source: SourceId,
        name: impl Into<Arc<str>>,
    ) -> Self {
        Self {
            reference_source,
            declaration_source,
            target: BindingTarget::Declaration(name.into()),
            producer: BindingProducer::Loader,
            dependency: None,
        }
    }

    /// A file alias selects declarations from exactly one admitted source.
    pub fn file_import(
        reference_source: SourceId,
        declaration_source: SourceId,
        alias: impl Into<Arc<str>>,
    ) -> Self {
        Self {
            reference_source,
            declaration_source,
            target: BindingTarget::FileAlias(alias.into()),
            producer: BindingProducer::Loader,
            dependency: None,
        }
    }

    /// Target of a designated product operand in Build code.
    pub fn product_file_import(
        reference_source: SourceId,
        declaration_source: SourceId,
        alias: impl Into<Arc<str>>,
    ) -> Self {
        Self {
            reference_source,
            declaration_source,
            target: BindingTarget::ProductFileAlias(alias.into()),
            producer: BindingProducer::Loader,
            dependency: None,
        }
    }

    /// The local file alias can name a different, requester-local package edge.
    /// Only the loader that actually selected that package supplies this evidence.
    pub fn from_dependency(mut self, selected: Option<(&str, PackageKeyIdentity)>) -> Self {
        self.dependency = selected.map(|(alias, package)| (alias.into(), package));
        self
    }

    fn prelude_namespace(&self) -> Option<&str> {
        match &self.target {
            BindingTarget::PreludeModule(import) => Some(import),
            _ => None,
        }
    }

    fn binds_declaration(&self, name: &str) -> bool {
        matches!(&self.target, BindingTarget::Declaration(bound) if bound.as_ref() == name)
    }

    /* The source whose top-level references this binding scopes. */
    pub const fn reference_source(&self) -> SourceId {
        self.reference_source
    }
}

/// A file-qualified declaration reference at a designated product operand.
#[derive(Clone, Copy)]
pub struct ImportedProductMember<'a> {
    source: Option<SourceId>,
    member: &'a str,
}

impl ImportedProductMember<'_> {
    pub fn matches(
        self,
        symbols: &SymbolTable,
        reference: SourceSpan,
        symbol: SymbolHandle,
        is_public: bool,
    ) -> bool {
        let Some(declaration) = symbols.symbol_provenance_source_span(symbol) else {
            return false;
        };
        let Some(file) = symbols.source_file(declaration) else {
            return false;
        };
        if self.source != Some(declaration.source_id)
            || file.dependency_scope != source_provenance::DependencyScope::Product
            || !symbols.symbol_source_is_selected(symbol)
            || !symbols.source_reference_can_describe_product_symbol(reference, symbol)
        {
            return false;
        }
        let visible = symbols.same_product_package_instance(reference, declaration)
            || (is_public
                && (file.origin.is_toolchain()
                    || file.package_identity.is_some_and(|owner| {
                        symbols
                            .sources
                            .as_deref()
                            .and_then(|sources| sources.product_dependencies_at(reference))
                            .is_some_and(|dependencies| {
                                dependencies.values().any(|target| *target == owner)
                            })
                    })));
        visible
            && symbols.file_member_path(symbol, &symbols.display_path(symbol, "::")) == self.member
    }
}

/*
    Outcome after declaration eligibility and source lookup precedence.
    Ambiguity must remain distinct from absence when composing static names.
*/
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SymbolLookup {
    NotFound,
    Unique(SymbolHandle),
    Ambiguous {
        first: SymbolHandle,
        second: SymbolHandle,
    },
}

/// Scoped lookup evidence retained by a source occurrence that has no selected
/// declaration. Absence is not reconstructed from other declarations' spellings.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum UnresolvedName {
    /// No lookup outcome was established, or selection needs a later judgment.
    #[default]
    Unserved,
    NoVisibleDeclaration,
    Ambiguous,
}

impl From<SymbolLookup> for UnresolvedName {
    fn from(lookup: SymbolLookup) -> Self {
        match lookup {
            SymbolLookup::NotFound => Self::NoVisibleDeclaration,
            SymbolLookup::Ambiguous { .. } => Self::Ambiguous,
            SymbolLookup::Unique(_) => Self::Unserved,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TopLevelSelection {
    Ordinary,
    SignatureFree,
}

impl SymbolLookup {
    pub fn unique(self) -> Option<SymbolHandle> {
        match self {
            Self::Unique(symbol) => Some(symbol),
            Self::NotFound | Self::Ambiguous { .. } => None,
        }
    }

    fn from_candidates(mut candidates: impl Iterator<Item = SymbolHandle>) -> Self {
        let Some(first) = candidates.next() else {
            return Self::NotFound;
        };
        if let Some(second) = candidates.find(|candidate| *candidate != first) {
            Self::Ambiguous { first, second }
        } else {
            Self::Unique(first)
        }
    }
}

impl SymbolTableBuilder {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_sources(sources: Option<Arc<SourceMap>>) -> Self {
        Self {
            sources,
            ..Self::default()
        }
    }

    pub fn with_sources_and_top_level_bindings(
        sources: Option<Arc<SourceMap>>,
        source_scoped_top_level_bindings: Vec<SourceScopedTopLevelBinding>,
    ) -> Self {
        Self {
            sources,
            source_scoped_top_level_bindings,
            ..Self::default()
        }
    }

    pub fn insert_root(&mut self, kind: SymbolKind, name: SymbolNameRef<'_>) -> SymbolHandle {
        let symbol = self.symbol_from_parts(SymbolHandle::invalid(), kind, name);
        let root = self.symbols.insert_root(symbol);
        self.root = root;

        root
    }

    pub fn insert_children<'name>(
        &mut self,
        parent: SymbolHandle,
        children: impl IntoIterator<Item = (SymbolKind, SymbolNameRef<'name>)>,
    ) -> HandleSpan<Symbol> {
        let children = children
            .into_iter()
            .map(|(kind, name)| self.symbol_from_parts(parent, kind, name))
            .collect::<Vec<_>>();
        self.symbols.insert_children(parent, children)
    }

    pub fn child_handles(span: HandleSpan<Symbol>) -> impl Iterator<Item = SymbolHandle> {
        span.handles()
    }

    pub fn finish(self) -> SymbolTable {
        SymbolTable {
            symbols: self.symbols,
            names: self.names,
            sources: self.sources,
            source_scoped_top_level_bindings: Arc::new(self.source_scoped_top_level_bindings),
            root: self.root,
            supplemental_children: SupplementalChildren::default(),
            module_symbols: SymbolRows::new(),
            source_module_index: Arc::default(),
            inherited_symbols: Arc::default(),
            root_names: RootNameIndexCache::default(),
            binding_source_index: BindingSourceIndexCache::default(),
            module_path_index: ModulePathIndexCache::default(),
            module_scope_index: ModuleScopeIndexCache::default(),
        }
    }

    fn symbol_from_parts(
        &mut self,
        parent: SymbolHandle,
        kind: SymbolKind,
        name: SymbolNameRef<'_>,
    ) -> Symbol {
        child_symbol(&mut self.names, self.sources.as_deref(), parent, kind, name)
    }
}

fn child_symbol(
    names: &mut SymbolRows<SymbolName>,
    sources: Option<&SourceMap>,
    parent: SymbolHandle,
    kind: SymbolKind,
    name: SymbolNameRef<'_>,
) -> Symbol {
    Symbol {
        parent,
        declaration_owner: SymbolHandle::invalid(),
        children: HandleSpan::empty(),
        kind,
        name: names.insert(name_from_source(name, sources)),
        generated_from: SymbolHandle::invalid(),
    }
}

/*
    Common append surface used while first constructing a symbol hierarchy and
    while extending one retained hierarchy. Both routes preserve contiguous
    child ranges; only top-level insertion differs.
*/
pub trait SymbolTableAppender {
    /* Source custody used while inserting explicit declaration namespaces. */
    fn source_map(&self) -> Option<Arc<SourceMap>>;

    fn insert_children<'name>(
        &mut self,
        parent: SymbolHandle,
        children: impl IntoIterator<Item = (SymbolKind, SymbolNameRef<'name>)>,
    ) -> HandleSpan<Symbol>;
}

impl SymbolTableAppender for SymbolTableBuilder {
    fn source_map(&self) -> Option<Arc<SourceMap>> {
        self.sources.clone()
    }

    fn insert_children<'name>(
        &mut self,
        parent: SymbolHandle,
        children: impl IntoIterator<Item = (SymbolKind, SymbolNameRef<'name>)>,
    ) -> HandleSpan<Symbol> {
        SymbolTableBuilder::insert_children(self, parent, children)
    }
}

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
            binding_source_index: _,
            module_path_index: _,
            module_scope_index: _,
        } = self;
        if symbols.len() < base.symbols.len()
            || !symbols
                .nodes()
                .iter()
                .take(base.symbols.len())
                .eq(base.symbols.nodes().iter())
            || names.len() < base.names.len()
            || !names.iter().take(base.names.len()).eq(base.names.iter())
            || sources != &base.sources
            || source_scoped_top_level_bindings != &base.source_scoped_top_level_bindings
            || root != &base.root
            || module_symbols != &base.module_symbols
            || source_module_index != &base.source_module_index
            || inherited_symbols != &base.inherited_symbols
        {
            return false;
        }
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

    fn append_children_from<'name>(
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
        if appended.is_empty() {
            return appended;
        }
        self.supplemental_children.append(parent, appended);
        self.root_names.clear();
        self.module_path_index.clear();
        self.module_scope_index.clear();
        appended
    }

    #[inline]
    pub fn get(&self, symbol: SymbolHandle) -> &Symbol {
        self.symbols.get(symbol)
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
        if previous.is_valid() && previous != owner {
            return Err("owned conformance realization has ambiguous enclosing capture scope");
        }
        self.symbols.get_mut(declaration).declaration_owner = owner;
        Ok(())
    }

    /* A discarded synthesized declaration cannot lend its old capture scope. */
    pub fn clear_declaration_owner(&mut self, declaration: SymbolHandle) {
        self.symbols.get_mut(declaration).declaration_owner = SymbolHandle::invalid();
    }

    /*
        Give one symbol a new spelling. Target-family selection promotes the
        realized target's body to the family path and demotes the body it
        replaces to its `<path>::<target>` spelling; handles are unchanged.
        The declaration's source span stays attached to the new spelling, so
        provenance and diagnostics are unchanged.
    */
    pub fn rename(&mut self, symbol: SymbolHandle, name: &str) {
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
        self.binding_source_index.clear();
        self.module_path_index.clear();
        self.module_scope_index.clear();
        self.root_names.clear();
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
        self.sources = sources;
        Arc::make_mut(&mut self.source_scoped_top_level_bindings)
            .extend(additional_source_scoped_top_level_bindings);
        self.binding_source_index.clear();
        self.module_path_index.clear();
        self.module_scope_index.clear();
        SymbolTableExtension { table: self }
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
        let mut inherited = vec![false; self.symbols.len() + 1];
        for (handle, _) in self.symbols.nodes().iter() {
            inherited[handle.arena_index() as usize] = self.symbol_source_is_selected(handle)
                && self
                    .provenance_source_span(handle)
                    .is_none_or(|span| sources.source_is_selected(span.source_id));
        }
        if let Some(previous) = self.sources.as_deref() {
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
        self.binding_source_index.clear();
        self.root_names.clear();
        self.module_path_index.clear();
        self.module_scope_index.clear();
        for binding in authored_imports {
            if let (BindingProducer::AuthoredFile { root, path }, BindingTarget::FileAlias(alias)) =
                (&binding.producer, &binding.target)
            {
                self.register_source_file_import(
                    binding.reference_source,
                    root.as_deref(),
                    path,
                    alias,
                );
            }
        }
        Ok(SymbolTableExtension { table: self })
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
        self.root_names.clear();
        self.module_path_index.clear();
        self.module_scope_index.clear();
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
        self.root_names.clear();
        self.module_path_index.clear();
        self.module_scope_index.clear();
        let names = &mut self.names;
        self.symbols.insert_children(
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
        )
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

    #[inline]
    pub fn child_handles(&self, parent: SymbolHandle) -> Option<SymbolChildHandles<'_>> {
        if self.get(parent).kind == SymbolKind::Module {
            return Some(SymbolChildHandles {
                contiguous: None,
                supplemental: self.supplemental_children.children(parent),
                namespace: self.module_children(parent).into_iter(),
            });
        }
        Some(SymbolChildHandles {
            contiguous: Some(self.symbols.child_handles(parent)?),
            supplemental: self.supplemental_children.children(parent),
            namespace: Vec::new().into_iter(),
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
        self.visit_lexical_declarations(scope, name, kinds, |symbol| candidates.push(symbol));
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
        });
        answer
    }

    fn visit_lexical_declarations(
        &self,
        mut scope: SymbolHandle,
        name: &str,
        kinds: &[SymbolKind],
        mut visit: impl FnMut(SymbolHandle),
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
                    visit(child);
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
        let requirement = if let Some((owner, member)) = name.rsplit_once("::") {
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
    fn top_level_children_matching_name(
        &self,
        name: &str,
        include_leaf: bool,
    ) -> Vec<SymbolHandle> {
        let index = self.root_name_rows();
        let mut merged = index.by_name.get(name).cloned().unwrap_or_default();
        if include_leaf && let Some(leaves) = index.by_leaf.get(name) {
            merged.extend_from_slice(leaves);
        }
        merged.sort_unstable_by_key(|(position, _)| *position);
        merged.dedup_by_key(|(_, symbol)| *symbol);
        merged.into_iter().map(|(_, symbol)| symbol).collect()
    }

    /*
        The bindings visible to `reference_source`, in binding order, via the
        per-source index instead of a whole-list scan per lookup. Activation
        is projected once here: lookup and collision consumers cannot recover
        authority from a historical row by forgetting their own filter.
    */
    pub(super) fn source_scoped_bindings_for(
        &self,
        reference_source: SourceId,
    ) -> &[SourceScopedTopLevelBinding] {
        const EMPTY: &[SourceScopedTopLevelBinding] = &[];
        self.source_binding_index()
            .by_source
            .get(&reference_source)
            .map_or(EMPTY, |scope| scope.bindings.as_slice())
    }

    /* The root children bucketed by name, built on the first name lookup. */
    fn root_name_rows(&self) -> &RootNameRows {
        let index = self.root_names.0.get_or_init(Default::default);
        index.names.get_or_init(|| self.root_name_index())
    }

    fn root_name_index(&self) -> RootNameRows {
        let mut index = RootNameRows::default();
        if let Some(children) = self.child_handles(self.root) {
            for (position, symbol) in children.enumerate() {
                let full_name = self.name(symbol);
                index
                    .by_name
                    .entry(full_name.into())
                    .or_default()
                    .push((position as u32, symbol));
                if let Some((_, leaf)) = full_name.rsplit_once("::") {
                    index
                        .by_leaf
                        .entry(leaf.into())
                        .or_default()
                        .push((position as u32, symbol));
                }
                if self.get(symbol).kind == SymbolKind::Domain {
                    index.domains.push(symbol);
                }
            }
        }
        index
    }

    /*
        Every module's members, built on the first module member lookup.
        Nested module symbols precede the root children a module declares.
        Building it reads no module's children, so it cannot reenter itself.
    */
    fn module_child_roster(&self) -> &ModuleChildRoster {
        self.root_names
            .0
            .get_or_init(Default::default)
            .module_children
            .get_or_init(|| {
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
                ModuleChildRoster::from_members(nested.chain(declared))
            })
    }

    /*
        The `find_module_qualified_reference` candidate roster — root
        children then module symbols, in the same order — bucketed by every
        key the match arms can select on. Built once per table state.
    */
    fn module_scope_index(&self) -> &ModuleScopeIndex {
        self.module_scope_index.0.get_or_init(|| {
            let mut index = ModuleScopeIndex::default();
            let candidates = self
                .child_handles(self.root)
                .into_iter()
                .flatten()
                .chain(self.module_symbols.iter().map(|(_, handle)| *handle));
            for (order, candidate) in (0u32..).zip(candidates) {
                let name = self.name(candidate);
                index
                    .by_name
                    .entry(name.into())
                    .or_default()
                    .push((order, candidate));
                let path = self.indexed_display_path(candidate);
                index
                    .by_path
                    .entry(path.as_ref().into())
                    .or_default()
                    .push((order, candidate));
                if self.get(candidate).kind == SymbolKind::Domain
                    && let Some((_, leaf)) = name.rsplit_once("::")
                {
                    index
                        .domain_leaves
                        .entry(leaf.into())
                        .or_default()
                        .push((order, candidate));
                }
            }
            index
        })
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
        let displayed = self.display_path(selected, "::");
        let member = self.file_member_path(selected, &displayed).to_owned();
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
        let module = self.symbol_module(symbol);
        let namespace = self.display_path(module, "::");
        displayed
            .strip_prefix(&namespace)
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
            return self
                .top_level_children_matching_name(declaration, domain_leaf)
                .into_iter()
                .filter(|symbol| {
                    self.symbol_provenance_source_span(*symbol)
                        .is_some_and(|span| span.source_id == source)
                        && kinds.contains(&self.get(*symbol).kind)
                        && (self.name(*symbol) == declaration
                            || (domain_leaf && self.get(*symbol).kind == SymbolKind::Domain))
                        && self.source_reference_can_see_symbol(reference, *symbol)
                        && matches_candidate(*symbol)
                })
                .collect();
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
        let candidates = self
            .top_level_children_matching_name(
                name,
                reference_is_source_backed && self.has_namespace_context(reference),
            )
            .into_iter()
            .filter(|symbol| {
                kinds.contains(&self.get(*symbol).kind)
                    && matches_candidate(*symbol)
                    && self.source_reference_can_see_symbol(reference, *symbol)
            })
            .collect::<Vec<_>>();

        if !reference_is_source_backed {
            if selection == TopLevelSelection::SignatureFree {
                return candidates;
            }
            return candidates.into_iter().take(1).collect();
        }

        if let Some(binding) = self
            .source_scoped_bindings_for(reference.source_id)
            .iter()
            .find(|binding| binding.binds_declaration(name))
        {
            let targets = candidates.iter().copied().filter(|symbol| {
                self.name(*symbol) == name
                    && self
                        .symbol_source_span(*symbol)
                        .is_some_and(|span| span.source_id == binding.declaration_source)
            });
            return targets.collect();
        }

        if self.has_namespace_context(reference) {
            return self.select_namespace_candidates(&candidates, name, reference);
        }
        if selection == TopLevelSelection::SignatureFree {
            let local = candidates
                .iter()
                .copied()
                .filter(|symbol| {
                    self.symbol_provenance_source_span(*symbol)
                        .is_some_and(|declaration| self.same_source_package(reference, declaration))
                })
                .collect::<Vec<_>>();
            return if local.is_empty() { candidates } else { local };
        }
        candidates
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
            .or_else(|| candidates.first().copied())
            .into_iter()
            .collect()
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
        if reference.span.start == reference.span.end {
            return None;
        }
        let binding = self
            .source_scoped_bindings_for(reference.source_id)
            .iter()
            .find(|binding| binding.binds_declaration(name))?;
        let mut family = self.child_handles(self.root)?.filter(|symbol| {
            self.get(*symbol).kind == SymbolKind::Operator
                && kinds.contains(&SymbolKind::Operator)
                && self.name(*symbol) == name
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
        if self.sources.as_deref().is_some_and(|sources| {
            sources.same_package(left_span, right_span)
                && !sources.same_checked_instance(left_span, right_span)
        }) {
            return true;
        }
        if let Some(sources) = self.sources.as_deref()
            && sources.file_at(left_span).is_some()
            && sources.file_at(right_span).is_some()
            && !sources.same_package(left_span, right_span)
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
        if self.get(symbol).kind != SymbolKind::Module && !self.inherited_symbol_is_selected(symbol)
        {
            return false;
        }
        let Some(declaration) = self.provenance_source_span(symbol) else {
            return true;
        };
        if self.get(symbol).kind == SymbolKind::Module {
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

    pub fn builtin_function_symbol(&self, function: BuiltinFunction) -> Option<SymbolHandle> {
        let builtin_offset = BUILTIN_TYPE_COUNT.checked_add(function.ordinal())?;
        self.child_handles(self.root)?
            .nth(builtin_offset)
            .filter(|symbol| self.get(*symbol).kind == SymbolKind::BuiltinFunction)
    }

    /*
        Classify only an exact compiler-installed root builtin-function slot.
        Names are deliberately irrelevant: same-spelled package declarations
        and generated source-free symbols are not compiler functions.
    */
    pub fn builtin_function_for_symbol(&self, symbol: SymbolHandle) -> Option<BuiltinFunction> {
        if !symbol.is_valid() || self.get(symbol).kind != SymbolKind::BuiltinFunction {
            return None;
        }
        self.root_slot_ordinal(symbol, BUILTIN_TYPE_COUNT, BuiltinFunction::COUNT)
            .and_then(BuiltinFunction::from_ordinal)
    }

    /*
        The root child installed for `declaration`, if this table carries the
        fixed `core::*` vocabulary at its canonical slots.
    */
    pub fn fixed_core_declaration_symbol(
        &self,
        declaration: FixedCoreDeclaration,
    ) -> Option<SymbolHandle> {
        let offset = BUILTIN_TYPE_COUNT
            .checked_add(BuiltinFunction::COUNT)?
            .checked_add(declaration.ordinal())?;
        self.child_handles(self.root)?
            .nth(offset)
            .filter(|symbol| self.get(*symbol).kind == SymbolKind::MathematicalDefinition)
    }

    /*
        Classify only an exact compiler-installed fixed `core::*` slot. An
        authored mathematical definition with the same spelling is not one.
    */
    pub fn fixed_core_declaration_for_symbol(
        &self,
        symbol: SymbolHandle,
    ) -> Option<FixedCoreDeclaration> {
        if !symbol.is_valid() || self.get(symbol).kind != SymbolKind::MathematicalDefinition {
            return None;
        }
        self.root_slot_ordinal(
            symbol,
            BUILTIN_TYPE_COUNT.checked_add(BuiltinFunction::COUNT)?,
            FixedCoreDeclaration::COUNT,
        )
        .and_then(FixedCoreDeclaration::from_ordinal)
    }

    /// The compiler's mathematical universe sorts. Their sole operand is a
    /// level in the proof calculus, with no ordinary constant carrier.
    pub fn universe_sort_for_symbol(&self, symbol: SymbolHandle) -> Option<FixedCoreDeclaration> {
        self.fixed_core_declaration_for_symbol(symbol)
            .filter(|sort| {
                matches!(
                    sort,
                    FixedCoreDeclaration::Type | FixedCoreDeclaration::Strict
                )
            })
    }

    /*
        The member's compiler-installed slot beneath its exact builtin owner.
        A package member with the same spelling never supplies this identity.
    */
    pub fn builtin_type_member_symbol(&self, member: BuiltinTypeMember) -> Option<SymbolHandle> {
        self.child_handles(
            self.child_handles(self.root)?
                .nth(member.owner().ordinal())?,
        )?
        .nth(member.ordinal())
        .filter(|symbol| self.get(*symbol).kind == SymbolKind::MathematicalDefinition)
    }

    pub fn builtin_type_member(&self, symbol: SymbolHandle) -> Option<BuiltinTypeMember> {
        symbol.is_valid().then_some(())?;
        let member = BuiltinTypeMember::AddressBound;
        (self.builtin_type_member_symbol(member) == Some(symbol)).then_some(member)
    }

    /// Scalar meaning is derived from the selected builtin, never its display name.
    pub fn primitive_type(
        &self,
        symbol: SymbolHandle,
    ) -> Option<crate::source_symbols::PrimitiveType> {
        self.builtin_type_atom(symbol)
            .and_then(crate::source_symbols::PrimitiveType::from_builtin_atom)
    }

    /*
        Classify only a compiler-installed root builtin type. A package
        declaration with the same spelling has a declaration kind, and a
        generated symbol has a derivation origin, so neither is a compiler
        atom.

        A fixed root slot answers for the roster. Every other installed
        builtin type is an integer carrier the compilation names
        (`integer_type_symbol`), and its name is that carrier's decimal
        spelling: the carrier is read back from it, so `u13` needs no row
        anywhere and has the same kind of identity `u32` has.
    */
    pub fn builtin_type_atom(&self, symbol: SymbolHandle) -> Option<BuiltinTypeAtom> {
        if !symbol.is_valid() {
            return None;
        }
        let entry = self.get(symbol);
        if entry.kind != SymbolKind::BuiltinType {
            return None;
        }
        if let Some(slot) = self.root_slot_ordinal(symbol, 0, BUILTIN_TYPE_COUNT) {
            return BuiltinTypeAtom::from_ordinal(slot);
        }
        if entry.parent != self.root || entry.generated_from.is_valid() {
            return None;
        }
        self.integer_family(symbol)
            .map(BuiltinTypeAtom::UnboundedInteger)
            .or_else(|| {
                FixedInteger::from_decimal_spelling(self.name(symbol)).map(BuiltinTypeAtom::Integer)
            })
            .filter(|atom| atom.roster_ordinal().is_none())
    }

    /*
        The symbol of a builtin type atom, when this table has one: the fixed
        slot of a roster member, otherwise the builtin type installed under
        an integer carrier's spelling. `None` for a carrier means no source
        of this compilation named it, so nothing can refer to it yet.
    */
    pub fn builtin_atom_symbol(&self, atom: BuiltinTypeAtom) -> Option<SymbolHandle> {
        if let Some(slot) = atom.roster_ordinal() {
            return self
                .child_handles(self.root)?
                .nth(slot)
                .filter(|symbol| self.get(*symbol).kind == SymbolKind::BuiltinType);
        }
        let name = atom.symbol_name();
        self.root_name_rows()
            .by_name
            .get(name.as_ref())
            .into_iter()
            .flatten()
            .map(|&(_, symbol)| symbol)
            .find(|symbol| self.builtin_type_atom(*symbol) == Some(atom))
    }

    /*
        Install a builtin type for each integer carrier that has no symbol
        yet, so a name such as `u13` resolves the way `u32` does. Carriers
        already present, including the eight with fixed slots, are left
        alone: one carrier has one symbol for the life of the table.
    */
    pub fn install_integer_types(&mut self, carriers: impl IntoIterator<Item = FixedInteger>) {
        let mut missing = carriers
            .into_iter()
            .filter(|carrier| {
                self.builtin_atom_symbol(BuiltinTypeAtom::Integer(*carrier))
                    .is_none()
            })
            .collect::<Vec<_>>();
        missing.sort_unstable();
        missing.dedup();
        if missing.is_empty() {
            return;
        }
        let names = missing
            .iter()
            .map(|carrier| carrier.to_string())
            .collect::<Vec<_>>();
        self.append_children(
            self.root,
            names
                .iter()
                .map(|name| (SymbolKind::BuiltinType, SymbolNameRef::Borrowed(name))),
        );
    }

    /*
        `u<N>` and `i<N>` apply a family of integers to a width, and the head
        of such an application needs a declaration to name, the way
        `Pair<u8>` names `Pair`. The two heads are builtin types installed
        beside the program's declarations under the spellings `u` and `i`, so
        they resolve like any other type name. They are installed only for a
        compilation that keeps such an application: every position a table
        without one publishes stays where it was.

        A bare head names the unbounded computational integer of its sign.
        Applying the head to a width selects a fixed-width carrier.
    */
    pub fn install_integer_families(&mut self) {
        let missing = [IntegerSign::Unsigned, IntegerSign::Signed]
            .into_iter()
            .filter(|sign| self.integer_family_symbol(*sign).is_none())
            .map(|sign| {
                (
                    SymbolKind::BuiltinType,
                    SymbolNameRef::Static(integer_family_name(sign)),
                )
            })
            .collect::<Vec<_>>();
        if !missing.is_empty() {
            self.append_children(self.root, missing);
        }
    }

    /* The sign of the integer family `symbol` is the head of, if it is one. */
    pub fn integer_family(&self, symbol: SymbolHandle) -> Option<IntegerSign> {
        if !symbol.is_valid() {
            return None;
        }
        let entry = self.get(symbol);
        if entry.kind != SymbolKind::BuiltinType
            || entry.parent != self.root
            || entry.generated_from.is_valid()
        {
            return None;
        }
        [IntegerSign::Unsigned, IntegerSign::Signed]
            .into_iter()
            .find(|sign| self.name(symbol) == integer_family_name(*sign))
    }

    pub fn integer_family_symbol(&self, sign: IntegerSign) -> Option<SymbolHandle> {
        self.root_name_rows()
            .by_name
            .get(integer_family_name(sign))
            .into_iter()
            .flatten()
            .map(|&(_, symbol)| symbol)
            .find(|symbol| self.integer_family(*symbol) == Some(sign))
    }

    /*
        Ordinal of `symbol` among the `count` compiler-installed root slots
        starting at root child `first`. The builder installs those slots as
        the root's first contiguous children, so an ordinal is an arena
        distance from the first child, confirmed by `nth` rather than a scan.
    */
    fn root_slot_ordinal(&self, symbol: SymbolHandle, first: usize, count: usize) -> Option<usize> {
        let start = self.child_handles(self.root)?.next()?;
        let ordinal = symbol.arena_index().checked_sub(start.arena_index())? as usize;
        let slot = ordinal.checked_sub(first).filter(|slot| *slot < count)?;
        (self.child_handles(self.root)?.nth(ordinal) == Some(symbol)).then_some(slot)
    }

    /*
        `display_path` for a roster member through the per-table snapshot:
        zero allocation on a hit, and handles minted after the snapshot
        (generated roots, late module registrations, extension children)
        miss the map and fall back to the parent walk.
    */
    pub(super) fn indexed_display_path(&self, symbol: SymbolHandle) -> std::borrow::Cow<'_, str> {
        let index = self.module_path_index.0.get_or_init(|| {
            let mut paths = arena::HandleKeyMap::default();
            for candidate in self
                .child_handles(self.root)
                .into_iter()
                .flatten()
                .chain(self.module_symbols.iter().map(|(_, handle)| *handle))
            {
                paths.insert(candidate, Arc::from(self.display_path(candidate, "::")));
            }
            ModulePathIndex { paths }
        });
        match index.paths.get(&symbol) {
            Some(path) => std::borrow::Cow::Borrowed(path.as_ref()),
            None => std::borrow::Cow::Owned(self.display_path(symbol, "::")),
        }
    }

    pub fn display_path(&self, symbol: SymbolHandle, separator: &str) -> String {
        if !symbol.is_valid() {
            return String::new();
        }

        let mut names = Vec::new();
        let mut current = symbol;

        while current.is_valid() && current != self.root {
            names.push(self.name(current));
            current = self.namespace_parent(current);
        }

        let byte_count = names.iter().map(|name| name.len()).sum::<usize>()
            + separator
                .len()
                .saturating_mul(names.len().saturating_sub(1));
        let mut path = String::with_capacity(byte_count);

        for (index, name) in names.iter().rev().enumerate() {
            if index > 0 {
                path.push_str(separator);
            }

            path.push_str(name);
        }

        path
    }

    pub fn symbols(&self) -> &SymbolHierarchy {
        &self.symbols
    }

    pub fn names(&self) -> &SymbolRows<SymbolName> {
        &self.names
    }
}

pub struct SymbolChildHandles<'table> {
    contiguous: Option<SpanHandles<Symbol>>,
    supplemental: SupplementalChildHandles<'table>,
    namespace: std::vec::IntoIter<SymbolHandle>,
}

impl Iterator for SymbolChildHandles<'_> {
    type Item = SymbolHandle;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.contiguous
            .as_mut()
            .and_then(Iterator::next)
            .or_else(|| self.namespace.next())
            .or_else(|| self.supplemental.next())
    }

    /*
        Skip whole parts by length: builtin lookups index the root's children
        by ordinal, and stepping through them one at a time was measurable.
    */
    fn nth(&mut self, mut n: usize) -> Option<Self::Item> {
        if let Some(contiguous) = self.contiguous.as_mut() {
            let length = contiguous.len();
            if n < length {
                return contiguous.nth(n);
            }
            n -= length;
            let _ = contiguous.nth(length);
        }
        let length = self.namespace.len();
        if n < length {
            return self.namespace.nth(n);
        }
        n -= length;
        let _ = self.namespace.nth(length);
        self.supplemental.nth(n)
    }
}

pub struct SymbolTableExtension {
    table: SymbolTable,
}

impl SymbolTableExtension {
    pub fn insert_top_level<'name>(
        &mut self,
        declarations: impl IntoIterator<Item = (SymbolKind, SymbolNameRef<'name>)>,
    ) -> Vec<SymbolHandle> {
        SymbolTableBuilder::child_handles(self.table.append_children(self.table.root, declarations))
            .collect()
    }

    /* Append beneath an existing declaration while retaining its exact node. */
    pub fn append_children<'name>(
        &mut self,
        parent: SymbolHandle,
        children: impl IntoIterator<Item = (SymbolKind, SymbolNameRef<'name>)>,
    ) -> HandleSpan<Symbol> {
        self.table.append_children(parent, children)
    }

    pub fn insert_children<'name>(
        &mut self,
        parent: SymbolHandle,
        children: impl IntoIterator<Item = (SymbolKind, SymbolNameRef<'name>)>,
    ) -> HandleSpan<Symbol> {
        let children = children
            .into_iter()
            .map(|(kind, name)| {
                child_symbol(
                    &mut self.table.names,
                    self.table.sources.as_deref(),
                    parent,
                    kind,
                    name,
                )
            })
            .collect::<Vec<_>>();
        self.table.symbols.insert_children(parent, children)
    }

    pub fn finish(mut self) -> SymbolTable {
        self.table.root_names.clear();
        self.table.module_path_index.clear();
        self.table.module_scope_index.clear();
        self.table
    }
}

impl SymbolTableAppender for SymbolTableExtension {
    fn source_map(&self) -> Option<Arc<SourceMap>> {
        self.table.source_map()
    }

    fn insert_children<'name>(
        &mut self,
        parent: SymbolHandle,
        children: impl IntoIterator<Item = (SymbolKind, SymbolNameRef<'name>)>,
    ) -> HandleSpan<Symbol> {
        SymbolTableExtension::insert_children(self, parent, children)
    }
}

fn name_from_source(name: SymbolNameRef<'_>, sources: Option<&SourceMap>) -> SymbolName {
    let text = match name {
        SymbolNameRef::OwnedSource { source_span, .. } => sources
            .and_then(|sources| sources.file_at(source_span))
            .map(|file| &file.source),
        _ => None,
    };
    SymbolName::from_ref_with_text(name, text)
}
