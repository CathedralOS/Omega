// Scoped declaration hierarchy (`SymbolTable`), its builder, append-only
// extensions, and derived lookup indices.
//
// `SymbolTable` stores symbols and their names in bounded-page copy-on-write
// `SymbolRows` arenas so snapshots and extensions share unchanged pages. A
// parent's initial children occupy a single contiguous `HandleSpan<Symbol>`;
// later additions (body locals, synthesized states, extension roots) attach
// through `SupplementalChildren` linked batches so existing handles and child
// ranges never relocate.
//
// To avoid O(N) root/module scans on every name lookup, the table eagerly
// maintains five derived indices behind `Arc` (`root_names`, `module_children`,
// `binding_source_index`, `module_path_index`, `module_scope_index`). When
// `SymbolTableExtension` appends root children without changing existing
// namespaces, those indices wrap the base table in a depth-1 overlay so forks
// keep sharing the base maps. Equality and `Record` wire encoding cover only
// the logical tables; `Record::read` rebuilds all derived indices on decode.
//
// Scope boundary: owns symbol storage, lexical/module/import name resolution,
// and source-activation visibility. It does not perform type checking or
// signature-based overload selection (it returns candidate rosters for typed
// callers), and it never mutates syntax trees.
//
// Provenance: implementation is split by responsibility across `builtins.rs`,
// `child_batches.rs`, `indices.rs`, `lookup.rs`, `modules.rs`, `mutation.rs`,
// and `source_queries.rs`. Unit tests live in `table/tests.rs` and
// `source_symbols/tests/`.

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
mod builtins;
mod child_batches;
mod indices;
use indices::{
    BindingSourceIndex, MODULE_ORDER_BIT, ModuleChildRoster, ModulePathIndex, ModuleScopeIndex,
    RootNameRows,
};
mod lookup;
mod modules;
mod mutation;

pub use modules::JoinedPath;
mod source_queries;
#[cfg(test)]
mod tests;
use super::{
    BuiltinFunction, BuiltinTypeAtom, BuiltinTypeMember, FixedCoreDeclaration, Symbol,
    SymbolHandle, SymbolKind, SymbolName, SymbolNameRef,
};
use child_batches::{SupplementalChildHandles, SupplementalChildren};

#[derive(Clone)]
pub struct SymbolTable {
    // --- Logical symbol hierarchy and source custody (serialized & compared) ---
    symbols: SymbolHierarchy,
    names: SymbolRows<SymbolName>,
    sources: Option<Arc<SourceMap>>,
    source_scoped_top_level_bindings: Arc<Vec<SourceScopedTopLevelBinding>>,
    root: SymbolHandle,
    supplemental_children: SupplementalChildren,
    module_symbols: SymbolRows<SymbolHandle>,
    // Dense `SourceId`-indexed map from a source to its declared module, avoiding
    // an O(#sources) scan on every module-qualified name walk.
    source_module_index: Arc<Vec<SymbolHandle>>,
    // Declaration membership snapshot at the last activation frontier. Later
    // allocations belong to the new cohort, so reselecting a source never
    // resurrects an older declaration that already left its predecessor's view.
    inherited_symbols: Arc<Vec<bool>>,

    // --- Derived lookup indices (omitted from wire encoding and `PartialEq`) ---
    root_names: Arc<RootNameRows>,
    module_children: Arc<ModuleChildRoster>,
    binding_source_index: Arc<BindingSourceIndex>,
    module_path_index: Arc<ModulePathIndex>,
    module_scope_index: Arc<ModuleScopeIndex>,
    namespace_indexes_current: bool, // False forces a full index rebuild on `SymbolTableExtension::finish`.
}

impl Default for SymbolTable {
    fn default() -> Self {
        static EMPTY: std::sync::OnceLock<SymbolTable> = std::sync::OnceLock::new();
        EMPTY
            .get_or_init(|| Self {
                symbols: SymbolHierarchy::default(),
                names: SymbolRows::default(),
                sources: None,
                source_scoped_top_level_bindings: Arc::default(),
                root: SymbolHandle::default(),
                supplemental_children: SupplementalChildren::default(),
                module_symbols: SymbolRows::default(),
                source_module_index: Arc::default(),
                inherited_symbols: Arc::default(),
                root_names: Arc::default(),
                module_children: Arc::default(),
                binding_source_index: Arc::default(),
                module_path_index: Arc::default(),
                module_scope_index: Arc::default(),
                namespace_indexes_current: false,
            })
            .clone()
    }
}

impl std::fmt::Debug for SymbolTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("SymbolTable")
            .field("symbols", &self.symbols)
            .field("names", &self.names)
            .field("sources", &self.sources)
            .field(
                "source_scoped_top_level_bindings",
                &self.source_scoped_top_level_bindings,
            )
            .field("root", &self.root)
            .field("supplemental_children", &self.supplemental_children)
            .field("module_symbols", &self.module_symbols)
            .field("source_module_index", &self.source_module_index)
            .field("inherited_symbols", &self.inherited_symbols)
            .finish()
    }
}

impl PartialEq for SymbolTable {
    fn eq(&self, other: &Self) -> bool {
        let sources_eq = match (&self.sources, &other.sources) {
            (Some(left), Some(right)) => Arc::ptr_eq(left, right) || left == right,
            (None, None) => true,
            _ => false,
        };
        self.root == other.root
            && self.symbols.nodes().eq_shared(other.symbols.nodes())
            && self.names.eq_shared(&other.names)
            && sources_eq
            && (Arc::ptr_eq(
                &self.source_scoped_top_level_bindings,
                &other.source_scoped_top_level_bindings,
            ) || self.source_scoped_top_level_bindings
                == other.source_scoped_top_level_bindings)
            && self.supplemental_children == other.supplemental_children
            && self.module_symbols.eq_shared(&other.module_symbols)
            && (Arc::ptr_eq(&self.source_module_index, &other.source_module_index)
                || self.source_module_index == other.source_module_index)
            && (Arc::ptr_eq(&self.inherited_symbols, &other.inherited_symbols)
                || self.inherited_symbols == other.inherited_symbols)
    }
}

impl Eq for SymbolTable {}

use std::cell::Cell;

thread_local! {
    static OMIT_SYMBOL_TABLE_SOURCES: Cell<bool> = const { Cell::new(false) };
}

struct OmitSymbolTableSourcesGuard(bool);

impl Drop for OmitSymbolTableSourcesGuard {
    fn drop(&mut self) {
        OMIT_SYMBOL_TABLE_SOURCES.with(|flag| flag.set(self.0));
    }
}

/// Runs `action` with `SymbolTable::write` writing `None` for its `sources` field so
/// callers that serialize a shared `SourceMap` once in an outer envelope avoid
/// duplicating it inside every embedded `SymbolTable`.
pub fn with_omitted_symbol_table_sources<R>(action: impl FnOnce() -> R) -> R {
    let previous = OMIT_SYMBOL_TABLE_SOURCES.with(|flag| flag.replace(true));
    let _guard = OmitSymbolTableSourcesGuard(previous);
    action()
}

impl SymbolTable {
    /// Compares two symbol tables ignoring their attached `SourceMap`.
    pub fn same_without_sources(&self, other: &Self) -> bool {
        let bindings_eq = Arc::ptr_eq(
            &self.source_scoped_top_level_bindings,
            &other.source_scoped_top_level_bindings,
        ) || self.source_scoped_top_level_bindings
            == other.source_scoped_top_level_bindings;
        let source_modules_eq = Arc::ptr_eq(&self.source_module_index, &other.source_module_index)
            || self.source_module_index == other.source_module_index;
        let inherited_eq = Arc::ptr_eq(&self.inherited_symbols, &other.inherited_symbols)
            || self.inherited_symbols == other.inherited_symbols;
        self.root == other.root
            && bindings_eq
            && source_modules_eq
            && inherited_eq
            && self.symbols.nodes().eq_shared(other.symbols.nodes())
            && self.names.eq_shared(&other.names)
            && self.supplemental_children == other.supplemental_children
            && self.module_symbols.eq_shared(&other.module_symbols)
    }
}

impl record_storage::Record for SymbolTable {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        let omit_sources = OMIT_SYMBOL_TABLE_SOURCES.with(Cell::get);
        output.record(|output| {
            self.symbols.write(output)?;
            self.names.write(output)?;
            if omit_sources {
                None::<Arc<SourceMap>>.write(output)?;
            } else {
                self.sources.write(output)?;
            }
            self.source_scoped_top_level_bindings.write(output)?;
            self.root.write(output)?;
            self.supplemental_children.write(output)?;
            self.module_symbols.write(output)?;
            self.source_module_index.write(output)?;
            self.inherited_symbols.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let empty = Self::default();
            let mut table = Self {
                symbols: SymbolHierarchy::read(input)?,
                names: SymbolRows::<SymbolName>::read(input)?,
                sources: Option::<Arc<SourceMap>>::read(input)?,
                source_scoped_top_level_bindings: Arc::<Vec<SourceScopedTopLevelBinding>>::read(
                    input,
                )?,
                root: SymbolHandle::read(input)?,
                supplemental_children: SupplementalChildren::read(input)?,
                module_symbols: SymbolRows::<SymbolHandle>::read(input)?,
                source_module_index: Arc::<Vec<SymbolHandle>>::read(input)?,
                inherited_symbols: Arc::<Vec<bool>>::read(input)?,
                root_names: empty.root_names,
                module_children: empty.module_children,
                binding_source_index: empty.binding_source_index,
                module_path_index: empty.module_path_index,
                module_scope_index: empty.module_scope_index,
                namespace_indexes_current: false,
            };
            table.rebuild_all_indexes();
            Ok(table)
        })
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SymbolTableBuilder {
    symbols: SymbolHierarchy,
    names: SymbolRows<SymbolName>,
    sources: Option<Arc<SourceMap>>,
    source_scoped_top_level_bindings: Vec<SourceScopedTopLevelBinding>,
    root: SymbolHandle,
}

// One compiler-owned top-level vocabulary binding for an exact source.
// The authored spelling remains unchanged; only references originating in
// `reference_source` select the same-spelled declaration authored in
// `declaration_source`, while every other source retains ordinary lookup.
#[derive(Debug, Clone, PartialEq, Eq, Hash, record_storage::Record)]
pub struct SourceScopedTopLevelBinding {
    reference_source: SourceId,
    declaration_source: SourceId,
    target: BindingTarget,
    producer: BindingProducer,
    dependency: Option<(Arc<str>, PackageKeyIdentity)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, record_storage::Record)]
enum BindingTarget {
    Declaration(Arc<str>),
    PreludeModule(Arc<str>),
    FileAlias(Arc<str>),
    ProductFileAlias(Arc<str>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, record_storage::Record)]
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

    /// Returns `(package_alias, package_identity)` when this binding crosses a dependency edge.
    pub fn dependency_edge(&self) -> Option<(&str, PackageKeyIdentity)> {
        self.dependency
            .as_ref()
            .map(|(alias, package)| (alias.as_ref(), *package))
    }

    fn prelude_namespace(&self) -> Option<&str> {
        match &self.target {
            BindingTarget::PreludeModule(import) => Some(import),
            BindingTarget::Declaration(_)
            | BindingTarget::FileAlias(_)
            | BindingTarget::ProductFileAlias(_) => None,
        }
    }

    fn binds_declaration(&self, name: &str) -> bool {
        matches!(&self.target, BindingTarget::Declaration(bound) if bound.as_ref() == name)
    }

    /* The source whose top-level references this binding scopes. */
    pub const fn reference_source(&self) -> SourceId {
        self.reference_source
    }

    /* Returns `(alias, target_source)` for file-alias and product-file-alias bindings. */
    pub fn file_alias_target(&self) -> Option<(&str, SourceId)> {
        match &self.target {
            BindingTarget::FileAlias(alias) | BindingTarget::ProductFileAlias(alias) => {
                Some((alias.as_ref(), self.declaration_source))
            }
            BindingTarget::Declaration(_) | BindingTarget::PreludeModule(_) => None,
        }
    }

    /// Returns `(alias, target_source)` for ordinary file-import aliases (`FileAlias`).
    pub fn file_import_alias(&self) -> Option<(&str, SourceId)> {
        match &self.target {
            BindingTarget::FileAlias(alias) => Some((alias.as_ref(), self.declaration_source)),
            BindingTarget::Declaration(_)
            | BindingTarget::PreludeModule(_)
            | BindingTarget::ProductFileAlias(_) => None,
        }
    }

    /// Returns `(alias, target_source)` for designated product-file aliases (`ProductFileAlias`).
    pub fn product_file_import_alias(&self) -> Option<(&str, SourceId)> {
        match &self.target {
            BindingTarget::ProductFileAlias(alias) => {
                Some((alias.as_ref(), self.declaration_source))
            }
            BindingTarget::Declaration(_)
            | BindingTarget::PreludeModule(_)
            | BindingTarget::FileAlias(_) => None,
        }
    }

    /// Returns `(namespace, target_source)` for compiler-supplied Build prelude module bindings.
    pub fn prelude_module_alias(&self) -> Option<(&str, SourceId)> {
        match &self.target {
            BindingTarget::PreludeModule(namespace) => {
                Some((namespace.as_ref(), self.declaration_source))
            }
            BindingTarget::Declaration(_)
            | BindingTarget::FileAlias(_)
            | BindingTarget::ProductFileAlias(_) => None,
        }
    }

    /// Returns `(dependency_alias, package_key)` when this import crosses a package edge.
    pub fn dependency(&self) -> Option<(&str, PackageKeyIdentity)> {
        self.dependency
            .as_ref()
            .map(|(alias, package)| (alias.as_ref(), *package))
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
        visible && symbols.file_member_path(symbol) == self.member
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
        let mut table = SymbolTable {
            symbols: self.symbols,
            names: self.names,
            sources: self.sources,
            source_scoped_top_level_bindings: Arc::new(self.source_scoped_top_level_bindings),
            root: self.root,
            supplemental_children: SupplementalChildren::default(),
            module_symbols: SymbolRows::new(),
            source_module_index: Arc::default(),
            inherited_symbols: Arc::default(),
            root_names: Arc::default(),
            module_children: Arc::default(),
            binding_source_index: Arc::default(),
            module_path_index: Arc::default(),
            module_scope_index: Arc::default(),
            namespace_indexes_current: false,
        };
        table.rebuild_all_indexes();
        table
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

pub struct SymbolChildHandles<'table> {
    contiguous: Option<SpanHandles<Symbol>>,
    supplemental: SupplementalChildHandles<'table>,
    namespace: std::slice::Iter<'table, SymbolHandle>,
    table: Option<&'table SymbolTable>,
}

impl Iterator for SymbolChildHandles<'_> {
    type Item = SymbolHandle;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if let Some(symbol) = self.contiguous.as_mut().and_then(Iterator::next) {
            return Some(symbol);
        }
        for &symbol in self.namespace.by_ref() {
            if self
                .table
                .is_none_or(|table| table.symbol_source_is_selected(symbol))
            {
                return Some(symbol);
            }
        }
        self.supplemental.next()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let contiguous = self.contiguous.as_ref().map_or(0, ExactSizeIterator::len);
        let namespace_upper = self.namespace.len();
        let namespace_lower = if self.table.is_none() {
            namespace_upper
        } else {
            0
        };
        let (extra_low, extra_high) = self.supplemental.size_hint();
        (
            contiguous
                .saturating_add(namespace_lower)
                .saturating_add(extra_low),
            extra_high.and_then(|high| {
                contiguous
                    .checked_add(namespace_upper)
                    .and_then(|base| base.checked_add(high))
            }),
        )
    }

    // Skip whole slices by length: builtin lookups index the root's children by
    // ordinal, and stepping through them one at a time was measurable.
    fn nth(&mut self, mut remaining: usize) -> Option<Self::Item> {
        if let Some(contiguous) = self.contiguous.as_mut() {
            let length = contiguous.len();
            if remaining < length {
                return contiguous.nth(remaining);
            }
            remaining -= length;
            let _ = contiguous.nth(length);
        }
        if let Some(table) = self.table {
            for &symbol in self.namespace.by_ref() {
                if table.symbol_source_is_selected(symbol) {
                    if remaining == 0 {
                        return Some(symbol);
                    }
                    remaining -= 1;
                }
            }
        } else {
            let length = self.namespace.len();
            if remaining < length {
                return self.namespace.nth(remaining).copied();
            }
            remaining -= length;
            let _ = self.namespace.nth(length);
        }
        self.supplemental.nth(remaining)
    }
}

pub struct SymbolTableExtension {
    table: SymbolTable,
    appended_roots: Vec<HandleSpan<Symbol>>, // Batches queued for incremental overlay update on `finish`.
    bindings_or_sources_changed: bool, // Forces `rebuild_binding_source_index` when indices stay current.
}

impl SymbolTableExtension {
    pub fn insert_top_level<'name>(
        &mut self,
        declarations: impl IntoIterator<Item = (SymbolKind, SymbolNameRef<'name>)>,
    ) -> Vec<SymbolHandle> {
        let root = self.table.root;
        let span = self.table.append_children_raw(
            root,
            declarations
                .into_iter()
                .map(|(kind, name)| (SymbolHandle::invalid(), kind, name)),
        );
        if self.table.namespace_indexes_current && !span.is_empty() {
            self.appended_roots.push(span);
        }
        SymbolTableBuilder::child_handles(span).collect()
    }

    /* Append beneath an existing declaration while retaining its exact node. */
    pub fn append_children<'name>(
        &mut self,
        parent: SymbolHandle,
        children: impl IntoIterator<Item = (SymbolKind, SymbolNameRef<'name>)>,
    ) -> HandleSpan<Symbol> {
        let span = self.table.append_children_raw(
            parent,
            children
                .into_iter()
                .map(|(kind, name)| (SymbolHandle::invalid(), kind, name)),
        );
        if parent == self.table.root && self.table.namespace_indexes_current && !span.is_empty() {
            self.appended_roots.push(span);
        }
        span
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
        self.table.namespace_indexes_current &= parent != self.table.root;
        self.table.symbols.insert_children(parent, children)
    }

    pub fn finish(mut self) -> SymbolTable {
        if self.table.namespace_indexes_current {
            if !self.appended_roots.is_empty() {
                self.table.record_root_children_spans(&self.appended_roots);
            }
            if self.bindings_or_sources_changed {
                // Visibility and loader imports are specific to this activation.
                self.table.rebuild_binding_source_index();
            }
        } else {
            self.table.rebuild_all_indexes();
        }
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
        SymbolNameRef::Borrowed(_) | SymbolNameRef::Source(_) | SymbolNameRef::Static(_) => None,
    };
    SymbolName::from_ref_with_text(name, text)
}
