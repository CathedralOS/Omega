/*
    Shared declaration selection before complete symbol assignment.

    `ConstantSelection::with_shared_base` collects declaration headers, builds
    a partial namespace with imports and builtin names, and exposes exact lookup
    for constants, nominal carriers, domains and traits. Given a retained base,
    it extends the same namespace for generated source. Preparation, initializer handling
    and resolution share this owner; generic-data synthesis is one consumer.
    Transient symbols remain private and do not escape into normalized syntax.
*/

mod declarations;
mod domains;
mod lookup;

pub(crate) use lookup::{
    GenericApplicationSubstitution, RootDeclarations, RootHeaders, has_deferred_const_argument,
    resolved_generic_argument, substituted_generic_arguments, type_mentions_parameters,
};

use crate::tables::syntax_items;
use std::sync::Arc;

use crate::source_inputs::SourceMap;
use crate::source_resolved::type_aliases::AliasBody;
use crate::source_symbols::{
    SourceScopedTopLevelBinding, SymbolTable, SymbolTableBuilder, builtin_function_symbols,
    builtin_type_symbols,
};
use diagnostics::Diagnostic;
use symbols::{SymbolKind, SymbolNameRef};
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{DataDefinition, DataMember, Item};

/* Scratch declaration roles, not parameter payloads or admission evidence. */
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum GenericParameterRole {
    Type,
    PackageWitness,
    Implementation,
    Const,
    Value,
    Machine,
    Proposition,
    Proof,
}

/// Parameter roles and lifetime count belong to the same selected declaration.
pub(super) struct GenericHeader {
    pub(super) roles: Vec<GenericParameterRole>,
    pub(super) lifetimes: usize,
}

/// Match authored opening markers with their package slots. Public arguments never
/// consume a witness slot, even when the declaration interleaves the two kinds.
pub(crate) fn package_opening_positions<'syntax>(
    syntax: &'syntax SyntaxTrees,
    head: &Identifier,
    formals: &[GenericParameterRole],
    arguments: &[syntax_trees::types::TypeReferenceHandle],
) -> Result<Vec<(usize, &'syntax Identifier)>, Diagnostic> {
    let mut openings = Vec::new();
    let mut actual = arguments.iter().peekable();
    for (position, role) in formals.iter().enumerate() {
        let marker = actual.peek().and_then(|handle| {
            match syntax.type_references.type_reference(**handle) {
                syntax_trees::types::TypeReferenceNode::SomeOpening(name) => Some(name),
                _ => None,
            }
        });
        if *role == GenericParameterRole::PackageWitness {
            if let Some(name) = marker {
                openings.push((position, name));
                actual.next();
            }
        } else if let Some(name) = marker {
            return Err(
                Diagnostic::error("a named opening must occupy a declared `some` slot")
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidPackageOpening)
                    .with_source_span(name.source_span()),
            );
        } else if actual.next().is_none() {
            return Err(
                Diagnostic::error("a package annotation omits a public argument")
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::PackageArgumentCountMismatch,
                    )
                    .with_source_span(head.source_span()),
            );
        }
    }
    if actual.next().is_some() {
        return Err(Diagnostic::error(
            "a package annotation supplies arguments beyond its declared slots",
        )
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidPackageOpening)
        .with_source_span(head.source_span()));
    }
    Ok(openings)
}

/* Private selection state; transient symbols never escape into normalized syntax. */
#[derive(Clone, Default)]
struct RootHeaderIndex(Arc<std::sync::Mutex<Option<IndexedRootHeaders>>>);

struct IndexedRootHeaders {
    handles_ptr: usize,
    root_count: usize,
    first: Option<syntax_trees::item::ItemHandle>,
    last: Option<syntax_trees::item::ItemHandle>,
    headers: Arc<RootHeaders>,
}

impl PartialEq for RootHeaderIndex {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for RootHeaderIndex {}

impl std::fmt::Debug for RootHeaderIndex {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("RootHeaderIndex")
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub(crate) struct ConstantSelection<'base> {
    symbols: SymbolTable,
    alias_bodies: Arc<[(source_text::SourceSpan, AliasBody)]>,
    retained: Option<SelectionBase<'base>>,
    // Geometry is derived for one structural-completion pass from its actual
    // resolved owner. A resumed pass reconstructs it from that owner's tree.
    #[record(skip)]
    array_lengths: Vec<(source_text::SourceSpan, Option<usize>)>,
    // Name-span index for the active `SyntaxTrees` forest, keyed by slice
    // identity and boundary handles so forest growth refreshes cleanly.
    #[record(skip)]
    root_headers: RootHeaderIndex,
}

/*
    Ephemeral syntax normalization borrows its predecessor; a deferred resolver
    owns that same predecessor across later body demands.
*/
#[derive(Debug, Clone, PartialEq, Eq)]
enum SelectionBase<'base> {
    Borrowed(&'base crate::source_resolved::SymbolResolvedTrees),
    Shared(Arc<crate::source_resolved::SymbolResolvedTrees>),
}

impl std::ops::Deref for SelectionBase<'_> {
    type Target = crate::source_resolved::SymbolResolvedTrees;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Borrowed(base) => base,
            Self::Shared(base) => base,
        }
    }
}

/*
    Representation adapters share the same immutable Core declaration contract.
    Neither a display name nor an opaque supply mode alone selects this meaning.
*/
pub(crate) fn is_core_layout_storage_source(
    symbols: &SymbolTable,
    name: &str,
    supply_mode: language_core::DataSupplyMode,
    reference: source_text::SourceSpan,
) -> bool {
    name == language_core::layout_storage::CONSTRUCTOR_NAME
        && supply_mode == language_core::DataSupplyMode::BoundaryOpaque
        && symbols.bundled_core_file(reference)
            == Some(language_core::bundled_files::BundledFile::CoreLayout)
}

impl<'base> ConstantSelection<'base> {
    /*
        Preserve header identities while replacing lookup membership. Pending
        bodies must not resolve against a declaration excluded by this consumer.
    */
    pub(crate) fn activate_sources(
        mut self,
        sources: Arc<SourceMap>,
        bindings: Vec<SourceScopedTopLevelBinding>,
    ) -> Result<Self, Vec<Diagnostic>> {
        self.symbols =
            self.symbols
                .begin_source_activation(Arc::clone(&sources), bindings.clone())
                .map_err(|reason| {
                    vec![Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                    )]
                })?
                .finish();
        if let Some(base) = self.retained.take() {
            let mut base = (*base).clone();
            base.symbols = base
                .symbols
                .begin_source_activation(sources, bindings)
                .map_err(|reason| {
                    vec![Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                    )]
                })?
                .finish();
            self.retained = Some(SelectionBase::Shared(Arc::new(base)));
        }
        Ok(self)
    }

    pub(crate) fn retained_base(&self) -> Option<&crate::source_resolved::SymbolResolvedTrees> {
        self.retained.as_deref()
    }

    /*
        Early declaration consumers share the prepared namespace's visibility
        and import identities. These handles belong to this header table;
        consumers rejoin declarations before publishing resolved symbols.
    */
    pub(crate) fn header_symbols(&self) -> &SymbolTable {
        &self.symbols
    }

    /*
        The namespace boundary for early declaration consistency, including
        dependency purpose. A logical path alone is not a foreign owner.
    */
    pub(crate) fn same_checked_package(
        &self,
        left: source_text::SourceSpan,
        right: source_text::SourceSpan,
    ) -> bool {
        self.symbols.same_source_package(left, right)
    }

    /// A selection with no retained base. Resolution builds its one selection
    /// with `with_shared_base` and threads it to every consumer; only tests
    /// build a standalone selection.
    #[cfg(test)]
    pub(crate) fn new(
        syntax: &SyntaxTrees,
        sources: Option<Arc<SourceMap>>,
        bindings: Vec<SourceScopedTopLevelBinding>,
    ) -> Result<Self, Vec<Diagnostic>> {
        Self::with_retained_base(syntax, sources, bindings, None)
    }

    pub(crate) fn with_shared_base(
        syntax: &SyntaxTrees,
        sources: Option<Arc<SourceMap>>,
        bindings: Vec<SourceScopedTopLevelBinding>,
        base: Option<Arc<crate::source_resolved::SymbolResolvedTrees>>,
    ) -> Result<ConstantSelection<'static>, Vec<Diagnostic>> {
        let ConstantSelection {
            symbols,
            alias_bodies,
            root_headers,
            ..
        } = ConstantSelection::with_retained_base(syntax, sources, bindings, base.as_deref())?;
        Ok(ConstantSelection {
            symbols,
            alias_bodies,
            array_lengths: Vec::new(),
            retained: base.map(SelectionBase::Shared),
            root_headers,
        })
    }

    pub(crate) fn with_retained_base(
        syntax: &SyntaxTrees,
        sources: Option<Arc<SourceMap>>,
        bindings: Vec<SourceScopedTopLevelBinding>,
        retained: Option<&'base crate::source_resolved::SymbolResolvedTrees>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut namespaces = crate::names::NamespaceDeclarations::default();
        let mut declarations = Vec::new();
        for item in syntax.root_items() {
            match item {
                Item::Const(definition) => declarations.push((
                    SymbolKind::Const,
                    crate::constants::semantic_const_name(syntax, definition),
                    definition.name.source_span(),
                    None,
                )),
                Item::Data(definition) => declarations.push((
                    SymbolKind::Data,
                    definition.name.as_str(syntax).to_owned(),
                    definition.name.source_span(),
                    Some(definition),
                )),
                Item::TypeAlias(definition) => declarations.push((
                    SymbolKind::TypeAlias,
                    definition.name.as_str(syntax).to_owned(),
                    definition.name.source_span(),
                    None,
                )),
                Item::Domain(definition) => declarations.push((
                    SymbolKind::Domain,
                    definition.name.as_str(syntax).to_owned(),
                    definition.name.source_span(),
                    None,
                )),
                Item::Trait(definition) => declarations.push((
                    SymbolKind::Trait,
                    definition.name.as_str(syntax).to_owned(),
                    definition.name.source_span(),
                    None,
                )),
                Item::Machine(definition) => declarations.push((
                    SymbolKind::Machine,
                    definition.name.as_str(syntax).to_owned(),
                    definition.name.source_span(),
                    None,
                )),
                Item::Conformance(definition) => {
                    if let Some(name) = &definition.alias {
                        declarations.push((
                            SymbolKind::Conformance,
                            name.as_str(syntax).to_owned(),
                            name.source_span(),
                            None,
                        ));
                    }
                }
                Item::Use(import) => namespaces.record_import(syntax, import),
                _ => {}
            }
        }
        let header_names = || {
            declarations.iter().map(|(kind, name, span, _)| {
                (
                    *kind,
                    SymbolNameRef::OwnedSource {
                        value: name,
                        source_span: *span,
                    },
                )
            })
        };
        let mut symbols = if let Some(base) = retained {
            let mut builder = base.symbols.clone().begin_extension(sources, bindings);
            let symbols = builder.insert_top_level(header_names());
            for (symbol, (_, _, _, definition)) in symbols.into_iter().zip(&declarations) {
                if let Some(definition) = definition {
                    append_variants(&mut builder, syntax, symbol, definition);
                }
            }
            builder.finish()
        } else {
            let mut builder =
                SymbolTableBuilder::with_sources_and_top_level_bindings(sources, bindings);
            let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
            let builtin_types = builtin_type_symbols();
            let builtin_functions = builtin_function_symbols();
            let builtin_count = builtin_types.len() + builtin_functions.len();
            let children = builder.insert_children(
                root,
                builtin_types
                    .into_iter()
                    .chain(builtin_functions)
                    .chain(header_names()),
            );
            for (symbol, (_, _, _, definition)) in SymbolTableBuilder::child_handles(children)
                .skip(builtin_count)
                .zip(&declarations)
            {
                if let Some(definition) = definition {
                    append_variants(&mut builder, syntax, symbol, definition);
                }
            }
            builder.finish()
        };
        crate::names::spelled_integers(syntax).install(&mut symbols);
        namespaces.register(&mut symbols)?;
        Ok(Self {
            symbols,
            alias_bodies: AliasBody::collect(syntax).into(),
            retained: retained.map(SelectionBase::Borrowed),
            array_lengths: Vec::new(),
            root_headers: RootHeaderIndex::default(),
        })
    }

    pub(super) fn root_headers(&self, syntax: &SyntaxTrees) -> Arc<RootHeaders> {
        let handles = syntax.root_item_handles();
        let handles_ptr = handles.as_ptr() as usize;
        let root_count = handles.len();
        let first = handles.first().copied();
        let last = handles.last().copied();
        let mut guard = self
            .root_headers
            .0
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        if let Some(indexed) = guard.as_ref()
            && indexed.handles_ptr == handles_ptr
            && indexed.root_count == root_count
            && indexed.first == first
            && indexed.last == last
        {
            return Arc::clone(&indexed.headers);
        }
        let headers = Arc::new(RootHeaders::of(syntax));
        *guard = Some(IndexedRootHeaders {
            handles_ptr,
            root_count,
            first,
            last,
            headers: Arc::clone(&headers),
        });
        headers
    }

    /*
        Select an exposed family after the caller has bound the authored
        carrier prefix to the enclosing declaration's exact type binder.
        Fixed-carrier families cannot classify that arbitrary open carrier.
        The returned address keeps declaration ownership when the carrier is
        substituted; the caller must retain the original occurrence's span.
    */
    pub(super) fn generic_carrier_domain_address(
        &self,
        syntax: &SyntaxTrees,
        leaf: &str,
        reference: source_text::SourceSpan,
    ) -> Option<String> {
        if reference.span.start == reference.span.end || leaf.contains("::") {
            return None;
        }
        let mut candidates = Vec::new();
        for &symbol in self.symbols.root_domain_children_with_leaf(leaf) {
            if self.symbols.name(symbol) != leaf
                || !self
                    .symbols
                    .source_reference_can_see_symbol(reference, symbol)
            {
                continue;
            }
            let exposed = self.symbols.source_domain_is_exposed(reference, symbol);
            if !exposed {
                continue;
            }
            let source_span = self.symbols.symbol_source_span(symbol);
            let syntax_generic_carrier = source_span.is_some_and(|span| {
                let headers = self.root_headers(syntax);
                headers.at(span).any(|handle| {
                    let Some(domain) = syntax.root_item(handle).as_domain() else {
                        return false;
                    };
                    if domain.name.source_span() != span || domain.name.as_str(syntax) != leaf {
                        return false;
                    }
                    let Some(parameter) =
                        syntax.items.type_parameters(domain.type_parameters).first()
                    else {
                        return false;
                    };
                    matches!(parameter.kind, syntax_trees::item::TypeParameterKind::Type)
                        && matches!(
                            syntax.type_references.type_reference(domain.target_type),
                            syntax_trees::types::TypeReferenceNode::Named(name)
                                if name.as_str(syntax) == parameter.name.as_str(syntax)
                        )
                })
            });
            let retained_generic_carrier = self.retained.as_deref().is_some_and(|retained| {
                retained.domain_definitions.iter().any(|domain| {
                    if domain.symbol != symbol {
                        return false;
                    }
                    let Some(parameter) = retained
                        .data_type_parameters(domain.type_parameters)
                        .first()
                    else {
                        return false;
                    };
                    matches!(
                        parameter.kind,
                        crate::source_resolved::data::TypeParameterKind::Type
                    ) && matches!(
                        &domain.target_type,
                        crate::source_resolved::types::TypeReference::Named { symbol, .. }
                            if parameter.symbol.is_valid() && *symbol == parameter.symbol
                    )
                })
            });
            if syntax_generic_carrier || retained_generic_carrier {
                candidates.push(symbol);
            }
        }
        let first = *candidates.first()?;
        let address = self.symbols.display_path(first, "::");
        if candidates.iter().any(|candidate| {
            self.symbols.display_path(*candidate, "::") != address
                || !self.symbols.same_symbol_source_package(first, *candidate)
        }) {
            return None;
        }
        let selects_family = |address: &str| {
            self.symbols.find_top_level_by_name_and_kinds_from_source(
                address,
                &[SymbolKind::Domain],
                reference,
            ) == Some(first)
        };
        if selects_family(&address) {
            return Some(address);
        }
        for path in self.symbols.prelude_module_paths(reference.source_id) {
            let target = self
                .symbols
                .prelude_module_target(reference.source_id, path);
            let address = if target == Some(first) {
                path.to_owned()
            } else if self
                .symbols
                .prelude_module_exposes_domain(reference, path, first)
            {
                format!("{path}::{leaf}")
            } else {
                continue;
            };
            if selects_family(&address) {
                return Some(address);
            }
        }
        None
    }

    pub(super) fn retained_identity(
        &self,
        syntax_trees: &syntax_trees::SyntaxTrees,
        name: &Identifier,
        kind: SymbolKind,
    ) -> Option<symbols::SymbolHandle> {
        let selected = self.symbols.find_top_level_by_name_and_kinds_from_source(
            name.as_str(syntax_trees),
            &[kind],
            name.source_span(),
        )?;
        let retained = self.retained.as_deref()?;
        if !retained.symbols.symbols().nodes().is_valid(selected) {
            return None;
        }
        (retained.symbols.get(selected).kind == kind).then_some(selected)
    }

    /*
        Rejoin an already selected nominal owner to one retained header. This
        exposes its telescope without selecting again by spelling or deciding
        whether a caller's type application is complete.
    */
    pub(super) fn retained_data_header(
        &self,
        selected: symbols::SymbolHandle,
    ) -> Option<&crate::source_resolved::data::DataDefinition> {
        let mut definitions = self
            .retained
            .as_deref()?
            .data_definitions
            .iter()
            .filter(|definition| definition.symbol == selected);
        let definition = definitions.next()?;
        definitions.next().is_none().then_some(definition)
    }
}

fn append_variants(
    builder: &mut impl crate::source_symbols::SymbolTableAppender,
    syntax: &SyntaxTrees,
    symbol: symbols::SymbolHandle,
    definition: &DataDefinition,
) {
    builder.insert_children(
        symbol,
        syntax_items(syntax)
            .data_members(definition.members)
            .iter()
            .filter_map(|member| {
                let DataMember::Variant(variant) = member else {
                    return None;
                };
                Some((
                    SymbolKind::Variant,
                    SymbolNameRef::OwnedSource {
                        value: variant.name.as_str(syntax),
                        source_span: variant.name.source_span(),
                    },
                ))
            }),
    );
}

/*
    The argument bindings one closed generic application establishes for its
    selected template's parameters: `Pair<u64>` binds `T` to the `u64` spelling.
    Bindings only name arguments that already exist as handles; a member type
    still spelling an open parameter resolves one application level at a time
    rather than materializing a substituted handle inside an immutable forest.
*/

/*
    Only the deferred frontier's owned predecessor is persistent. Normalization's
    temporary borrow cannot escape as an independently restorable source owner.
*/
impl record_storage::Record for SelectionBase<'_> {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        match self {
            Self::Shared(base) => record_storage::Record::write(base, output),
            Self::Borrowed(_) => {
                Err(output.error("borrowed declaration selection is not a persistent frontier"))
            }
        }
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        record_storage::Record::read(input).map(Self::Shared)
    }
}

#[cfg(test)]
mod retained_namespace_tests {
    use super::*;
    #[test]
    fn early_declaration_selection_retains_directory_namespace_names() {
        let mut files = SourceMap::default();
        let source = files
            .add_with_metadata(
                "package/example/definitions.omg".into(),
                "imported".into(),
                "package".into(),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let syntax = SyntaxTrees::new(source);
        let selection = ConstantSelection::new(&syntax, Some(Arc::new(files)), Vec::new()).unwrap();
        let symbols = selection.header_symbols();
        assert_eq!(
            symbols.display_path(symbols.source_module(source), "::"),
            "example"
        );
    }
}
