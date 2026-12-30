use super::super::{declaration_lookup, member_identities};

/// Flat root-item slices built in one pass over `SyntaxTrees` so package review
/// never repeats O(N) scans over `ast.root_item_handles()`.
struct PackageDeclarationIndex {
    domains: Box<[syntax_trees::item::ItemHandle]>,
    boundary_traits: Box<[syntax_trees::item::ItemHandle]>,
    named_conformances: Box<[syntax_trees::item::ItemHandle]>,
}

impl PackageDeclarationIndex {
    fn from_syntax(ast: &syntax_trees::SyntaxTrees) -> Self {
        let mut domains = Vec::new();
        let mut boundary_traits = Vec::new();
        let mut named_conformances = Vec::new();
        for &handle in ast.root_item_handles() {
            match ast.root_item(handle) {
                syntax_trees::item::Item::Domain(_) => domains.push(handle),
                syntax_trees::item::Item::Trait(definition) if definition.is_boundary => {
                    boundary_traits.push(handle);
                }
                syntax_trees::item::Item::Conformance(witness) if witness.alias.is_some() => {
                    named_conformances.push(handle);
                }
                syntax_trees::item::Item::Trait(_)
                | syntax_trees::item::Item::Conformance(_)
                | syntax_trees::item::Item::Machine(_)
                | syntax_trees::item::Item::Data(_)
                | syntax_trees::item::Item::TypeAlias(_)
                | syntax_trees::item::Item::Const(_)
                | syntax_trees::item::Item::Capability(_)
                | syntax_trees::item::Item::Measure(_)
                | syntax_trees::item::Item::Use(_)
                | syntax_trees::item::Item::Package(_) => {}
            }
        }
        Self {
            domains: domains.into_boxed_slice(),
            boundary_traits: boundary_traits.into_boxed_slice(),
            named_conformances: named_conformances.into_boxed_slice(),
        }
    }
}

/// Marker error returned when multiple non-`Use` root declarations share one `SymbolId`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AmbiguousRootItem;

/// Package review needs the exact declaration bindings used during lowering,
/// including declarations with no executable body. Keep them only for review.
pub struct PackageDeclarations {
    pub syntax: symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    pub bodies: Vec<(u32, semantic_vocabulary::MachineId)>,
    pub indexed_helpers:
        Vec<prepared_typed_trees_to_lowered_program::side_table_lowering::IndexedHelper>,
    pub erased_private_machines: Vec<u32>,
    pub service_owners: Vec<Option<u32>>,
    index: PackageDeclarationIndex,
}

impl PackageDeclarations {
    pub fn new(
        syntax: symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
        bodies: Vec<(u32, semantic_vocabulary::MachineId)>,
        indexed_helpers: Vec<
            prepared_typed_trees_to_lowered_program::side_table_lowering::IndexedHelper,
        >,
        erased_private_machines: Vec<u32>,
        service_owners: Vec<Option<u32>>,
    ) -> Self {
        let index = PackageDeclarationIndex::from_syntax(&syntax.ast);
        Self {
            syntax,
            bodies,
            indexed_helpers,
            erased_private_machines,
            service_owners,
            index,
        }
    }

    #[inline]
    pub fn lookup_unique_or_ambiguous_item(
        &self,
        symbol: symbol_resolved_trees::side_table::SymbolId,
    ) -> Result<Option<syntax_trees::item::ItemHandle>, AmbiguousRootItem> {
        match self
            .syntax
            .resolved
            .lookup_root_item_for_symbol(&self.syntax.ast, symbol)
        {
            symbol_resolved_trees::side_table::RootItemLookup::Unique(handle) => Ok(Some(handle)),
            symbol_resolved_trees::side_table::RootItemLookup::Absent => Ok(None),
            symbol_resolved_trees::side_table::RootItemLookup::Ambiguous => Err(AmbiguousRootItem),
        }
    }

    #[inline]
    pub fn unique_item_for_symbol(
        &self,
        symbol: symbol_resolved_trees::side_table::SymbolId,
    ) -> Option<syntax_trees::item::ItemHandle> {
        self.syntax
            .resolved
            .unique_item_for_symbol(&self.syntax.ast, symbol)
    }

    #[inline]
    pub fn unique_item_for_raw_symbol(&self, raw: u32) -> Option<syntax_trees::item::ItemHandle> {
        let symbol = symbol_resolved_trees::side_table::SymbolId::new(raw)?;
        self.unique_item_for_symbol(symbol)
    }

    #[inline]
    pub fn boundary_trait_owner_for_raw_symbol(&self, raw: u32) -> Option<(u32, u32)> {
        let symbol = symbol_resolved_trees::side_table::SymbolId::new(raw)?;
        let (owner, ordinal) = self.syntax.resolved.trait_method(symbol)?;
        Some((owner.raw(), ordinal))
    }

    #[inline]
    pub fn conformance_member_location_for_raw_symbol(
        &self,
        raw: u32,
    ) -> Option<(syntax_trees::item::ItemHandle, usize)> {
        let symbol = symbol_resolved_trees::side_table::SymbolId::new(raw)?;
        let (owner, ordinal) = self.syntax.resolved.conformance_member_location(symbol)?;
        let handle = self.unique_item_for_symbol(owner)?;
        Some((handle, ordinal as usize))
    }

    #[inline]
    pub fn has_root_item_for_symbol(
        &self,
        symbol: symbol_resolved_trees::side_table::SymbolId,
    ) -> bool {
        self.syntax.resolved.has_root_item_for_symbol(symbol)
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn from_test_source_map(
        files: &crate::source_inputs::SourceMap,
        imports: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
    ) -> Self {
        use std::sync::Arc;
        let mut syntax = syntax_trees::SyntaxTrees::default();
        let mut scratch = tokens::TokenScratch::default();
        for file in files.selected_files() {
            let lexed = source_lexer::lex_unit_reusing(file.source.as_ref(), &mut scratch)
                .expect("lex test source");
            source_parser::parse_with_shared_source(
                &mut syntax,
                file.source_id,
                source_files::SlabStr::from(file.source.as_ref()),
                &lexed,
            )
            .expect("parse test source");
        }
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest {
                syntax,
                sources: Some(Arc::new(files.clone())),
                top_level_bindings: imports,
            },
            syntax_trees_to_symbol_resolved_trees::ResolutionOptions::default(),
        );
        assert!(
            resolved.is_ok(),
            "stage 02 refusals: {:?}",
            resolved.side_table.refusals()
        );
        let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
        assert!(
            typed.is_ok(),
            "stage 03 refusals: {:?}",
            typed.typing_diagnostics()
        );
        Self::new(typed, Vec::new(), Vec::new(), Vec::new(), Vec::new())
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn clear_expression_symbol_for_test(
        &mut self,
        expression: syntax_trees::expression::ExpressionHandle,
    ) {
        self.syntax
            .resolved
            .expr_syms
            .clear(&self.syntax.dense_index.expressions, expression);
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn clear_static_descriptors_for_test(&mut self) {
        self.syntax.resolved.clear_static_descriptors();
    }

    #[inline]
    pub fn domain_items(&self) -> &[syntax_trees::item::ItemHandle] {
        &self.index.domains
    }

    #[inline]
    pub fn boundary_trait_items(&self) -> &[syntax_trees::item::ItemHandle] {
        &self.index.boundary_traits
    }

    #[inline]
    pub fn named_conformance_items(&self) -> &[syntax_trees::item::ItemHandle] {
        &self.index.named_conformances
    }

    /// Use the same resolved declaration identities as contract lowering in Stage 05.
    fn intrinsic(
        &self,
        expression: syntax_trees::expression::ExpressionHandle,
    ) -> Option<symbol_resolved_trees::side_table::IntrinsicDeclaration> {
        let syntax = &self.syntax;
        let symbol = syntax
            .resolved
            .expression_symbol(&syntax.dense_index, expression)?;
        syntax.resolved.intrinsic(symbol.raw())
    }

    pub fn is_integer_embed(&self, expression: syntax_trees::expression::ExpressionHandle) -> bool {
        self.intrinsic(expression)
            == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Embed)
    }

    pub fn is_address_bound(&self, expression: syntax_trees::expression::ExpressionHandle) -> bool {
        self.intrinsic(expression)
            == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::AddressBound)
    }

    pub fn is_old(&self, expression: syntax_trees::expression::ExpressionHandle) -> bool {
        self.intrinsic(expression)
            == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Old)
    }

    /// Match a resolved built-in `size_of::<T>()` or `align_of::<T>()` call route.
    pub fn data_layout_query(
        &self,
        expression: syntax_trees::expression::ExpressionHandle,
    ) -> Option<language_core::data_layout_queries::DataLayoutQueryKind> {
        let syntax = &self.syntax;
        match syntax
            .resolved
            .call_route_for_expression(&syntax.dense_index, expression)
            .map(|route| route.kind)
        {
            Some(symbol_resolved_trees::side_table::CallRouteKind::DataLayout(query)) => {
                Some(query)
            }
            _ => None,
        }
    }

    pub fn is_representation_trait(
        &self,
        files: &crate::source_inputs::SourceMap,
        schema: &syntax_trees::item::TraitDefinition,
    ) -> bool {
        declaration_lookup::opaque_representations::is_representation_trait(
            &self.syntax.ast,
            files,
            schema,
        )
    }
    pub fn signature_type(
        &self,
        files: &crate::source_inputs::SourceMap,
        reference: syntax_trees::types::TypeReferenceHandle,
    ) -> Result<String, String> {
        member_identities::review_type(&self.syntax, files, reference)
    }

    pub fn authenticated_layout_subject(
        &self,
        files: &crate::source_inputs::SourceMap,
        carrier: typed_trees::side_table::TypeId,
    ) -> Option<typed_trees::side_table::TypeId> {
        member_identities::authenticated_layout_subject(&self.syntax, files, carrier)
    }

    pub fn builtin_generic_constructor(
        &self,
        reference: syntax_trees::types::TypeReferenceHandle,
    ) -> Option<&'static str> {
        let symbol = self
            .syntax
            .resolved
            .type_symbol(&self.syntax.dense_index, reference)?;
        match self.syntax.resolved.intrinsic(symbol.raw()) {
            Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Atomic) => Some("Atomic"),
            Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::TypeWitness) => {
                Some("Type")
            }
            Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Unsigned) => Some("u"),
            Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Signed) => Some("i"),
            _ => None,
        }
    }
}

pub(crate) fn in_contract(ast: &syntax_trees::SyntaxTrees, span: source_text::SourceSpan) -> bool {
    use syntax_trees::item::{Item, ProofFact};
    ast.root_items().any(|item| {
        let Item::Machine(machine) = item else {
            return false;
        };
        ast.items
            .capability_contracts(machine.contracts)
            .iter()
            .chain(
                ast.items
                    .state_handles(machine.states)
                    .iter()
                    .flat_map(|&handle| {
                        ast.items
                            .capability_contracts(ast.items.state(handle).contracts)
                    }),
            )
            .flat_map(|clause| ast.items.proof_facts(clause.facts))
            .any(|fact| {
                let ProofFact::Expression(expression) = fact else {
                    return false;
                };
                let clause = ast.expressions.source_span(*expression);
                clause.source_id == span.source_id
                    && clause.span.start <= span.span.start
                    && span.span.end <= clause.span.end
            })
    })
}
