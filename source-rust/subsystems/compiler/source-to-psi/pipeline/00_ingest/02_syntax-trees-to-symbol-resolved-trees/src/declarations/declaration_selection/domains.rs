//! Domain reachability, pooling, and identity lookup within a
//! `ConstantSelection`.

use super::{ConstantSelection, RootHeaders};
use crate::tables::syntax_type_references;
use symbols::SymbolKind;
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{DomainDefinition, Item};

impl<'base> ConstantSelection<'base> {
    pub(in crate::declarations) fn retained_domain_identity(
        &self,
        syntax_trees: &syntax_trees::SyntaxTrees,
        carrier: &Identifier,
        name: &Identifier,
    ) -> Option<symbols::SymbolHandle> {
        let carrier = self.symbols.find_top_level_by_name_and_kinds_from_source(
            carrier.as_str(syntax_trees),
            &[SymbolKind::BuiltinType, SymbolKind::Data],
            carrier.source_span(),
        )?;
        let retained = self.retained.as_deref()?;
        if !retained.symbols.symbols().nodes().is_valid(carrier) {
            return None;
        }
        if !matches!(
            retained.symbols.get(carrier).kind,
            SymbolKind::BuiltinType | SymbolKind::Data
        ) {
            return None;
        }
        let qualified = if name.as_str(syntax_trees).contains("::") {
            self.symbols.find_top_level_by_name_and_kinds_from_source(
                name.as_str(syntax_trees),
                &[SymbolKind::Domain],
                name.source_span(),
            )?
        } else {
            symbols::SymbolHandle::invalid()
        };
        let mut candidates = retained.domain_definitions.iter().filter(|domain| {
        matches!(&domain.target_type, crate::source_resolved::types::TypeReference::Named { symbol, .. } if *symbol == carrier)
            && (if qualified.is_valid() {
                domain.symbol == qualified
            } else {
                domain.name.as_str().rsplit("::").next() == Some(name.as_str(syntax_trees))
            })
            && self.symbols.source_reference_can_see_symbol(name.source_span(), domain.symbol)
    });
        let selected = candidates.next()?.symbol;
        candidates.next().is_none().then_some(selected)
    }

    /*
        Whether one top-level domain symbol is visible to `reference` and
        reachable under module name law for the authored spelling — qualified
        paths name their exact declaration, relative and leaf spellings need
        the module's own source or a narrow import, and unmoduled domains keep
        root scope.
    */
    fn domain_symbol_is_reachable(
        &self,
        symbol: symbols::SymbolHandle,
        selected: symbols::SymbolHandle,
        authored: &str,
        reference: source_text::SourceSpan,
    ) -> bool {
        if selected == symbol {
            return true;
        }
        // Test the kind before rendering a path: most root symbols are not
        // domains, and `display_path` allocates for each one it renders.
        if self.symbols.get(symbol).kind != SymbolKind::Domain {
            return false;
        }
        if authored.contains("::") && self.symbols.display_path_eq(symbol, authored) {
            return false;
        }
        self.symbols
            .source_reference_can_see_symbol(reference, symbol)
            && crate::names::domain_name_reaches(
                &self.symbols,
                symbol,
                self.symbols.name(symbol),
                authored,
                reference,
            )
    }

    /*
        The root symbols `domain_symbol_is_reachable` can accept for `authored`
        and these selections. Non-file-alias lookups can only accept a selected
        symbol itself or a root domain with the same leaf segment as `authored`.
    */
    fn visit_reachable_domain_candidates(
        &self,
        authored: &str,
        file_alias: bool,
        selected: &[symbols::SymbolHandle],
        mut visit: impl FnMut(symbols::SymbolHandle) -> bool,
    ) {
        if file_alias {
            if selected.iter().all(|symbol| {
                !symbol.is_valid() || self.symbols.get(*symbol).kind == SymbolKind::Domain
            }) {
                for symbol in self.symbols.root_domain_children() {
                    if !visit(symbol) {
                        return;
                    }
                }
            } else {
                for symbol in self
                    .symbols
                    .child_handles(self.symbols.root())
                    .into_iter()
                    .flatten()
                {
                    if !visit(symbol) {
                        return;
                    }
                }
            }
            return;
        }

        let authored_leaf = authored
            .rsplit_once("::")
            .map_or(authored, |(_, leaf)| leaf);
        let leaf_candidates = self.symbols.root_domain_children_with_leaf(authored_leaf);
        for (index, &symbol) in selected.iter().enumerate() {
            if !symbol.is_valid()
                || selected[..index].contains(&symbol)
                || leaf_candidates.contains(&symbol)
                || self.symbols.get(symbol).parent != self.symbols.root()
            {
                continue;
            }
            if !visit(symbol) {
                return;
            }
        }
        for &symbol in leaf_candidates {
            if !visit(symbol) {
                return;
            }
        }
    }

    fn unique_domain_declaration<'syntax>(
        &self,
        syntax: &'syntax SyntaxTrees,
        headers: Option<&RootHeaders>,
        symbol: symbols::SymbolHandle,
        span: source_text::SourceSpan,
    ) -> Option<&'syntax DomainDefinition> {
        let name = self.symbols.name(symbol);
        if let Some(headers) = headers.filter(|headers| headers.serves(syntax)) {
            let mut declarations =
                headers
                    .at(span)
                    .filter_map(|handle| match syntax.root_item(handle) {
                        Item::Domain(definition)
                            if definition.name.source_span() == span
                                && definition.name.as_str(syntax) == name =>
                        {
                            Some(definition)
                        }
                        _ => None,
                    });
            let definition = declarations.next()?;
            return declarations.next().is_none().then_some(definition);
        }
        let headers = self.root_headers(syntax);
        let mut declarations =
            headers
                .at(span)
                .filter_map(|handle| match syntax.root_item(handle) {
                    Item::Domain(definition)
                        if definition.name.source_span() == span
                            && definition.name.as_str(syntax) == name =>
                    {
                        Some(definition)
                    }
                    _ => None,
                });
        let definition = declarations.next()?;
        declarations.next().is_none().then_some(definition)
    }

    /*
        Whether the authored spelling reaches an in-forest domain declaration
        under module name law, including generic families whose closed
        membership `domain` declines to evaluate. When `domain` returns `None`
        this distinguishes absence — nothing was reachable, so a retained-base
        owner may still be selected — from a contested spelling whose reachable
        in-forest candidates the resolver will pool and reject or own itself.
    */
    pub(in crate::declarations) fn contested_domain(
        &self,
        syntax: &SyntaxTrees,
        authored: &str,
        reference: source_text::SourceSpan,
    ) -> bool {
        let selected = self
            .symbols
            .find_top_level_by_name_and_kinds_from_source(
                authored,
                &[SymbolKind::Domain],
                reference,
            )
            .unwrap_or_else(symbols::SymbolHandle::invalid);
        let mut found = false;
        self.visit_reachable_domain_candidates(
            authored,
            authored.starts_with('|'),
            &[selected],
            |symbol| {
                if !self.domain_symbol_is_reachable(symbol, selected, authored, reference) {
                    return true;
                }
                let Some(span) = self.symbols.symbol_source_span(symbol) else {
                    return true;
                };
                let name = self.symbols.name(symbol);
                let headers = self.root_headers(syntax);
                if headers.at(span).any(|handle| {
                    matches!(syntax.root_item(handle), Item::Domain(definition)
                        if definition.name.source_span() == span
                            && definition.name.as_str(syntax) == name)
                }) {
                    found = true;
                    return false;
                }
                true
            },
        );
        found
    }

    /*
        Pool every in-forest domain declaration the authored spelling reaches
        under module name law, narrowed to the candidates module-local
        precedence leaves for `reference`. The pool retains declaration
        custody so each caller can distinguish a generic family from a closed
        domain before deciding what `None` means.
    */
    fn pooled_domains<'syntax>(
        &self,
        syntax: &'syntax SyntaxTrees,
        headers: Option<&RootHeaders>,
        authored: &str,
        reference: source_text::SourceSpan,
        carrier: Option<&str>,
    ) -> Vec<(symbols::SymbolHandle, &'syntax DomainDefinition)> {
        let selected = self
            .symbols
            .find_top_level_by_name_and_kinds_from_source(
                authored,
                &[SymbolKind::Domain],
                reference,
            )
            .unwrap_or_else(symbols::SymbolHandle::invalid);
        let mut pool = Vec::new();
        let relative = carrier.map(|carrier| format!("{carrier}::{authored}"));
        let relative_selected = relative
            .as_ref()
            .and_then(|relative| {
                self.symbols.find_top_level_by_name_and_kinds_from_source(
                    relative,
                    &[SymbolKind::Domain],
                    reference,
                )
            })
            .unwrap_or_else(symbols::SymbolHandle::invalid);
        let file_alias = authored.starts_with('|')
            || relative
                .as_deref()
                .is_some_and(|relative| relative.starts_with('|'));
        self.visit_reachable_domain_candidates(
            authored,
            file_alias,
            &[selected, relative_selected],
            |symbol| {
                if !self.domain_symbol_is_reachable(symbol, selected, authored, reference)
                    && !relative.as_ref().is_some_and(|relative| {
                        self.domain_symbol_is_reachable(
                            symbol,
                            relative_selected,
                            relative,
                            reference,
                        )
                    })
                {
                    return true;
                }
                let Some(span) = self.symbols.symbol_source_span(symbol) else {
                    return true;
                };
                if let Some(definition) =
                    self.unique_domain_declaration(syntax, headers, symbol, span)
                {
                    pool.push((symbol, definition));
                }
                true
            },
        );
        pool
    }

    /*
        Select one non-generic declared domain under module name law for a
        pre-resolution fact evaluation. This is the same selection the full
        resolver later applies to the fact's retained path: qualified spellings
        name the exact `module::Carrier::Domain` declaration, relative attached
        spellings reach a module-owned domain only from its own module, a leaf
        reaches a foreign domain only through a narrow import of the exact
        declaration, and unmoduled domains keep root scope.

        `None` means undecidable here — nothing selected, competing owners,
        a reachable generic family (its closed membership belongs to the
        downstream family normalization), or a retained-base domain with no
        declaration in this forest. Callers keep the fact as a checked
        obligation rather than discharge it against a guessed owner.
    */
    pub(in crate::declarations) fn domain<'syntax>(
        &self,
        syntax: &'syntax SyntaxTrees,
        authored: &str,
        reference: source_text::SourceSpan,
        carrier: Option<&str>,
    ) -> Option<&'syntax DomainDefinition> {
        let pool = self.pooled_domains(syntax, None, authored, reference, carrier);
        if pool
            .iter()
            .any(|(_, definition)| !definition.type_parameters.is_empty())
        {
            return None;
        }
        let (first_symbol, first) = pool.first()?;
        if pool[1..].iter().any(|(symbol, _)| {
            !self.symbols.same_display_path(*first_symbol, *symbol)
                || !self
                    .symbols
                    .same_symbol_source_package(*first_symbol, *symbol)
        }) {
            return None;
        }
        Some(*first)
    }

    /*
        Select one generic domain family under the same law as `domain`, for
        pre-resolution index canonicalization. The spelling's unique preferred
        owner must be a generic declaration — a carrier/indexed family — so
        its telescope owns the argument fold. `None` means the application
        keeps its authored arguments for ordinary resolution: nothing
        reachable, competing distinct owners, or a non-generic owner whose
        declaration carries no index telescope here.
    */
    pub(in crate::declarations) fn domain_family<'syntax>(
        &self,
        syntax: &'syntax SyntaxTrees,
        authored: &str,
        reference: source_text::SourceSpan,
        carrier: Option<&str>,
    ) -> Option<(symbols::SymbolHandle, &'syntax DomainDefinition)> {
        self.domain_family_in(syntax, None, authored, reference, carrier)
    }

    fn domain_family_in<'syntax>(
        &self,
        syntax: &'syntax SyntaxTrees,
        headers: Option<&RootHeaders>,
        authored: &str,
        reference: source_text::SourceSpan,
        carrier: Option<&str>,
    ) -> Option<(symbols::SymbolHandle, &'syntax DomainDefinition)> {
        let pool = self.pooled_domains(syntax, headers, authored, reference, carrier);
        let (first_symbol, first) = pool.first()?;
        if pool[1..].iter().any(|(symbol, _)| {
            !self.symbols.same_display_path(*first_symbol, *symbol)
                || !self
                    .symbols
                    .same_symbol_source_package(*first_symbol, *symbol)
        }) {
            return None;
        }
        (!first.type_parameters.is_empty()).then_some((*first_symbol, *first))
    }

    /// A bare family may share its leaf with a family on another nominal type.
    /// Its carrier can distinguish those already visible in the reference file.
    pub(in crate::declarations) fn domain_family_on_type<'syntax>(
        &self,
        syntax: &'syntax SyntaxTrees,
        headers: &RootHeaders,
        name: &Identifier,
        carrier: syntax_trees::types::TypeReferenceHandle,
    ) -> Option<&'syntax DomainDefinition> {
        let authored = name.as_str(syntax);
        let reference = name.source_span();
        if let Some((_, family)) =
            self.domain_family_in(syntax, Some(headers), authored, reference, None)
        {
            return Some(family);
        }
        if authored.contains("::") {
            return None;
        }
        use syntax_trees::types::TypeReferenceNode;
        let owner = match syntax_type_references(syntax).type_reference(carrier) {
            TypeReferenceNode::Named(name)
            | TypeReferenceNode::Generic {
                base_name: name, ..
            } => name,
            _ => return None,
        };
        let qualified = format!("{}::{authored}", owner.as_str(syntax));
        let (symbol, family) =
            self.domain_family_in(syntax, Some(headers), &qualified, reference, None)?;
        self.domain_symbol_is_reachable(
            symbol,
            symbols::SymbolHandle::invalid(),
            authored,
            reference,
        )
        .then_some(family)
    }
}
