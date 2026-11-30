//! Domain reachability, pooling, and identity lookup within a
//! `ConstantSelection`.

use super::ConstantSelection;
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
        if authored.contains("::") && self.symbols.display_path(symbol, "::") == authored {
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
        The root symbols `domain_symbol_is_reachable` can accept for these
        selections, in root order. Only a selection itself passes without being
        a domain, so the domain roster serves whenever every valid selection is
        a domain; any other selection keeps the whole root roster.
    */
    fn reachable_domain_candidates(
        &self,
        selected: &[symbols::SymbolHandle],
    ) -> Box<dyn Iterator<Item = symbols::SymbolHandle> + '_> {
        if selected.iter().all(|symbol| {
            !symbol.is_valid() || self.symbols.get(*symbol).kind == SymbolKind::Domain
        }) {
            Box::new(self.symbols.root_domain_children())
        } else {
            Box::new(
                self.symbols
                    .child_handles(self.symbols.root())
                    .into_iter()
                    .flatten(),
            )
        }
    }

    /*
        Whether the authored spelling reaches any domain declaration visible
        from `reference` under module name law, in this forest or the
        retained base, whatever its carrier or index telescope.
    */
    pub(in crate::declarations) fn names_a_domain(
        &self,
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
        selected.is_valid()
            || self.reachable_domain_candidates(&[selected]).any(|symbol| {
                self.domain_symbol_is_reachable(symbol, selected, authored, reference)
            })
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
        self.reachable_domain_candidates(&[selected])
            .filter(|symbol| {
                self.domain_symbol_is_reachable(*symbol, selected, authored, reference)
            })
            .any(|symbol| {
                let Some(span) = self.symbols.symbol_source_span(symbol) else {
                    return false;
                };
                syntax.root_items().any(|item| {
                    matches!(item, Item::Domain(definition)
                    if definition.name.source_span() == span
                        && definition.name.as_str(syntax) == self.symbols.name(symbol))
                })
            })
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
        for symbol in self.reachable_domain_candidates(&[selected, relative_selected]) {
            if !self.domain_symbol_is_reachable(symbol, selected, authored, reference)
                && !relative.as_ref().is_some_and(|relative| {
                    self.domain_symbol_is_reachable(symbol, relative_selected, relative, reference)
                })
            {
                continue;
            }
            let Some(span) = self.symbols.symbol_source_span(symbol) else {
                continue;
            };
            let mut declarations = syntax.root_items().filter_map(|item| match item {
                Item::Domain(definition)
                    if definition.name.source_span() == span
                        && definition.name.as_str(syntax) == self.symbols.name(symbol) =>
                {
                    Some(definition)
                }
                _ => None,
            });
            let Some(definition) = declarations.next() else {
                continue;
            };
            if declarations.next().is_some() {
                continue;
            }
            pool.push((symbol, definition));
        }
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
        let pool = self.pooled_domains(syntax, authored, reference, carrier);
        if pool
            .iter()
            .any(|(_, definition)| !definition.type_parameters.is_empty())
        {
            return None;
        }
        let (first_symbol, first) = pool.first()?;
        let first_path = self.symbols.display_path(*first_symbol, "::");
        if pool.iter().any(|(symbol, _)| {
            self.symbols.display_path(*symbol, "::") != first_path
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
        let pool = self.pooled_domains(syntax, authored, reference, carrier);
        let (first_symbol, first) = pool.first()?;
        let first_path = self.symbols.display_path(*first_symbol, "::");
        if pool.iter().any(|(symbol, _)| {
            self.symbols.display_path(*symbol, "::") != first_path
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
        name: &Identifier,
        carrier: syntax_trees::types::TypeReferenceHandle,
    ) -> Option<&'syntax DomainDefinition> {
        let authored = name.as_str(syntax);
        let reference = name.source_span();
        if let Some((_, family)) = self.domain_family(syntax, authored, reference, None) {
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
        let (symbol, family) = self.domain_family(syntax, &qualified, reference, None)?;
        self.domain_symbol_is_reachable(
            symbol,
            symbols::SymbolHandle::invalid(),
            authored,
            reference,
        )
        .then_some(family)
    }
}
