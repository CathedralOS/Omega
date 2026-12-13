//! Nominal data, type-alias, generic header, constructor, trait, and constant
//! selection queries on `ConstantSelection`.

use super::{
    ConstantSelection, GenericHeader, GenericParameterRole, RootDeclarations, RootHeaders,
    is_core_layout_storage_source,
};
use crate::names::constructor_type;
use crate::source_resolved::type_aliases::AliasBody;
use diagnostics::Diagnostic;
use symbols::SymbolKind;
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{DataDefinition, Item};

impl<'base> ConstantSelection<'base> {
    /*
        Select the nominal carrier in the authored type/constructor's source.
        Header handles remain transient; declaration custody is rejoined after
        ordinary resolution allocates the receiving generic slot.
    */
    pub(crate) fn data<'syntax>(
        &self,
        syntax: &'syntax SyntaxTrees,
        name: &Identifier,
    ) -> Result<&'syntax DataDefinition, String> {
        self.data_among(syntax, None, name)
    }

    /*
        `data` for a caller that selects many names in one unchanged forest
        and indexed its root declarations once.
    */
    pub(crate) fn data_in<'syntax>(
        &self,
        roots: &RootDeclarations<'syntax>,
        name: &Identifier,
    ) -> Result<&'syntax DataDefinition, String> {
        self.data_among(roots.syntax(), Some(roots), name)
    }

    fn data_among<'syntax>(
        &self,
        syntax: &'syntax SyntaxTrees,
        roots: Option<&RootDeclarations<'_>>,
        name: &Identifier,
    ) -> Result<&'syntax DataDefinition, String> {
        let selected = self
            .symbols
            .find_top_level_by_name_and_kinds_from_source(
                name.as_str(syntax),
                &[SymbolKind::Data],
                name.source_span(),
            )
            .ok_or_else(|| {
                format!(
                    "`{name}` does not select one declared canonical data type",
                    name = name.as_str(syntax)
                )
            })?;
        self.data_declaration_among(syntax, roots, name, selected)
    }

    /*
        Leaf scheduling needs the selected carrier's closed telescope, not its
        syntax members. A retained predecessor owns the same authoritative
        declaration header even when its source is outside this resumed cohort.
        Value admission and materialization still check the exact full carrier.
    */
    pub(crate) fn require_closed_data_leaf(
        &self,
        syntax: &SyntaxTrees,
        name: &Identifier,
    ) -> Result<(), String> {
        let selected = self
            .symbols
            .find_top_level_by_name_and_kinds_from_source(
                name.as_str(syntax),
                &[SymbolKind::Data],
                name.source_span(),
            )
            .ok_or_else(|| {
                "computed nominal constant requires one selected data declaration".to_owned()
            })?;
        let reference = self
            .symbols
            .symbol_source_span(selected)
            .ok_or_else(|| "computed nominal carrier has no declaration custody".to_owned())?;
        let headers = self.root_headers(syntax);
        if headers.at(reference).any(|handle| {
            matches!(
                syntax.root_item(handle),
                Item::Data(data)
                    if data.name.source_span() == reference
                        && data.name.as_str(syntax) == self.symbols.name(selected)
            )
        }) {
            let data = self.data_declaration(syntax, name, selected)?;
            return if data.type_parameters.is_empty() && data.lifetime_parameters.is_empty() {
                Ok(())
            } else {
                Err("computed named constant requires a closed target declaration".to_owned())
            };
        }
        let data = self
            .retained_data_header(selected)
            .filter(|data| data.symbol == selected)
            .ok_or_else(|| {
                "computed nominal carrier lost its selected declaration header".to_owned()
            })?;
        if !data.is_public
            && !self
                .symbols
                .same_source_package(name.source_span(), reference)
        {
            return Err("named type is private to another package".to_owned());
        }
        if !data.type_parameters.is_empty() || !data.lifetime_parameters.is_empty() {
            return Err("computed named constant requires a closed target declaration".to_owned());
        }
        Ok(())
    }

    /*
        Recognize the already selected representation constructor, never an
        authored type with the same spelling. Its immutable source also owns
        the semantic-type and explicitly selected policy parameter contract.
    */
    pub(in crate::declarations) fn is_core_layout_storage(
        &self,
        syntax: &SyntaxTrees,
        definition: &DataDefinition,
    ) -> bool {
        is_core_layout_storage_source(
            &self.symbols,
            definition.name.as_str(syntax),
            definition.supply_mode,
            definition.name.source_span(),
        )
    }

    /*
        Select an alias in the ordinary type namespace. A same-scope nominal
        or builtin remains that declaration, never a name-based alias fallback.
    */
    pub(crate) fn type_alias_source(
        &self,
        syntax: &SyntaxTrees,
        name: &Identifier,
    ) -> Option<source_text::SourceSpan> {
        let selected = self.symbols.find_top_level_by_name_and_kinds_from_source(
            name.as_str(syntax),
            &[
                SymbolKind::BuiltinType,
                SymbolKind::Data,
                SymbolKind::TypeAlias,
            ],
            name.source_span(),
        )?;
        (self.symbols.get(selected).kind == SymbolKind::TypeAlias)
            .then(|| self.symbols.symbol_source_span(selected))
            .flatten()
    }

    pub(crate) fn alias_body(&self, span: source_text::SourceSpan) -> Option<&AliasBody> {
        let mut local = self.alias_bodies.iter().filter(|(name, _)| *name == span);
        if let Some((_, body)) = local.next() {
            return local.next().is_none().then_some(body);
        }
        let mut retained = self
            .retained_base()?
            .type_aliases
            .iter()
            .filter(|alias| alias.name.source_span() == span);
        let selected = retained.next()?;
        retained.next().is_none().then_some(&selected.body)
    }

    pub(crate) fn has_aliases(&self) -> bool {
        !self.alias_bodies.is_empty()
            || self
                .retained_base()
                .is_some_and(|base| !base.type_aliases.is_empty())
    }

    pub(crate) fn generic_parameter_roles(
        &self,
        syntax: &SyntaxTrees,
        name: &Identifier,
        kinds: &[SymbolKind],
    ) -> Option<Vec<GenericParameterRole>> {
        self.generic_header(syntax, None, name, kinds)
            .map(|header| header.roles)
    }

    /*
        `generic_parameter_roles` for a caller that asks about many names in
        one forest and indexed its root headers once. Every candidate passes
        the same kind, span and spelling test in root order, read from the
        forest as it is now.
    */
    pub(crate) fn generic_parameter_roles_in(
        &self,
        syntax: &SyntaxTrees,
        headers: &RootHeaders,
        name: &Identifier,
        kinds: &[SymbolKind],
    ) -> Option<Vec<GenericParameterRole>> {
        self.generic_header(syntax, Some(headers), name, kinds)
            .map(|header| header.roles)
    }

    /*
        Single-lookup helper for `declared_types::Expansion::reference`: returns
        both the type-alias source span (if `name` selects a `TypeAlias` in the
        ordinary type namespace) and its generic parameter roles (if any), while
        avoiding a second symbol-table lookup in the common case.
    */
    pub(crate) fn type_reference_head_info(
        &self,
        syntax: &SyntaxTrees,
        headers: &RootHeaders,
        name: &Identifier,
    ) -> (
        Option<source_text::SourceSpan>,
        Option<Vec<GenericParameterRole>>,
    ) {
        const ALL_KINDS: &[SymbolKind] = &[
            SymbolKind::BuiltinType,
            SymbolKind::Data,
            SymbolKind::TypeAlias,
            SymbolKind::Trait,
            SymbolKind::Conformance,
            SymbolKind::Machine,
        ];
        if let Some(selected) = self.symbols.find_top_level_by_name_and_kinds_from_source(
            name.as_str(syntax),
            ALL_KINDS,
            name.source_span(),
        ) {
            let kind = self.symbols.get(selected).kind;
            if kind == SymbolKind::BuiltinType {
                return (None, None);
            }
            let alias = (kind == SymbolKind::TypeAlias)
                .then(|| self.symbols.symbol_source_span(selected))
                .flatten();
            let roles = self
                .generic_header_for_symbol(syntax, Some(headers), selected)
                .map(|header| header.roles);
            return (alias, roles);
        }
        // Ambiguity with a non-type kind (e.g. a machine) can make the wider
        // lookup return `None` while the narrower type namespace still selects
        // a unique alias.
        let alias = self
            .has_aliases()
            .then(|| self.type_alias_source(syntax, name))
            .flatten();
        (alias, None)
    }

    pub(in crate::declarations) fn generic_header(
        &self,
        syntax: &SyntaxTrees,
        headers: Option<&RootHeaders>,
        name: &Identifier,
        kinds: &[SymbolKind],
    ) -> Option<GenericHeader> {
        let selected = self.symbols.find_top_level_by_name_and_kinds_from_source(
            name.as_str(syntax),
            kinds,
            name.source_span(),
        )?;
        self.generic_header_for_symbol(syntax, headers, selected)
    }

    fn generic_header_for_symbol(
        &self,
        syntax: &SyntaxTrees,
        headers: Option<&RootHeaders>,
        selected: symbols::SymbolHandle,
    ) -> Option<GenericHeader> {
        let selected_kind = self.symbols.get(selected).kind;
        if selected_kind == SymbolKind::BuiltinType {
            return None;
        }
        let reference = self.symbols.symbol_source_span(selected)?;
        let selected_name = self.symbols.name(selected);
        let mut matched: Option<(arena::HandleSpan<syntax_trees::item::TypeParameter>, usize)> =
            None;
        let mut inspect = |handle: syntax_trees::item::ItemHandle| -> bool {
            let (kind, declaration, parameters, lifetimes) = match syntax.root_item(handle) {
                Item::Data(data) => (
                    SymbolKind::Data,
                    &data.name,
                    data.type_parameters,
                    data.lifetime_parameters.len(),
                ),
                Item::Domain(domain) => {
                    (SymbolKind::Domain, &domain.name, domain.type_parameters, 0)
                }
                Item::TypeAlias(alias) => (
                    SymbolKind::TypeAlias,
                    &alias.name,
                    alias.type_parameters,
                    alias.lifetime_parameters.len(),
                ),
                Item::Machine(machine) => (
                    SymbolKind::Machine,
                    &machine.name,
                    machine.type_parameters,
                    machine.lifetime_parameters.len(),
                ),
                Item::Trait(definition) => (
                    SymbolKind::Trait,
                    &definition.name,
                    definition.type_parameters,
                    definition.lifetime_parameters.len(),
                ),
                Item::Conformance(definition) => {
                    let Some(alias) = definition.alias.as_ref() else {
                        return true;
                    };
                    (
                        SymbolKind::Conformance,
                        alias,
                        definition.type_parameters,
                        definition.lifetime_parameters.len(),
                    )
                }
                _ => return true,
            };
            if kind == selected_kind
                && declaration.source_span() == reference
                && declaration.as_str(syntax) == selected_name
            {
                if matched.is_some() {
                    matched = None;
                    return false;
                }
                matched = Some((parameters, lifetimes));
            }
            true
        };
        let unique = match headers {
            Some(headers) if headers.serves(syntax) => {
                let mut ok = true;
                for handle in headers.at(reference) {
                    if !inspect(handle) {
                        ok = false;
                        break;
                    }
                }
                ok
            }
            _ => {
                let indexed = self.root_headers(syntax);
                let mut ok = true;
                for handle in indexed.at(reference) {
                    if !inspect(handle) {
                        ok = false;
                        break;
                    }
                }
                ok
            }
        };
        if !unique {
            return None;
        }
        if let Some((parameters, lifetimes)) = matched {
            return Some(GenericHeader {
                lifetimes,
                roles: syntax
                    .items
                    .type_parameters(parameters)
                    .iter()
                    .map(|parameter| match parameter.kind {
                        syntax_trees::item::TypeParameterKind::SomeType => {
                            GenericParameterRole::PackageWitness
                        }
                        syntax_trees::item::TypeParameterKind::Type => GenericParameterRole::Type,
                        syntax_trees::item::TypeParameterKind::Implementation => {
                            GenericParameterRole::Implementation
                        }
                        syntax_trees::item::TypeParameterKind::Const { .. } => {
                            GenericParameterRole::Const
                        }
                        syntax_trees::item::TypeParameterKind::Value { .. } => {
                            GenericParameterRole::Value
                        }
                        syntax_trees::item::TypeParameterKind::Machine { .. } => {
                            GenericParameterRole::Machine
                        }
                        syntax_trees::item::TypeParameterKind::Proposition { .. } => {
                            GenericParameterRole::Proposition
                        }
                        syntax_trees::item::TypeParameterKind::Proof { .. } => {
                            GenericParameterRole::Proof
                        }
                    })
                    .collect(),
            });
        }
        use crate::source_resolved::data::TypeParameterKind as Kind;
        let base = self.retained_base()?;
        let (parameters, lifetimes) = match selected_kind {
            SymbolKind::Data => {
                let data = base.data_definition_by_symbol(selected)?;
                (data.type_parameters, data.lifetime_parameters.len())
            }
            SymbolKind::Domain => (
                base.domain_definition_by_symbol(selected)?.type_parameters,
                0,
            ),
            SymbolKind::TypeAlias => {
                let alias = base
                    .type_aliases
                    .iter()
                    .find(|row| row.symbol == selected)?;
                (alias.type_parameters, alias.lifetime_parameters.len())
            }
            SymbolKind::Machine => {
                let machine = base.machines.unique_by_symbol(selected)?;
                (machine.type_parameters, machine.lifetime_parameters.len())
            }
            SymbolKind::Trait => {
                let definition = base.trait_definition(selected)?;
                (
                    definition.type_parameters,
                    definition.lifetime_parameters.len(),
                )
            }
            SymbolKind::Conformance => {
                let definition = base
                    .conformances
                    .iter()
                    .find(|row| row.symbol == selected)?;
                (
                    definition.type_parameters,
                    definition.lifetime_parameters.len(),
                )
            }
            _ => return None,
        };
        Some(GenericHeader {
            lifetimes,
            roles: base
                .data_type_parameters(parameters)
                .iter()
                .map(|parameter| match parameter.kind {
                    Kind::Type => GenericParameterRole::Type,
                    Kind::SomeType => GenericParameterRole::PackageWitness,
                    Kind::Implementation => GenericParameterRole::Implementation,
                    Kind::Const { .. } => GenericParameterRole::Const,
                    Kind::Value { .. } => GenericParameterRole::Value,
                    Kind::Machine { .. } => GenericParameterRole::Machine,
                    Kind::Proposition { .. } => GenericParameterRole::Proposition,
                    Kind::Proof { .. } => GenericParameterRole::Proof,
                })
                .collect(),
        })
    }

    pub(crate) fn constructor<'syntax>(
        &self,
        syntax: &'syntax SyntaxTrees,
        name: &Identifier,
    ) -> Result<(&'syntax DataDefinition, Option<Identifier>), String> {
        let text = name.as_str(syntax);
        let (selected, case) = match constructor_type(&self.symbols, text, name.source_span())? {
            Some(found) => found,
            None => text
                .rsplit_once("::")
                .and_then(|(owner, case)| {
                    self.alias_carrier(owner, name.source_span())
                        .filter(|carrier| {
                            crate::names::data_declares_case(&self.symbols, *carrier, case)
                        })
                        .map(|carrier| (carrier, Some(case)))
                })
                .ok_or_else(|| {
                    format!("`{text}` does not select one declared constructor carrier")
                })?,
        };
        let definition = self.data_declaration(syntax, name, selected)?;
        let case = case.map(|case| Identifier::new(case, name.trailing_span(case.len())));
        Ok((definition, case))
    }

    /*
        A transparent alias names its normalized carrier
        (generics.md#transparent-type-aliases): `Alias::Case` is that
        carrier's case, and an alias-spelled constant value is that carrier's
        value.
    */
    pub(crate) fn data_through_aliases<'syntax>(
        &self,
        syntax: &'syntax SyntaxTrees,
        name: &Identifier,
    ) -> Result<&'syntax DataDefinition, String> {
        let selected = self
            .alias_carrier(name.as_str(syntax), name.source_span())
            .ok_or_else(|| {
                format!(
                    "`{name}` does not select one declared canonical data type",
                    name = name.as_str(syntax)
                )
            })?;
        self.data_declaration(syntax, name, selected)
    }

    // Follow each alias's authored right-hand side to the data declaration.
    fn alias_carrier(
        &self,
        owner: &str,
        mut reference: source_text::SourceSpan,
    ) -> Option<symbols::SymbolHandle> {
        use syntax_trees::types::TypeReferenceNode;
        let mut owner = owner.to_owned();
        for _ in 0..64 {
            let selected = self.symbols.find_top_level_by_name_and_kinds_from_source(
                &owner,
                &[SymbolKind::Data, SymbolKind::TypeAlias],
                reference,
            )?;
            if self.symbols.get(selected).kind == SymbolKind::Data {
                return Some(selected);
            }
            let span = self.symbols.symbol_source_span(selected)?;
            let (declarations, alias) = self.alias_body(span)?.declaration(span)?;
            let base = match declarations.type_references.type_reference(alias.expansion) {
                TypeReferenceNode::Named(base) => base,
                TypeReferenceNode::Generic { base_name, .. } => base_name,
                _ => return None,
            };
            owner = base.as_str(declarations).to_owned();
            reference = base.source_span();
        }
        None
    }

    pub(crate) fn builtin_type(
        &self,
        syntax_trees: &syntax_trees::SyntaxTrees,
        name: &Identifier,
    ) -> Option<symbols::BuiltinTypeAtom> {
        self.symbols
            .builtin_type_atom(self.builtin_type_symbol(syntax_trees, name)?)
    }

    pub(in crate::declarations) fn integer_family(
        &self,
        syntax: &SyntaxTrees,
        name: &Identifier,
    ) -> Option<numerics::integer_carrier::IntegerSign> {
        self.symbols
            .integer_family(self.builtin_type_symbol(syntax, name)?)
    }

    fn builtin_type_symbol(
        &self,
        syntax: &SyntaxTrees,
        name: &Identifier,
    ) -> Option<symbols::SymbolHandle> {
        self.symbols.find_top_level_by_name_and_kinds_from_source(
            name.as_str(syntax),
            &[SymbolKind::BuiltinType, SymbolKind::Data],
            name.source_span(),
        )
    }

    pub(in crate::declarations) fn install_integer_types(
        &mut self,
        carriers: impl IntoIterator<Item = numerics::integer_carrier::FixedInteger>,
    ) {
        self.symbols.install_integer_types(carriers);
    }

    pub(in crate::declarations) fn type_declaration_kind(
        &self,
        syntax: &SyntaxTrees,
        name: &Identifier,
    ) -> Result<Option<SymbolKind>, Diagnostic> {
        match self
            .symbols
            .lookup_top_level_by_name_and_kinds_from_source_matching(
                name.as_str(syntax),
                &[
                    SymbolKind::BuiltinType,
                    SymbolKind::Data,
                    SymbolKind::Domain,
                    SymbolKind::TypeAlias,
                    SymbolKind::Trait,
                ],
                name.source_span(),
                |_| true,
            ) {
            crate::source_symbols::SymbolLookup::Unique(symbol) => {
                Ok(Some(self.symbols.get(symbol).kind))
            }
            crate::source_symbols::SymbolLookup::NotFound => Ok(None),
            crate::source_symbols::SymbolLookup::Ambiguous { .. } => Err(Diagnostic::error(
                format!("type path owner `{}` is ambiguous", name.as_str(syntax)),
            )
            .with_source_span(name.source_span())
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::AmbiguousTypePathOwner)),
        }
    }

    /*
        Select one trait header in the authored occurrence's source context.
        The lookup distinguishes unique, absent, and ambiguous selection so the
        caller can reject ambiguity rather than guessing a same-leaf template.
    */
    pub(crate) fn trait_lookup(
        &self,
        syntax_trees: &syntax_trees::SyntaxTrees,
        name: &Identifier,
    ) -> crate::source_symbols::SymbolLookup {
        self.symbols
            .lookup_top_level_by_name_and_kinds_from_source_matching(
                name.as_str(syntax_trees),
                &[SymbolKind::Trait],
                name.source_span(),
                |_| true,
            )
    }

    /*
        The selected declaration's logical namespace path, for generated
        references that must re-resolve in another source's import scope.
    */
    pub(crate) fn declaration_path(&self, symbol: symbols::SymbolHandle) -> String {
        self.symbols.display_path(symbol, "::")
    }

    /*
        Re-expose a normalized constant's exact retained declaration in the
        original occurrence's lexical scope. Coordinates here are the existing
        normalization custody join, not a new name-based semantic identity.
        Every proposed qualified/imported spelling must select that same header.
    */
    pub(in crate::declarations) fn retained_const_name(
        &self,
        syntax: &SyntaxTrees,
        origin: &syntax_trees::types::ConstArgumentOrigin,
    ) -> Result<Identifier, Diagnostic> {
        let reject = || {
            Diagnostic::error("inferred constant lost its exact retained declaration selection")
                .with_source_span(origin.reference)
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ConstantCustodyInvalid)
        };
        let mut selected = self
            .symbols
            .symbols()
            .nodes()
            .iter()
            .filter_map(|(handle, symbol)| {
                (symbol.kind == SymbolKind::Const
                    && self.symbols.symbol_source_span(handle) == Some(origin.declaration))
                .then_some(handle)
            });
        let selected_header = selected.next().ok_or_else(reject)?;
        if selected.next().is_some() {
            return Err(reject());
        }
        let selects = |path: &str| {
            self.symbols.find_top_level_by_name_and_kinds_from_source(
                path,
                &[SymbolKind::Const],
                origin.reference,
            ) == Some(selected_header)
        };
        let path = self.declaration_path(selected_header);
        let candidates = [path, self.symbols.name(selected_header).to_owned()];
        for candidate in candidates.into_iter().chain(self.symbols.file_import_names(
            origin.reference.source_id,
            origin.declaration.source_id,
            selected_header,
        )) {
            if !selects(&candidate) {
                continue;
            }
            let name = Identifier::new(candidate, origin.reference);
            let definition = self.select(syntax, &name)?.ok_or_else(reject)?;
            if definition.name.source_span() != origin.declaration
                || syntax.expressions.source_span(definition.value()) != origin.initializer
            {
                return Err(reject());
            }
            return Ok(name);
        }
        Err(
            Diagnostic::error("inferred constant has no exact source-visible reference")
                .with_source_span(origin.reference)
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ConstantCustodyInvalid),
        )
    }

    /*
        Whether one authored name selects an exact constant declaration in its
        own source scope. Private or ambiguous candidates still count as
        constants here: the leaf's checked admission and package custody own
        the legality verdict, while this lookup only distinguishes a value
        reference from a literal case or constructor spelling.
    */
    pub(crate) fn selects_const(
        &self,
        syntax_trees: &syntax_trees::SyntaxTrees,
        name: &Identifier,
    ) -> bool {
        self.symbols
            .find_top_level_by_name_and_kinds_from_source(
                name.as_str(syntax_trees),
                &[SymbolKind::Const],
                name.source_span(),
            )
            .is_some()
    }
}
