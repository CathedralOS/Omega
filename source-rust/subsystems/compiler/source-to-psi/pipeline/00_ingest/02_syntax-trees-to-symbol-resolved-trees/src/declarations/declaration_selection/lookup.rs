//! Source-declaration item resolution, lookup paths, const headers, generic
//! substitution helpers, and root declaration tables.

use super::ConstantSelection;
use crate::tables::syntax_type_references;
use diagnostics::Diagnostic;
use symbols::SymbolKind;
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{ConstDefinition, DataDefinition, Item};

impl<'base> ConstantSelection<'base> {
    /// Keep an uninvoked applied declaration available when its receiver is a
    /// bundled reflection query. An ordinary machine with that spelling still
    /// receives the value its argument constructs.
    pub(in crate::declarations) fn describes_declaration(
        &self,
        syntax: &SyntaxTrees,
        callee: syntax_trees::expression::ExpressionHandle,
    ) -> bool {
        use language_core::core_vocabulary::CoreVocabulary;
        use syntax_trees::expression::ExpressionNode;
        use syntax_trees::identifier::JoinedSyntaxPath;

        if !callee.is_valid() {
            return false;
        }
        let ExpressionNode::Name {
            members,
            application: None,
        } = syntax.expressions.expression(callee)
        else {
            return false;
        };
        let path = syntax.expressions.identifier_path_members(*members);
        let selected = self.symbols.find_top_level_by_name_and_kinds_from_source(
            &path.joined_path_in(syntax),
            &[SymbolKind::Machine],
            syntax.expressions.source_span(callee),
        );
        matches!(selected.and_then(|symbol| self.symbols.core_vocabulary(symbol)),
            Some(CoreVocabulary::Reflection(query)) if query.is_declaration_query())
    }

    pub(crate) fn qualified_payload_free_case<'syntax>(
        &self,
        syntax: &'syntax SyntaxTrees,
        name: &Identifier,
    ) -> Result<Option<(&'syntax DataDefinition, Identifier)>, String> {
        let Some((owner, _, case)) = crate::names::qualified_payload_free_case_type(
            &self.symbols,
            name.as_str(syntax),
            name.source_span(),
        )?
        else {
            return Ok(None);
        };
        let definition = self.data_declaration(syntax, name, owner)?;
        Ok(Some((
            definition,
            Identifier::new(case, name.trailing_span(case.len())),
        )))
    }

    /// Checks whether `name` selects an accessible qualified payload-free sum
    /// case in either the active syntax forest or a retained base package.
    pub(crate) fn has_qualified_payload_free_case(
        &self,
        syntax: &SyntaxTrees,
        name: &Identifier,
    ) -> Result<bool, String> {
        let Some((owner, _, _)) = crate::names::qualified_payload_free_case_type(
            &self.symbols,
            name.as_str(syntax),
            name.source_span(),
        )?
        else {
            return Ok(false);
        };
        let reference = self.symbols.symbol_source_span(owner).ok_or_else(|| {
            "internal compiler error: resolved declaration has no source".to_owned()
        })?;
        let headers = self.root_headers(syntax);
        if headers.at(reference).any(|handle| {
            matches!(
                syntax.root_item(handle),
                Item::Data(data)
                    if data.name.source_span() == reference
                        && data.name.as_str(syntax) == self.symbols.name(owner)
            )
        }) {
            let _ = self.data_declaration(syntax, name, owner)?;
            return Ok(true);
        }
        let Some(data) = self
            .retained_data_header(owner)
            .filter(|data| data.symbol == owner)
        else {
            return Err("selected canonical declaration lost its source custody".to_owned());
        };
        if !data.is_public
            && !self
                .symbols
                .same_source_package(name.source_span(), reference)
        {
            return Err(format!(
                "declaration `{}` is private to another package",
                name.as_str(syntax)
            ));
        }
        Ok(true)
    }

    pub(super) fn data_declaration<'syntax>(
        &self,
        syntax: &'syntax SyntaxTrees,
        name: &Identifier,
        selected: symbols::SymbolHandle,
    ) -> Result<&'syntax DataDefinition, String> {
        self.data_declaration_among(syntax, None, name, selected)
    }

    pub(super) fn data_declaration_among<'syntax>(
        &self,
        syntax: &'syntax SyntaxTrees,
        roots: Option<&RootDeclarations<'_>>,
        name: &Identifier,
        selected: symbols::SymbolHandle,
    ) -> Result<&'syntax DataDefinition, String> {
        let declaration = self.source_declaration_item_among(syntax, roots, name, selected)?;
        syntax
            .root_item(declaration)
            .as_data()
            .ok_or_else(|| "selected named type is not a data declaration".to_owned())
    }

    /*
        Select an implementation in the authored argument's own namespace.
        Return its live syntax identity, never a transient header symbol.
    */
    pub(in crate::declarations) fn implementation_item(
        &self,
        syntax: &SyntaxTrees,
        name: &Identifier,
    ) -> Result<syntax_trees::item::ItemHandle, String> {
        let selected = self
            .symbols
            .find_top_level_by_name_and_kinds_from_source(
                name.as_str(syntax),
                &[SymbolKind::Conformance],
                name.source_span(),
            )
            .ok_or_else(|| "implementation argument does not select one declaration".to_owned())?;
        self.source_declaration_item(syntax, name, selected)
    }

    fn source_declaration_item(
        &self,
        syntax: &SyntaxTrees,
        name: &Identifier,
        selected: symbols::SymbolHandle,
    ) -> Result<syntax_trees::item::ItemHandle, String> {
        self.source_declaration_item_among(syntax, None, name, selected)
    }

    /*
        `source_declaration_item`, reading candidates from `roots` when the
        caller indexed the forest once for many lookups. The index only
        narrows candidates to the selected name span; every candidate passes
        the same kind, span and spelling test in root order.
    */
    fn source_declaration_item_among(
        &self,
        syntax: &SyntaxTrees,
        roots: Option<&RootDeclarations<'_>>,
        name: &Identifier,
        selected: symbols::SymbolHandle,
    ) -> Result<syntax_trees::item::ItemHandle, String> {
        let span = self.symbols.symbol_source_span(selected).ok_or_else(|| {
            "internal compiler error: resolved declaration has no source".to_owned()
        })?;
        let kind = self.symbols.get(selected).kind;
        let owned_headers;
        let candidates: Box<dyn Iterator<Item = syntax_trees::item::ItemHandle> + '_> = match roots
        {
            Some(roots) if std::ptr::eq(roots.syntax, syntax) => Box::new(roots.at(span)),
            _ => {
                owned_headers = self.root_headers(syntax);
                Box::new(owned_headers.at(span))
            }
        };
        let mut declarations = candidates.filter_map(|handle| {
            let (declaration_kind, declaration_name, is_public) = match syntax.root_item(handle) {
                Item::Data(data) => (SymbolKind::Data, &data.name, data.is_public),
                Item::Conformance(implementation) => (
                    SymbolKind::Conformance,
                    implementation.alias.as_ref()?,
                    implementation.is_public,
                ),
                _ => return None,
            };
            (declaration_kind == kind
                && declaration_name.source_span() == span
                && declaration_name.as_str(syntax) == self.symbols.name(selected))
            .then_some((handle, is_public))
        });
        let (declaration, is_public) = declarations
            .next()
            .ok_or_else(|| "selected canonical declaration lost its source custody".to_owned())?;
        if declarations.next().is_some() {
            return Err("selected canonical declaration has ambiguous source custody".to_owned());
        }
        if !is_public && !self.symbols.same_source_package(name.source_span(), span) {
            return Err(format!(
                "declaration `{}` is private to another package",
                name.as_str(syntax)
            ));
        }
        Ok(declaration)
    }

    /*
        Find a lookup spelling for the already selected template. This is not
        identity: every candidate is checked against the same selected header.
        Keep requester imports and the use span; never relocate a use to its
        declaration merely to make generated instance lookup succeed.
    */
    pub(in crate::declarations) fn data_lookup_path(
        &self,
        syntax: &SyntaxTrees,
        name: &Identifier,
    ) -> Option<String> {
        self.declaration_lookup_path(syntax, name, SymbolKind::Data)
    }

    pub(in crate::declarations) fn declaration_lookup_path(
        &self,
        syntax: &SyntaxTrees,
        name: &Identifier,
        kind: SymbolKind,
    ) -> Option<String> {
        let selected = self.symbols.find_top_level_by_name_and_kinds_from_source(
            name.as_str(syntax),
            &[kind],
            name.source_span(),
        )?;
        self.lookup_path_for_selected(syntax, name, selected, kind)
    }

    pub(in crate::declarations) fn data_lookup_path_for_declaration(
        &self,
        syntax: &SyntaxTrees,
        declaration: &Identifier,
        requester: &Identifier,
    ) -> Option<String> {
        let selected = self.symbols.find_top_level_by_name_and_kinds_from_source(
            declaration.as_str(syntax),
            &[SymbolKind::Data],
            declaration.source_span(),
        )?;
        if self.symbols.symbol_source_span(selected) != Some(declaration.source_span()) {
            return None;
        }
        self.lookup_path_for_selected(syntax, requester, selected, SymbolKind::Data)
    }

    fn lookup_path_for_selected(
        &self,
        syntax: &SyntaxTrees,
        name: &Identifier,
        selected: symbols::SymbolHandle,
        kind: SymbolKind,
    ) -> Option<String> {
        let path = self.symbols.display_path(selected, "::");
        let declaration = self.symbols.symbol_source_span(selected)?;
        let selects = |path: &str| {
            self.symbols.find_top_level_by_name_and_kinds_from_source(
                path,
                &[kind],
                name.source_span(),
            ) == Some(selected)
        };
        if self
            .symbols
            .same_source_package(name.source_span(), declaration)
            && selects(&path)
        {
            return Some(path);
        }
        if name.as_str(syntax).contains("::") && selects(name.as_str(syntax)) {
            return Some(name.as_str(syntax).to_owned());
        }
        self.symbols
            .file_import_names(
                name.source_span().source_id,
                declaration.source_id,
                selected,
            )
            .find(|candidate| selects(candidate))
            .or_else(|| selects(name.as_str(syntax)).then(|| name.as_str(syntax).to_owned()))
    }

    /*
        The constant header one authored name selects from its own source
        scope, named by its declaration's source span. The header may
        belong to this forest or to the retained base, so the caller joins
        the span to whichever holds the declaration. A name that selects no
        constant, or more than one, has no header.
    */
    pub(crate) fn const_header(
        &self,
        syntax: &SyntaxTrees,
        name: &Identifier,
    ) -> Result<Option<source_text::SourceSpan>, Diagnostic> {
        if name.source_span().span.start == name.source_span().span.end {
            return Ok(None);
        }
        let Some(selected) = self.symbols.find_top_level_by_name_and_kinds_from_source(
            name.as_str(syntax),
            &[SymbolKind::Const],
            name.source_span(),
        ) else {
            return Ok(None);
        };
        self.symbols
            .symbol_source_span(selected)
            .map(Some)
            .ok_or_else(|| {
                Diagnostic::error("selected constant header has no retained declaration source")
                    .with_source_span(name.source_span())
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ConstantCustodyInvalid)
            })
    }

    /* Geometry borrows completed values from this pass's resolved owner. */
    pub(crate) fn with_array_lengths(
        &self,
        mut lengths: Vec<(source_text::SourceSpan, Option<usize>)>,
    ) -> Self {
        lengths.sort_by_key(|(reference, _)| {
            (
                reference.source_id.0,
                reference.span.start,
                reference.span.end,
            )
        });
        let mut selection = self.clone();
        selection.array_lengths = lengths;
        selection
    }

    pub(crate) fn selected_array_length(
        &self,
        reference: source_text::SourceSpan,
    ) -> Result<usize, String> {
        let key = |reference: source_text::SourceSpan| {
            (
                reference.source_id.0,
                reference.span.start,
                reference.span.end,
            )
        };
        let first = self
            .array_lengths
            .partition_point(|(known, _)| key(*known) < key(reference));
        let mut selected = self.array_lengths[first..]
            .iter()
            .take_while(|(known, _)| *known == reference);
        let length = selected
            .next()
            .and_then(|(_, value)| *value)
            .ok_or_else(|| {
                "array extent requires a completed integer value selected in its lexical scope"
                    .to_owned()
            })?;
        if selected.any(|(_, other)| *other != Some(length)) {
            return Err("array extent occurrence has conflicting selected values".to_owned());
        }
        Ok(length)
    }

    /*
        Return exact declaration custody, not a handle from the header table.
        No match includes unresolved or ambiguous selection; callers must defer
        it to ordinary validation, never fall back to a lexical constant map.
    */
    pub(crate) fn select(
        &self,
        syntax: &SyntaxTrees,
        name: &Identifier,
    ) -> Result<Option<ConstDefinition>, Diagnostic> {
        let Some(declaration_span) = self.const_header(syntax, name)? else {
            return Ok(None);
        };
        let headers = self.root_headers(syntax);
        let mut declarations = headers.at(declaration_span).filter_map(|handle| {
            let Item::Const(definition) = syntax.root_item(handle) else {
                return None;
            };
            (definition.name.source_span() == declaration_span).then_some(definition)
        });
        let declaration = declarations.next().ok_or_else(|| {
            Diagnostic::error("selected constant header lost its exact source declaration")
                .with_source_span(name.source_span())
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ConstantCustodyInvalid)
        })?;
        if declarations.next().is_some() {
            return Err(Diagnostic::error(
                "selected constant header has ambiguous source declaration custody",
            )
            .with_source_span(name.source_span())
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ConstantCustodyInvalid));
        }
        if !declaration.is_public
            && !self
                .symbols
                .same_source_package(name.source_span(), declaration_span)
        {
            return Err(Diagnostic::error(format!(
                "constant `{name}` selects a private declaration in another package",
                name = name.as_str(syntax)
            ))
            .with_source_span(name.source_span())
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::PrivateConstantAccess));
        }
        Ok(Some(declaration.clone()))
    }
}

const GENERIC_SUBSTITUTION_INLINE_LIMIT: usize = 16;

#[inline]
fn substitution_key_hash(key: &str) -> u64 {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(key)
}

#[derive(Clone, Debug, Default)]
pub(crate) struct GenericApplicationSubstitution {
    rows: Vec<(u64, String, syntax_trees::types::TypeReferenceHandle)>,
    slots: Option<Box<[Option<usize>]>>,
}

impl GenericApplicationSubstitution {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    fn find_row_position(&self, key_hash: u64, key: &str) -> Option<usize> {
        if let Some(slots) = &self.slots {
            let mask = slots.len() - 1;
            let mut slot_position = (key_hash as usize) & mask;
            loop {
                let row_position = slots[slot_position]?;
                let (candidate_hash, candidate_key, _) = &self.rows[row_position];
                if *candidate_hash == key_hash && candidate_key.as_str() == key {
                    return Some(row_position);
                }
                slot_position = (slot_position + 1) & mask;
            }
        } else {
            self.rows
                .iter()
                .position(|(candidate_hash, candidate_key, _)| {
                    *candidate_hash == key_hash && candidate_key.as_str() == key
                })
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![None; slot_count].into_boxed_slice();
        let mask = slot_count - 1;
        for (row_position, (entry_hash, _, _)) in self.rows.iter().enumerate() {
            let mut slot_position = (*entry_hash as usize) & mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Some(row_position);
        }
        self.slots = Some(slots);
    }

    fn index_new_row(&mut self, row_position: usize) {
        if let Some(slots) = &mut self.slots {
            if self.rows.len() * 2 >= slots.len() {
                let next_slot_count = slots.len() * 2;
                self.rebuild_slots(next_slot_count);
                return;
            }
            let mask = slots.len() - 1;
            let mut slot_position = (self.rows[row_position].0 as usize) & mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Some(row_position);
        } else if self.rows.len() > GENERIC_SUBSTITUTION_INLINE_LIMIT {
            let initial_slot_count = (self.rows.len() * 2).next_power_of_two().max(64);
            self.rebuild_slots(initial_slot_count);
        }
    }

    pub(crate) fn contains_key(&self, key: &str) -> bool {
        self.find_row_position(substitution_key_hash(key), key)
            .is_some()
    }

    pub(crate) fn get(&self, key: &str) -> Option<&syntax_trees::types::TypeReferenceHandle> {
        let row_position = self.find_row_position(substitution_key_hash(key), key)?;
        Some(&self.rows[row_position].2)
    }

    pub(crate) fn insert(&mut self, key: String, value: syntax_trees::types::TypeReferenceHandle) {
        let key_hash = substitution_key_hash(key.as_str());
        if let Some(row_position) = self.find_row_position(key_hash, key.as_str()) {
            self.rows[row_position].2 = value;
            return;
        }
        let row_position = self.rows.len();
        self.rows.push((key_hash, key, value));
        self.index_new_row(row_position);
    }
}

impl std::ops::Index<&str> for GenericApplicationSubstitution {
    type Output = syntax_trees::types::TypeReferenceHandle;

    fn index(&self, key: &str) -> &Self::Output {
        self.get(key)
            .expect("generic application substitution key missing")
    }
}

impl FromIterator<(String, syntax_trees::types::TypeReferenceHandle)>
    for GenericApplicationSubstitution
{
    fn from_iter<T: IntoIterator<Item = (String, syntax_trees::types::TypeReferenceHandle)>>(
        iter: T,
    ) -> Self {
        let iter = iter.into_iter();
        let (lower_bound, _) = iter.size_hint();
        let mut out = Self {
            rows: Vec::with_capacity(lower_bound),
            slots: None,
        };
        for (key, value) in iter {
            out.insert(key, value);
        }
        out
    }
}

/*
    Whether `type_reference` still spells one of the bound parameter names.
    Only structural positions are scanned; an expression-bearing position (a
    deferred const argument or a range bound) conservatively counts as open
    whenever any binding exists, because its expression may name a parameter.
*/
pub(crate) fn type_mentions_parameters(
    syntax: &SyntaxTrees,
    type_reference: syntax_trees::types::TypeReferenceHandle,
    substitution: &GenericApplicationSubstitution,
) -> bool {
    use syntax_trees::types::{FixedArrayLength, TypeConstraintNode, TypeReferenceNode};
    if substitution.is_empty() {
        return false;
    }
    match syntax.type_references.type_reference(type_reference) {
        TypeReferenceNode::Named(name) => substitution.contains_key(name.as_str(syntax)),
        TypeReferenceNode::Generic { arguments, .. } => syntax_type_references(syntax)
            .type_reference_handles(*arguments)
            .iter()
            .any(|argument| type_mentions_parameters(syntax, *argument, substitution)),
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            type_mentions_parameters(syntax, *element_type, substitution)
                || matches!(length, FixedArrayLength::ConstParameter(name) if substitution.contains_key(name.as_str(syntax)))
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            type_mentions_parameters(syntax, *base_type, substitution)
                || syntax_type_references(syntax)
                    .constraints(*constraints)
                    .iter()
                    .any(|constraint| match constraint {
                        TypeConstraintNode::Domain(domain) => syntax_type_references(syntax)
                            .type_reference_handles(domain.arguments)
                            .iter()
                            .any(|argument| {
                                type_mentions_parameters(syntax, *argument, substitution)
                            }),

                        TypeConstraintNode::Named(_) | TypeConstraintNode::ArithmeticDomain(_) => {
                            false
                        }
                    })
        }
        TypeReferenceNode::Reference { referee, .. } => {
            type_mentions_parameters(syntax, *referee, substitution)
        }
        TypeReferenceNode::Slice { element_type } => {
            type_mentions_parameters(syntax, *element_type, substitution)
        }
        TypeReferenceNode::ConstExpression(_) => true,
        _ => false,
    }
}

/*
    Resolve one generic argument spelling through the enclosing application's
    bindings. A bare parameter name reselects its already-closed argument
    handle; a composite spelling that still names a parameter cannot
    materialize a substituted handle inside an immutable forest and declines.
*/
pub(crate) fn resolved_generic_argument(
    syntax: &SyntaxTrees,
    argument: syntax_trees::types::TypeReferenceHandle,
    substitution: &GenericApplicationSubstitution,
) -> Result<syntax_trees::types::TypeReferenceHandle, String> {
    if let Some(name) = syntax.type_references.type_reference(argument).as_named()
        && let Some(resolved) = substitution.get(name.as_str(syntax))
    {
        return Ok(*resolved);
    }
    if type_mentions_parameters(syntax, argument, substitution) {
        return Err("member access on a computed constant requires a concrete type".to_owned());
    }
    Ok(argument)
}

/*
    Builds the substitution a closed generic application yields: every
    parameter name bound to its resolved argument handle.
*/
pub(crate) fn substituted_generic_arguments(
    syntax: &SyntaxTrees,
    parameters: &[syntax_trees::item::TypeParameter],
    argument_handles: &[syntax_trees::types::TypeReferenceHandle],
    substitution: &GenericApplicationSubstitution,
) -> Result<GenericApplicationSubstitution, String> {
    let mut next_substitution = GenericApplicationSubstitution::new();
    for (parameter, argument) in parameters.iter().zip(argument_handles.iter()) {
        next_substitution.insert(
            parameter.name.as_str(syntax).to_owned(),
            resolved_generic_argument(syntax, *argument, substitution)?,
        );
    }
    Ok(next_substitution)
}

/*
    Whether `type_reference` contains a deferred `ConstExpression` argument.
    Probe forests replace those arguments with layout stand-ins, so a carrier
    spelling containing one drifts from the materialized constructor's name;
    closed leaf destinations must be probe-stable.
*/
pub(crate) fn has_deferred_const_argument(
    syntax: &SyntaxTrees,
    type_reference: syntax_trees::types::TypeReferenceHandle,
) -> bool {
    use syntax_trees::types::{TypeConstraintNode, TypeReferenceNode};
    match syntax.type_references.type_reference(type_reference) {
        TypeReferenceNode::ConstExpression(_) => true,
        TypeReferenceNode::Generic { arguments, .. } => syntax_type_references(syntax)
            .type_reference_handles(*arguments)
            .iter()
            .any(|argument| has_deferred_const_argument(syntax, *argument)),
        TypeReferenceNode::FixedArray { element_type, .. }
        | TypeReferenceNode::Slice { element_type } => {
            has_deferred_const_argument(syntax, *element_type)
        }
        TypeReferenceNode::Reference { referee, .. } => {
            has_deferred_const_argument(syntax, *referee)
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            has_deferred_const_argument(syntax, *base_type)
                || syntax_type_references(syntax)
                    .constraints(*constraints)
                    .iter()
                    .any(|constraint| match constraint {
                        TypeConstraintNode::Domain(domain) => syntax_type_references(syntax)
                            .type_reference_handles(domain.arguments)
                            .iter()
                            .any(|argument| has_deferred_const_argument(syntax, *argument)),
                        _ => false,
                    })
        }
        _ => false,
    }
}

/*
    Root data and conformance declarations of one borrowed forest, ordered by
    their name span. The borrow keeps the forest unchanged while the index
    lives; ties keep root order.
*/
pub(crate) struct RootDeclarations<'syntax> {
    syntax: &'syntax SyntaxTrees,
    headers: RootHeaders,
}

impl<'syntax> RootDeclarations<'syntax> {
    pub(crate) fn syntax(&self) -> &'syntax SyntaxTrees {
        self.syntax
    }

    pub(crate) fn of(syntax: &'syntax SyntaxTrees) -> Self {
        Self {
            syntax,
            headers: RootHeaders::of(syntax),
        }
    }

    /* Root declaration items named at `span`, in root order. */
    pub(crate) fn at(
        &self,
        span: source_text::SourceSpan,
    ) -> impl Iterator<Item = syntax_trees::item::ItemHandle> + '_ {
        self.headers.at(span)
    }
}

/*
    The root items of one forest that declare a generic header (data, domain,
    alias, machine, trait or named conformance), ordered by their name span;
    ties keep root order.

    The rows name items, not their contents. A caller that rewrites headers
    in place, such as declared-type normalization changing a parameter's
    kind, keeps the index and reads each candidate's current header. A caller
    holding the index must still re-test every candidate, because the index
    only narrows the search to one name span. `serves` refuses a forest
    whose root roster has grown since the index was built.
*/
pub(crate) struct RootHeaders {
    root_count: usize,
    rows: Vec<((usize, usize, usize), usize, syntax_trees::item::ItemHandle)>,
}

impl RootHeaders {
    pub(crate) fn of(syntax: &SyntaxTrees) -> Self {
        let mut rows = syntax
            .root_item_handles()
            .iter()
            .enumerate()
            .filter_map(|(position, handle)| {
                let name = match syntax.root_item(*handle) {
                    Item::Const(constant) => &constant.name,
                    Item::Data(data) => &data.name,
                    Item::Domain(domain) => &domain.name,
                    Item::TypeAlias(alias) => &alias.name,
                    Item::Machine(machine) => &machine.name,
                    Item::Trait(definition) => &definition.name,
                    Item::Conformance(implementation) => implementation.alias.as_ref()?,
                    _ => return None,
                };
                Some((span_key(name.source_span()), position, *handle))
            })
            .collect::<Vec<_>>();
        rows.sort_unstable_by_key(|(key, position, _)| (*key, *position));
        Self {
            root_count: syntax.root_item_handles().len(),
            rows,
        }
    }

    /* Whether these rows still list every root item of `syntax`. */
    pub(crate) fn serves(&self, syntax: &SyntaxTrees) -> bool {
        syntax.root_item_handles().len() == self.root_count
    }

    /* Root header items named at `span`, in root order. */
    pub(crate) fn at(
        &self,
        span: source_text::SourceSpan,
    ) -> impl Iterator<Item = syntax_trees::item::ItemHandle> + '_ {
        let key = span_key(span);
        let start = self.rows.partition_point(|(row, _, _)| *row < key);
        self.rows[start..]
            .iter()
            .take_while(move |(row, _, _)| *row == key)
            .map(|(_, _, handle)| *handle)
    }
}

fn span_key(span: source_text::SourceSpan) -> (usize, usize, usize) {
    (span.source_id.0, span.span.start, span.span.end)
}

#[cfg(test)]
mod substitution_table_tests {
    use super::GenericApplicationSubstitution;
    use syntax_trees::types::TypeReferenceHandle;

    #[test]
    fn generic_application_substitution_promotes_past_inline_threshold() {
        let handle = |idx: u32| TypeReferenceHandle::from_parts(idx, 1);
        let mut table: GenericApplicationSubstitution = (0u32..32u32)
            .rev()
            .map(|param_index| (format!("T{param_index}"), handle(param_index + 1)))
            .collect();
        assert!(table.slots.is_some());
        for param_index in 0u32..32u32 {
            let key = format!("T{param_index}");
            assert!(table.contains_key(key.as_str()));
            assert_eq!(table.get(key.as_str()), Some(&handle(param_index + 1)));
        }
        table.insert(String::from("T5"), handle(999));
        assert_eq!(table["T5"], handle(999));
        assert!(!table.contains_key("Missing"));
    }
}
