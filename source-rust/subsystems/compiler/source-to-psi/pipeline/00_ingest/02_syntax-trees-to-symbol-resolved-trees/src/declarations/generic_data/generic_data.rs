/*
    Structural arguments retain the declarations and values chosen by resolution.

    Shared type/constant utilities serve declaration validation and structural
    machine equations. The private specializer consumes only the closed type roots
    introduced by equation completion, after provisional resolution has selected
    their value names. Its templates, substitutions and pending instances are
    private working state; synthesized declarations remain in SyntaxTrees.
*/

use crate::declarations::declaration_selection;
use crate::tables::syntax_type_references;
use application_identity::const_value::CanonicalConstValue;
use arena::HandleSpan;
use diagnostics::Diagnostic;
use numeric_literals::IntegerLiteral;
use std::borrow::Borrow;
use syntax_trees::SyntaxTrees;

/// Flat sorted key-value table for small generic parameter and local-type
/// environments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SortedMap<K, V>(Vec<(K, V)>);

impl<K, V> Default for SortedMap<K, V> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<K: Ord, V> SortedMap<K, V> {
    pub(crate) fn new() -> Self {
        Self(Vec::new())
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(crate) fn contains_key<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.0
            .binary_search_by(|(existing, _)| existing.borrow().cmp(key))
            .is_ok()
    }

    pub(crate) fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.0
            .binary_search_by(|(existing, _)| existing.borrow().cmp(key))
            .ok()
            .map(|index| &self.0[index].1)
    }

    pub(crate) fn get_mut<Q>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.0
            .binary_search_by(|(existing, _)| existing.borrow().cmp(key))
            .ok()
            .map(|index| &mut self.0[index].1)
    }

    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V> {
        match self.0.binary_search_by(|(existing, _)| existing.cmp(&key)) {
            Ok(index) => Some(std::mem::replace(&mut self.0[index].1, value)),
            Err(index) => {
                self.0.insert(index, (key, value));
                None
            }
        }
    }

    pub(crate) fn remove<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.0
            .binary_search_by(|(existing, _)| existing.borrow().cmp(key))
            .ok()
            .map(|index| self.0.remove(index).1)
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.0.iter().map(|(key, value)| (key, value))
    }
}

impl<K: Ord, V> FromIterator<(K, V)> for SortedMap<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
        let mut out = Self::new();
        for (key, value) in iter {
            out.insert(key, value);
        }
        out
    }
}

/// Flat sorted key set for small symbolic-parameter and variant-name sets.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SortedSet<K>(Vec<K>);

impl<K> Default for SortedSet<K> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<K: Ord> SortedSet<K> {
    pub(crate) fn new() -> Self {
        Self(Vec::new())
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(crate) fn contains<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.0
            .binary_search_by(|existing| existing.borrow().cmp(key))
            .is_ok()
    }

    pub(crate) fn insert(&mut self, key: K) -> bool {
        match self.0.binary_search(&key) {
            Ok(_) => false,
            Err(index) => {
                self.0.insert(index, key);
                true
            }
        }
    }

    pub(crate) fn iter(&self) -> std::slice::Iter<'_, K> {
        self.0.iter()
    }
}

impl<K: Ord> Extend<K> for SortedSet<K> {
    fn extend<T: IntoIterator<Item = K>>(&mut self, iter: T) {
        for item in iter {
            self.insert(item);
        }
    }
}

impl<K: Ord> FromIterator<K> for SortedSet<K> {
    fn from_iter<T: IntoIterator<Item = K>>(iter: T) -> Self {
        let mut rows: Vec<K> = iter.into_iter().collect();
        rows.sort_unstable();
        rows.dedup();
        Self(rows)
    }
}
use syntax_trees::expression::{BinaryOperator, ExpressionHandle, ExpressionNode};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    ConstDefinition, DataDefinition, DataMember, Item, ProofFact, TypeParameterKind,
};
use syntax_trees::statement::StatementNode;
use syntax_trees::types::{
    FixedArrayLength, TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode,
};

mod arguments;
mod const_evaluation;
mod discovery;
pub(crate) mod domain_heads;
mod eligibility;
pub(crate) use crate::declarations::type_equations as equations;
pub(crate) use equations::{template_type_equation_offsets, validate_materialized_type_equations};
pub(crate) mod source_modules;
mod substitution;
mod synthesis;
mod uses;

mod work_domain;
pub(crate) use uses::statement_type_inputs;
pub(super) use uses::{
    collect_expression_handles, collect_statement_expression_handles, visit_expression_type_inputs,
};

pub(crate) use arguments::{
    DomainCarrier, DomainHead, closed_argument_identity, closed_parameter_argument_identity,
    domain_application_head, domain_index_telescope, monomorphizable_argument_slugs,
    normalize_domain_head_positions, normalize_machine_domain_heads, selected_domain_family,
    type_reference_slug,
};
pub(in crate::declarations::generic_data) use arguments::{
    canonicalize_monomorphizable_argument_handles, complete_argument_tuple,
};
pub(crate) use const_evaluation::{
    ConstFactValue, ConstScalarSpelling, ConstScalarValue, closed_fixed_array_length,
    evaluate_const_fact_binary, evaluate_const_fact_expression, evaluate_const_membership_fact,
    fold_closed_scalar_initializers,
};
pub(in crate::declarations::generic_data) use const_evaluation::{
    ConstPredicateAdmission, EvaluatedConst, canonicalize_closed_domain_indices,
    canonicalize_selected_declaration_value,
    canonicalize_selected_declaration_value_with_admission, canonicalize_selected_index_expression,
    collect_data_type_reference_positions, const_integer_type, const_integer_within_budget,
    domain_index_parameters, evaluate_const_argument_expression, generic_const_integer_types,
    integer_literal_value, normalize_generic_template_const_expressions,
    prepare_closed_application, qualified_const_name, replace_const_expression_names_from,
    syntax_type_identity, validate_syntax_integer_range,
};
pub(in crate::declarations) use const_evaluation::{
    canonicalize_selected_const_definition, collect_type_positions,
};
use declaration_selection::ConstantSelection;
pub(crate) use discovery::{ClosedArgumentIdentity, ClosedConstraintIdentity, selected_data_item};
pub(in crate::declarations::generic_data) use discovery::{
    GenericData, GenericDataShape, Instantiation, PendingRewrite, selected_generic_data,
};
pub(crate) use substitution::{
    closed_name_identity, substitute_member, type_reference_mentions_parameter,
};

/// A closed application can occur in an authored field or signature before any
/// machine call asks to recover a static argument. Give those applications to
/// the same instantiator that handles the type roots produced by a call.
pub(crate) fn materialize_authored_equations(
    syntax: &mut SyntaxTrees,
    selection: &ConstantSelection,
) -> Result<(), Vec<Diagnostic>> {
    let templates = equation_templates(syntax);
    if templates.is_empty() {
        return Ok(());
    }
    let positions = const_evaluation::collect_selected_type_reference_positions(
        syntax,
        syntax.root_item_handles(),
    );
    let type_roots = equation_applications_with_templates(syntax, selection, positions, &templates);
    if type_roots.is_empty() {
        return Ok(());
    }
    materialize_type_roots(syntax, selection, &type_roots)
}

/// Materialize the closed applications among `positions` whose data template
/// declares type equations. An application of a template without equations
/// stays an application, whether authored or produced by a call's equation
/// completion, so both spellings of `Token<SEVEN>` keep one type identity.
pub(crate) fn materialize_equation_applications(
    syntax: &mut SyntaxTrees,
    selection: &ConstantSelection,
    positions: Vec<TypeReferenceHandle>,
) -> Result<(), Vec<Diagnostic>> {
    let type_roots = equation_applications(syntax, selection, positions);
    if type_roots.is_empty() {
        return Ok(());
    }
    materialize_type_roots(syntax, selection, &type_roots)
}

fn equation_templates(syntax: &SyntaxTrees) -> arena::HandleSet<Item> {
    let mut templates = arena::HandleSet::new();
    for &handle in syntax.root_item_handles() {
        let Some(data) = syntax.root_item(handle).as_data() else {
            continue;
        };
        if !data.type_parameters.is_empty()
            && !equations::classify_type_equations(
                syntax,
                syntax.items.type_parameters(data.type_parameters),
                syntax.items.proof_facts(data.requires_facts),
            )
            .is_empty()
        {
            templates.insert(handle);
        }
    }
    templates
}

/// The positions among `positions` that apply a data template with type equations.
pub(crate) fn equation_applications(
    syntax: &SyntaxTrees,
    selection: &ConstantSelection,
    positions: Vec<TypeReferenceHandle>,
) -> Vec<TypeReferenceHandle> {
    let templates = equation_templates(syntax);
    if templates.is_empty() {
        return Vec::new();
    }
    equation_applications_with_templates(syntax, selection, positions, &templates)
}

fn equation_applications_with_templates(
    syntax: &SyntaxTrees,
    selection: &ConstantSelection,
    positions: Vec<TypeReferenceHandle>,
    templates: &arena::HandleSet<Item>,
) -> Vec<TypeReferenceHandle> {
    let declarations = declaration_selection::RootDeclarations::of(syntax);
    positions
        .into_iter()
        .filter(|&reference| {
            let TypeReferenceNode::Generic { base_name, .. } =
                syntax.type_references.type_reference(reference)
            else {
                return false;
            };
            discovery::selected_data_item_in(&declarations, Some(selection), base_name)
                .is_some_and(|declaration| templates.contains(&declaration))
        })
        .collect()
}

pub(crate) fn materialize_type_roots(
    syntax: &mut SyntaxTrees,
    selection: &ConstantSelection,
    type_roots: &[TypeReferenceHandle],
) -> Result<(), Vec<Diagnostic>> {
    let mut diagnostics = Vec::new();
    synthesis::desugar_generic_data_instances_in(
        syntax,
        &mut diagnostics,
        Some(selection),
        work_domain::GenericDataWorkDomain {
            type_roots,
            declarations: &[],
        },
    )?;
    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}

/*
    Whether this exact selected destination carries declaration predicates.
    This schedules the ordinary checked result judgment; it proves nothing.
*/
pub(crate) fn const_destination_requires_proof(
    syntax: &SyntaxTrees,
    definition: &ConstDefinition,
    selection: Option<&ConstantSelection>,
) -> bool {
    if !definition.type_reference.is_valid() {
        return false;
    }
    const_evaluation::const_type_requires_declaration_proof(
        syntax,
        definition.type_reference,
        &mut Vec::new(),
        selection,
    )
}

/*
    Whether the definition's retained qualification names its own destination
    and initializer: the qualification the definition itself already satisfies.
*/
pub(super) fn qualification_names_itself(definition: &ConstDefinition) -> bool {
    definition.type_reference.is_valid()
        && definition
            .preparation()
            .qualification
            .as_ref()
            .is_some_and(|qualification| {
                qualification.destination == definition.type_reference
                    && qualification.initializer == definition.value()
            })
}

/*
    Canonicalize one source const declaration against its own declared type.

    This is the narrow handoff used by declaration/API retention. The returned
    value's structural encoding is semantic material; its display text remains
    diagnostic-only. A constrained carrier canonicalizes at its base and then
    owes the compile-time owner's checked declaration-site result judgment.
    The judgment retains the exact destination and completed initializer;
    encoding alone cannot publish an unproved qualification.
*/
pub(crate) fn canonicalize_selected_declared_const_definition(
    syntax: &SyntaxTrees,
    definition: &ConstDefinition,
    selection: Option<&ConstantSelection>,
) -> Result<CanonicalConstValue, String> {
    if !definition.type_reference.is_valid() {
        return Err("unannotated constant type is inferred during typing".to_owned());
    }
    if definition.preparation().pending_qualification.is_some() {
        return Err("constant destination qualification remains pending".to_owned());
    }
    let mut payload = definition.clone();
    if let TypeReferenceNode::Constrained {
        base_type,
        constraints,
    } = syntax_type_references(syntax).type_reference(definition.type_reference)
    {
        let has_domain = syntax_type_references(syntax)
            .constraints(*constraints)
            .iter()
            .any(|constraint| matches!(constraint, TypeConstraintNode::Domain(_)));
        if has_domain && !qualification_names_itself(definition) {
            return Err(
                "constant qualification requires a checked declaration-site result judgment"
                    .to_owned(),
            );
        }
        if has_domain {
            payload.declaration.type_reference = *base_type;
        }
    }
    if qualification_names_itself(definition) {
        canonicalize_selected_declaration_value_with_admission(
            syntax,
            &payload,
            selection,
            ConstPredicateAdmission::CheckedDestination,
        )
    } else {
        canonicalize_selected_declaration_value(syntax, &payload, selection)
    }
}

/*
    Replay direct structural arguments at their actual generic owner. The
    encoded label is consistency data; the selected template's parameter owns
    the carrier used by the existing canonical encoder.
*/
pub(crate) fn validate_direct_const_arguments(
    syntax: &SyntaxTrees,
    base_name: &Identifier,
    arguments: &[TypeReferenceHandle],
    selection: Option<&ConstantSelection>,
) -> Result<(), Diagnostic> {
    let has_direct = arguments.iter().any(|argument| {
        syntax_type_references(syntax)
            .const_argument_normalization(*argument)
            .is_some_and(crate::constants::normalization_requires_expression)
    });
    if !has_direct {
        return Ok(());
    }
    let selection = selection.ok_or_else(|| {
        Diagnostic::error("direct constant argument has no declaration selection context")
            .with_source_span(base_name.source_span())
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ConstantCustodyInvalid)
    })?;
    let definition = selection.data(syntax, base_name).map_err(|message| {
        Diagnostic::error(message)
            .with_source_span(base_name.source_span())
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ConstantCustodyInvalid)
    })?;
    let parameters = syntax
        .items
        .type_parameters(definition.type_parameters)
        .iter()
        .filter(|parameter| !matches!(parameter.kind, TypeParameterKind::SomeType));
    if parameters.clone().count() != arguments.len() {
        return Err(
            Diagnostic::error("direct constant argument lost its exact template slot")
                .with_source_span(base_name.source_span())
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ConstantCustodyInvalid),
        );
    }
    for (argument, parameter) in arguments.iter().zip(parameters) {
        let Some(normalization) =
            syntax_type_references(syntax).const_argument_normalization(*argument)
        else {
            continue;
        };
        if !crate::constants::normalization_requires_expression(normalization) {
            continue;
        }
        crate::constants::validate_normalized_expression(syntax, normalization)?;
        let TypeParameterKind::Const { type_reference } = parameter.kind else {
            return Err(Diagnostic::error(
                "direct constant argument no longer selects a const parameter",
            )
            .with_source_span(normalization.reference)
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ConstantCustodyInvalid));
        };
        let value = canonicalize_selected_index_expression(
            syntax,
            type_reference,
            type_reference,
            if normalization.materialized_expression.is_valid() {
                normalization.materialized_expression
            } else {
                normalization.authored_expression
            },
            Some(selection),
        )
        .map_err(|message| {
            Diagnostic::error(message)
                .with_source_span(normalization.reference)
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidConstGenericArgument)
        })?;
        if value.encoding != normalization.canonical_result_encoding {
            return Err(Diagnostic::error(
                "direct constant expression differs from its normalized value",
            )
            .with_source_span(normalization.reference)
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ConstantCustodyInvalid));
        }
    }
    Ok(())
}
