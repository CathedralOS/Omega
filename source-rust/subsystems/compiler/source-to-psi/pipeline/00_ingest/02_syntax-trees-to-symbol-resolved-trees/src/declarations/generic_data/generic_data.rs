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
use std::hash::{BuildHasher, Hash};
use syntax_trees::SyntaxTrees;

const GENERIC_ENV_INLINE_LIMIT: usize = 16;

#[inline]
fn generic_env_hash<Q: Hash + ?Sized>(key: &Q) -> u64 {
    arena::BuildIndexHasher.hash_one(key)
}

/// Hash-prefiltered inline-16-to-open-addressed key-value table for generic
/// parameter and local-type environments.
#[derive(Clone, Debug)]
pub(crate) struct SortedMap<K, V> {
    rows: Vec<(u64, K, V)>,
    slots: Option<Box<[Option<usize>]>>,
}

impl<K, V> Default for SortedMap<K, V> {
    fn default() -> Self {
        Self {
            rows: Vec::new(),
            slots: None,
        }
    }
}

impl<K: Eq + Hash, V: PartialEq> PartialEq for SortedMap<K, V> {
    fn eq(&self, other: &Self) -> bool {
        self.rows.len() == other.rows.len()
            && self
                .rows
                .iter()
                .all(|(hash, key, value)| other.get_with_hash(*hash, key) == Some(value))
    }
}

impl<K: Eq + Hash, V: Eq> Eq for SortedMap<K, V> {}

impl<K: Eq + Hash, V> SortedMap<K, V> {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    fn find_position_with_hash<Q>(&self, key_hash: u64, key: &Q) -> Option<(usize, usize)>
    where
        K: Borrow<Q>,
        Q: Eq + ?Sized,
    {
        if let Some(slots) = &self.slots {
            let mask = slots.len() - 1;
            let mut slot_position = (key_hash as usize) & mask;
            loop {
                let row_position = slots[slot_position]?;
                let (candidate_hash, candidate_key, _) = &self.rows[row_position];
                if *candidate_hash == key_hash && candidate_key.borrow() == key {
                    return Some((row_position, slot_position));
                }
                slot_position = (slot_position + 1) & mask;
            }
        } else {
            self.rows
                .iter()
                .position(|(candidate_hash, candidate_key, _)| {
                    *candidate_hash == key_hash && candidate_key.borrow() == key
                })
                .map(|row_position| (row_position, 0))
        }
    }

    fn get_with_hash<Q>(&self, key_hash: u64, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Eq + ?Sized,
    {
        let (row_position, _) = self.find_position_with_hash(key_hash, key)?;
        Some(&self.rows[row_position].2)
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
        } else if self.rows.len() > GENERIC_ENV_INLINE_LIMIT {
            let initial_slot_count = (self.rows.len() * 2).next_power_of_two().max(64);
            self.rebuild_slots(initial_slot_count);
        }
    }

    pub(crate) fn contains_key<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.find_position_with_hash(generic_env_hash(key), key)
            .is_some()
    }

    pub(crate) fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.get_with_hash(generic_env_hash(key), key)
    }

    pub(crate) fn get_mut<Q>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        let (row_position, _) = self.find_position_with_hash(generic_env_hash(key), key)?;
        Some(&mut self.rows[row_position].2)
    }

    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V> {
        let key_hash = generic_env_hash(&key);
        if let Some((row_position, _)) = self.find_position_with_hash(key_hash, &key) {
            return Some(std::mem::replace(&mut self.rows[row_position].2, value));
        }
        let row_position = self.rows.len();
        self.rows.push((key_hash, key, value));
        self.index_new_row(row_position);
        None
    }

    pub(crate) fn remove<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        let (removed_row_index, removed_slot) =
            self.find_position_with_hash(generic_env_hash(key), key)?;
        let last_row_index = self.rows.len() - 1;
        if let Some(slots) = &mut self.slots {
            let mask = slots.len() - 1;
            let mut hole_slot = removed_slot;
            let mut scan_slot = (hole_slot + 1) & mask;
            while let Some(candidate_row) = slots[scan_slot] {
                let home_slot = (self.rows[candidate_row].0 as usize) & mask;
                let dist_from_home = scan_slot.wrapping_sub(home_slot) & mask;
                let dist_from_hole = scan_slot.wrapping_sub(hole_slot) & mask;
                if dist_from_home >= dist_from_hole {
                    slots[hole_slot] = Some(candidate_row);
                    hole_slot = scan_slot;
                }
                scan_slot = (scan_slot + 1) & mask;
            }
            slots[hole_slot] = None;
        }
        let (_, _, removed_value) = self.rows.swap_remove(removed_row_index);
        if removed_row_index != last_row_index
            && let Some(slots) = &mut self.slots
        {
            let mask = slots.len() - 1;
            let mut slot_position = (self.rows[removed_row_index].0 as usize) & mask;
            while let Some(candidate_row) = slots[slot_position] {
                if candidate_row == last_row_index {
                    slots[slot_position] = Some(removed_row_index);
                    break;
                }
                slot_position = (slot_position + 1) & mask;
            }
        }
        Some(removed_value)
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.rows.iter().map(|(_, key, value)| (key, value))
    }
}

impl<K: Eq + Hash, V> FromIterator<(K, V)> for SortedMap<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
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

/// Hash-prefiltered inline-16-to-open-addressed key set for symbolic-parameter
/// and variant-name sets.
#[derive(Clone, Debug)]
pub(crate) struct SortedSet<K> {
    rows: Vec<(u64, K)>,
    slots: Option<Box<[Option<usize>]>>,
}

impl<K> Default for SortedSet<K> {
    fn default() -> Self {
        Self {
            rows: Vec::new(),
            slots: None,
        }
    }
}

impl<K: Eq + Hash> PartialEq for SortedSet<K> {
    fn eq(&self, other: &Self) -> bool {
        self.rows.len() == other.rows.len()
            && self
                .rows
                .iter()
                .all(|(hash, key)| other.contains_with_hash(*hash, key))
    }
}

impl<K: Eq + Hash> Eq for SortedSet<K> {}

impl<K: Eq + Hash> SortedSet<K> {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    fn contains_with_hash<Q>(&self, key_hash: u64, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Eq + ?Sized,
    {
        if let Some(slots) = &self.slots {
            let mask = slots.len() - 1;
            let mut slot_position = (key_hash as usize) & mask;
            while let Some(row_position) = slots[slot_position] {
                let (candidate_hash, candidate_key) = &self.rows[row_position];
                if *candidate_hash == key_hash && candidate_key.borrow() == key {
                    return true;
                }
                slot_position = (slot_position + 1) & mask;
            }
            false
        } else {
            self.rows.iter().any(|(candidate_hash, candidate_key)| {
                *candidate_hash == key_hash && candidate_key.borrow() == key
            })
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![None; slot_count].into_boxed_slice();
        let mask = slot_count - 1;
        for (row_position, (entry_hash, _)) in self.rows.iter().enumerate() {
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
        } else if self.rows.len() > GENERIC_ENV_INLINE_LIMIT {
            let initial_slot_count = (self.rows.len() * 2).next_power_of_two().max(64);
            self.rebuild_slots(initial_slot_count);
        }
    }

    pub(crate) fn contains<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.contains_with_hash(generic_env_hash(key), key)
    }

    pub(crate) fn insert(&mut self, key: K) -> bool {
        let key_hash = generic_env_hash(&key);
        if self.contains_with_hash(key_hash, &key) {
            return false;
        }
        let row_position = self.rows.len();
        self.rows.push((key_hash, key));
        self.index_new_row(row_position);
        true
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &K> {
        self.rows.iter().map(|(_, key)| key)
    }
}

impl<K: Eq + Hash> Extend<K> for SortedSet<K> {
    fn extend<T: IntoIterator<Item = K>>(&mut self, iter: T) {
        for item in iter {
            self.insert(item);
        }
    }
}

impl<K: Eq + Hash> FromIterator<K> for SortedSet<K> {
    fn from_iter<T: IntoIterator<Item = K>>(iter: T) -> Self {
        let iter = iter.into_iter();
        let (lower_bound, _) = iter.size_hint();
        let mut out = Self {
            rows: Vec::with_capacity(lower_bound),
            slots: None,
        };
        for item in iter {
            out.insert(item);
        }
        out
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

#[cfg(test)]
mod open_env_tests {
    use super::{SortedMap, SortedSet};

    #[test]
    fn generic_env_map_promotes_and_removes_with_backward_shift() {
        let mut map = SortedMap::<String, u64>::new();
        for item_index in 0u64..40u64 {
            assert_eq!(map.insert(format!("P{item_index}"), item_index * 3), None);
        }
        assert!(map.slots.is_some());
        assert_eq!(map.insert(String::from("P7"), 700), Some(21));
        assert_eq!(map.get("P7"), Some(&700));
        *map.get_mut("P12").expect("P12 present") = 1200;
        assert_eq!(map.get("P12"), Some(&1200));

        // Remove every even key to exercise backward-shift deletion and swap_remove relocation.
        for item_index in (0u64..40u64).step_by(2) {
            let expected = if item_index == 12 {
                1200
            } else {
                item_index * 3
            };
            assert_eq!(
                map.remove(format!("P{item_index}").as_str()),
                Some(expected)
            );
            assert!(!map.contains_key(format!("P{item_index}").as_str()));
        }
        for item_index in (1u64..40u64).step_by(2) {
            let expected = if item_index == 7 { 700 } else { item_index * 3 };
            assert_eq!(map.get(format!("P{item_index}").as_str()), Some(&expected));
        }

        // Order-independent equality across inline vs open-indexed maps.
        let forward: SortedMap<String, u64> = (0u64..20u64)
            .map(|item_index| (format!("K{item_index}"), item_index))
            .collect();
        let reverse: SortedMap<String, u64> = (0u64..20u64)
            .rev()
            .map(|item_index| (format!("K{item_index}"), item_index))
            .collect();
        assert_eq!(forward, reverse);
    }

    #[test]
    fn generic_env_set_promotes_and_deduplicates() {
        let mut set = SortedSet::<String>::new();
        for item_index in 0u64..32u64 {
            assert!(set.insert(format!("V{item_index}")));
        }
        assert!(set.slots.is_some());
        assert!(!set.insert(String::from("V15")));
        set.extend([String::from("V15"), String::from("V99")]);
        assert!(set.contains("V99"));
        assert!(!set.contains("V100"));

        let from_iter_set: SortedSet<String> = (0u64..32u64)
            .rev()
            .map(|item_index| format!("V{item_index}"))
            .chain(std::iter::once(String::from("V99")))
            .collect();
        assert_eq!(set, from_iter_set);
    }
}
