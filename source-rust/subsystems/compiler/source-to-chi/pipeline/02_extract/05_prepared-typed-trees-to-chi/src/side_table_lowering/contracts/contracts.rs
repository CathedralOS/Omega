// Stage 05 contract and invariant lowering (`requires`, `ensures`, `data ... requires`,
// and domain membership predicate expansion) directly from frozen `SyntaxTrees` and
// Stage 02â€“04 additive side-tables into canonical `semantic_vocabulary::Proposition`.
//
// We lower every contract clause inside a `ClauseScope` that maps source names
// (formals, `result`, `self`, const/type parameters, and inlined call arguments) to
// their canonical `ValueId`s, `PlaceId`s, and `ScalarTerm`s. Nested inline expansions
// push and restore argument bindings on `SubstitutionFrames`, a flat stack backed by
// a single `Vec` so cloning `ClauseScope` across recursive expansions avoids nested
// `Vec<Vec<...>>` allocations. This anchor also wires up signature value-index
// equalities (`bind_value_indices`), pure boolean literal `ensures` synthesis for
// private helpers, and theorem parameter extraction (`collect_theorem_parameters`),
// while delegating domain, inheritance, inlining, and proposition details to its
// sibling submodules.

// Scope boundary: this module translates authored and synthesized contract clauses
// into canonical propositions, but it never proves or discharges them. Stage 06
// (`06_lowered-program-to-checked-program`) is the sole verdict that checks every
// lowered and synthesized clause against the machine body.

mod boundary_delegation;
mod constructor_result;
pub(crate) mod content;
#[cfg(test)]
mod contract_tests;
mod domains;
mod inheritance;
mod inlining;
mod machine_contracts;
mod math_and_types;
mod propositions;

use boundary_delegation::{BoundaryDelegationContext, apply_boundary_delegations};
pub(super) use boundary_delegation::{
    BoundaryDelegationEvaluation, DelegatedBoundaryRecord, pre_extract_delegated_boundaries,
};
pub(super) use domains::{
    applied_record_predicate, domain_predicate, domain_predicate_with_arguments, indexed_clauses,
};
pub(crate) use domains::{
    lower_data_requires, lower_domain_entry_clauses, lower_generic_width_requires,
    lower_open_generic_layout_requires, lower_record_requires_facts,
};
pub(crate) use inheritance::propagate_conformance_trait_bound_contracts;
pub(super) use inlining::{carrier_name_for_type_reference, resolved_inline_machine};
pub(super) use machine_contracts::format_domain_qualified_name;
pub(crate) use machine_contracts::{
    MachineContractOutput, MachineContractTarget, StateSignatureContractTarget,
    format_domain_membership_statement, format_scalar_carrier_name, integer_carrier_width,
    lower_machine_contracts, lower_machine_contracts_read_only, lower_state_signature_contracts,
};
pub(super) use math_and_types::{
    CoreNatBinaryOp, callback_result_relation_declaration, callback_subject_record_type,
    core_nat_binary_op, static_callback,
};
pub(in crate::side_table_lowering) use propositions::scalar_type_from_type_id;
pub(super) use propositions::{is_identity, is_mere_call, lookup_record_or_sum_field};

use domains::*;
pub(super) use domains::{
    domain_carrier_type_param_name, domain_width_const_binding, domain_width_param_name,
};
use inheritance::*;
use inlining::*;
use machine_contracts::*;
use math_and_types::*;
use propositions::*;
use symbol_resolved_trees::side_table::IntrinsicDeclaration;

use semantic_vocabulary::{
    ByteSequencePredicate, CanonicalStructuralPathSegment, ContentPlaceVersion,
    IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue, IntegerMathLiteral, IntegerMathTerm,
    IntegerSign, IntegerType, IntegerValue, MachineId, PlaceId, Proposition, ScalarReadProjection,
    ScalarTerm, ScalarType, StructuralCaseId, StructuralTypeId, ValueId,
};
use syntax_trees::expression::{BinaryOperator, ExpressionHandle, ExpressionNode, UnaryOperator};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    CapabilityContract, CapabilityContractKind, DataDefinition, DomainDefinition, Item, Machine,
    MathematicalDefinitionBody, ProofFact, ProofMembershipFact, State, StateSignatureHandle,
    TypeParameterKind,
};
use syntax_trees::statement::{
    StatementNode, TransitionExit, TransitionGuardNode, TransitionTargetNode,
};
use terminal_check_tables::Checked;
use terminal_psi::ArrayExtent;
use typed_trees::side_table::{TypeId, TypeKind};

use super::context::SideTableContext;
use super::declarations::substitute_generic_param_type;
use crate::Unserved;
use crate::body::{Regions, Signature, StorageShape, ValueType};
use std::sync::Arc;

// Integer comparisons over erased scalar parameters have a contract
// representation. Check formation with fresh formal values, without assuming
// the proposition or treating it as a proof of itself.
pub(super) fn check_integer_predicate(
    context: &SideTableContext<'_>,
    entry: MachineId,
    definition: &syntax_trees::item::MathematicalDefinition,
    body: ExpressionHandle,
) -> Checked<()> {
    use syntax_trees::item::MathematicalTypeNode;
    let syntax = context.syntax;
    let refusal = || {
        crate::reject(
            entry,
            crate::SourceOrigin::of(definition.name.source_span()),
            format!(
                "invalid mathematical integer predicate `{}`",
                definition.name.as_str(syntax)
            ),
        )
    };
    let mut bindings = Vec::new();
    for &handle in syntax.items.mathematical_parameters(definition.parameters) {
        let parameter = syntax.items.mathematical_parameter(handle);
        let MathematicalTypeNode::Ordinary(reference) =
            syntax.items.mathematical_type(parameter.ty)
        else {
            return Err(refusal());
        };
        let scalar = context
            .type_reference_type(*reference)
            .and_then(|ty| scalar_type_from_type_id(context, ty))
            .filter(|scalar| matches!(scalar, ScalarType::Integer(_)))
            .ok_or_else(refusal)?;
        let value = ValueId::new(bindings.len() as u64 + 1).ok_or_else(refusal)?;
        bindings.push((
            Arc::from(parameter.name.as_str(syntax)),
            ScalarTerm::value(value, scalar),
            scalar,
        ));
    }
    let scalar = bindings.first().ok_or_else(refusal)?.2;
    let mut scope = ClauseScope::for_domain_entry(entry, &[], scalar, bindings);
    scope.self_scalar = None;
    lower_proposition(context, &scope, body).map(|_| ())
}

/// Per-formal binding metadata stored contiguously in `ClauseScope::formals`.
#[derive(Clone)]
struct ClauseFormal {
    name: Option<Arc<str>>,
    value_type: ValueType, // Lowered value type of this source formal parameter.
    domain: Option<symbol_resolved_trees::side_table::SymbolId>, // Semantic domain symbol when constrained by a domain type.
    value: Option<ValueId>, // `Some` for runtime scalar formals; `None` for places and erased formals.
    place: Option<PlaceId>, // 1-based `PlaceId` for structural or borrowed formals; `None` for plain scalars.
    is_borrowed: bool,      // True when passed by borrow rather than owned.
}

/// Read-only binding scope for lowering a `requires`, `ensures`, or `data ... requires` clause.
#[derive(Clone)]
struct ClauseScope<'a> {
    machine_id: MachineId, // Owning machine used to anchor refusals and canonicalize propositions.
    spec_type_args: &'a [u32], // Active Stage 04 specialization type/const arguments for this machine.
    formals: Vec<ClauseFormal>,
    result_value: Option<(ValueId, ScalarType)>, // Present only when `allow_result` is set and the signature returns a scalar.
    result_policy: Option<crate::body::Policy>, // Arithmetic/domain policy attached to the return type, if any.
    result_place: Option<(PlaceId, StructuralTypeId)>, // Present only when `allow_result` is set and the signature returns a record.
    self_structural: Option<(
        PlaceId,
        Vec<CanonicalStructuralPathSegment>,
        StructuralTypeId,
    )>, // Active `self` storage root, projection path, and type during `data requires` lowering.
    self_data_definition: Option<&'a DataDefinition>, // Source `DataDefinition` backing `self_structural`, when known.
    self_scalar: Option<(ScalarTerm, ScalarType)>, // Active scalar `self` binding during domain-entry predicate lowering.
    const_bindings: Vec<(Arc<str>, ScalarTerm, ScalarType)>, // Named const-parameter bindings visible to scalar expression lowering.
    composite_const_bindings: Vec<(Arc<str>, prepared_source::side_table::ConstValueId)>, // Named composite constant bindings resolved from Stage 04.
    type_param_bindings: Vec<(symbol_resolved_trees::side_table::SymbolId, TypeId)>, // Concrete `TypeId` substitutions for generic type parameters in scope.
    relation_bindings: Vec<(Arc<str>, symbol_resolved_trees::side_table::SymbolId)>, // Trait relation parameters (`R: C -> C -> |proof|::Type`) bound to mathematical definitions.
    active_case: Option<StructuralCaseId>, // Sum-type case currently narrowed by an enclosing match/guard.
    place_version: ContentPlaceVersion, // Selects pre-call (`Entry`) vs. post-call (`Current`) storage state in `ensures`.
    conformance: Option<syntax_trees::item::ItemHandle>, // Enclosing conformance item when lowering a trait-conformance member contract.
    is_state_signature: bool, // True when lowering a bodyless state/theorem signature rather than a machine state.
    is_boundary_ensures: bool, // True when lowering `ensures` on a boundary declaration.
    arg_substitutions: Vec<(Arc<str>, ExpressionHandle, usize)>, // Current inline call's `(param_name, arg_expr, caller_frame_depth)` bindings.
    parent_substitutions: SubstitutionFrames, // Saved caller substitution frames for nested inline contract expansions.
    pattern_place_bindings: Vec<(
        Arc<str>,
        PlaceId,
        Vec<CanonicalStructuralPathSegment>,
        ValueType,
    )>, // Destructured match-arm payload bindings `(name, root, path, value_type)`.
    inline_depth: u8,
    layout_queries: Vec<(ExpressionHandle, ScalarTerm)>, // Guarded at 128 to prevent infinite recursion on cyclic inline predicates.
    premises: Vec<Proposition>,
    at_completion: bool,
    collects_clause_calls: bool,
}

/// Flat stack of saved argument-substitution frames, avoiding nested `Vec<Vec<...>>`
/// allocations when cloning `ClauseScope` across inline contract expansions.
#[derive(Clone, Default)]
struct SubstitutionFrames {
    entries: Vec<(Arc<str>, ExpressionHandle, usize)>, // Contiguous pool of `(param_name, arg_expr, eval_depth)` across all pushed frames.
    frame_starts: Vec<(u32, usize)>, // `(start_offset_in_entries, saved_const_bindings_len)` for each pushed frame.
}

impl SubstitutionFrames {
    fn depth(&self) -> usize {
        self.frame_starts.len()
    }

    fn push_frame(&mut self, frame: &[(Arc<str>, ExpressionHandle, usize)], constants: usize) {
        let start = u32::try_from(self.entries.len()).expect("substitution frame pool fits in u32");
        self.frame_starts.push((start, constants));
        self.entries.extend_from_slice(frame);
    }

    fn pop_to_depth(
        &mut self,
        target_depth: usize,
    ) -> Option<Vec<(Arc<str>, ExpressionHandle, usize)>> {
        if self.frame_starts.len() <= target_depth {
            return None;
        }
        let target_start = self.frame_starts[target_depth].0 as usize;
        let target_end = self
            .frame_starts
            .get(target_depth + 1)
            .map_or(self.entries.len(), |&(offset, _)| offset as usize);
        self.frame_starts.truncate(target_depth);
        self.entries.truncate(target_end);
        Some(self.entries.drain(target_start..).collect())
    }
}

impl<'a> ClauseScope<'a> {
    fn from_signature(
        context: &SideTableContext<'_>,
        machine_id: MachineId,
        spec_type_args: &'a [u32],
        state: Option<&State>,
        signature: &Signature,
        allow_result: bool,
    ) -> Self {
        let formal_values = signature.formal_values();
        let mut formals = Vec::with_capacity(signature.parameters.len());
        let mut next_place = 1u64;
        for (position, &value_type) in signature.parameters.iter().enumerate() {
            let is_borrowed = signature.borrowed(position).is_some();
            let place = if signature.is_place(position) {
                let id = PlaceId::new(next_place);
                next_place += 1;
                id
            } else {
                None
            };
            formals.push(ClauseFormal {
                name: None,
                value_type,
                domain: None,
                value: formal_values.get(position).copied().flatten(),
                place,
                is_borrowed,
            });
        }
        let mut result_policy_from_syntax = None;
        if let Some(state_node) = state {
            for (position, &param_handle) in context
                .syntax
                .items
                .state_parameters(state_node.parameters)
                .iter()
                .enumerate()
            {
                let parameter = context.syntax.items.state_parameter(param_handle);
                if let Some(formal) = formals.get_mut(position) {
                    formal.name = Some(Arc::from(parameter.name.as_str(context.syntax)));
                    formal.domain =
                        context.semantic_domain_for_type_reference(parameter.type_reference);
                    if let ValueType::Scalar(_, qual) = &mut formal.value_type
                        && qual.policy.is_none()
                        && let Some(policy) =
                            super::declarations::policy_for_type_reference_qualified(
                                context,
                                parameter.type_reference,
                            )
                    {
                        qual.policy = Some(policy);
                    }
                }
            }
            if allow_result && state_node.return_type.is_valid() {
                result_policy_from_syntax =
                    super::declarations::policy_for_type_reference_qualified(
                        context,
                        state_node.return_type,
                    );
            }
        }

        let (result_value, result_policy, result_place) = if allow_result {
            match signature.result {
                Some(ValueType::Scalar(scalar_type, qualification)) => {
                    // Runtime scalar ValueIds are 1-based and count only non-erased, non-borrowed
                    // scalar formals, so the scalar result occupies `scalar_formals + 1`.
                    let scalar_formals = signature
                        .parameters
                        .iter()
                        .enumerate()
                        .filter(|&(position, ty)| {
                            ty.declared().is_some()
                                && !signature.is_erased(position)
                                && signature.borrowed(position).is_none()
                        })
                        .count();
                    let id = ValueId::new(scalar_formals as u64 + 1);
                    (
                        id.map(|value_id| (value_id, scalar_type)),
                        qualification.policy,
                        None,
                    )
                }
                Some(ValueType::Record(record_id, _, _)) => (
                    None,
                    None,
                    signature
                        .structural_result_place()
                        .map(|place_id| (place_id, record_id)),
                ),
                None => (None, None, None),
            }
        } else {
            (None, None, None)
        };

        Self {
            machine_id,
            spec_type_args,
            formals,
            result_value,
            result_policy: result_policy.or(result_policy_from_syntax),
            result_place,
            self_structural: None,
            self_data_definition: None,
            self_scalar: None,
            const_bindings: Vec::new(),
            composite_const_bindings: Vec::new(),
            type_param_bindings: Vec::new(),
            relation_bindings: Vec::new(),
            active_case: None,
            place_version: ContentPlaceVersion::Current,
            conformance: None,
            is_state_signature: false,
            is_boundary_ensures: false,
            arg_substitutions: Vec::new(),
            parent_substitutions: SubstitutionFrames::default(),
            pattern_place_bindings: Vec::new(),
            inline_depth: 0,
            layout_queries: Vec::new(),
            premises: Vec::new(),
            at_completion: false,
            collects_clause_calls: false,
        }
    }

    fn from_state_signature(
        context: &SideTableContext<'_>,
        machine_id: MachineId,
        spec_type_arguments: &'a [u32],
        state_signature: &syntax_trees::item::StateSignature,
        signature: &Signature,
        allow_result: bool,
    ) -> Self {
        let mut scope = Self::from_signature(
            context,
            machine_id,
            spec_type_arguments,
            None,
            signature,
            allow_result,
        );
        let mut slot = 0usize;
        for &param_handle in context
            .syntax
            .items
            .state_parameters(state_signature.parameters)
        {
            let param = context.syntax.items.state_parameter(param_handle);
            if let Some(formal) = scope.formals.get_mut(slot) {
                formal.name = Some(Arc::from(param.name.as_str(context.syntax)));
            }
            slot += 1;
        }
        scope.const_bindings = const_bindings_from_type_params(
            context,
            state_signature.type_parameters,
            spec_type_arguments,
        );
        for parameter in context
            .syntax
            .items
            .type_parameters(state_signature.type_parameters)
        {
            if matches!(parameter.kind, TypeParameterKind::Value { .. })
                && !is_theorem_type_parameter(context, parameter)
            {
                if let Some(formal) = scope.formals.get_mut(slot) {
                    formal.name = Some(Arc::from(parameter.name.as_str(context.syntax)));
                }
                slot += 1;
            }
        }
        scope.is_state_signature = true;
        scope
    }

    fn for_data_record(
        machine_id: MachineId,
        spec_type_args: &'a [u32],
        record_id: StructuralTypeId,
    ) -> Self {
        Self {
            machine_id,
            spec_type_args,
            formals: Vec::new(),
            result_value: None,
            result_policy: None,
            result_place: None,
            self_structural: Some((
                PlaceId::new(1).expect("self place id"),
                Vec::new(),
                record_id,
            )),
            self_data_definition: None,
            self_scalar: None,
            const_bindings: Vec::new(),
            composite_const_bindings: Vec::new(),
            type_param_bindings: Vec::new(),
            relation_bindings: Vec::new(),
            active_case: None,
            place_version: ContentPlaceVersion::Current,
            conformance: None,
            is_state_signature: false,
            is_boundary_ensures: false,
            arg_substitutions: Vec::new(),
            parent_substitutions: SubstitutionFrames::default(),
            pattern_place_bindings: Vec::new(),
            inline_depth: 0,
            layout_queries: Vec::new(),
            premises: Vec::new(),
            at_completion: false,
            collects_clause_calls: false,
        }
    }

    fn for_domain_entry(
        machine_id: MachineId,
        spec_type_args: &'a [u32],
        scalar_type: ScalarType,
        const_bindings: Vec<(Arc<str>, ScalarTerm, ScalarType)>,
    ) -> Self {
        Self {
            machine_id,
            spec_type_args,
            formals: Vec::new(),
            result_value: None,
            result_policy: None,
            result_place: None,
            self_structural: None,
            self_data_definition: None,
            self_scalar: Some((
                ScalarTerm::value(ValueId::new(1).expect("val1"), scalar_type),
                scalar_type,
            )),
            const_bindings,
            composite_const_bindings: Vec::new(),
            type_param_bindings: Vec::new(),
            relation_bindings: Vec::new(),
            active_case: None,
            place_version: ContentPlaceVersion::Current,
            conformance: None,
            is_state_signature: false,
            is_boundary_ensures: false,
            arg_substitutions: Vec::new(),
            parent_substitutions: SubstitutionFrames::default(),
            pattern_place_bindings: Vec::new(),
            inline_depth: 0,
            layout_queries: Vec::new(),
            premises: Vec::new(),
            at_completion: false,
            collects_clause_calls: false,
        }
    }

    fn with_active_case(&self, case_id: StructuralCaseId) -> Self {
        let mut next = self.clone();
        next.active_case = Some(case_id);
        next
    }

    fn with_self_scalar(&self, term: ScalarTerm, scalar_type: ScalarType) -> Self {
        let mut next = self.clone();
        next.self_scalar = Some((term, scalar_type));
        next
    }

    fn with_self_structural(
        &self,
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        record_id: StructuralTypeId,
    ) -> Self {
        let mut next = self.clone();
        next.self_structural = Some((root, path, record_id));
        next.self_scalar = None;
        next.active_case = None;
        next
    }

    fn with_place_version(&self, version: ContentPlaceVersion) -> Self {
        let mut next = self.clone();
        next.place_version = version;
        next
    }

    fn push_arg_substitutions(&self, bindings: Vec<(Arc<str>, ExpressionHandle)>) -> Option<Self> {
        if self.inline_depth >= 128 {
            return None;
        }
        let caller_depth = self.parent_substitutions.depth();
        let mut next = self.clone();
        next.parent_substitutions
            .push_frame(&self.arg_substitutions, self.const_bindings.len());
        next.arg_substitutions = bindings
            .into_iter()
            .map(|(param, expr)| (param, expr, caller_depth))
            .collect();
        next.inline_depth += 1;
        Some(next)
    }

    fn push_local_substitution(
        &self,
        name: impl Into<Arc<str>>,
        expression: ExpressionHandle,
    ) -> Option<Self> {
        if self.inline_depth >= 128 {
            return None;
        }
        let name: Arc<str> = name.into();
        let current_depth = self.parent_substitutions.depth();
        let mut next = self.clone();
        next.parent_substitutions
            .push_frame(&self.arg_substitutions, self.const_bindings.len());
        next.arg_substitutions
            .retain(|(param, _, _)| param != &name);
        next.arg_substitutions
            .push((name, expression, current_depth));
        next.inline_depth += 1;
        Some(next)
    }

    fn resolve_arg_substitution(&self, name: &str) -> Option<(ExpressionHandle, Self)> {
        let (expression, eval_depth) =
            self.arg_substitutions
                .iter()
                .find_map(|(param, expression, depth)| {
                    (param.as_ref() == name).then_some((*expression, *depth))
                })?;
        let mut eval_scope = self.clone();
        // Value arguments are evaluated in the caller's constant environment; callee
        // const bindings are prepended, so draining the `added` prefix restores the caller's slice.
        let (_, count) = *self.parent_substitutions.frame_starts.get(eval_depth)?;
        let added = eval_scope.const_bindings.len().checked_sub(count)?;
        eval_scope.const_bindings.drain(..added);
        if let Some(frame) = eval_scope.parent_substitutions.pop_to_depth(eval_depth) {
            eval_scope.arg_substitutions = frame;
        }
        Some((expression, eval_scope))
    }

    fn lookup_formal(&self, name: &str) -> Option<usize> {
        self.formals
            .iter()
            .position(|entry| entry.name.as_deref() == Some(name))
    }

    fn set_formal_names(&mut self, names: &[Arc<str>]) {
        for (formal, name) in self.formals.iter_mut().zip(names) {
            formal.name = Some(Arc::clone(name));
        }
    }

    fn push_formal_name(&mut self, name: Arc<str>) {
        if let Some(formal) = self.formals.iter_mut().find(|formal| formal.name.is_none()) {
            formal.name = Some(name);
        }
    }

    fn formal_names_vec(&self) -> Vec<Arc<str>> {
        self.formals
            .iter()
            .map(|formal| formal.name.clone().unwrap_or_else(|| Arc::from("")))
            .collect()
    }
}

/// For a private, non-boundary helper machine whose entire body is a single boolean literal
/// (`machine premise(...) -> bool { true }` / `{ false }`) and which has no authored `ensures`,
/// synthesize its exact tautological `ensures result == <literal>` postcondition so callers
/// (such as `abstract_signature_call`) can discharge contracts from its return value. Stage 06
/// still verifies the synthesized clause against the machine's body.
fn maybe_synthesize_pure_boolean_literal_ensures(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    spec_type_arguments: &[u32],
    machine_declaration: &Machine,
    state: Option<&State>,
    signature: &mut Signature,
) -> Checked<()> {
    if machine_declaration.is_public
        || machine_declaration.boundary
        || !signature.ensures.is_empty()
        || !matches!(
            signature.result,
            Some(ValueType::Scalar(scalar_type, _)) if scalar_type.is_boolean()
        )
    {
        return Ok(());
    }
    let Some(state_node) = state else {
        return Ok(());
    };
    let Some(literal_value) = pure_boolean_literal_body(context, state_node, 0) else {
        return Ok(());
    };
    let ensures_scope = ClauseScope::from_signature(
        context,
        machine_id,
        spec_type_arguments,
        state,
        signature,
        true,
    );
    let Some((result_id, result_scalar)) = ensures_scope.result_value else {
        return Ok(());
    };
    let eq = crate::canonical::equal(
        ScalarTerm::value(result_id, result_scalar),
        ScalarTerm::Boolean(literal_value),
        machine_id,
    )?;
    signature.ensures = std::sync::Arc::from(crate::canonical::clauses(
        vec![eq],
        crate::canonical::Repeated::Merge,
        machine_id,
    )?);
    Ok(())
}

fn pure_boolean_literal_body(
    context: &SideTableContext<'_>,
    state_node: &State,
    depth: u8,
) -> Option<bool> {
    if depth >= 4 {
        return None;
    }
    let statements = context.syntax.items.statements(state_node.statements);
    if statements.len() != 1 {
        return None;
    }
    let expression = match context.syntax.statements.statement(statements[0]) {
        StatementNode::Expression(expression) => *expression,
        StatementNode::Call(call) if !call.discards_result => call.expression,
        StatementNode::Transition(transition_handle)
            if {
                let transition = context.syntax.statements.transition(*transition_handle);
                matches!(transition.guard, TransitionGuardNode::Always)
                    && matches!(transition.exit, TransitionExit::Ordinary)
            } =>
        {
            let transition = context.syntax.statements.transition(*transition_handle);
            match context
                .syntax
                .statements
                .transition_target(transition.target)
            {
                TransitionTargetNode::Value(expression)
                | TransitionTargetNode::Named(expression) => *expression,
                _ => return None,
            }
        }
        _ => return None,
    };
    if !expression.is_valid() {
        return None;
    }
    match context.syntax.expressions.expression(expression) {
        ExpressionNode::Boolean(literal_value) => Some(*literal_value),
        ExpressionNode::Call(_) => {
            let symbol = context.effective_expression_symbol(None, expression)?;
            let callee = context.machine_decl(context.machine_source_for_symbol(symbol.raw())?)?;
            if callee.is_public || callee.boundary {
                return None;
            }
            let [state] = context.syntax.items.state_handles(callee.states) else {
                return None;
            };
            pure_boolean_literal_body(context, context.syntax.items.state(*state), depth + 1)
        }
        _ => None,
    }
}

/// Lowers `requires`, `ensures`, and `crashes` clauses on `machine_decl` and `state` into `signature`.
fn indexed_signature(context: &SideTableContext<'_>, signature: &Signature) -> bool {
    signature.parameters.iter().chain(signature.result.iter()).any(|value|matches!(value,ValueType::Record(record,..) if context.records.get(*record).is_some_and(|row|row.erased.iter().any(|field|field.value_parameter.is_some()))))
}

fn bind_signature_indices(
    context: &SideTableContext<'_>,
    parameters: impl Iterator<Item = syntax_trees::types::TypeReferenceHandle>,
    result: syntax_trees::types::TypeReferenceHandle,
    requires_scope: &ClauseScope<'_>,
    ensures_scope: &ClauseScope<'_>,
    requires: &mut Vec<Proposition>,
    ensures: &mut Vec<Proposition>,
) -> Checked<()> {
    for (slot, reference) in parameters.enumerate() {
        if let Some(formal) = requires_scope.formals.get(slot)
            && let ValueType::Record(record, ..) = formal.value_type
            && let Some(place) = formal.place
        {
            bind_value_indices(context, requires_scope, place, record, reference, requires)?;
            let mut cursor = reference;
            let mut is_mutable_ref = false;
            while cursor.is_valid() {
                match context.syntax.type_references.type_reference(cursor) {
                    syntax_trees::types::TypeReferenceNode::Constrained { base_type, .. } => {
                        cursor = *base_type;
                    }
                    syntax_trees::types::TypeReferenceNode::Reference { access, .. } => {
                        is_mutable_ref = !matches!(access, language_core::ReferenceAccess::Shared);
                        break;
                    }
                    _ => break,
                }
            }
            if is_mutable_ref
                && let Some(ensures_place) = ensures_scope.formals.get(slot).and_then(|f| f.place)
            {
                bind_value_indices(
                    context,
                    ensures_scope,
                    ensures_place,
                    record,
                    reference,
                    ensures,
                )?;
            }
        }
    }
    if let Some((place, record)) = ensures_scope.result_place {
        bind_value_indices(context, ensures_scope, place, record, result, ensures)?;
    }
    Ok(())
}

fn bind_value_indices(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    place: PlaceId,
    record: StructuralTypeId,
    reference: syntax_trees::types::TypeReferenceHandle,
    clauses: &mut Vec<Proposition>,
) -> Checked<()> {
    use syntax_trees::types::TypeReferenceNode;
    let invalid =
        || Unserved::Contract("unresolved value index in signature").at_machine(scope.machine_id);
    let syntax = context.syntax;
    let mut reference = reference;
    while reference.is_valid() {
        match syntax.type_references.type_reference(reference) {
            TypeReferenceNode::Constrained { base_type, .. } => reference = *base_type,
            TypeReferenceNode::Reference { referee, .. } => reference = *referee,
            _ => break,
        }
    }
    let definition = context.records.get(record).ok_or_else(invalid)?;
    if reference.is_valid()
        && context
            .type_reference_type(reference)
            .and_then(|ty| context.typed.type_pool.row(ty))
            .is_some_and(|row| row.kind == typed_trees::TypeKind::GenericParam)
    {
        return Ok(());
    }
    for field in definition
        .erased
        .iter()
        .filter(|field| field.value_parameter.is_some())
    {
        if !reference.is_valid() {
            return Err(invalid());
        }
        let owner = context
            .type_reference_type(reference)
            .and_then(|ty| context.typed.type_pool.row(ty))
            .and_then(|row| context.item_for_symbol(row.data_first))
            .ok_or_else(invalid)?;
        let position = field.value_parameter.ok_or_else(invalid)?;
        // Reject if the type reference resolves to a different owner item (e.g., an alias)
        // so we never bind positional generic arguments against the wrong record's value indices.
        if context
            .record_metadata_for(record)
            .and_then(|metadata| metadata.owner)
            .and_then(|symbol| context.item_for_symbol(symbol))
            != Some(owner)
            || context.value_parameter(record, position).is_none()
        {
            return Err(invalid());
        }
        let ValueType::Scalar(scalar, ..) = field.value_type else {
            return Err(invalid());
        };
        let resolve_named = |spelling: &str| -> Checked<ScalarTerm> {
            if let Some(slot) = scope.lookup_formal(spelling) {
                let formal = &scope.formals[slot];
                if formal.value_type != field.value_type {
                    return Err(invalid());
                }
                return Ok(ScalarTerm::value(formal.value.ok_or_else(invalid)?, scalar));
            }
            if let Some((_, bound_term, bound_scalar)) = scope
                .const_bindings
                .iter()
                .find(|(bound, _, _)| bound.as_ref() == spelling)
                && *bound_scalar == scalar
            {
                return Ok(bound_term.clone());
            }
            Err(invalid())
        };
        let expected = match syntax.type_references.type_reference(reference) {
            TypeReferenceNode::Generic { arguments, .. } => {
                let argument = *syntax
                    .type_references
                    .type_reference_handles(*arguments)
                    .get(position)
                    .ok_or_else(invalid)?;
                match syntax.type_references.type_reference(argument) {
                    TypeReferenceNode::Named(name) => resolve_named(name.as_str(syntax))?,
                    TypeReferenceNode::ConstExpression(handle) => {
                        lower_scalar_term(context, scope, *handle, Some(scalar))?.0
                    }
                    _ => return Err(invalid()),
                }
            }
            TypeReferenceNode::StaticSelection(selection)
            | TypeReferenceNode::ConstructorCarrier(selection) => {
                let mut static_arguments: Vec<&syntax_trees::expression::StaticMachineArgument> =
                    Vec::new();
                if let Some(app) = &selection.application {
                    static_arguments.extend(app.arguments.iter());
                    if app.member.is_valid()
                        && let Some(member) = syntax.expressions.static_member(app.member)
                        && let Some(member_app) = &member.application
                    {
                        static_arguments.extend(member_app.arguments.iter());
                    }
                }
                let static_argument = *static_arguments.get(position).ok_or_else(invalid)?;
                if let Some(const_lit) = &static_argument.const_literal
                    && let Some(literal_value) = const_lit.value_u64()
                {
                    let ScalarType::Integer(int_ty) = scalar else {
                        return Err(invalid());
                    };
                    ScalarTerm::integer_literal(int_ty, bignum::BigInt::from(literal_value))
                        .map_err(|_| invalid())?
                } else if static_argument.type_reference.is_valid() {
                    match syntax
                        .type_references
                        .type_reference(static_argument.type_reference)
                    {
                        TypeReferenceNode::ConstExpression(handle) => {
                            lower_scalar_term(context, scope, *handle, Some(scalar))?.0
                        }
                        TypeReferenceNode::Named(name) => resolve_named(name.as_str(syntax))?,
                        _ => return Err(invalid()),
                    }
                } else if let Some(name) = static_argument.path.last() {
                    resolve_named(name.as_str(syntax))?
                } else {
                    return Err(invalid());
                }
            }
            _ => return Err(invalid()),
        };
        let path = vec![CanonicalStructuralPathSegment::Field(field.id)];
        let actual = match scalar {
            ScalarType::Integer(scalar_type) => ScalarTerm::IntegerField {
                version: ContentPlaceVersion::Current,
                root: place,
                path,
                scalar_type,
            },
            ScalarType::BooleanBits(width) => ScalarTerm::BooleanField {
                version: ContentPlaceVersion::Current,
                root: place,
                path,
                width,
            },
            _ => return Err(invalid()),
        };
        clauses.push(crate::canonical::equal(actual, expected, scope.machine_id)?);
    }
    Ok(())
}

pub(crate) fn resolve_theorem_contract_signature(
    context: &SideTableContext<'_>,
    type_reference: syntax_trees::types::TypeReferenceHandle,
) -> Option<StateSignatureHandle> {
    if !type_reference.is_valid() {
        return None;
    }
    match context
        .syntax
        .type_references
        .type_reference(type_reference)
    {
        syntax_trees::types::TypeReferenceNode::Callable { signature } => {
            let state_signature = context.syntax.items.state_signature(*signature);
            let is_unit_return = !state_signature.return_type.is_valid()
                || matches!(
                    context
                        .syntax
                        .type_references
                        .type_reference(state_signature.return_type),
                    syntax_trees::types::TypeReferenceNode::Unit
                );
            is_unit_return.then_some(*signature)
        }
        syntax_trees::types::TypeReferenceNode::Named(_) => {
            let symbol = context
                .resolved
                .type_symbol(context.dense_index, type_reference)?;
            let syntax_trees::item::Item::TypeAlias(alias) = context
                .syntax
                .items
                .item(context.item_for_symbol(symbol.raw())?)
            else {
                return None;
            };
            let target = if alias.authored_expansion.is_valid() {
                alias.authored_expansion
            } else {
                alias.expansion
            };
            resolve_theorem_contract_signature(context, target)
        }
        _ => None,
    }
}

pub(crate) fn is_theorem_type_parameter(
    context: &SideTableContext<'_>,
    type_param: &syntax_trees::item::TypeParameter,
) -> bool {
    let TypeParameterKind::Value { type_reference } = type_param.kind else {
        return false;
    };
    resolve_theorem_contract_signature(context, type_reference).is_some()
}

pub(crate) fn collect_theorem_parameters(context: &mut SideTableContext<'_>) -> Checked<()> {
    let plans: Vec<(MachineId, super::context::MachineSource, Vec<u32>)> = context
        .machine_plans
        .iter()
        .map(|plan| {
            let type_args = plan
                .spec_id
                .map(|spec_id| context.prepared.specialization_type_args(spec_id).to_vec())
                .unwrap_or_default();
            (plan.machine_id, plan.source, type_args)
        })
        .collect();
    for (machine_id, source, spec_type_args) in plans {
        let Some(machine_decl) = context.machine_decl(source) else {
            continue;
        };
        let type_parameters: Vec<(usize, String, Option<StateSignatureHandle>)> = context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters)
            .iter()
            .enumerate()
            .filter_map(|(tp_index, type_param)| {
                let TypeParameterKind::Value { type_reference } = type_param.kind else {
                    return None;
                };
                let signature_handle = resolve_theorem_contract_signature(context, type_reference)?;
                Some((
                    tp_index,
                    type_param.name.as_str(context.syntax).to_owned(),
                    Some(signature_handle),
                ))
            })
            .collect();
        let mut proof_position: u32 = 0;
        for (tp_index, param_name, sig_handle_opt) in type_parameters {
            let Some(signature_handle) = sig_handle_opt else {
                continue;
            };
            let state_signature = context.syntax.items.state_signature(signature_handle);
            let parameter_handles: Vec<syntax_trees::item::StateParameterHandle> = context
                .syntax
                .items
                .state_parameters(state_signature.parameters)
                .to_vec();
            let mut parameters = Vec::with_capacity(parameter_handles.len());
            let mut value_decls = Vec::new();
            let mut data_subjects = Vec::new();
            for parameter_handle in parameter_handles {
                let param = context.syntax.items.state_parameter(parameter_handle);
                let Some(raw_ty) = context.type_reference_type(param.type_reference) else {
                    return Err(
                        Unserved::Contract("theorem contract parameter missing type")
                            .at_machine(machine_id),
                    );
                };
                let Some(value_type) = context.lower_type_for_reference(
                    machine_id,
                    param.type_reference,
                    raw_ty,
                    &spec_type_args,
                )?
                else {
                    continue;
                };
                match value_type {
                    ValueType::Scalar(scalar_type, _) => {
                        let next_id =
                            ValueId::new((value_decls.len() + 1) as u64).ok_or_else(|| {
                                Unserved::Contract("theorem contract parameter count overflow")
                                    .at_machine(machine_id)
                            })?;
                        value_decls.push(terminal_psi::ValueDeclaration {
                            id: next_id,
                            scalar_type,
                            qualifications: semantic_vocabulary::ScalarQualificationSetId::default(
                            ),
                            secrecy: semantic_vocabulary::ScalarSecrecy::Public,
                        });
                    }
                    ValueType::Record(structural_type, _, _) => {
                        let next_place = PlaceId::new((data_subjects.len() + 1) as u64)
                            .ok_or_else(|| {
                                Unserved::Contract("theorem contract sum subject count overflow")
                                    .at_machine(machine_id)
                            })?;
                        data_subjects.push(terminal_psi::TheoremDataSubject {
                            place: next_place,
                            structural_type,
                        });
                    }
                }
                parameters.push(value_type);
            }
            let contract_signature = Signature {
                operational: crate::body::OperationalCeilings::default(),
                parameters: std::sync::Arc::from(parameters),
                erased: std::sync::Arc::from([]),
                borrowed: std::sync::Arc::from([]),
                result: None,
                membership_requires: std::sync::Arc::from([]),
                membership_ensures: std::sync::Arc::from([]),
                termination_premises: std::sync::Arc::from([]),
                content_ensures: std::sync::Arc::from([]),
                requires: std::sync::Arc::from([]),
                ensures: std::sync::Arc::from([]),
                crashes: crate::body::CrashCeiling::Inferred,
                reaches: crate::body::Ceiling::Inferred,
                invokes: crate::body::Ceiling::Inferred,
                termination: crate::body::Termination::Silent,
                ranking: None,
            };
            let state_signature = context.syntax.items.state_signature(signature_handle);
            let contracts: Vec<CapabilityContract> = context
                .syntax
                .items
                .capability_contracts(state_signature.contracts)
                .to_vec();
            let requires_scope = ClauseScope::from_state_signature(
                context,
                machine_id,
                &spec_type_args,
                state_signature,
                &contract_signature,
                false,
            );
            let ensures_scope = ClauseScope::from_state_signature(
                context,
                machine_id,
                &spec_type_args,
                state_signature,
                &contract_signature,
                true,
            );
            let mut requires_clauses = Vec::new();
            let mut ensures_clauses = Vec::new();
            for contract in contracts {
                let facts: Vec<ProofFact> =
                    context.syntax.items.proof_facts(contract.facts).to_vec();
                match contract.kind {
                    CapabilityContractKind::Requires => {
                        for fact in facts {
                            match fact {
                                ProofFact::Expression(expr_handle) => {
                                    let prop =
                                        lower_proposition(context, &requires_scope, expr_handle)?;
                                    if !matches!(prop, Proposition::Truth) {
                                        requires_clauses.push(prop);
                                    }
                                }
                                ProofFact::Membership(_) => {
                                    lower_proof_fact(
                                        context,
                                        &requires_scope,
                                        fact,
                                        &mut requires_clauses,
                                    )?;
                                }
                            }
                        }
                    }
                    CapabilityContractKind::Ensures => {
                        for fact in facts {
                            lower_proof_fact(context, &ensures_scope, fact, &mut ensures_clauses)?;
                        }
                    }
                    CapabilityContractKind::EnsuresForResultCase { .. }
                    | CapabilityContractKind::Crashes { .. }
                    | CapabilityContractKind::CallbackDelegation { .. } => {}
                }
            }
            let contract = terminal_psi::TheoremContract {
                parameters: value_decls,
                data_subjects,
                requires: requires_clauses,
                ensures: ensures_clauses,
                proof_parameters: Vec::new(),
            };
            context
                .theorem_parameters
                .push(terminal_psi::TheoremParameter {
                    machine: machine_id,
                    proof_position,
                    contract,
                });
            context.theorem_param_bindings.push((
                machine_id,
                tp_index,
                std::sync::Arc::from(param_name),
                proof_position,
            ));
            proof_position = proof_position.saturating_add(1);
        }
    }
    Ok(())
}

fn lower_contract_layout_type_reference(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    spec_type_arguments: &[u32],
    type_param_bindings: &[(symbol_resolved_trees::side_table::SymbolId, TypeId)],
    handle: syntax_trees::types::TypeReferenceHandle,
) -> Checked<Option<Option<ValueType>>> {
    if !handle.is_valid() {
        return Ok(None);
    }
    if let Some(type_id) = context.type_reference_type(handle) {
        return Ok(Some(context.lower_type_for_reference(
            machine_id,
            handle,
            type_id,
            spec_type_arguments,
        )?));
    }
    let node = context
        .syntax
        .type_references
        .type_reference(handle)
        .clone();
    match node {
        syntax_trees::types::TypeReferenceNode::Constrained { base_type, .. } => {
            lower_contract_layout_type_reference(
                context,
                machine_id,
                spec_type_arguments,
                type_param_bindings,
                base_type,
            )
        }
        syntax_trees::types::TypeReferenceNode::Named(_) => {
            if let Some(symbol) = context.resolved.type_symbol(context.dense_index, handle) {
                if let Some(&(_, concrete_ty)) = type_param_bindings
                    .iter()
                    .find(|&&(param_sym, _)| param_sym == symbol)
                {
                    return Ok(Some(context.lower_type(machine_id, concrete_ty, &[])?));
                }
                return Ok(Some(context.lower_named_type_symbol(
                    machine_id,
                    symbol.raw(),
                    None,
                )?));
            }
            Ok(None)
        }
        syntax_trees::types::TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            let Some(Some(lowered_elem)) = lower_contract_layout_type_reference(
                context,
                machine_id,
                spec_type_arguments,
                type_param_bindings,
                element_type,
            )?
            else {
                return Ok(None);
            };
            let concrete_length: u64 = match length {
                syntax_trees::types::FixedArrayLength::Literal(length_value) => length_value as u64,
                syntax_trees::types::FixedArrayLength::Expression(type_ref) => {
                    let syntax_trees::types::TypeReferenceNode::ConstExpression(expr) =
                        context.syntax.type_references.type_reference(type_ref)
                    else {
                        return Ok(None);
                    };
                    let ExpressionNode::Integer(lit) = context.syntax.expressions.expression(*expr)
                    else {
                        return Ok(None);
                    };
                    let Some(length_value) = lit.value_u64() else {
                        return Ok(None);
                    };
                    length_value
                }
                syntax_trees::types::FixedArrayLength::ConstParameter(_)
                | syntax_trees::types::FixedArrayLength::ConstCall(_) => return Ok(None),
            };
            let (elem_record, elem_mult) = match lowered_elem {
                ValueType::Record(record_id, _, _) => {
                    let mult = context
                        .records
                        .get(record_id)
                        .map_or(terminal_psi::StructuralMultiplicity::Affine, |record| {
                            record.multiplicity
                        });
                    (record_id, mult)
                }
                ValueType::Scalar(scalar_type, qual) => (
                    context.intern_scalar_element_record(scalar_type, qual),
                    terminal_psi::StructuralMultiplicity::Unrestricted,
                ),
            };
            let array_record = context.intern_fixed_array_record(
                elem_record,
                crate::body::Qualification::NONE,
                concrete_length,
                elem_mult,
            );
            Ok(Some(Some(ValueType::record(array_record))))
        }
        syntax_trees::types::TypeReferenceNode::Reference { .. }
        | syntax_trees::types::TypeReferenceNode::Slice { .. }
        | syntax_trees::types::TypeReferenceNode::Generic { .. }
        | syntax_trees::types::TypeReferenceNode::StaticSelection(_)
        | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(_)
        | syntax_trees::types::TypeReferenceNode::Callable { .. }
        | syntax_trees::types::TypeReferenceNode::ConstExpression(_)
        | syntax_trees::types::TypeReferenceNode::SomeOpening(_)
        | syntax_trees::types::TypeReferenceNode::Unit => Ok(None),
    }
}

pub(super) enum ContractContext<'a, 'ctx> {
    Mutable(&'a mut SideTableContext<'ctx>),
    ReadOnly {
        context: &'a SideTableContext<'ctx>,
        needs_serial: bool,
    },
}

impl<'ctx> std::ops::Deref for ContractContext<'_, 'ctx> {
    type Target = SideTableContext<'ctx>;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Mutable(context) => context,
            Self::ReadOnly { context, .. } => context,
        }
    }
}

impl<'ctx> ContractContext<'_, 'ctx> {
    #[inline]
    pub(super) fn is_read_only(&self) -> bool {
        matches!(self, Self::ReadOnly { .. })
    }

    #[inline]
    pub(super) fn needs_serial(&self) -> bool {
        matches!(
            self,
            Self::ReadOnly {
                needs_serial: true,
                ..
            }
        )
    }

    #[inline]
    pub(super) fn as_mut_or_defer(&mut self) -> Option<&mut SideTableContext<'ctx>> {
        match self {
            Self::Mutable(context) => Some(context),
            Self::ReadOnly { needs_serial, .. } => {
                *needs_serial = true;
                None
            }
        }
    }

    pub(super) fn lower_service_reaches_or_defer(
        &mut self,
        reaches: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    ) -> Option<Vec<semantic_vocabulary::ServiceId>> {
        match self {
            Self::Mutable(context) => Some(context.lower_service_reaches(reaches)),
            Self::ReadOnly {
                context,
                needs_serial,
            } => match context.lookup_service_reaches(reaches) {
                Some(services) => Some(services),
                None => {
                    *needs_serial = true;
                    None
                }
            },
        }
    }
}

pub(super) fn collect_contract_layout_queries(
    context: &mut ContractContext<'_, '_>,
    machine_id: MachineId,
    spec_type_arguments: &[u32],
    type_param_bindings: &[(symbol_resolved_trees::side_table::SymbolId, TypeId)],
    expression_handle: ExpressionHandle,
    out: &mut Vec<(ExpressionHandle, ScalarTerm)>,
) -> Checked<()> {
    use language_core::data_layout_queries::DataLayoutQueryKind;
    use symbol_resolved_trees::side_table::CallRouteKind;
    use terminal_psi::LayoutMeasurement;

    if !expression_handle.is_valid() || context.needs_serial() {
        return Ok(());
    }
    let node = context
        .syntax
        .expressions
        .expression(expression_handle)
        .clone();
    match node {
        ExpressionNode::Binary(binary) => {
            collect_contract_layout_queries(
                context,
                machine_id,
                spec_type_arguments,
                type_param_bindings,
                binary.left,
                out,
            )?;
            collect_contract_layout_queries(
                context,
                machine_id,
                spec_type_arguments,
                type_param_bindings,
                binary.right,
                out,
            )?;
        }
        ExpressionNode::Unary(unary) => {
            collect_contract_layout_queries(
                context,
                machine_id,
                spec_type_arguments,
                type_param_bindings,
                unary.operand,
                out,
            )?;
        }
        ExpressionNode::Cast(cast_handle) => {
            let cast = context.syntax.expressions.cast(cast_handle);
            collect_contract_layout_queries(
                context,
                machine_id,
                spec_type_arguments,
                type_param_bindings,
                cast.value,
                out,
            )?;
        }
        ExpressionNode::Block(block) => {
            if block.tail.is_valid() {
                collect_contract_layout_queries(
                    context,
                    machine_id,
                    spec_type_arguments,
                    type_param_bindings,
                    block.tail,
                    out,
                )?;
            }
        }
        ExpressionNode::Match(match_expr) => {
            let subjects: Vec<ExpressionHandle> = context
                .syntax
                .expressions
                .match_captures(match_expr)
                .iter()
                .map(|&capture| context.syntax.expressions.match_subject(capture).subject)
                .collect();
            for subject in subjects {
                collect_contract_layout_queries(
                    context,
                    machine_id,
                    spec_type_arguments,
                    type_param_bindings,
                    subject,
                    out,
                )?;
            }
            let arm_bodies: Vec<ExpressionHandle> = context
                .syntax
                .expressions
                .match_arms(match_expr.arms)
                .iter()
                .map(|arm| arm.value)
                .collect();
            for body in arm_bodies {
                collect_contract_layout_queries(
                    context,
                    machine_id,
                    spec_type_arguments,
                    type_param_bindings,
                    body,
                    out,
                )?;
            }
        }
        ExpressionNode::Name {
            application: None, ..
        } => {
            if !out.iter().any(|&(handle, _)| handle == expression_handle)
                && let Some(symbol) = context
                    .resolved
                    .expression_symbol(context.dense_index, expression_handle)
                && let Some(item_handle) = context.item_for_symbol(symbol.raw())
                && let syntax_trees::item::Item::Const(const_def) =
                    context.syntax.items.item(item_handle)
                && matches!(
                    context
                        .resolved
                        .call_route_for_expression(context.dense_index, const_def.value())
                        .map(|route| route.kind),
                    Some(CallRouteKind::DataLayout(_))
                )
            {
                let mut nested = Vec::new();
                collect_contract_layout_queries(
                    context,
                    machine_id,
                    spec_type_arguments,
                    type_param_bindings,
                    const_def.value(),
                    &mut nested,
                )?;
                if let Some((_, term)) = nested
                    .into_iter()
                    .find(|&(expression_handle, _)| expression_handle == const_def.value())
                {
                    out.push((expression_handle, term));
                }
            }
        }
        ExpressionNode::Call(call) => {
            let argument_handles: Vec<ExpressionHandle> = context
                .syntax
                .expressions
                .expression_handles(call.arguments)
                .to_vec();
            if argument_handles.is_empty()
                && !call.receiver.is_valid()
                && call.lifetime_arguments.is_empty()
                && call.evidence_arguments.is_empty()
                && let Some(CallRouteKind::DataLayout(query)) = context
                    .resolved
                    .call_route_for_expression(context.dense_index, expression_handle)
                    .map(|route| route.kind)
                && !out.iter().any(|&(handle, _)| handle == expression_handle)
            {
                let static_arguments = if call.callee.is_valid()
                    && let ExpressionNode::Name {
                        application: Some(application),
                        ..
                    } = context.syntax.expressions.expression(call.callee)
                {
                    if application.member.is_valid()
                        || !application.lifetime_arguments.is_empty()
                        || !call.machine_arguments.is_empty()
                    {
                        return Ok(());
                    }
                    application.arguments.clone()
                } else {
                    call.machine_arguments.clone()
                };
                let [operand] = &static_arguments[..] else {
                    return Ok(());
                };
                let measurement = match query {
                    DataLayoutQueryKind::Size => LayoutMeasurement::Size,
                    DataLayoutQueryKind::Alignment => LayoutMeasurement::Alignment,
                };
                let Some(mutable_context) = context.as_mut_or_defer() else {
                    return Ok(());
                };
                let lowered_value_type = if operand.type_reference.is_valid() {
                    let Some(lowered) = lower_contract_layout_type_reference(
                        mutable_context,
                        machine_id,
                        spec_type_arguments,
                        type_param_bindings,
                        operand.type_reference,
                    )?
                    else {
                        return Ok(());
                    };
                    lowered
                } else if !operand.path.is_empty() && operand.application.is_none() {
                    if operand.path.len() == 1
                        && let Some(ty) = mutable_context
                            .typed
                            .builtin_operand(operand.path[0].source_span())
                    {
                        mutable_context.lower_type(machine_id, ty, spec_type_arguments)?
                    } else if let Some(symbol) = mutable_context
                        .resolved
                        .static_argument_symbol(mutable_context.dense_index, operand)
                    {
                        if let Some(&(_, concrete_ty)) = type_param_bindings
                            .iter()
                            .find(|&&(param_sym, _)| param_sym == symbol)
                        {
                            mutable_context.lower_type(machine_id, concrete_ty, &[])?
                        } else {
                            mutable_context.lower_named_type_symbol(
                                machine_id,
                                symbol.raw(),
                                None,
                            )?
                        }
                    } else {
                        return Ok(());
                    }
                } else {
                    return Ok(());
                };
                let u64_int = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
                let u64_scalar = ScalarType::Integer(u64_int);
                let term = match lowered_value_type {
                    None => {
                        let unit_bytes = match measurement {
                            LayoutMeasurement::Size => 0u128,
                            LayoutMeasurement::Alignment => 1u128,
                        };
                        ScalarTerm::integer(u64_int, IntegerValue::Unsigned(unit_bytes))
                            .expect("0/1 fits in u64")
                    }
                    Some(ValueType::Record(record_id, _, _)) => {
                        if let Some(bytes) =
                            mutable_context.closed_layout_query_bytes(record_id, measurement)
                        {
                            ScalarTerm::integer(u64_int, IntegerValue::Unsigned(u128::from(bytes)))
                                .expect("u64 fits in u64")
                        } else {
                            let application = mutable_context.intern_layout_observation(
                                machine_id,
                                record_id,
                                measurement,
                            )?;
                            ScalarTerm::Application {
                                application,
                                scalar_type: u64_scalar,
                            }
                        }
                    }
                    Some(ValueType::Scalar(scalar_type, _)) => {
                        let subject = mutable_context.intern_scalar_element_record(
                            scalar_type,
                            crate::body::Qualification::NONE,
                        );
                        if let Some(bytes) =
                            mutable_context.closed_layout_query_bytes(subject, measurement)
                        {
                            ScalarTerm::integer(u64_int, IntegerValue::Unsigned(u128::from(bytes)))
                                .expect("u64 fits in u64")
                        } else {
                            let application = mutable_context.intern_layout_observation(
                                machine_id,
                                subject,
                                measurement,
                            )?;
                            ScalarTerm::Application {
                                application,
                                scalar_type: u64_scalar,
                            }
                        }
                    }
                };
                out.push((expression_handle, term));
            } else {
                for argument in argument_handles {
                    collect_contract_layout_queries(
                        context,
                        machine_id,
                        spec_type_arguments,
                        type_param_bindings,
                        argument,
                        out,
                    )?;
                }
            }
        }
        ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Member(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::String(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => {}
    }
    Ok(())
}
