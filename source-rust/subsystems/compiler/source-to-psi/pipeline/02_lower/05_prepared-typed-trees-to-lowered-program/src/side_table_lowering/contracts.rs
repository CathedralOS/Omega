//! Stage 05 contract and invariant lowering (`requires`, `ensures`, `data ... requires`,
//! and domain membership predicate expansion) directly from frozen `SyntaxTrees` and
//! Stage 02–04 additive side-tables into canonical `semantic_vocabulary::Proposition`.

use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ContentPlaceVersion, IeeeFloatComparisonKind, IeeeFloatFormat,
    IeeeFloatValue, IntegerSign, IntegerType, MachineId, PlaceId, Proposition,
    ScalarReadProjection, ScalarTerm, ScalarType, StructuralCaseId, StructuralTypeId, ValueId,
};
use syntax_trees::expression::{BinaryOperator, ExpressionHandle, ExpressionNode, UnaryOperator};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    CapabilityContract, CapabilityContractKind, DataDefinition, DomainDefinition, Machine,
    ProofFact, ProofMembershipFact, State, StateSignatureHandle,
};
use terminal_check_tables::{Checked, Construct};
use terminal_psi::ArrayExtent;
use typed_trees::side_table::TypeId;

use super::context::SideTableContext;
use super::declarations::substitute_generic_param_type;
use crate::body::{Regions, Signature, StorageShape, ValueType};
use crate::{Unserved, refuse};

/// Read-only binding scope for lowering a `requires`, `ensures`, or `data ... requires` clause.
struct ClauseScope<'a> {
    machine_id: MachineId,
    spec_type_args: &'a [u32],
    formal_names: Vec<String>,
    formal_types: Vec<ValueType>,
    formal_values: Vec<Option<ValueId>>,
    formal_places: Vec<Option<PlaceId>>,
    formal_is_borrowed: Vec<bool>,
    result_value: Option<(ValueId, ScalarType)>,
    result_place: Option<(PlaceId, StructuralTypeId)>,
    self_structural: Option<(
        PlaceId,
        Vec<CanonicalStructuralPathSegment>,
        StructuralTypeId,
    )>,
    self_scalar: Option<(ScalarTerm, ScalarType)>,
    const_bindings: Vec<(String, ScalarTerm, ScalarType)>,
    active_case: Option<StructuralCaseId>,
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
        let mut formal_names = Vec::with_capacity(signature.parameters.len());
        if let Some(state_node) = state {
            for &param_handle in context.syntax.items.state_parameters(state_node.parameters) {
                let param = context.syntax.items.state_parameter(param_handle);
                formal_names.push(param.name.as_str(context.syntax).to_owned());
            }
        }
        let formal_values = signature.formal_values();
        let mut formal_places = Vec::with_capacity(signature.parameters.len());
        let mut formal_is_borrowed = Vec::with_capacity(signature.parameters.len());
        let mut next_place = 1u64;
        for position in 0..signature.parameters.len() {
            let borrowed = signature.borrowed(position).is_some();
            formal_is_borrowed.push(borrowed);
            if signature.is_place(position) {
                formal_places.push(PlaceId::new(next_place));
                next_place += 1;
            } else {
                formal_places.push(None);
            }
        }

        let (result_value, result_place) = if allow_result {
            match signature.result {
                Some(ValueType::Scalar(scalar_type, _)) => {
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
                    (id.map(|value_id| (value_id, scalar_type)), None)
                }
                Some(ValueType::Record(record_id, _, _)) => (
                    None,
                    signature
                        .structural_result_place()
                        .map(|place_id| (place_id, record_id)),
                ),
                Some(ValueType::Rigid(_)) | None => (None, None),
            }
        } else {
            (None, None)
        };

        Self {
            machine_id,
            spec_type_args,
            formal_names,
            formal_types: signature.parameters.clone(),
            formal_values,
            formal_places,
            formal_is_borrowed,
            result_value,
            result_place,
            self_structural: None,
            self_scalar: None,
            const_bindings: Vec::new(),
            active_case: None,
        }
    }

    fn from_state_signature(
        context: &SideTableContext<'_>,
        machine_id: MachineId,
        spec_type_args: &'a [u32],
        state_signature: &syntax_trees::item::StateSignature,
        signature: &Signature,
        allow_result: bool,
    ) -> Self {
        let mut scope = Self::from_signature(
            context,
            machine_id,
            spec_type_args,
            None,
            signature,
            allow_result,
        );
        for &param_handle in context
            .syntax
            .items
            .state_parameters(state_signature.parameters)
        {
            let param = context.syntax.items.state_parameter(param_handle);
            scope
                .formal_names
                .push(param.name.as_str(context.syntax).to_owned());
        }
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
            formal_names: Vec::new(),
            formal_types: Vec::new(),
            formal_values: Vec::new(),
            formal_places: Vec::new(),
            formal_is_borrowed: Vec::new(),
            result_value: None,
            result_place: None,
            self_structural: Some((
                PlaceId::new(1).expect("self place id"),
                Vec::new(),
                record_id,
            )),
            self_scalar: None,
            const_bindings: Vec::new(),
            active_case: None,
        }
    }

    fn for_domain_entry(
        machine_id: MachineId,
        spec_type_args: &'a [u32],
        scalar_type: ScalarType,
        const_bindings: Vec<(String, ScalarTerm, ScalarType)>,
    ) -> Self {
        Self {
            machine_id,
            spec_type_args,
            formal_names: Vec::new(),
            formal_types: Vec::new(),
            formal_values: Vec::new(),
            formal_places: Vec::new(),
            formal_is_borrowed: Vec::new(),
            result_value: None,
            result_place: None,
            self_structural: None,
            self_scalar: Some((
                ScalarTerm::value(ValueId::new(1).expect("val1"), scalar_type),
                scalar_type,
            )),
            const_bindings,
            active_case: None,
        }
    }

    fn with_active_case(&self, case_id: StructuralCaseId) -> Self {
        Self {
            machine_id: self.machine_id,
            spec_type_args: self.spec_type_args,
            formal_names: self.formal_names.clone(),
            formal_types: self.formal_types.clone(),
            formal_values: self.formal_values.clone(),
            formal_places: self.formal_places.clone(),
            formal_is_borrowed: self.formal_is_borrowed.clone(),
            result_value: self.result_value,
            result_place: self.result_place,
            self_structural: self.self_structural.clone(),
            self_scalar: self.self_scalar.clone(),
            const_bindings: self.const_bindings.clone(),
            active_case: Some(case_id),
        }
    }

    fn with_self_scalar(&self, term: ScalarTerm, scalar_type: ScalarType) -> Self {
        Self {
            machine_id: self.machine_id,
            spec_type_args: self.spec_type_args,
            formal_names: self.formal_names.clone(),
            formal_types: self.formal_types.clone(),
            formal_values: self.formal_values.clone(),
            formal_places: self.formal_places.clone(),
            formal_is_borrowed: self.formal_is_borrowed.clone(),
            result_value: self.result_value,
            result_place: self.result_place,
            self_structural: self.self_structural.clone(),
            self_scalar: Some((term, scalar_type)),
            const_bindings: self.const_bindings.clone(),
            active_case: self.active_case,
        }
    }

    fn with_self_structural(
        &self,
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        record_id: StructuralTypeId,
    ) -> Self {
        Self {
            machine_id: self.machine_id,
            spec_type_args: self.spec_type_args,
            formal_names: self.formal_names.clone(),
            formal_types: self.formal_types.clone(),
            formal_values: self.formal_values.clone(),
            formal_places: self.formal_places.clone(),
            formal_is_borrowed: self.formal_is_borrowed.clone(),
            result_value: self.result_value,
            result_place: self.result_place,
            self_structural: Some((root, path, record_id)),
            self_scalar: None,
            const_bindings: self.const_bindings.clone(),
            active_case: None,
        }
    }

    fn lookup_formal(&self, name: &str) -> Option<usize> {
        self.formal_names.iter().position(|entry| entry == name)
    }
}

/// Lowers `requires`, `ensures`, and `crashes` clauses on `machine_decl` and `state` into `signature`.
pub(crate) fn lower_machine_contracts(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    spec_type_args: &[u32],
    machine_decl: &Machine,
    state: Option<&State>,
    signature: &mut Signature,
) -> Checked<()> {
    let mut contracts: Vec<CapabilityContract> = context
        .syntax
        .items
        .capability_contracts(machine_decl.contracts)
        .to_vec();
    if let Some(state_node) = state {
        contracts.extend(
            context
                .syntax
                .items
                .capability_contracts(state_node.contracts)
                .iter()
                .cloned(),
        );
    }
    if contracts.is_empty() {
        return Ok(());
    }

    let mut requires_scope =
        ClauseScope::from_signature(context, machine_id, spec_type_args, state, signature, false);
    let mut ensures_scope =
        ClauseScope::from_signature(context, machine_id, spec_type_args, state, signature, true);
    let const_bindings =
        const_bindings_from_type_params(context, machine_decl.type_parameters, spec_type_args);
    requires_scope.const_bindings.extend(const_bindings.clone());
    ensures_scope.const_bindings.extend(const_bindings);

    let mut requires_clauses = Vec::new();
    let mut ensures_clauses = Vec::new();
    let mut authored_crash_routes: Vec<terminal_psi::CrashRouteBucket> = Vec::new();

    for contract in contracts {
        let facts: Vec<ProofFact> = context.syntax.items.proof_facts(contract.facts).to_vec();
        match contract.kind {
            CapabilityContractKind::Requires => {
                for fact in facts {
                    lower_proof_fact(context, &requires_scope, fact, &mut requires_clauses)?;
                }
            }
            CapabilityContractKind::Ensures => {
                for fact in facts {
                    lower_proof_fact(context, &ensures_scope, fact, &mut ensures_clauses)?;
                }
            }
            CapabilityContractKind::Crashes {
                cause, modality, ..
            } => {
                if modality == language_core::OperationalModality::Must {
                    signature.operational.must_crash = true;
                }
                if !facts.is_empty() {
                    let mut guard_clauses = Vec::new();
                    for fact in facts {
                        lower_proof_fact(context, &requires_scope, fact, &mut guard_clauses)?;
                    }
                    let guard = crash_guard_from_clauses(guard_clauses, machine_id)?;
                    push_crash_route(&mut authored_crash_routes, cause, guard);
                } else {
                    push_crash_route(
                        &mut authored_crash_routes,
                        cause,
                        terminal_psi::CrashRouteGuard::Truth,
                    );
                }
            }
            CapabilityContractKind::EnsuresForResultCase { .. } => {}
        }
    }

    if !authored_crash_routes.is_empty() {
        authored_crash_routes.sort_by_key(|bucket| bucket.cause);
        signature.crashes = crate::body::CrashCeiling::Authored(authored_crash_routes);
    }

    if !requires_clauses.is_empty() {
        signature.requires = crate::canonical::clauses(
            requires_clauses,
            crate::canonical::Repeated::Merge,
            machine_id,
        )?;
    }
    if !ensures_clauses.is_empty() {
        signature.ensures = crate::canonical::clauses(
            ensures_clauses,
            crate::canonical::Repeated::Merge,
            machine_id,
        )?;
    }
    Ok(())
}

/// Lowers `requires` and `ensures` clauses on a callable `StateSignature` into `signature`.
pub(crate) fn lower_state_signature_contracts(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    spec_type_args: &[u32],
    state_sig_handle: StateSignatureHandle,
    signature: &mut Signature,
) -> Checked<()> {
    let state_sig = context.syntax.items.state_signature(state_sig_handle);
    let contracts: Vec<CapabilityContract> = context
        .syntax
        .items
        .capability_contracts(state_sig.contracts)
        .to_vec();
    if contracts.is_empty() {
        return Ok(());
    }
    let requires_scope = ClauseScope::from_state_signature(
        context,
        machine_id,
        spec_type_args,
        state_sig,
        signature,
        false,
    );
    let ensures_scope = ClauseScope::from_state_signature(
        context,
        machine_id,
        spec_type_args,
        state_sig,
        signature,
        true,
    );
    let mut requires_clauses = Vec::new();
    let mut ensures_clauses = Vec::new();
    let mut authored_crash_routes: Vec<terminal_psi::CrashRouteBucket> = Vec::new();
    for contract in contracts {
        let facts: Vec<ProofFact> = context.syntax.items.proof_facts(contract.facts).to_vec();
        match contract.kind {
            CapabilityContractKind::Requires => {
                for fact in facts {
                    lower_proof_fact(context, &requires_scope, fact, &mut requires_clauses)?;
                }
            }
            CapabilityContractKind::Ensures => {
                for fact in facts {
                    lower_proof_fact(context, &ensures_scope, fact, &mut ensures_clauses)?;
                }
            }
            CapabilityContractKind::Crashes {
                cause, modality, ..
            } => {
                if modality == language_core::OperationalModality::Must {
                    signature.operational.must_crash = true;
                }
                if !facts.is_empty() {
                    let mut guard_clauses = Vec::new();
                    for fact in facts {
                        lower_proof_fact(context, &requires_scope, fact, &mut guard_clauses)?;
                    }
                    let guard = crash_guard_from_clauses(guard_clauses, machine_id)?;
                    push_crash_route(&mut authored_crash_routes, cause, guard);
                } else {
                    push_crash_route(
                        &mut authored_crash_routes,
                        cause,
                        terminal_psi::CrashRouteGuard::Truth,
                    );
                }
            }
            CapabilityContractKind::EnsuresForResultCase { .. } => {}
        }
    }
    if !authored_crash_routes.is_empty() {
        authored_crash_routes.sort_by_key(|bucket| bucket.cause);
        signature.crashes = crate::body::CrashCeiling::Authored(authored_crash_routes);
    }
    if !requires_clauses.is_empty() {
        signature.requires = crate::canonical::clauses(
            requires_clauses,
            crate::canonical::Repeated::Merge,
            machine_id,
        )?;
    }
    if !ensures_clauses.is_empty() {
        signature.ensures = crate::canonical::clauses(
            ensures_clauses,
            crate::canonical::Repeated::Merge,
            machine_id,
        )?;
    }
    Ok(())
}

/// Lowers `domain ... requires ...` predicates for an `as +Domain` domain-entry cast
/// into canonical `ExpressionKind::Establish` clauses with `self` bound to `ValueId(1)`.
pub(crate) fn lower_domain_entry_clauses(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    spec_type_args: &[u32],
    domain_def: &DomainDefinition,
    scalar_type: ScalarType,
    const_bindings: Vec<(String, ScalarTerm, ScalarType)>,
) -> Checked<Vec<Proposition>> {
    let facts: Vec<ProofFact> = context.syntax.items.proof_facts(domain_def.facts).to_vec();
    if facts.is_empty() {
        return Ok(Vec::new());
    }
    let scope =
        ClauseScope::for_domain_entry(machine_id, spec_type_args, scalar_type, const_bindings);
    let mut lowered = Vec::new();
    for fact in facts {
        lower_proof_fact(context, &scope, fact, &mut lowered)?;
    }
    if lowered.is_empty() {
        Ok(Vec::new())
    } else {
        crate::canonical::clauses(lowered, crate::canonical::Repeated::Merge, machine_id)
    }
}

/// Lowers `data Name requires ...` standing invariants into `RecordType.requires`.
pub(crate) fn lower_data_requires(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    record_id: StructuralTypeId,
    definition: &DataDefinition,
    spec_type_args: &[u32],
) -> Checked<Vec<Proposition>> {
    let facts: Vec<ProofFact> = context
        .syntax
        .items
        .proof_facts(definition.requires_facts)
        .to_vec();
    if facts.is_empty() {
        return Ok(Vec::new());
    }
    let mut scope = ClauseScope::for_data_record(machine_id, spec_type_args, record_id);
    scope.const_bindings.extend(const_bindings_from_type_params(
        context,
        definition.type_parameters,
        spec_type_args,
    ));
    let mut lowered = Vec::new();
    for fact in facts {
        lower_proof_fact(context, &scope, fact, &mut lowered)?;
    }
    if lowered.is_empty() {
        Ok(Vec::new())
    } else {
        crate::canonical::clauses(lowered, crate::canonical::Repeated::Merge, machine_id)
    }
}

fn lower_proof_fact(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    fact: ProofFact,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    match fact {
        ProofFact::Expression(expr_handle) => {
            lower_proposition_into(context, scope, expr_handle, out)
        }
        ProofFact::Membership(membership) => {
            lower_membership_fact_into(context, scope, membership, out)
        }
    }
}

fn lower_membership_fact_into(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    membership: ProofMembershipFact,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    let items_members = context
        .syntax
        .items
        .identifier_path_members(membership.domain);
    let domain_members = if !items_members.is_empty() {
        items_members
    } else {
        context
            .syntax
            .expressions
            .identifier_path_members(membership.domain)
    };
    let domain_name = domain_members
        .last()
        .map(|ident| ident.as_str(context.syntax).to_owned())
        .unwrap_or_default();
    if let Some(domain_def) = context.domain_definition_by_name(&domain_name) {
        return expand_domain_facts(context, scope, membership.value, domain_def, out);
    }
    if context.is_declared_domain_name(&domain_name) {
        return Ok(());
    }
    if let Some(prop) =
        try_lower_structural_case_membership(context, scope, membership.value, &domain_name)
    {
        out.push(prop);
        return Ok(());
    }
    Err(refuse(
        scope.machine_id,
        Construct::Machine,
        Unserved::Expression("unknown domain in contract membership clause"),
    ))
}

fn try_lower_structural_case_membership(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    value_expr: ExpressionHandle,
    case_name: &str,
) -> Option<Proposition> {
    let (root_place, path, record_id) = resolve_structural_place(context, scope, value_expr)?;
    let metadata = context.record_metadata_for(record_id)?;
    let case_index = metadata
        .case_names
        .iter()
        .position(|name| name == case_name)?;
    let record = context.records.get(record_id)?;
    let StorageShape::Sum(cases) = &record.shape else {
        return None;
    };
    let case = cases.get(case_index)?;
    Some(Proposition::StructuralCaseMembership {
        subject: semantic_vocabulary::StructuralCaseSubject::new(root_place, path),
        case: case.id,
    })
}

fn expand_domain_facts(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    value_expr: ExpressionHandle,
    domain_def: &DomainDefinition,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    let facts: Vec<ProofFact> = context.syntax.items.proof_facts(domain_def.facts).to_vec();
    if facts.is_empty() {
        return Ok(());
    }
    let domain_scope = if let Some((root_place, path, record_id)) =
        resolve_structural_place(context, scope, value_expr)
    {
        scope.with_self_structural(root_place, path, record_id)
    } else {
        let (subject_term, subject_scalar) = lower_scalar_term(context, scope, value_expr, None)?;
        scope.with_self_scalar(subject_term, subject_scalar)
    };
    for fact in facts {
        lower_proof_fact(context, &domain_scope, fact, out)?;
    }
    Ok(())
}

fn lower_proposition_into(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    let mut prop = lower_proposition(context, scope, expr_handle)?;
    push_flattened_proposition(&mut prop, out);
    Ok(())
}

fn push_flattened_proposition(prop: &mut Proposition, out: &mut Vec<Proposition>) {
    match prop {
        Proposition::Truth => {}
        Proposition::Conjunction(parts) => {
            for part in parts.iter_mut() {
                push_flattened_proposition(part, out);
            }
        }
        other => out.push(other.clone()),
    }
}

fn lower_proposition(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> Checked<Proposition> {
    let node = context.syntax.expressions.expression(expr_handle).clone();
    match node {
        ExpressionNode::Boolean(true) => Ok(Proposition::Truth),
        ExpressionNode::Boolean(false) => Ok(Proposition::Falsehood),
        ExpressionNode::Binary(bin) => match bin.operator {
            BinaryOperator::And => {
                let left = lower_proposition(context, scope, bin.left)?;
                let right = if let Some(case_id) = active_case_from_proposition(&left) {
                    let right_scope = scope.with_active_case(case_id);
                    lower_proposition(context, &right_scope, bin.right)?
                } else {
                    lower_proposition(context, scope, bin.right)?
                };
                let mut parts = Vec::new();
                push_flattened_conjunction(left, &mut parts);
                push_flattened_conjunction(right, &mut parts);
                crate::canonical::conjunction(parts, scope.machine_id)
            }
            BinaryOperator::Or => {
                let left = lower_proposition(context, scope, bin.left)?;
                let right = lower_proposition(context, scope, bin.right)?;
                let mut parts = Vec::new();
                push_flattened_disjunction(left, &mut parts);
                push_flattened_disjunction(right, &mut parts);
                crate::canonical::disjunction(parts, scope.machine_id)
            }
            BinaryOperator::Equal
            | BinaryOperator::NotEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual => {
                let hint = infer_operand_scalar_hint(context, scope, bin.left)
                    .or_else(|| infer_operand_scalar_hint(context, scope, bin.right));
                let (left_term, left_ty) = lower_scalar_term(context, scope, bin.left, hint)?;
                let (right_term, _right_ty) =
                    lower_scalar_term(context, scope, bin.right, Some(left_ty))?;
                if let ScalarType::IeeeFloat(format) = left_ty {
                    let (kind, left, right) = match bin.operator {
                        BinaryOperator::Equal => {
                            (IeeeFloatComparisonKind::Equal, left_term, right_term)
                        }
                        BinaryOperator::NotEqual => {
                            (IeeeFloatComparisonKind::NotEqual, left_term, right_term)
                        }
                        BinaryOperator::Less => {
                            (IeeeFloatComparisonKind::LessThan, left_term, right_term)
                        }
                        BinaryOperator::LessOrEqual => {
                            (IeeeFloatComparisonKind::LessOrEqual, left_term, right_term)
                        }
                        BinaryOperator::Greater => {
                            (IeeeFloatComparisonKind::LessThan, right_term, left_term)
                        }
                        BinaryOperator::GreaterOrEqual => {
                            (IeeeFloatComparisonKind::LessOrEqual, right_term, left_term)
                        }
                        _ => unreachable!(),
                    };
                    return crate::canonical::canonical_clause(
                        Proposition::ScalarIeeeFloatComparison {
                            kind,
                            format,
                            left,
                            right,
                        },
                        scope.machine_id,
                    );
                }
                match bin.operator {
                    BinaryOperator::Equal => {
                        crate::canonical::equal(left_term, right_term, scope.machine_id)
                    }
                    BinaryOperator::NotEqual => {
                        if matches!(left_ty, ScalarType::Integer(_)) {
                            crate::canonical::disjunction(
                                vec![
                                    Proposition::LessThan(left_term.clone(), right_term.clone()),
                                    Proposition::LessThan(right_term, left_term),
                                ],
                                scope.machine_id,
                            )
                        } else {
                            let eq =
                                crate::canonical::equal(left_term, right_term, scope.machine_id)?;
                            Ok(Proposition::Implication {
                                premise: Box::new(eq),
                                conclusion: Box::new(Proposition::Falsehood),
                            })
                        }
                    }
                    BinaryOperator::Less => Ok(Proposition::LessThan(left_term, right_term)),
                    BinaryOperator::LessOrEqual => {
                        Ok(Proposition::LessOrEqual(left_term, right_term))
                    }
                    BinaryOperator::Greater => Ok(Proposition::LessThan(right_term, left_term)),
                    BinaryOperator::GreaterOrEqual => {
                        Ok(Proposition::LessOrEqual(right_term, left_term))
                    }
                    _ => unreachable!(),
                }
            }
            _ => Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("unsupported binary operator in contract proposition"),
            )),
        },
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
            let inner = lower_proposition(context, scope, unary.operand)?;
            Ok(Proposition::Implication {
                premise: Box::new(inner),
                conclusion: Box::new(Proposition::Falsehood),
            })
        }
        ExpressionNode::Membership(membership) => {
            let domain_name = context
                .syntax
                .expressions
                .identifier_path_members(membership.domain)
                .last()
                .map(|ident| ident.as_str(context.syntax).to_owned())
                .unwrap_or_default();
            if let Some(domain_def) = context.domain_definition_by_name(&domain_name) {
                let mut parts = Vec::new();
                expand_domain_facts(context, scope, membership.value, domain_def, &mut parts)?;
                return if parts.is_empty() {
                    Ok(Proposition::Truth)
                } else {
                    crate::canonical::conjunction(parts, scope.machine_id)
                };
            }
            if context.is_declared_domain_name(&domain_name) {
                return Ok(Proposition::Truth);
            }
            if let Some(prop) =
                try_lower_structural_case_membership(context, scope, membership.value, &domain_name)
            {
                return Ok(prop);
            }
            Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("unknown domain in contract membership expression"),
            ))
        }
        ExpressionNode::Call(call) => {
            if let Some(prop) = try_eval_compile_time_contract_call(context, scope, &call) {
                return Ok(prop);
            }
            Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("unsupported call expression in contract proposition"),
            ))
        }
        _ => {
            let (term, scalar_ty) =
                lower_scalar_term(context, scope, expr_handle, Some(ScalarType::Boolean))?;
            if scalar_ty == ScalarType::Boolean {
                crate::canonical::equal(term, ScalarTerm::Boolean(true), scope.machine_id)
            } else {
                Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("non-boolean expression in contract proposition"),
                ))
            }
        }
    }
}

fn infer_operand_scalar_hint(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> Option<ScalarType> {
    if let Some(raw_ty) = context.effective_expression_type(None, expr_handle) {
        let concrete = substitute_generic_param_type(context, raw_ty, scope.spec_type_args);
        if let Some(scalar) = scalar_type_from_type_id(context, concrete) {
            return Some(scalar);
        }
    }
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() == 1 {
                let name = idents[0].as_str(context.syntax);
                if name == "result"
                    && let Some((_, ty)) = scope.result_value
                {
                    return Some(ty);
                }
                if name == "self"
                    && let Some((_, ty)) = &scope.self_scalar
                {
                    return Some(*ty);
                }
                if let Some((_, _, ty)) = scope
                    .const_bindings
                    .iter()
                    .find(|(binding_name, _, _)| binding_name == name)
                {
                    return Some(*ty);
                }
                if let Some(pos) = scope.lookup_formal(name)
                    && let Some(scalar) = scope.formal_types[pos].scalar()
                {
                    return Some(scalar);
                }
                if let Some((_, _, record_id)) = &scope.self_structural
                    && let Some((_, field_ty)) =
                        lookup_record_or_sum_field(context, *record_id, name, scope.active_case)
                {
                    return field_ty.scalar();
                }
            }
            None
        }
        ExpressionNode::Float(spelling) => {
            let text = spelling.as_str(context.syntax);
            let format = if text.ends_with("f32") {
                IeeeFloatFormat::Binary32
            } else {
                IeeeFloatFormat::Binary64
            };
            Some(ScalarType::IeeeFloat(format))
        }
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference => {
            infer_operand_scalar_hint(context, scope, unary.operand)
        }
        ExpressionNode::Member(member) => {
            let member_name = member.member.as_str(context.syntax);
            if matches!(member_name, "length" | "len")
                && resolve_structural_place(context, scope, member.receiver).is_some()
            {
                return Some(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).ok()?,
                ));
            }
            let (_, field_ty) =
                resolve_member_place(context, scope, member.receiver, &member.member)?;
            field_ty.scalar()
        }
        ExpressionNode::Indexed(indexed) => {
            let (_, elem_ty) =
                resolve_indexed_place(context, scope, indexed.collection, indexed.index)?;
            elem_ty.scalar()
        }
        ExpressionNode::Boolean(_) => Some(ScalarType::Boolean),
        _ => None,
    }
}

fn lower_scalar_term(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
    expected_scalar: Option<ScalarType>,
) -> Checked<(ScalarTerm, ScalarType)> {
    let node = context.syntax.expressions.expression(expr_handle).clone();
    match node {
        ExpressionNode::Boolean(value) => Ok((ScalarTerm::Boolean(value), ScalarType::Boolean)),
        ExpressionNode::Float(spelling) => {
            let raw_text = spelling.as_str(context.syntax);
            let format = if raw_text.ends_with("f32") {
                IeeeFloatFormat::Binary32
            } else if raw_text.ends_with("f64") {
                IeeeFloatFormat::Binary64
            } else if let Some(ScalarType::IeeeFloat(fmt)) = expected_scalar {
                fmt
            } else {
                IeeeFloatFormat::Binary64
            };
            let cleaned = raw_text
                .trim_end_matches("f32")
                .trim_end_matches("f64")
                .replace('_', "");
            let parsed = cleaned.parse::<f64>().map_err(|_| {
                refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("invalid float literal in contract clause"),
                )
            })?;
            let ieee = match format {
                IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32((parsed as f32).to_bits()),
                IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(parsed.to_bits()),
            };
            Ok((
                ScalarTerm::IeeeFloatLiteral(ieee),
                ScalarType::IeeeFloat(format),
            ))
        }
        ExpressionNode::Integer(literal) => {
            let int_ty = expected_scalar
                .and_then(|scalar| match scalar {
                    ScalarType::Integer(integer) => Some(integer),
                    _ => None,
                })
                .or_else(|| {
                    context
                        .effective_expression_type(None, expr_handle)
                        .and_then(|raw_ty| {
                            let concrete = substitute_generic_param_type(
                                context,
                                raw_ty,
                                scope.spec_type_args,
                            );
                            match scalar_type_from_type_id(context, concrete)? {
                                ScalarType::Integer(integer) => Some(integer),
                                _ => None,
                            }
                        })
                })
                .unwrap_or_else(|| IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"));
            let raw_bignum = literal.value_bignum().ok_or_else(|| {
                refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("invalid integer literal in contract"),
                )
            })?;
            let term = ScalarTerm::integer_literal(int_ty, raw_bignum).map_err(|_| {
                refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("invalid integer literal in contract"),
                )
            })?;
            Ok((term, ScalarType::Integer(int_ty)))
        }
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(members);
            if idents.len() == 2 {
                let type_name = idents[0].as_str(context.syntax);
                let bound_name = idents[1].as_str(context.syntax);
                if let Some((term, scalar_ty)) =
                    builtin_integer_bound_term(type_name, bound_name, expected_scalar)
                {
                    return Ok((term, scalar_ty));
                }
            }
            if let Some(symbol_id) = context.effective_expression_symbol(None, expr_handle) {
                if let Some(const_val) = context.prepared.symbol_const_value(symbol_id.raw())
                    && let Some(term_pair) =
                        scalar_term_from_prepared_const(const_val, expected_scalar)
                {
                    return Ok(term_pair);
                }
                if let Some(item_handle) = context.item_for_symbol(symbol_id.raw())
                    && let syntax_trees::item::Item::Const(const_def) =
                        context.syntax.items.item(item_handle)
                {
                    return lower_scalar_term(context, scope, const_def.value(), expected_scalar);
                }
            }
            if idents.len() != 1 {
                return Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("multi-segment name in contract clause not supported"),
                ));
            }
            let name = idents[0].as_str(context.syntax);
            if name == "result"
                && let Some((result_id, result_scalar)) = scope.result_value
            {
                return Ok((ScalarTerm::value(result_id, result_scalar), result_scalar));
            }
            if name == "self"
                && let Some((ref self_term, self_scalar)) = scope.self_scalar
            {
                return Ok((self_term.clone(), self_scalar));
            }
            if let Some((_, term, ty)) = scope
                .const_bindings
                .iter()
                .find(|(binding_name, _, _)| binding_name == name)
            {
                return Ok((term.clone(), *ty));
            }
            if let Some(pos) = scope.lookup_formal(name) {
                if let Some(value_id) = scope.formal_values.get(pos).copied().flatten()
                    && let Some(scalar_type) = scope.formal_types[pos].scalar()
                {
                    return Ok((ScalarTerm::value(value_id, scalar_type), scalar_type));
                }
                if scope.formal_is_borrowed.get(pos).copied().unwrap_or(false)
                    && let Some(place_id) = scope.formal_places.get(pos).copied().flatten()
                    && let Some(scalar_type) = scope.formal_types[pos].scalar()
                {
                    return Ok((
                        scalar_field_term(
                            ContentPlaceVersion::Current,
                            place_id,
                            Vec::new(),
                            scalar_type,
                        ),
                        scalar_type,
                    ));
                }
            }
            if let Some((self_place, ref self_path, record_id)) = scope.self_structural
                && let Some((extra_segments, field_ty)) =
                    lookup_record_or_sum_field(context, record_id, name, scope.active_case)
                && let Some(scalar_type) = field_ty.scalar()
            {
                let mut full_path = self_path.clone();
                full_path.extend(extra_segments);
                return Ok((
                    scalar_field_term(
                        ContentPlaceVersion::Current,
                        self_place,
                        full_path,
                        scalar_type,
                    ),
                    scalar_type,
                ));
            }
            Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("unresolved identifier in contract clause"),
            ))
        }
        ExpressionNode::Unary(unary) => match unary.operator {
            UnaryOperator::Dereference => {
                // `$slot` in `requires`/`ensures` refers to the borrowed formal's storage place.
                if let ExpressionNode::Name { members, .. } =
                    context.syntax.expressions.expression(unary.operand)
                {
                    let idents = context.syntax.expressions.identifier_path_members(*members);
                    if idents.len() == 1 {
                        let name = idents[0].as_str(context.syntax);
                        if let Some(pos) = scope.lookup_formal(name)
                            && let Some(place_id) = scope.formal_places.get(pos).copied().flatten()
                            && let Some(scalar_type) = scope.formal_types[pos].scalar()
                        {
                            return Ok((
                                scalar_field_term(
                                    ContentPlaceVersion::Current,
                                    place_id,
                                    Vec::new(),
                                    scalar_type,
                                ),
                                scalar_type,
                            ));
                        }
                    }
                }
                Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("unsupported dereference in contract clause"),
                ))
            }
            _ => Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("unsupported unary operator in contract clause"),
            )),
        },
        ExpressionNode::Member(member) => {
            let member_name = member.member.as_str(context.syntax);
            if matches!(member_name, "length" | "len")
                && let Some((root_place, path, owner_record)) =
                    resolve_structural_place(context, scope, member.receiver)
                && let Some(record) = context.records.get(owner_record)
            {
                let u64_int = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
                let u64_scalar = ScalarType::Integer(u64_int);
                match record.shape {
                    StorageShape::FixedArray {
                        length: ArrayExtent::Literal(length),
                        ..
                    } => {
                        let term =
                            ScalarTerm::integer_literal(u64_int, bignum::BigInt::from(length))
                                .map_err(|_| {
                                    refuse(
                                        scope.machine_id,
                                        Construct::Machine,
                                        Unserved::Expression(
                                            "invalid fixed array length in contract clause",
                                        ),
                                    )
                                })?;
                        return Ok((term, u64_scalar));
                    }
                    StorageShape::ElementView { .. } | StorageShape::ByteSequence(_) => {
                        let mut read_path: Vec<ScalarReadProjection> =
                            path.into_iter().map(ScalarReadProjection::from).collect();
                        read_path.push(ScalarReadProjection::Extent);
                        return Ok((
                            ScalarTerm::StructuralRead {
                                root: root_place,
                                path: read_path,
                                scalar_type: u64_scalar,
                            },
                            u64_scalar,
                        ));
                    }
                    _ => {}
                }
            }
            let ((root_place, path), field_ty) =
                resolve_member_place(context, scope, member.receiver, &member.member).ok_or_else(
                    || {
                        refuse(
                            scope.machine_id,
                            Construct::Machine,
                            Unserved::Expression("unresolved member projection in contract clause"),
                        )
                    },
                )?;
            let scalar_type = field_ty.scalar().ok_or_else(|| {
                refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("non-scalar member projection in contract clause"),
                )
            })?;
            Ok((
                scalar_field_term(ContentPlaceVersion::Current, root_place, path, scalar_type),
                scalar_type,
            ))
        }
        ExpressionNode::Indexed(indexed) => {
            let ((root_place, path), elem_ty) =
                resolve_indexed_place(context, scope, indexed.collection, indexed.index)
                    .ok_or_else(|| {
                        refuse(
                            scope.machine_id,
                            Construct::Machine,
                            Unserved::Expression(
                                "unresolved indexed projection in contract clause",
                            ),
                        )
                    })?;
            let scalar_type = elem_ty.scalar().ok_or_else(|| {
                refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("non-scalar indexed projection in contract clause"),
                )
            })?;
            Ok((
                scalar_field_term(ContentPlaceVersion::Current, root_place, path, scalar_type),
                scalar_type,
            ))
        }
        ExpressionNode::Binary(bin) => {
            let hint = expected_scalar
                .or_else(|| infer_operand_scalar_hint(context, scope, bin.left))
                .or_else(|| infer_operand_scalar_hint(context, scope, bin.right));
            let (left, left_ty) = lower_scalar_term(context, scope, bin.left, hint)?;
            let (right, _) = lower_scalar_term(context, scope, bin.right, Some(left_ty))?;
            let ScalarType::Integer(int_ty) = left_ty else {
                return Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("non-integer binary term in contract clause"),
                ));
            };
            let term = match bin.operator {
                BinaryOperator::Add => ScalarTerm::exact_integer_add(int_ty, left, right),
                BinaryOperator::Subtract => ScalarTerm::exact_integer_subtract(int_ty, left, right),
                BinaryOperator::Multiply => ScalarTerm::exact_integer_multiply(int_ty, left, right),
                BinaryOperator::Divide => ScalarTerm::exact_integer_divide(int_ty, left, right),
                BinaryOperator::Modulo => ScalarTerm::exact_integer_remainder(int_ty, left, right),
                BinaryOperator::BitwiseAnd => ScalarTerm::integer_bitwise_and(int_ty, left, right),
                BinaryOperator::BitwiseOr => ScalarTerm::integer_bitwise_or(int_ty, left, right),
                BinaryOperator::BitwiseXor => ScalarTerm::integer_bitwise_xor(int_ty, left, right),
                _ => {
                    return Err(refuse(
                        scope.machine_id,
                        Construct::Machine,
                        Unserved::Expression("unsupported binary arithmetic in contract clause"),
                    ));
                }
            }
            .map_err(|_| {
                refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("invalid integer arithmetic in contract clause"),
                )
            })?;
            Ok((term, left_ty))
        }
        ExpressionNode::Cast(cast) => {
            let (operand, operand_ty) = lower_scalar_term(context, scope, cast.value, None)?;
            let target_scalar = context
                .type_reference_type(cast.target_type)
                .and_then(|raw_ty| {
                    let concrete =
                        substitute_generic_param_type(context, raw_ty, scope.spec_type_args);
                    scalar_type_from_type_id(context, concrete)
                })
                .or(expected_scalar)
                .unwrap_or(operand_ty);
            if let (ScalarType::Integer(source_int), ScalarType::Integer(target_int)) =
                (operand_ty, target_scalar)
            {
                let cast_term = ScalarTerm::integer_exact_cast(target_int, source_int, operand)
                    .map_err(|_| {
                        refuse(
                            scope.machine_id,
                            Construct::Machine,
                            Unserved::Expression("invalid integer cast in contract clause"),
                        )
                    })?;
                Ok((cast_term, ScalarType::Integer(target_int)))
            } else {
                Ok((operand, target_scalar))
            }
        }
        _ => Err(refuse(
            scope.machine_id,
            Construct::Machine,
            Unserved::Expression("unsupported expression in contract scalar term"),
        )),
    }
}

fn scalar_field_term(
    version: ContentPlaceVersion,
    root: PlaceId,
    path: Vec<CanonicalStructuralPathSegment>,
    scalar_type: ScalarType,
) -> ScalarTerm {
    match scalar_type {
        ScalarType::Integer(integer) => ScalarTerm::IntegerField {
            version,
            root,
            path,
            scalar_type: integer,
        },
        ScalarType::Boolean => ScalarTerm::BooleanField {
            version,
            root,
            path,
        },
        ScalarType::IeeeFloat(format) => ScalarTerm::IeeeFloatField {
            version,
            root,
            path,
            format,
        },
        ScalarType::Callable(_) => ScalarTerm::BooleanField {
            version,
            root,
            path,
        },
    }
}

fn resolve_structural_place(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> Option<(
    PlaceId,
    Vec<CanonicalStructuralPathSegment>,
    StructuralTypeId,
)> {
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() != 1 {
                return None;
            }
            let name = idents[0].as_str(context.syntax);
            if name == "self"
                && let Some((place_id, ref path, record_id)) = scope.self_structural
            {
                Some((place_id, path.clone(), record_id))
            } else if name == "result"
                && let Some((place_id, record_id)) = scope.result_place
            {
                Some((place_id, Vec::new(), record_id))
            } else {
                let pos = scope.lookup_formal(name)?;
                let place_id = scope.formal_places.get(pos).copied().flatten()?;
                let ValueType::Record(record_id, _, _) = scope.formal_types[pos] else {
                    return None;
                };
                Some((place_id, Vec::new(), record_id))
            }
        }
        ExpressionNode::Member(inner) => {
            let ((root_place, inner_path), inner_ty) =
                resolve_member_place(context, scope, inner.receiver, &inner.member)?;
            let ValueType::Record(record_id, _, _) = inner_ty else {
                return None;
            };
            Some((root_place, inner_path, record_id))
        }
        ExpressionNode::Indexed(indexed) => {
            let ((root_place, inner_path), inner_ty) =
                resolve_indexed_place(context, scope, indexed.collection, indexed.index)?;
            let ValueType::Record(record_id, _, _) = inner_ty else {
                return None;
            };
            Some((root_place, inner_path, record_id))
        }
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference => {
            resolve_structural_place(context, scope, unary.operand)
        }
        _ => None,
    }
}

fn resolve_indexed_place(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    collection_expr: ExpressionHandle,
    index_expr: ExpressionHandle,
) -> Option<((PlaceId, Vec<CanonicalStructuralPathSegment>), ValueType)> {
    let (root_place, mut path, owner_record) =
        resolve_structural_place(context, scope, collection_expr)?;
    let record = context.records.get(owner_record)?;
    let StorageShape::FixedArray {
        element,
        qualification,
        ..
    } = record.shape
    else {
        return None;
    };
    let ExpressionNode::Integer(literal) = context.syntax.expressions.expression(index_expr) else {
        return None;
    };
    let raw_index = literal.value_u64()?;
    path.push(CanonicalStructuralPathSegment::FixedIndex(raw_index));
    let elem_value_type = match context.records.get(element).map(|row| &row.shape) {
        Some(StorageShape::PrimitiveScalar {
            scalar_type,
            qualification: elem_qual,
        }) => ValueType::Scalar(
            *scalar_type,
            if qualification.is_none() {
                *elem_qual
            } else {
                qualification
            },
        ),
        _ => ValueType::Record(element, qualification, Regions::NONE),
    };
    Some(((root_place, path), elem_value_type))
}

fn resolve_member_place(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    object_expr: ExpressionHandle,
    field_ident: &Identifier,
) -> Option<((PlaceId, Vec<CanonicalStructuralPathSegment>), ValueType)> {
    let field_name = field_ident.as_str(context.syntax);
    let (root_place, mut path, owner_record) =
        resolve_structural_place(context, scope, object_expr)?;
    let (extra_segments, field_ty) =
        lookup_record_or_sum_field(context, owner_record, field_name, scope.active_case)?;
    path.extend(extra_segments);
    Some(((root_place, path), field_ty))
}

fn active_case_from_proposition(prop: &Proposition) -> Option<StructuralCaseId> {
    match prop {
        Proposition::StructuralCaseMembership { case, .. } => Some(*case),
        Proposition::Conjunction(parts) => parts.iter().find_map(active_case_from_proposition),
        _ => None,
    }
}

fn lookup_record_or_sum_field(
    context: &SideTableContext<'_>,
    record_id: StructuralTypeId,
    field_name: &str,
    active_case: Option<StructuralCaseId>,
) -> Option<(Vec<CanonicalStructuralPathSegment>, ValueType)> {
    let metadata = context.record_metadata_for(record_id)?;
    let record = context.records.get(record_id)?;
    match &record.shape {
        StorageShape::Record(fields) => {
            let field_index = metadata
                .field_names
                .iter()
                .position(|name| name == field_name)?;
            let field = fields.get(field_index)?;
            Some((
                vec![CanonicalStructuralPathSegment::Field(field.id)],
                field.value_type,
            ))
        }
        StorageShape::Sum(cases) => {
            if let Some(target_case_id) = active_case {
                for (case_index, case) in cases.iter().enumerate() {
                    if case.id == target_case_id
                        && let Some(case_fields) = metadata.case_field_names.get(case_index)
                        && let Some(field_index) =
                            case_fields.iter().position(|name| name == field_name)
                        && let Some(field) = case.fields.get(field_index)
                    {
                        return Some((
                            vec![
                                CanonicalStructuralPathSegment::Case(case.id),
                                CanonicalStructuralPathSegment::Field(field.id),
                            ],
                            field.value_type,
                        ));
                    }
                }
            }
            for (case_index, case_fields) in metadata.case_field_names.iter().enumerate() {
                if let Some(field_index) = case_fields.iter().position(|name| name == field_name)
                    && let Some(case) = cases.get(case_index)
                    && let Some(field) = case.fields.get(field_index)
                {
                    return Some((
                        vec![
                            CanonicalStructuralPathSegment::Case(case.id),
                            CanonicalStructuralPathSegment::Field(field.id),
                        ],
                        field.value_type,
                    ));
                }
            }
            None
        }
        _ => None,
    }
}

fn scalar_type_from_type_id(context: &SideTableContext<'_>, type_id: TypeId) -> Option<ScalarType> {
    match type_id {
        TypeId::BOOL => Some(ScalarType::Boolean),
        TypeId::I8 => Some(ScalarType::Integer(
            IntegerType::new(IntegerSign::Signed, 8).ok()?,
        )),
        TypeId::I16 => Some(ScalarType::Integer(
            IntegerType::new(IntegerSign::Signed, 16).ok()?,
        )),
        TypeId::I32 => Some(ScalarType::Integer(
            IntegerType::new(IntegerSign::Signed, 32).ok()?,
        )),
        TypeId::I64 => Some(ScalarType::Integer(
            IntegerType::new(IntegerSign::Signed, 64).ok()?,
        )),
        TypeId::U8 => Some(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 8).ok()?,
        )),
        TypeId::U16 => Some(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 16).ok()?,
        )),
        TypeId::U32 => Some(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).ok()?,
        )),
        TypeId::U64 => Some(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).ok()?,
        )),
        TypeId::F32 => Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)),
        TypeId::F64 => Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)),
        _ => {
            let row = context.typed.type_pool.row(type_id)?;
            match row.kind {
                typed_trees::side_table::TypeKind::Float => {
                    let format = if row.data_first == 32 {
                        IeeeFloatFormat::Binary32
                    } else {
                        IeeeFloatFormat::Binary64
                    };
                    Some(ScalarType::IeeeFloat(format))
                }
                typed_trees::side_table::TypeKind::PolicyInteger
                | typed_trees::side_table::TypeKind::ConstInteger => {
                    let base = TypeId::new(row.data_first)?;
                    scalar_type_from_type_id(context, base)
                }
                typed_trees::side_table::TypeKind::Reference => {
                    let referent = TypeId::new(row.data_first)?;
                    scalar_type_from_type_id(context, referent)
                }
                _ => None,
            }
        }
    }
}

fn push_flattened_conjunction(prop: Proposition, out: &mut Vec<Proposition>) {
    match &prop {
        Proposition::Truth => {}
        Proposition::Conjunction(parts) => {
            for part in parts {
                push_flattened_conjunction(part.clone(), out);
            }
        }
        _ => out.push(prop),
    }
}

fn push_flattened_disjunction(prop: Proposition, out: &mut Vec<Proposition>) {
    match &prop {
        Proposition::Falsehood => {}
        Proposition::Disjunction(parts) => {
            for part in parts {
                push_flattened_disjunction(part.clone(), out);
            }
        }
        _ => out.push(prop),
    }
}

fn crash_guard_from_clauses(
    mut clauses: Vec<Proposition>,
    machine_id: MachineId,
) -> Checked<terminal_psi::CrashRouteGuard> {
    if clauses.is_empty() {
        return Ok(terminal_psi::CrashRouteGuard::Truth);
    }
    let prop = if clauses.len() == 1 {
        clauses.pop().unwrap()
    } else {
        let mut flat = Vec::new();
        for clause in clauses {
            push_flattened_conjunction(clause, &mut flat);
        }
        crate::canonical::conjunction(flat, machine_id)?
    };
    match prop {
        Proposition::Truth => Ok(terminal_psi::CrashRouteGuard::Truth),
        other => Ok(terminal_psi::CrashRouteGuard::Predicate(
            terminal_psi::CrashPredicateTerm::new(other),
        )),
    }
}

fn push_crash_route(
    routes: &mut Vec<terminal_psi::CrashRouteBucket>,
    cause: semantic_vocabulary::CrashCause,
    guard: terminal_psi::CrashRouteGuard,
) {
    if let Some(bucket) = routes.iter_mut().find(|bucket| bucket.cause == cause) {
        if !bucket.alternatives.contains(&guard) {
            bucket.alternatives.push(guard);
        }
    } else {
        routes.push(terminal_psi::CrashRouteBucket {
            cause,
            alternatives: vec![guard],
        });
    }
}

fn try_eval_compile_time_contract_call(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    call: &syntax_trees::expression::TableCallExpression,
) -> Option<Proposition> {
    let target_name = call.target.as_str(context.syntax);
    let callee_name = if !target_name.is_empty() {
        target_name.rsplit("::").next().unwrap_or(target_name)
    } else if call.callee.is_valid()
        && let ExpressionNode::Name { members, .. } =
            context.syntax.expressions.expression(call.callee)
    {
        context
            .syntax
            .expressions
            .identifier_path_members(*members)
            .last()?
            .as_str(context.syntax)
    } else {
        return None;
    };
    if callee_name == "is_fixed_width_integer" {
        let is_fixed_int = scope
            .self_scalar
            .as_ref()
            .is_some_and(|(_, scalar)| matches!(scalar, ScalarType::Integer(_)))
            || scope.spec_type_args.first().copied().is_some_and(|raw_ty| {
                TypeId::new(raw_ty).is_some_and(|type_id| {
                    matches!(
                        scalar_type_from_type_id(context, type_id),
                        Some(ScalarType::Integer(_))
                    )
                })
            });
        return Some(if is_fixed_int {
            Proposition::Truth
        } else {
            Proposition::Falsehood
        });
    }
    None
}

fn const_bindings_from_type_params(
    context: &SideTableContext<'_>,
    type_params: arena::HandleSpan<syntax_trees::item::TypeParameter>,
    spec_type_args: &[u32],
) -> Vec<(String, ScalarTerm, ScalarType)> {
    let mut bindings = Vec::new();
    let params = context.syntax.items.type_parameters(type_params);
    for (param, &raw_arg) in params.iter().zip(spec_type_args.iter()) {
        let Some(type_id) = TypeId::new(raw_arg) else {
            continue;
        };
        let Some(row) = context.typed.type_pool.row(type_id) else {
            continue;
        };
        if row.kind != typed_trees::side_table::TypeKind::ConstInteger {
            continue;
        }
        let Some(carrier_id) = TypeId::new(row.data_first) else {
            continue;
        };
        let Some(ScalarType::Integer(int_ty)) = scalar_type_from_type_id(context, carrier_id)
        else {
            continue;
        };
        let raw_bits = u64::from(row.data_second) | (u64::from(row.data_third) << 32);
        let value_big = if int_ty.sign() == IntegerSign::Signed {
            bignum::BigInt::from(raw_bits as i64)
        } else {
            bignum::BigInt::from(raw_bits)
        };
        if let Ok(term) = ScalarTerm::integer_literal(int_ty, value_big) {
            bindings.push((
                param.name.as_str(context.syntax).to_owned(),
                term,
                ScalarType::Integer(int_ty),
            ));
        }
    }
    bindings
}

fn scalar_term_from_prepared_const(
    const_val: prepared_source::side_table::PreparedConstValue,
    expected_scalar: Option<ScalarType>,
) -> Option<(ScalarTerm, ScalarType)> {
    match const_val {
        prepared_source::side_table::PreparedConstValue::Bool(value) => {
            Some((ScalarTerm::Boolean(value), ScalarType::Boolean))
        }
        prepared_source::side_table::PreparedConstValue::Uint(value) => {
            let int_ty = match expected_scalar {
                Some(ScalarType::Integer(ty)) => ty,
                _ => IntegerType::new(IntegerSign::Unsigned, 64).ok()?,
            };
            let term = ScalarTerm::integer_literal(int_ty, bignum::BigInt::from(value)).ok()?;
            Some((term, ScalarType::Integer(int_ty)))
        }
        prepared_source::side_table::PreparedConstValue::Int(value) => {
            let int_ty = match expected_scalar {
                Some(ScalarType::Integer(ty)) => ty,
                _ => IntegerType::new(IntegerSign::Signed, 64).ok()?,
            };
            let term = ScalarTerm::integer_literal(int_ty, bignum::BigInt::from(value)).ok()?;
            Some((term, ScalarType::Integer(int_ty)))
        }
        prepared_source::side_table::PreparedConstValue::FloatBits(bits) => {
            let format = match expected_scalar {
                Some(ScalarType::IeeeFloat(fmt)) => fmt,
                _ => IeeeFloatFormat::Binary64,
            };
            let ieee = match format {
                IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32(bits as u32),
                IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(bits),
            };
            Some((
                ScalarTerm::IeeeFloatLiteral(ieee),
                ScalarType::IeeeFloat(format),
            ))
        }
        _ => None,
    }
}

fn builtin_integer_bound_term(
    type_name: &str,
    bound_name: &str,
    expected_scalar: Option<ScalarType>,
) -> Option<(ScalarTerm, ScalarType)> {
    let (sign, bits, raw_val): (IntegerSign, u16, i128) = match (type_name, bound_name) {
        ("u8", "MIN") => (IntegerSign::Unsigned, 8, 0),
        ("u8", "MAX") => (IntegerSign::Unsigned, 8, u8::MAX as i128),
        ("u16", "MIN") => (IntegerSign::Unsigned, 16, 0),
        ("u16", "MAX") => (IntegerSign::Unsigned, 16, u16::MAX as i128),
        ("u32", "MIN") => (IntegerSign::Unsigned, 32, 0),
        ("u32", "MAX") => (IntegerSign::Unsigned, 32, u32::MAX as i128),
        ("u64", "MIN") => (IntegerSign::Unsigned, 64, 0),
        ("u64", "MAX") => (IntegerSign::Unsigned, 64, u64::MAX as i128),
        ("i8", "MIN") => (IntegerSign::Signed, 8, i8::MIN as i128),
        ("i8", "MAX") => (IntegerSign::Signed, 8, i8::MAX as i128),
        ("i16", "MIN") => (IntegerSign::Signed, 16, i16::MIN as i128),
        ("i16", "MAX") => (IntegerSign::Signed, 16, i16::MAX as i128),
        ("i32", "MIN") => (IntegerSign::Signed, 32, i32::MIN as i128),
        ("i32", "MAX") => (IntegerSign::Signed, 32, i32::MAX as i128),
        ("i64", "MIN") => (IntegerSign::Signed, 64, i64::MIN as i128),
        ("i64", "MAX") => (IntegerSign::Signed, 64, i64::MAX as i128),
        _ => return None,
    };
    let int_ty = match expected_scalar {
        Some(ScalarType::Integer(ty)) => ty,
        _ => IntegerType::new(sign, bits).ok()?,
    };
    let term = ScalarTerm::integer_literal(int_ty, bignum::BigInt::from(raw_val)).ok()?;
    Some((term, ScalarType::Integer(int_ty)))
}
