//! Stage 05 contract and invariant lowering (`requires`, `ensures`, `data ... requires`,
//! and domain membership predicate expansion) directly from frozen `SyntaxTrees` and
//! Stage 02â€“04 additive side-tables into canonical `semantic_vocabulary::Proposition`.

pub(crate) mod content;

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
use terminal_check_tables::{Checked, Construct};
use terminal_psi::ArrayExtent;
use typed_trees::side_table::{TypeId, TypeKind};

use super::context::SideTableContext;
use super::declarations::substitute_generic_param_type;
use crate::body::{Regions, Signature, StorageShape, ValueType};
use crate::{Unserved, refuse};

/// Read-only binding scope for lowering a `requires`, `ensures`, or `data ... requires` clause.
#[derive(Clone)]
struct ClauseScope<'a> {
    machine_id: MachineId,
    spec_type_args: &'a [u32],
    formal_names: Vec<String>,
    formal_types: Vec<ValueType>,
    formal_domains: Vec<Option<symbol_resolved_trees::side_table::SymbolId>>,
    formal_values: Vec<Option<ValueId>>,
    formal_places: Vec<Option<PlaceId>>,
    formal_is_borrowed: Vec<bool>,
    result_value: Option<(ValueId, ScalarType)>,
    result_policy: Option<crate::body::Policy>,
    result_place: Option<(PlaceId, StructuralTypeId)>,
    self_structural: Option<(
        PlaceId,
        Vec<CanonicalStructuralPathSegment>,
        StructuralTypeId,
    )>,
    self_data_definition: Option<&'a DataDefinition>,
    self_scalar: Option<(ScalarTerm, ScalarType)>,
    const_bindings: Vec<(String, ScalarTerm, ScalarType)>,
    composite_const_bindings: Vec<(String, prepared_source::side_table::ConstValueId)>,
    type_param_bindings: Vec<(symbol_resolved_trees::side_table::SymbolId, TypeId)>,
    active_case: Option<StructuralCaseId>,
    place_version: ContentPlaceVersion,
    conformance: Option<syntax_trees::item::ItemHandle>,
    is_state_signature: bool,
    is_boundary_ensures: bool,
    arg_substitutions: Vec<(String, ExpressionHandle, usize)>,
    parent_substitutions: SubstitutionFrames,
    inline_depth: u8,
}

/// Flat stack of saved argument-substitution frames, avoiding nested `Vec<Vec<...>>`
/// allocations when cloning `ClauseScope` across inline contract expansions.
#[derive(Clone, Default)]
struct SubstitutionFrames {
    entries: Vec<(String, ExpressionHandle, usize)>,
    frame_starts: Vec<u32>,
}

impl SubstitutionFrames {
    fn depth(&self) -> usize {
        self.frame_starts.len()
    }

    fn push_frame(&mut self, frame: &[(String, ExpressionHandle, usize)]) {
        let start = u32::try_from(self.entries.len()).expect("substitution frame pool fits in u32");
        self.frame_starts.push(start);
        self.entries.extend_from_slice(frame);
    }

    fn pop_to_depth(
        &mut self,
        target_depth: usize,
    ) -> Option<Vec<(String, ExpressionHandle, usize)>> {
        if self.frame_starts.len() <= target_depth {
            return None;
        }
        let target_start = self.frame_starts[target_depth] as usize;
        let target_end = self
            .frame_starts
            .get(target_depth + 1)
            .map_or(self.entries.len(), |&offset| offset as usize);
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
        let mut formal_names = Vec::with_capacity(signature.parameters.len());
        let mut formal_types = signature.parameters.clone();
        let mut formal_domains = Vec::with_capacity(signature.parameters.len());
        let mut result_policy_from_syntax = None;
        if let Some(state_node) = state {
            for (position, &param_handle) in context
                .syntax
                .items
                .state_parameters(state_node.parameters)
                .iter()
                .enumerate()
            {
                let param = context.syntax.items.state_parameter(param_handle);
                formal_names.push(param.name.as_str(context.syntax).to_owned());
                formal_domains
                    .push(context.semantic_domain_for_type_reference(param.type_reference));
                if let Some(ValueType::Scalar(_, qual)) = formal_types.get_mut(position)
                    && qual.policy.is_none()
                    && let Some(policy) = super::declarations::policy_for_type_reference_qualified(
                        context,
                        param.type_reference,
                    )
                {
                    qual.policy = Some(policy);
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

        let (result_value, result_policy, result_place) = if allow_result {
            match signature.result {
                Some(ValueType::Scalar(scalar_type, qualification)) => {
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
                Some(ValueType::Rigid(_)) | None => (None, None, None),
            }
        } else {
            (None, None, None)
        };

        Self {
            machine_id,
            spec_type_args,
            formal_names,
            formal_types,
            formal_domains,
            formal_values,
            formal_places,
            formal_is_borrowed,
            result_value,
            result_policy: result_policy.or(result_policy_from_syntax),
            result_place,
            self_structural: None,
            self_data_definition: None,
            self_scalar: None,
            const_bindings: Vec::new(),
            composite_const_bindings: Vec::new(),
            type_param_bindings: Vec::new(),
            active_case: None,
            place_version: ContentPlaceVersion::Current,
            conformance: None,
            is_state_signature: false,
            is_boundary_ensures: false,
            arg_substitutions: Vec::new(),
            parent_substitutions: SubstitutionFrames::default(),
            inline_depth: 0,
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
        scope.const_bindings = const_bindings_from_type_params(
            context,
            state_signature.type_parameters,
            spec_type_args,
        );
        for parameter in context
            .syntax
            .items
            .type_parameters(state_signature.type_parameters)
        {
            if matches!(parameter.kind, TypeParameterKind::Value { .. })
                && !is_theorem_type_parameter(context, parameter)
            {
                scope
                    .formal_names
                    .push(parameter.name.as_str(context.syntax).to_owned());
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
            formal_names: Vec::new(),
            formal_types: Vec::new(),
            formal_domains: Vec::new(),
            formal_values: Vec::new(),
            formal_places: Vec::new(),
            formal_is_borrowed: Vec::new(),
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
            active_case: None,
            place_version: ContentPlaceVersion::Current,
            conformance: None,
            is_state_signature: false,
            is_boundary_ensures: false,
            arg_substitutions: Vec::new(),
            parent_substitutions: SubstitutionFrames::default(),
            inline_depth: 0,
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
            formal_domains: Vec::new(),
            formal_values: Vec::new(),
            formal_places: Vec::new(),
            formal_is_borrowed: Vec::new(),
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
            active_case: None,
            place_version: ContentPlaceVersion::Current,
            conformance: None,
            is_state_signature: false,
            is_boundary_ensures: false,
            arg_substitutions: Vec::new(),
            parent_substitutions: SubstitutionFrames::default(),
            inline_depth: 0,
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

    fn push_arg_substitutions(&self, bindings: Vec<(String, ExpressionHandle)>) -> Option<Self> {
        if self.inline_depth >= 128 {
            return None;
        }
        let caller_depth = self.parent_substitutions.depth();
        let mut next = self.clone();
        next.parent_substitutions
            .push_frame(&self.arg_substitutions);
        next.arg_substitutions = bindings
            .into_iter()
            .map(|(param, expr)| (param, expr, caller_depth))
            .collect();
        next.inline_depth += 1;
        Some(next)
    }

    fn push_local_substitution(&self, name: String, expr: ExpressionHandle) -> Option<Self> {
        if self.inline_depth >= 128 {
            return None;
        }
        let current_depth = self.parent_substitutions.depth();
        let mut next = self.clone();
        next.parent_substitutions
            .push_frame(&self.arg_substitutions);
        next.arg_substitutions
            .retain(|(param, _, _)| param != &name);
        next.arg_substitutions.push((name, expr, current_depth));
        next.inline_depth += 1;
        Some(next)
    }

    fn resolve_arg_substitution(&self, name: &str) -> Option<(ExpressionHandle, Self)> {
        let (expr, eval_depth) = self
            .arg_substitutions
            .iter()
            .find_map(|(param, expr, depth)| (param == name).then_some((*expr, *depth)))?;
        let mut eval_scope = self.clone();
        if let Some(frame) = eval_scope.parent_substitutions.pop_to_depth(eval_depth) {
            eval_scope.arg_substitutions = frame;
        }
        Some((expr, eval_scope))
    }

    fn lookup_formal(&self, name: &str) -> Option<usize> {
        self.formal_names.iter().position(|entry| entry == name)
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
    spec_type_args: &[u32],
    machine_decl: &Machine,
    state: Option<&State>,
    signature: &mut Signature,
) -> Checked<()> {
    if machine_decl.is_public
        || machine_decl.boundary
        || !signature.ensures.is_empty()
        || !matches!(
            signature.result,
            Some(ValueType::Scalar(ScalarType::Boolean, _))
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
    let ensures_scope =
        ClauseScope::from_signature(context, machine_id, spec_type_args, state, signature, true);
    let Some((result_id, result_scalar)) = ensures_scope.result_value else {
        return Ok(());
    };
    let eq = crate::canonical::equal(
        ScalarTerm::value(result_id, result_scalar),
        ScalarTerm::Boolean(literal_value),
        machine_id,
    )?;
    signature.ensures =
        crate::canonical::clauses(vec![eq], crate::canonical::Repeated::Merge, machine_id)?;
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
    let stmts = context.syntax.items.statements(state_node.statements);
    if stmts.len() != 1 {
        return None;
    }
    let expr = match context.syntax.statements.statement(stmts[0]) {
        StatementNode::Expression(expr) => *expr,
        StatementNode::Call(call) if !call.discards_result => call.expression,
        StatementNode::Transition(transition)
            if matches!(transition.guard, TransitionGuardNode::Always)
                && matches!(transition.exit, TransitionExit::Ordinary) =>
        {
            match context
                .syntax
                .statements
                .transition_target(transition.target)
            {
                TransitionTargetNode::Value(expr) | TransitionTargetNode::Named(expr) => *expr,
                _ => return None,
            }
        }
        _ => return None,
    };
    if !expr.is_valid() {
        return None;
    }
    match context.syntax.expressions.expression(expr) {
        ExpressionNode::Boolean(literal_value) => Some(*literal_value),
        ExpressionNode::Call(_) => {
            let symbol = context.effective_expression_symbol(None, expr)?;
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
        if let Some(ValueType::Record(record, ..)) = requires_scope.formal_types.get(slot)
            && let Some(place) = requires_scope.formal_places.get(slot).copied().flatten()
        {
            bind_value_indices(context, requires_scope, place, *record, reference, requires)?;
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
    let invalid = || {
        refuse(
            scope.machine_id,
            Construct::Machine,
            Unserved::Contract("unresolved value index in signature"),
        )
    };
    let syntax = context.syntax;
    let definition = context.records.get(record).ok_or_else(invalid)?;
    for field in definition
        .erased
        .iter()
        .filter(|field| field.value_parameter.is_some())
    {
        if !reference.is_valid() {
            return Err(invalid());
        }
        let TypeReferenceNode::Generic { arguments, .. } =
            syntax.type_references.type_reference(reference)
        else {
            return Err(invalid());
        };
        let owner = context
            .type_reference_type(reference)
            .and_then(|ty| context.typed.type_pool.row(ty))
            .and_then(|row| context.item_for_symbol(row.data_first))
            .ok_or_else(invalid)?;
        let position = field.value_parameter.ok_or_else(invalid)?;
        if context
            .record_metadata_for(record)
            .and_then(|metadata| metadata.owner)
            .and_then(|symbol| context.item_for_symbol(symbol.raw()))
            != Some(owner)
            || context.value_parameter(record, position).is_none()
        {
            return Err(invalid());
        }
        let argument = *syntax
            .type_references
            .type_reference_handles(*arguments)
            .get(position)
            .ok_or_else(invalid)?;
        let ValueType::Scalar(scalar, ..) = field.value_type else {
            return Err(invalid());
        };
        let expected = match syntax.type_references.type_reference(argument) {
            TypeReferenceNode::Named(name) => {
                let slot = scope
                    .formal_names
                    .iter()
                    .position(|formal| formal == name.as_str(syntax))
                    .ok_or_else(invalid)?;
                if scope.formal_types.get(slot) != Some(&field.value_type) {
                    return Err(invalid());
                }
                ScalarTerm::value(
                    scope
                        .formal_values
                        .get(slot)
                        .copied()
                        .flatten()
                        .ok_or_else(invalid)?,
                    scalar,
                )
            }
            TypeReferenceNode::ConstExpression(handle) => {
                lower_scalar_term(context, scope, *handle, Some(scalar))?.0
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
            ScalarType::Boolean => ScalarTerm::BooleanField {
                version: ContentPlaceVersion::Current,
                root: place,
                path,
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
            let state_sig = context.syntax.items.state_signature(*signature);
            let is_unit_return = !state_sig.return_type.is_valid()
                || matches!(
                    context
                        .syntax
                        .type_references
                        .type_reference(state_sig.return_type),
                    syntax_trees::types::TypeReferenceNode::Unit
                );
            is_unit_return.then_some(*signature)
        }
        syntax_trees::types::TypeReferenceNode::Named(ident) => {
            let target_name = ident.as_str(context.syntax);
            let leaf = target_name.rsplit("::").next().unwrap_or(target_name);
            for item in context.syntax.root_items() {
                if let syntax_trees::item::Item::TypeAlias(alias) = item
                    && alias.name.as_str(context.syntax) == leaf
                {
                    let target = if alias.authored_expansion.is_valid() {
                        alias.authored_expansion
                    } else {
                        alias.expansion
                    };
                    return resolve_theorem_contract_signature(context, target);
                }
            }
            None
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
        let type_params: Vec<(usize, String, Option<StateSignatureHandle>)> = context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters)
            .iter()
            .enumerate()
            .filter_map(|(tp_index, type_param)| {
                let TypeParameterKind::Value { type_reference } = type_param.kind else {
                    return None;
                };
                let sig_handle = resolve_theorem_contract_signature(context, type_reference)?;
                Some((
                    tp_index,
                    type_param.name.as_str(context.syntax).to_owned(),
                    Some(sig_handle),
                ))
            })
            .collect();
        let mut proof_position: u32 = 0;
        for (tp_index, param_name, sig_handle_opt) in type_params {
            let Some(sig_handle) = sig_handle_opt else {
                continue;
            };
            let state_sig = context.syntax.items.state_signature(sig_handle);
            let param_handles: Vec<syntax_trees::item::StateParameterHandle> = context
                .syntax
                .items
                .state_parameters(state_sig.parameters)
                .to_vec();
            let mut parameters = Vec::with_capacity(param_handles.len());
            let mut value_decls = Vec::new();
            let mut data_subjects = Vec::new();
            for param_handle in param_handles {
                let param = context.syntax.items.state_parameter(param_handle);
                let Some(raw_ty) = context.type_reference_type(param.type_reference) else {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Contract("theorem contract parameter missing type"),
                    ));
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
                                refuse(
                                    machine_id,
                                    Construct::Machine,
                                    Unserved::Contract("theorem contract parameter count overflow"),
                                )
                            })?;
                        value_decls.push(terminal_psi::ValueDeclaration {
                            id: next_id,
                            scalar_type,
                            qualifications: semantic_vocabulary::ScalarQualificationSetId::default(
                            ),
                        });
                    }
                    ValueType::Record(structural_type, _, _) => {
                        let next_place = PlaceId::new((data_subjects.len() + 1) as u64)
                            .ok_or_else(|| {
                                refuse(
                                    machine_id,
                                    Construct::Machine,
                                    Unserved::Contract(
                                        "theorem contract sum subject count overflow",
                                    ),
                                )
                            })?;
                        data_subjects.push(terminal_psi::TheoremDataSubject {
                            place: next_place,
                            structural_type,
                        });
                    }
                    ValueType::Rigid(_) => {}
                }
                parameters.push(value_type);
            }
            let contract_sig = Signature {
                operational: crate::body::OperationalCeilings::default(),
                parameters,
                erased: Vec::new(),
                borrowed: Vec::new(),
                result: None,
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                termination_premises: Vec::new(),
                content_ensures: Vec::new(),
                requires: Vec::new(),
                ensures: Vec::new(),
                crashes: crate::body::CrashCeiling::Inferred,
                reaches: crate::body::Ceiling::Inferred,
                invokes: crate::body::Ceiling::Inferred,
                termination: crate::body::Termination::Silent,
                ranking: None,
            };
            let state_sig = context.syntax.items.state_signature(sig_handle);
            let contracts: Vec<CapabilityContract> = context
                .syntax
                .items
                .capability_contracts(state_sig.contracts)
                .to_vec();
            let requires_scope = ClauseScope::from_state_signature(
                context,
                machine_id,
                &spec_type_args,
                state_sig,
                &contract_sig,
                false,
            );
            let ensures_scope = ClauseScope::from_state_signature(
                context,
                machine_id,
                &spec_type_args,
                state_sig,
                &contract_sig,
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
                    _ => {}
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
            context
                .theorem_param_bindings
                .push((machine_id, tp_index, param_name, proof_position));
            proof_position = proof_position.saturating_add(1);
        }
    }
    Ok(())
}

pub(crate) fn lower_machine_contracts(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    conformance: Option<syntax_trees::item::ItemHandle>,
    spec_type_args: &[u32],
    machine_decl: &Machine,
    state: Option<&State>,
    signature: &mut Signature,
) -> Checked<()> {
    let enclosing_conf_type_params = enclosing_conformance_type_parameters(context, machine_decl);
    let has_type_params = super::declarations::needs_static_arguments(context, machine_decl)
        || enclosing_conf_type_params.is_some_and(|params| !params.is_empty());
    if has_type_params && spec_type_args.is_empty() {
        return Ok(());
    }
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
    let has_param_or_return_domains = state.is_some_and(|state_node| {
        context
            .syntax
            .items
            .state_parameters(state_node.parameters)
            .iter()
            .any(|&param_handle| {
                let param = context.syntax.items.state_parameter(param_handle);
                type_reference_has_non_policy_domain(context, param.type_reference)
            })
            || (state_node.return_type.is_valid()
                && type_reference_has_non_policy_domain(context, state_node.return_type))
    });
    let has_satisfies = !machine_decl.satisfies.is_empty() || enclosing_conf_type_params.is_some();
    if contracts.is_empty()
        && !has_param_or_return_domains
        && !has_satisfies
        && !indexed_signature(context, signature)
    {
        maybe_synthesize_pure_boolean_literal_ensures(
            context,
            machine_id,
            spec_type_args,
            machine_decl,
            state,
            signature,
        )?;
        return Ok(());
    }

    let mut requires_scope =
        ClauseScope::from_signature(context, machine_id, spec_type_args, state, signature, false);
    let mut ensures_scope =
        ClauseScope::from_signature(context, machine_id, spec_type_args, state, signature, true);
    requires_scope.conformance = conformance;
    ensures_scope.conformance = conformance;
    if state.is_some() {
        for type_param in context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters)
        {
            if matches!(type_param.kind, TypeParameterKind::Value { .. })
                && !is_theorem_type_parameter(context, type_param)
            {
                let name = type_param.name.as_str(context.syntax).to_owned();
                requires_scope.formal_names.push(name.clone());
                ensures_scope.formal_names.push(name);
            }
        }
    }
    ensures_scope.is_boundary_ensures =
        machine_decl.boundary || is_float_meaning_wrapper(context, machine_decl, state);
    if let Some(conf_params) = enclosing_conf_type_params {
        let conf_param_count = context.syntax.items.type_parameters(conf_params).len();
        let conf_args = &spec_type_args[..spec_type_args.len().min(conf_param_count)];
        let machine_args = spec_type_args.get(conf_param_count..).unwrap_or(&[]);
        let conf_const = const_bindings_from_type_params(context, conf_params, conf_args);
        let conf_composite =
            composite_const_bindings_from_type_params(context, conf_params, conf_args);
        let conf_types = type_param_bindings_from_type_params(context, conf_params, conf_args);
        requires_scope.const_bindings.extend(conf_const.clone());
        ensures_scope.const_bindings.extend(conf_const);
        requires_scope
            .composite_const_bindings
            .extend(conf_composite.clone());
        ensures_scope
            .composite_const_bindings
            .extend(conf_composite);
        requires_scope
            .type_param_bindings
            .extend(conf_types.clone());
        ensures_scope.type_param_bindings.extend(conf_types);
        let const_bindings =
            const_bindings_from_type_params(context, machine_decl.type_parameters, machine_args);
        let composite_bindings = composite_const_bindings_from_type_params(
            context,
            machine_decl.type_parameters,
            machine_args,
        );
        let type_param_bindings = type_param_bindings_from_type_params(
            context,
            machine_decl.type_parameters,
            machine_args,
        );
        requires_scope.const_bindings.extend(const_bindings.clone());
        ensures_scope.const_bindings.extend(const_bindings);
        requires_scope
            .composite_const_bindings
            .extend(composite_bindings.clone());
        ensures_scope
            .composite_const_bindings
            .extend(composite_bindings);
        requires_scope
            .type_param_bindings
            .extend(type_param_bindings.clone());
        ensures_scope
            .type_param_bindings
            .extend(type_param_bindings);
    } else {
        let effective_type_params = if machine_decl.type_parameters.is_empty()
            && !spec_type_args.is_empty()
        {
            let target_span = machine_decl.name.source_span();
            fn find_enclosing_type_params(
                syntax: &syntax_trees::SyntaxTrees,
                machine: &syntax_trees::item::Machine,
                target_span: source_text::SourceSpan,
            ) -> Option<arena::HandleSpan<syntax_trees::item::TypeParameter>> {
                for nested in machine.nested_machines.handles() {
                    if let Item::Machine(child) = syntax.items.item(nested) {
                        if child.name.source_span() == target_span {
                            return Some(machine.type_parameters);
                        }
                        if let Some(found) = find_enclosing_type_params(syntax, child, target_span)
                        {
                            return if !found.is_empty() {
                                Some(found)
                            } else {
                                Some(machine.type_parameters)
                            };
                        }
                    }
                }
                None
            }
            context
                .syntax
                .roots
                .items
                .iter()
                .find_map(|&root_handle| {
                    let Item::Machine(root_m) = context.syntax.items.item(root_handle) else {
                        return None;
                    };
                    if root_m.type_parameters.is_empty() {
                        return None;
                    }
                    find_enclosing_type_params(context.syntax, root_m, target_span)
                })
                .unwrap_or(machine_decl.type_parameters)
        } else {
            machine_decl.type_parameters
        };
        let const_bindings =
            const_bindings_from_type_params(context, effective_type_params, spec_type_args);
        let composite_bindings = composite_const_bindings_from_type_params(
            context,
            effective_type_params,
            spec_type_args,
        );
        let type_param_bindings =
            type_param_bindings_from_type_params(context, effective_type_params, spec_type_args);
        requires_scope.const_bindings.extend(const_bindings.clone());
        ensures_scope.const_bindings.extend(const_bindings);
        requires_scope
            .composite_const_bindings
            .extend(composite_bindings.clone());
        ensures_scope
            .composite_const_bindings
            .extend(composite_bindings);
        requires_scope
            .type_param_bindings
            .extend(type_param_bindings.clone());
        ensures_scope
            .type_param_bindings
            .extend(type_param_bindings);
    }

    let mut requires_clauses = Vec::new();
    let mut ensures_clauses = Vec::new();
    if indexed_signature(context, signature)
        && let Some(header) = state
    {
        bind_signature_indices(
            context,
            context
                .syntax
                .items
                .state_parameters(header.parameters)
                .iter()
                .map(|&handle| context.syntax.items.state_parameter(handle).type_reference),
            header.return_type,
            &requires_scope,
            &ensures_scope,
            &mut requires_clauses,
            &mut ensures_clauses,
        )?;
    }
    let mut authored_crash_routes: Vec<terminal_psi::CrashRouteBucket> = Vec::new();

    if let Some(state_node) = state {
        for (position, &param_handle) in context
            .syntax
            .items
            .state_parameters(state_node.parameters)
            .iter()
            .enumerate()
        {
            let param = context.syntax.items.state_parameter(param_handle);
            expand_formal_domain_predicates(
                context,
                &requires_scope,
                position,
                param.type_reference,
                &mut requires_clauses,
            )?;
        }
        if state_node.return_type.is_valid() {
            expand_result_domain_predicates(
                context,
                &ensures_scope,
                state_node.return_type,
                signature.result,
                &mut ensures_clauses,
            )?;
        }
    }

    let mut ensures_texts = Vec::new();
    if !machine_decl.satisfies.is_empty() {
        inherit_satisfies_trait_contracts(
            context,
            machine_id,
            machine_decl,
            &requires_scope,
            &ensures_scope,
            signature,
            &mut requires_clauses,
            &mut ensures_clauses,
            &mut ensures_texts,
            &mut authored_crash_routes,
        )?;
    }
    inherit_enclosing_conformance_trait_contracts(
        context,
        machine_id,
        conformance,
        machine_decl,
        &requires_scope,
        &ensures_scope,
        signature,
        &mut requires_clauses,
        &mut ensures_clauses,
        &mut ensures_texts,
        &mut authored_crash_routes,
    )?;

    let evidence_bindings: Vec<(String, String)> = if !spec_type_args.is_empty() {
        context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters)
            .iter()
            .zip(spec_type_args.iter())
            .filter_map(|(param, &raw_arg)| {
                let TypeParameterKind::Const { type_reference } = param.kind else {
                    return None;
                };
                let item_handle = context.service_implementation(raw_arg, type_reference)?;
                let Item::Conformance(conf) = context.syntax.items.item(item_handle) else {
                    return None;
                };
                let bound_name = conf.alias.as_ref()?.as_str(context.syntax).to_owned();
                Some((param.name.as_str(context.syntax).to_owned(), bound_name))
            })
            .collect()
    } else {
        Vec::new()
    };

    let mut requires_texts: Vec<Option<crate::ClauseText>> = vec![None; requires_clauses.len()];
    ensures_texts.resize(ensures_clauses.len(), None);

    for contract in contracts {
        let facts: Vec<ProofFact> = context.syntax.items.proof_facts(contract.facts).to_vec();
        match contract.kind {
            CapabilityContractKind::Requires => {
                for fact in facts {
                    let before = requires_clauses.len();
                    let rendered = clause_text_from_proof_fact(
                        context.syntax,
                        &requires_scope.formal_names,
                        &requires_scope.const_bindings,
                        &evidence_bindings,
                        false,
                        &fact,
                    );
                    lower_signature_fact(
                        context,
                        &requires_scope,
                        fact.clone(),
                        signature,
                        false,
                        &mut requires_clauses,
                    )?;
                    let mut rendered = rendered;
                    if matches!(&requires_clauses[before..], [Proposition::Falsehood])
                        && let Some(reason) =
                            array_equation_mismatch(context, &requires_scope, &fact)
                    {
                        rendered.pieces = vec![crate::Piece::Text(reason)];
                    }
                    requires_texts.resize(requires_clauses.len(), None);
                    for slot in &mut requires_texts[before..] {
                        *slot = Some(rendered.clone());
                    }
                }
            }
            CapabilityContractKind::Ensures => {
                for fact in facts {
                    let before = ensures_clauses.len();
                    let rendered = clause_text_from_proof_fact(
                        context.syntax,
                        &ensures_scope.formal_names,
                        &ensures_scope.const_bindings,
                        &evidence_bindings,
                        true,
                        &fact,
                    );
                    lower_signature_fact(
                        context,
                        &ensures_scope,
                        fact,
                        signature,
                        true,
                        &mut ensures_clauses,
                    )?;
                    ensures_texts.resize(ensures_clauses.len(), None);
                    for slot in &mut ensures_texts[before..] {
                        *slot = Some(rendered.clone());
                    }
                }
            }
            CapabilityContractKind::Crashes {
                cause, modality, ..
            } => {
                if modality == language_core::OperationalModality::Must {
                    signature.operational.must_crash = true;
                } else if facts.is_empty()
                    && !machine_decl.is_public
                    && !machine_decl.boundary
                    && can_narrow_generic_callback_crash(context, &requires_scope, state, cause)
                {
                    continue;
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
            CapabilityContractKind::EnsuresForResultCase { result_case } => {
                lower_ensures_for_result_case(
                    context,
                    machine_id,
                    &ensures_scope,
                    result_case,
                    facts,
                    &mut ensures_clauses,
                )?;
                ensures_texts.resize(ensures_clauses.len(), None);
            }
        }
    }

    if !authored_crash_routes.is_empty() {
        authored_crash_routes.sort_by_key(|bucket| bucket.cause);
        signature.crashes = crate::body::CrashCeiling::Authored(authored_crash_routes);
    }

    let mut aligned_requires_texts = Vec::new();
    if !requires_clauses.is_empty() {
        let authored_requires = requires_clauses.clone();
        signature.requires = crate::canonical::clauses(
            requires_clauses,
            crate::canonical::Repeated::Merge,
            machine_id,
        )?;
        if requires_texts.iter().any(Option::is_some) {
            aligned_requires_texts = signature
                .requires
                .iter()
                .enumerate()
                .map(|(index, clause)| {
                    authored_requires
                        .iter()
                        .enumerate()
                        .find_map(|(pos, candidate)| {
                            (candidate == clause)
                                .then(|| requires_texts.get(pos).and_then(Option::clone))
                                .flatten()
                        })
                        .unwrap_or_else(|| crate::ClauseText {
                            pieces: vec![crate::Piece::Text(format!("clause {}", index + 1))],
                            source: None,
                        })
                })
                .collect();
        }
    }
    let mut aligned_ensures_texts = Vec::new();
    if !ensures_clauses.is_empty() {
        let authored_ensures = ensures_clauses.clone();
        signature.ensures = crate::canonical::clauses(
            ensures_clauses,
            crate::canonical::Repeated::Merge,
            machine_id,
        )?;
        if ensures_texts.iter().any(Option::is_some) {
            aligned_ensures_texts = signature
                .ensures
                .iter()
                .enumerate()
                .map(|(index, clause)| {
                    authored_ensures
                        .iter()
                        .enumerate()
                        .find_map(|(pos, candidate)| {
                            (candidate == clause)
                                .then(|| ensures_texts.get(pos).and_then(Option::clone))
                                .flatten()
                        })
                        .unwrap_or_else(|| crate::ClauseText {
                            pieces: vec![crate::Piece::Text(format!("clause {}", index + 1))],
                            source: None,
                        })
                })
                .collect();
        }
    } else {
        maybe_synthesize_pure_boolean_literal_ensures(
            context,
            machine_id,
            spec_type_args,
            machine_decl,
            state,
            signature,
        )?;
    }
    if !aligned_requires_texts.is_empty() || !aligned_ensures_texts.is_empty() {
        context.set_machine_contract_texts(
            machine_id,
            aligned_requires_texts,
            aligned_ensures_texts,
        );
    }
    Ok(())
}

pub(crate) fn format_scalar_carrier_name(scalar_type: ScalarType) -> String {
    match scalar_type {
        ScalarType::Boolean => "bool".to_owned(),
        ScalarType::Integer(int_type) => {
            let prefix = match int_type.sign() {
                IntegerSign::Signed => "i",
                IntegerSign::Unsigned => "u",
            };
            match int_type.carrier() {
                semantic_vocabulary::IntegerCarrier::Address => "address".to_owned(),
                semantic_vocabulary::IntegerCarrier::Fixed
                | semantic_vocabulary::IntegerCarrier::Unbounded => match int_type.bits() {
                    Some(bits) => format!("{prefix}{bits}"),
                    None => prefix.to_owned(),
                },
            }
        }
        ScalarType::IeeeFloat(format) => match format {
            semantic_vocabulary::IeeeFloatFormat::Binary32 => "f32".to_owned(),
            semantic_vocabulary::IeeeFloatFormat::Binary64 => "f64".to_owned(),
        },
        ScalarType::Callable(_) => "callable".to_owned(),
    }
}

pub(crate) fn format_domain_membership_statement(
    context: &SideTableContext<'_>,
    domain_def: Option<&DomainDefinition>,
    carrier_label: Option<&str>,
    fallback_name: &str,
    const_arguments: &[String],
) -> String {
    let syntax = context.syntax;
    let Some(definition) = domain_def else {
        return format!("domain `{fallback_name}`");
    };
    // Follow the same single membership expansion as the proof. Stop at
    // conjunctions and applied domains rather than guessing a failing branch.
    let mut definition = definition;
    let mut seen = Vec::new();
    while const_arguments.is_empty()
        && definition.type_parameters.is_empty()
        && let [ProofFact::Membership(member)] = syntax.items.proof_facts(definition.facts)
        && member.domain_arguments.is_empty()
        && !seen.contains(&definition.name.source_span())
        && let Some(parent) = resolve_membership_domain(
            context,
            syntax.items.identifier_path_members(member.domain),
            member.value,
            None,
        )
    {
        seen.push(definition.name.source_span());
        definition = parent;
    }
    let domain_name = definition.name.as_str(syntax);
    let qualified_name = match carrier_label {
        Some(carrier)
            if matches!(
                syntax
                    .type_references
                    .type_reference(definition.target_type),
                syntax_trees::types::TypeReferenceNode::FixedArray { .. }
            ) =>
        {
            format!(
                "{carrier}::{}",
                domain_name.rsplit("::").next().unwrap_or(domain_name)
            )
        }
        Some(carrier) if !domain_name.contains("::") => format!("{carrier}::{domain_name}"),
        _ => domain_name.to_owned(),
    };
    let facts = syntax.items.proof_facts(definition.facts);
    if facts.is_empty() {
        return format!("domain `{qualified_name}`");
    }
    let const_param_names: Vec<String> = syntax
        .items
        .type_parameters(definition.type_parameters)
        .iter()
        .map(|param| param.name.as_str(syntax).to_owned())
        .collect();
    let rendered_facts: Vec<String> = facts
        .iter()
        .map(|fact| {
            let clause_text =
                clause_text_from_proof_fact(syntax, &const_param_names, &[], &[], false, fact);
            let mut rendered = String::new();
            for piece in &clause_text.pieces {
                match piece {
                    crate::Piece::Text(text) => rendered.push_str(text),
                    crate::Piece::Formal(position) => {
                        if let Some(arg) = const_arguments.get(*position) {
                            rendered.push_str(arg);
                        } else if let Some(param_name) = const_param_names.get(*position) {
                            rendered.push_str(param_name);
                        }
                    }
                }
            }
            rendered
        })
        .collect();
    format!(
        "domain `{qualified_name}` requires `{}`",
        rendered_facts.join(", ")
    )
}

fn clause_text_from_proof_fact(
    syntax: &syntax_trees::SyntaxTrees,
    formal_names: &[String],
    const_bindings: &[(String, ScalarTerm, ScalarType)],
    evidence_bindings: &[(String, String)],
    is_ensures: bool,
    fact: &ProofFact,
) -> crate::ClauseText {
    let mut out = crate::ClauseText::default();
    match fact {
        ProofFact::Expression(handle) => {
            out.source = crate::SourceOrigin::of(syntax.expressions.source_span(*handle)).span();
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                *handle,
                &mut out,
            );
        }
        ProofFact::Membership(membership) => {
            out.source =
                crate::SourceOrigin::of(syntax.expressions.source_span(membership.value)).span();
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                membership.value,
                &mut out,
            );
            out.push_text(" in ");
            let parts = syntax.items.identifier_path_members(membership.domain);
            for (index, part) in parts.iter().enumerate() {
                if index != 0 {
                    out.push_text("::");
                }
                out.push_text(part.as_str(syntax));
            }
        }
    }
    out
}

fn write_clause_text_from_syntax(
    syntax: &syntax_trees::SyntaxTrees,
    formal_names: &[String],
    const_bindings: &[(String, ScalarTerm, ScalarType)],
    evidence_bindings: &[(String, String)],
    is_ensures: bool,
    handle: syntax_trees::expression::ExpressionHandle,
    out: &mut crate::ClauseText,
) {
    use syntax_trees::expression::ExpressionNode;
    if !handle.is_valid() {
        return;
    }
    match syntax.expressions.expression(handle) {
        ExpressionNode::Name {
            members,
            application,
        } if application.is_none() => {
            let parts = syntax.expressions.identifier_path_members(*members);
            if let [single] = parts {
                let name = single.as_str(syntax);
                if !(is_ensures && name == "result")
                    && let Some(position) = formal_names.iter().position(|formal| formal == name)
                {
                    out.pieces.push(crate::Piece::Formal(position));
                    return;
                }
                if let Some((_, term, _)) = const_bindings.iter().find(|(n, _, _)| n == name) {
                    match term {
                        ScalarTerm::Integer {
                            value: IntegerValue::Unsigned(v),
                            ..
                        } => {
                            out.push_text(&v.to_string());
                            return;
                        }
                        ScalarTerm::Integer {
                            value: IntegerValue::Signed(v),
                            ..
                        } => {
                            out.push_text(&v.to_string());
                            return;
                        }
                        ScalarTerm::Boolean(b) => {
                            out.push_text(if *b { "true" } else { "false" });
                            return;
                        }
                        _ => {}
                    }
                }
                if let Some((_, bound)) = evidence_bindings.iter().find(|(param, _)| param == name)
                {
                    out.push_text(bound);
                    return;
                }
            }
            if parts.len() == 2
                && let Some((_, bound)) = evidence_bindings
                    .iter()
                    .find(|(param, _)| param == parts[0].as_str(syntax))
            {
                out.push_text(bound);
                out.push_text(".");
                out.push_text(parts[1].as_str(syntax));
                return;
            }
            out.push_text(&syntax.expressions.expression(handle).display_name(syntax));
        }
        ExpressionNode::Binary(binary) => {
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                binary.left,
                out,
            );
            out.push_text(" ");
            out.push_text(binary.operator.display_name());
            out.push_text(binary.policy.operator_suffix());
            out.push_text(" ");
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                binary.right,
                out,
            );
        }
        ExpressionNode::Unary(unary) => {
            out.push_text(unary.operator.display_name());
            let grouped = matches!(
                syntax.expressions.expression(unary.operand),
                ExpressionNode::Binary(_)
            );
            if grouped {
                out.push_text("(");
            }
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                unary.operand,
                out,
            );
            if grouped {
                out.push_text(")");
            }
        }
        ExpressionNode::Member(member) => {
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                member.receiver,
                out,
            );
            out.push_text(".");
            match member.position {
                Some(position) => out.push_text(&position.to_string()),
                None => out.push_text(member.member.as_str(syntax)),
            }
        }
        ExpressionNode::Indexed(indexed) => {
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                indexed.collection,
                out,
            );
            out.push_text("[");
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                indexed.index,
                out,
            );
            out.push_text("]");
        }
        ExpressionNode::Range(range) => {
            let separator = if range.end_inclusive { "..=" } else { ".." };
            if range.start.is_valid() {
                write_clause_text_from_syntax(
                    syntax,
                    formal_names,
                    const_bindings,
                    evidence_bindings,
                    is_ensures,
                    range.start,
                    out,
                );
            }
            out.push_text(separator);
            if range.end.is_valid() {
                write_clause_text_from_syntax(
                    syntax,
                    formal_names,
                    const_bindings,
                    evidence_bindings,
                    is_ensures,
                    range.end,
                    out,
                );
            }
        }
        ExpressionNode::Borrow(borrow) => {
            out.push_text(borrow.access.borrow_prefix());
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                borrow.target,
                out,
            );
        }
        ExpressionNode::Cast(cast) => {
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                cast.value,
                out,
            );
            out.push_text(" as ");
            let parts = syntax
                .expressions
                .identifier_path_members(cast.target_label);
            for (index, part) in parts.iter().enumerate() {
                if index != 0 {
                    out.push_text("::");
                }
                out.push_text(part.as_str(syntax));
            }
        }
        ExpressionNode::Membership(membership) => {
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                membership.value,
                out,
            );
            out.push_text(" in ");
            let parts = syntax
                .expressions
                .identifier_path_members(membership.domain);
            for (index, part) in parts.iter().enumerate() {
                if index != 0 {
                    out.push_text("::");
                }
                out.push_text(part.as_str(syntax));
            }
        }
        ExpressionNode::Call(call) => {
            if call.receiver.is_valid() {
                let bound_receiver = match syntax.expressions.expression(call.receiver) {
                    ExpressionNode::Name {
                        members,
                        application,
                    } if application.is_none() => {
                        let parts = syntax.expressions.identifier_path_members(*members);
                        if let [single] = parts {
                            let name = single.as_str(syntax);
                            evidence_bindings
                                .iter()
                                .find(|(param, _)| param == name)
                                .map(|(_, bound)| bound.as_str())
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(bound) = bound_receiver {
                    out.push_text(bound);
                    out.push_text(".");
                } else {
                    write_clause_text_from_syntax(
                        syntax,
                        formal_names,
                        const_bindings,
                        evidence_bindings,
                        is_ensures,
                        call.receiver,
                        out,
                    );
                    out.push_text(if call.target_is_static { "::" } else { "." });
                }
            }
            out.push_text(call.target.as_str(syntax));
            out.push_text("(");
            let args = syntax.expressions.expression_handles(call.arguments);
            for (index, &arg) in args.iter().enumerate() {
                if index != 0 {
                    out.push_text(", ");
                }
                write_clause_text_from_syntax(
                    syntax,
                    formal_names,
                    const_bindings,
                    evidence_bindings,
                    is_ensures,
                    arg,
                    out,
                );
            }
            out.push_text(")");
        }
        _ => {
            out.push_text(&syntax.expressions.expression(handle).display_name(syntax));
        }
    }
}

/// Lowers `requires` and `ensures` clauses on a callable `StateSignature` into `signature`.
/// Returns each canonical requirement's zero-based authored clause, if any.
/// A single requires clause can contribute multiple independent proof obligations.
pub(crate) fn lower_state_signature_contracts(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    spec_type_args: &[u32],
    state_sig_handle: StateSignatureHandle,
    signature: &mut Signature,
) -> Checked<Vec<Option<usize>>> {
    let state_sig = context.syntax.items.state_signature(state_sig_handle);
    let contracts: Vec<CapabilityContract> = context
        .syntax
        .items
        .capability_contracts(state_sig.contracts)
        .to_vec();
    let param_handles: Vec<syntax_trees::item::StateParameterHandle> = context
        .syntax
        .items
        .state_parameters(state_sig.parameters)
        .to_vec();
    let has_domain_predicates = param_handles.iter().any(|&handle| {
        let param = context.syntax.items.state_parameter(handle);
        type_reference_has_non_policy_domain(context, param.type_reference)
    }) || (state_sig.return_type.is_valid()
        && type_reference_has_non_policy_domain(context, state_sig.return_type));
    if contracts.is_empty() && !indexed_signature(context, signature) && !has_domain_predicates {
        return Ok(Vec::new());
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
    if indexed_signature(context, signature) {
        bind_signature_indices(
            context,
            context
                .syntax
                .items
                .state_parameters(state_sig.parameters)
                .iter()
                .map(|&handle| context.syntax.items.state_parameter(handle).type_reference),
            state_sig.return_type,
            &requires_scope,
            &ensures_scope,
            &mut requires_clauses,
            &mut ensures_clauses,
        )?;
    }
    let mut authored_crash_routes: Vec<terminal_psi::CrashRouteBucket> = Vec::new();
    for (position, &param_handle) in param_handles.iter().enumerate() {
        let param = context.syntax.items.state_parameter(param_handle);
        expand_formal_domain_predicates(
            context,
            &requires_scope,
            position,
            param.type_reference,
            &mut requires_clauses,
        )?;
    }
    if state_sig.return_type.is_valid() {
        expand_result_domain_predicates(
            context,
            &ensures_scope,
            state_sig.return_type,
            signature.result,
            &mut ensures_clauses,
        )?;
    }
    let mut origins = vec![None; requires_clauses.len()];
    let mut authored = 0;
    for contract in contracts {
        let facts: Vec<ProofFact> = context.syntax.items.proof_facts(contract.facts).to_vec();
        match contract.kind {
            CapabilityContractKind::Requires => {
                for fact in facts {
                    lower_signature_fact(
                        context,
                        &requires_scope,
                        fact,
                        signature,
                        false,
                        &mut requires_clauses,
                    )?;
                }
                origins.resize(requires_clauses.len(), Some(authored));
                authored += 1;
            }
            CapabilityContractKind::Ensures => {
                for fact in facts {
                    lower_signature_fact(
                        context,
                        &ensures_scope,
                        fact,
                        signature,
                        true,
                        &mut ensures_clauses,
                    )?;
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
            CapabilityContractKind::EnsuresForResultCase { result_case } => {
                lower_ensures_for_result_case(
                    context,
                    machine_id,
                    &ensures_scope,
                    result_case,
                    facts,
                    &mut ensures_clauses,
                )?;
            }
        }
    }
    if !authored_crash_routes.is_empty() {
        authored_crash_routes.sort_by_key(|bucket| bucket.cause);
        signature.crashes = crate::body::CrashCeiling::Authored(authored_crash_routes);
    }
    if !requires_clauses.is_empty() {
        (signature.requires, origins) = crate::canonical::associated_clauses(
            requires_clauses.into_iter().zip(origins).collect(),
            crate::canonical::Repeated::Merge,
            machine_id,
        )?
        .into_iter()
        .unzip();
    }
    if !ensures_clauses.is_empty() {
        signature.ensures = crate::canonical::clauses(
            ensures_clauses,
            crate::canonical::Repeated::Merge,
            machine_id,
        )?;
    }
    Ok(origins)
}

pub(super) fn format_type_reference_name(
    syntax: &syntax_trees::SyntaxTrees,
    handle: syntax_trees::types::TypeReferenceHandle,
) -> Option<String> {
    use syntax_trees::types::TypeReferenceNode;
    if !handle.is_valid() {
        return None;
    }
    match syntax.type_references.type_reference(handle) {
        TypeReferenceNode::Named(ident) => Some(ident.as_str(syntax).to_owned()),
        TypeReferenceNode::Generic { base_name, .. } => Some(base_name.as_str(syntax).to_owned()),
        TypeReferenceNode::StaticSelection(path) | TypeReferenceNode::ConstructorCarrier(path) => {
            let parts: Vec<&str> = path
                .path
                .iter()
                .map(|segment| segment.as_str(syntax))
                .collect();
            (!parts.is_empty()).then(|| parts.join("::"))
        }
        TypeReferenceNode::Constrained { base_type, .. } => {
            format_type_reference_name(syntax, *base_type)
        }
        TypeReferenceNode::Reference {
            referee, access, ..
        } => {
            let inner = format_type_reference_name(syntax, *referee)?;
            let prefix = match access {
                language_core::ReferenceAccess::Shared => "@",
                language_core::ReferenceAccess::Mutable => "@mutable ",
                language_core::ReferenceAccess::WriteOnly => "@out ",
            };
            Some(format!("{prefix}{inner}"))
        }
        TypeReferenceNode::Slice { element_type } => {
            let inner = format_type_reference_name(syntax, *element_type)?;
            Some(format!("[{inner}]"))
        }
        TypeReferenceNode::FixedArray { element_type, .. } => {
            let inner = format_type_reference_name(syntax, *element_type)?;
            Some(format!("[{inner}]"))
        }
        _ => None,
    }
}

pub(super) fn format_domain_qualified_name(
    syntax: &syntax_trees::SyntaxTrees,
    definition: &DomainDefinition,
) -> String {
    let domain_name = definition.name.as_str(syntax);
    if domain_name.contains("::") {
        return domain_name.to_owned();
    }
    match format_type_reference_name(syntax, definition.target_type) {
        Some(carrier) if !carrier.is_empty() => format!("{carrier}::{domain_name}"),
        _ => domain_name.to_owned(),
    }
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

/// Publish the complete carrier predicate independently of the issuer list.
/// The declaration uses the same canonical self slot as a cast or entry check.
pub(super) fn domain_predicate(
    context: &SideTableContext<'_>,
    machine: MachineId,
    definition: &DomainDefinition,
    carrier: ValueType,
) -> Checked<Proposition> {
    let clauses = match carrier {
        ValueType::Scalar(scalar, _) => {
            let scope = ClauseScope::for_domain_entry(machine, &[], scalar, Vec::new());
            let mut clauses = Vec::new();
            lower_qualified_facts(context, &scope, definition, Some(carrier), &mut clauses)?;
            clauses
        }
        ValueType::Record(record, ..) => {
            let scope = ClauseScope::for_data_record(machine, &[], record);
            let mut clauses = Vec::new();
            lower_qualified_facts(context, &scope, definition, Some(carrier), &mut clauses)?;
            clauses
        }
        _ => return Err(super::access::unsupported(machine)),
    };
    crate::canonical::conjunction(clauses, machine)
}

/// Lowers `data Name requires ...` standing invariants into `RecordType.requires`.
/// In a kernel family law the first values are exactly the integer indices.
/// Payload references in an induction step project the matched case of self.
pub(super) fn indexed_clauses(
    context: &SideTableContext<'_>,
    machine: MachineId,
    indices: &[crate::read::families::FamilyValue],
    case: Option<&crate::read::families::FamilyCase>,
    data: Option<(StructuralTypeId, &DataDefinition)>,
    operation: Option<(&Machine, &State)>,
) -> Checked<Vec<Proposition>> {
    let mut scope = ClauseScope::for_data_record(
        machine,
        &[],
        data.map_or_else(
            || StructuralTypeId::new(1).expect("one"),
            |(record, _)| record,
        ),
    );
    if data.is_none() {
        scope.self_structural = None;
    }
    let invalid = || {
        refuse(
            machine,
            Construct::Machine,
            Unserved::Contract("unsupported indexed clause"),
        )
    };
    for (position, index) in indices.iter().enumerate() {
        let ty = ScalarType::Integer(index.integer().ok_or_else(invalid)?);
        let value = ValueId::new(position as u64 + 1).ok_or_else(invalid)?;
        scope
            .const_bindings
            .push((index.name.clone(), ScalarTerm::value(value, ty), ty));
    }
    if let Some(case) = case {
        for field in &case.payload {
            let ty = ScalarType::Integer(field.integer().ok_or_else(invalid)?);
            let path = vec![
                CanonicalStructuralPathSegment::Case(case.case),
                CanonicalStructuralPathSegment::Field(field.field.ok_or_else(invalid)?),
            ];
            scope.const_bindings.push((
                field.name.clone(),
                scalar_field_term(
                    ContentPlaceVersion::Current,
                    PlaceId::new(1).expect("self"),
                    path,
                    ty,
                ),
                ty,
            ));
        }
    }
    let mut result = Vec::new();
    if let Some((_, definition)) = data {
        scope.self_data_definition = Some(definition);
        for fact in context.syntax.items.proof_facts(definition.requires_facts) {
            lower_proof_fact(context, &scope, fact.clone(), &mut result)?;
        }
    }
    if let Some((decl, state)) = operation {
        for contract in context
            .syntax
            .items
            .capability_contracts(decl.contracts)
            .iter()
            .chain(context.syntax.items.capability_contracts(state.contracts))
        {
            if matches!(contract.kind, CapabilityContractKind::Requires) {
                for fact in context.syntax.items.proof_facts(contract.facts) {
                    lower_proof_fact(context, &scope, fact.clone(), &mut result)?;
                }
            } else if case.is_some() {
                return Err(invalid());
            }
        }
    }
    Ok(result)
}

/// Lowers `requires` clauses of a generic machine over its rigid `const` width
/// parameters (ignoring clauses that reference runtime parameters, since runtime
/// inputs cannot prove their own width positive).
pub(crate) fn lower_generic_width_requires(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    width_param_names: &[String],
    signature: &Signature,
    requires_facts: &[ProofFact],
) -> Vec<Proposition> {
    let formal_values = signature.formal_values();
    let formal_count = width_param_names.len();
    let scope = ClauseScope {
        machine_id,
        spec_type_args: &[],
        formal_names: width_param_names.to_vec(),
        formal_types: signature.parameters[..formal_count].to_vec(),
        formal_domains: vec![None; formal_count],
        formal_values: formal_values[..formal_count].to_vec(),
        formal_places: vec![None; formal_count],
        formal_is_borrowed: vec![false; formal_count],
        result_value: None,
        result_policy: None,
        result_place: None,
        self_structural: None,
        self_data_definition: None,
        self_scalar: None,
        const_bindings: Vec::new(),
        composite_const_bindings: Vec::new(),
        type_param_bindings: Vec::new(),
        active_case: None,
        place_version: ContentPlaceVersion::Entry,
        conformance: None,
        is_state_signature: false,
        is_boundary_ensures: false,
        arg_substitutions: Vec::new(),
        parent_substitutions: SubstitutionFrames::default(),
        inline_depth: 0,
    };

    fn collect_conjuncts(
        syntax: &syntax_trees::SyntaxTrees,
        expr: syntax_trees::expression::ExpressionHandle,
        out: &mut Vec<ProofFact>,
    ) {
        if let syntax_trees::expression::ExpressionNode::Binary(binary) =
            syntax.expressions.expression(expr)
            && binary.operator == syntax_trees::expression::BinaryOperator::And
        {
            collect_conjuncts(syntax, binary.left, out);
            collect_conjuncts(syntax, binary.right, out);
            return;
        }
        out.push(ProofFact::Expression(expr));
    }

    let mut facts = Vec::new();
    for fact in requires_facts {
        match fact {
            ProofFact::Expression(expr) => collect_conjuncts(context.syntax, *expr, &mut facts),
            other => facts.push(other.clone()),
        }
    }

    let mut lowered = Vec::new();
    for fact in facts {
        let mut clause_out = Vec::new();
        if lower_proof_fact(context, &scope, fact, &mut clause_out).is_ok() {
            lowered.extend(clause_out);
        }
    }
    lowered
}

pub(crate) fn lower_data_requires(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    record_id: StructuralTypeId,
    definition: &DataDefinition,
    spec_type_args: &[u32],
) -> Checked<Vec<Proposition>> {
    if !definition.type_parameters.is_empty() && spec_type_args.is_empty() {
        return Ok(Vec::new());
    }
    let facts: Vec<ProofFact> = context
        .syntax
        .items
        .proof_facts(definition.requires_facts)
        .to_vec();
    let mut scope = ClauseScope::for_data_record(machine_id, spec_type_args, record_id);
    scope.self_data_definition = Some(definition);
    scope.const_bindings.extend(const_bindings_from_type_params(
        context,
        definition.type_parameters,
        spec_type_args,
    ));
    scope
        .type_param_bindings
        .extend(type_param_bindings_from_type_params(
            context,
            definition.type_parameters,
            spec_type_args,
        ));
    let mut lowered = Vec::new();
    for fact in facts {
        match fact {
            ProofFact::Expression(expression_handle) => {
                lowered.push(lower_proposition(context, &scope, expression_handle)?);
            }
            ProofFact::Membership(membership) => {
                lower_membership_fact_into(context, &scope, membership, &mut lowered)?;
            }
        }
    }
    lower_data_field_domain_constraints(
        context,
        &scope,
        machine_id,
        record_id,
        definition,
        &mut lowered,
    )?;
    if lowered.is_empty() {
        Ok(Vec::new())
    } else {
        crate::canonical::clauses(lowered, crate::canonical::Repeated::Merge, machine_id)
    }
}

fn lower_data_field_domain_constraints(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    machine_id: MachineId,
    record_id: StructuralTypeId,
    definition: &DataDefinition,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    let Some(record) = context.records.get(record_id) else {
        return Ok(());
    };
    let root_place = PlaceId::new(1).expect("self place id");
    let members = context.syntax.items.data_members(definition.members);
    match &record.shape {
        StorageShape::Record(record_fields) => {
            let mut field_ordinal = 0usize;
            for member in members {
                let syntax_trees::item::DataMember::Field(field) = member else {
                    continue;
                };
                if field.relevance == language_core::BindingRelevance::Erased {
                    continue;
                }
                let Some(record_field) = record_fields.get(field_ordinal) else {
                    break;
                };
                field_ordinal += 1;
                let path = vec![CanonicalStructuralPathSegment::Field(record_field.id)];
                expand_type_ref_domain_constraints(
                    context,
                    scope,
                    root_place,
                    &path,
                    record_field.value_type,
                    field.type_reference,
                    out,
                )?;
            }
        }
        StorageShape::Sum(cases) => {
            let mut case_ordinal = 0usize;
            for member in members {
                let syntax_trees::item::DataMember::Variant(variant) = member else {
                    continue;
                };
                let Some(case_type) = cases.get(case_ordinal) else {
                    break;
                };
                let current_case_ordinal = case_ordinal;
                case_ordinal += 1;
                let mut owed = Vec::new();
                let mut payload_ordinal = 0usize;
                for payload_field in context.syntax.items.data_payload_fields(variant.payload) {
                    if payload_field.relevance == language_core::BindingRelevance::Erased {
                        continue;
                    }
                    let Some(record_field) = case_type.fields.get(payload_ordinal) else {
                        break;
                    };
                    payload_ordinal += 1;
                    let path = vec![
                        CanonicalStructuralPathSegment::Case(case_type.id),
                        CanonicalStructuralPathSegment::Field(record_field.id),
                    ];
                    expand_type_ref_domain_constraints(
                        context,
                        scope,
                        root_place,
                        &path,
                        record_field.value_type,
                        payload_field.type_reference,
                        &mut owed,
                    )?;
                }
                if owed.is_empty() {
                    continue;
                }
                let in_case = |case_id| Proposition::StructuralCaseMembership {
                    subject: semantic_vocabulary::StructuralCaseSubject::new(
                        root_place,
                        Vec::new(),
                    ),
                    case: case_id,
                };
                owed.push(in_case(case_type.id));
                let mut disjuncts = Vec::with_capacity(cases.len());
                disjuncts.push(crate::canonical::conjunction(owed, machine_id)?);
                for (other_ordinal, other_case) in cases.iter().enumerate() {
                    if other_ordinal != current_case_ordinal {
                        disjuncts.push(in_case(other_case.id));
                    }
                }
                out.push(if disjuncts.len() == 1 {
                    disjuncts.remove(0)
                } else {
                    Proposition::Disjunction(crate::canonical::clauses(
                        disjuncts,
                        crate::canonical::Repeated::Refuse,
                        machine_id,
                    )?)
                });
            }
        }
        _ => {}
    }
    Ok(())
}

fn expand_type_ref_domain_constraints(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    root_place: PlaceId,
    path: &[CanonicalStructuralPathSegment],
    value_type: ValueType,
    type_reference: syntax_trees::types::TypeReferenceHandle,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    if !type_reference.is_valid() {
        return Ok(());
    }
    let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } = context
        .syntax
        .type_references
        .type_reference(type_reference)
    else {
        return Ok(());
    };
    for ordinal in 0..context
        .syntax
        .type_references
        .constraints(*constraints)
        .len()
    {
        let Some(domain_def) = context.constraint_definition(type_reference, ordinal) else {
            continue;
        };
        if domain_def.facts.is_empty() {
            continue;
        }
        let mut domain_scope = match value_type {
            ValueType::Scalar(scalar_type, _) => {
                let term = scalar_field_term(
                    ContentPlaceVersion::Current,
                    root_place,
                    path.to_vec(),
                    scalar_type,
                );
                scope.with_self_scalar(term, scalar_type)
            }
            ValueType::Record(child_record_id, _, _) => {
                scope.with_self_structural(root_place, path.to_vec(), child_record_id)
            }
            _ => continue,
        };
        let constraint = &context.syntax.type_references.constraints(*constraints)[ordinal];
        bind_domain_constraint_arguments(
            context,
            scope,
            domain_def,
            constraint.arguments,
            &mut domain_scope,
        );
        lower_qualified_facts(context, &domain_scope, domain_def, Some(value_type), out)?;
    }
    Ok(())
}

fn resolve_membership_domain<'a>(
    context: &'a SideTableContext<'a>,
    domain_members: &[Identifier],
    subject: ExpressionHandle,
    expr_handle: Option<ExpressionHandle>,
) -> Option<&'a syntax_trees::item::DomainDefinition> {
    let resolved_symbol = domain_members
        .last()
        .and_then(|member| context.proof_symbol(member.source_span()))
        .or_else(|| {
            expr_handle.and_then(|handle| {
                context
                    .resolved
                    .expression_symbol(context.dense_index, handle)
            })
        });
    if let Some(symbol) = resolved_symbol
        && let Some(item_handle) = context.item_for_symbol(symbol.raw())
        && let Item::Domain(domain_def) = context.syntax.items.item(item_handle)
    {
        return Some(domain_def);
    }
    let full_name = domain_members
        .iter()
        .map(|ident| ident.as_str(context.syntax))
        .collect::<Vec<_>>()
        .join("::");
    if let Some(domain_def) = context.domain_for_subject(&full_name, subject) {
        return Some(domain_def);
    }
    if domain_members.len() >= 2 {
        let first = domain_members[0].as_str(context.syntax);
        if first.starts_with('|') && first.ends_with('|') {
            let unqualified = domain_members[1..]
                .iter()
                .map(|ident| ident.as_str(context.syntax))
                .collect::<Vec<_>>()
                .join("::");
            if let Some(domain_def) = context.domain_for_subject(&unqualified, subject) {
                return Some(domain_def);
            }
        }
    }
    None
}

/// A routed membership promises a fact about the value itself. Keep it
/// separate from the carrier predicates which Stage 06 must also prove.
fn lower_signature_fact(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    fact: ProofFact,
    signature: &mut Signature,
    ensures: bool,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    use crate::body::{RuntimeMembership, RuntimeMembershipSubject};
    if ensures
        && let ProofFact::Expression(handle) = fact
        && let Some(equation) = content::equation(context, scope, handle)
    {
        // The implementation may restate an inherited law at another span.
        // Its source location is diagnostic metadata, not part of the proof.
        if !signature.content_ensures.iter().any(|prior| {
            prior.algebra == equation.algebra
                && prior.left == equation.left
                && prior.right == equation.right
        }) {
            signature.content_ensures.push(equation);
        }
        return Ok(());
    }
    let (value, members, arguments, expr_handle) = match fact {
        ProofFact::Membership(membership) => (
            membership.value,
            context
                .syntax
                .items
                .identifier_path_members(membership.domain),
            membership.domain_arguments,
            None,
        ),
        ProofFact::Expression(handle) => match context.syntax.expressions.expression(handle) {
            ExpressionNode::Membership(membership) => (
                membership.value,
                context
                    .syntax
                    .expressions
                    .identifier_path_members(membership.domain),
                membership.domain_arguments,
                Some(handle),
            ),
            _ => return lower_proof_fact(context, scope, fact, out),
        },
    };
    let Some(definition) = resolve_membership_domain(context, members, value, expr_handle)
        .filter(|definition| super::access::needs_membership(context, definition))
    else {
        return lower_proof_fact(context, scope, fact, out);
    };
    if !arguments.is_empty() {
        return Err(super::access::unsupported(scope.machine_id));
    }
    let domain = super::access::instance(context, definition, scope.machine_id)?;
    let subject =
        if let Some((root, path, carrier)) = resolve_structural_place(context, scope, value) {
            RuntimeMembershipSubject::Structural {
                root,
                path,
                carrier,
                version: scope.place_version,
            }
        } else {
            RuntimeMembershipSubject::Scalar(lower_scalar_term(context, scope, value, None)?.0)
        };
    // Like read/clauses/predicates, require an identifiable result or formal.
    // A computed scalar has no persistent storage to which a grant could attach.
    let identified = match &subject {
        RuntimeMembershipSubject::Scalar(ScalarTerm::Value { id, .. }) => {
            scope.formal_values.contains(&Some(*id))
                || scope.result_value.is_some_and(|(result, _)| result == *id)
        }
        RuntimeMembershipSubject::Structural { root, .. }
        | RuntimeMembershipSubject::Scalar(
            ScalarTerm::BooleanField { root, .. }
            | ScalarTerm::IntegerField { root, .. }
            | ScalarTerm::IeeeFloatField { root, .. },
        ) => {
            scope.formal_places.contains(&Some(*root))
                || scope
                    .result_place
                    .is_some_and(|(result, _)| result == *root)
        }
        _ => false,
    };
    if !identified {
        return Err(super::access::unsupported(scope.machine_id));
    }
    let membership = RuntimeMembership { domain, subject };
    let target = if ensures {
        &mut signature.membership_ensures
    } else if definition.classification
        == Some(language_core::DomainClassification::ProgressProfile)
    {
        &mut signature.termination_premises
    } else {
        &mut signature.membership_requires
    };
    if !target.contains(&membership) {
        target.push(membership);
    }
    expand_carrier_predicates(context, scope, value, definition, out)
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
    if let Some(domain_def) =
        resolve_membership_domain(context, domain_members, membership.value, None)
    {
        return expand_domain_facts(context, scope, membership.value, domain_def, out);
    }
    let domain_name = domain_members
        .iter()
        .map(|ident| ident.as_str(context.syntax))
        .collect::<Vec<_>>()
        .join("::");
    if context.is_declared_domain_name(&domain_name) {
        return Ok(());
    }
    let symbol = domain_members
        .last()
        .and_then(|member| context.proof_symbol(member.source_span()));
    if let Some(prop) =
        try_lower_structural_case_membership(context, scope, membership.value, &domain_name, symbol)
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
    symbol: Option<symbol_resolved_trees::side_table::SymbolId>,
) -> Option<Proposition> {
    let (root_place, path, record_id) = resolve_structural_place(context, scope, value_expr)?;
    let case_index = context.case_index(record_id, symbol, case_name)?;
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
    // Conditional propositions cannot unconditionally grant membership.
    // Only a proved unrestricted plan without content reduces to its predicates.
    if content::has_projection(context, domain_def)
        || domain_def.access_policy.as_deref().is_some_and(|policy| {
            !matches!(
                super::views::issuer_plan(context, policy),
                Some(super::access::Issuance::Unrestricted)
            )
        })
    {
        return Err(super::access::unsupported(scope.machine_id));
    }
    expand_carrier_predicates(context, scope, value_expr, domain_def, out)
}

fn expand_carrier_predicates(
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

fn unwrap_constrained_type_reference(
    context: &SideTableContext<'_>,
    mut type_ref: syntax_trees::types::TypeReferenceHandle,
) -> Option<arena::HandleSpan<syntax_trees::types::DomainConstraint>> {
    while type_ref.is_valid() {
        match context.syntax.type_references.type_reference(type_ref) {
            syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } => {
                return Some(*constraints);
            }
            syntax_trees::types::TypeReferenceNode::Reference { referee, .. } => {
                type_ref = *referee;
            }
            _ => return None,
        }
    }
    None
}

fn type_reference_has_non_policy_domain(
    context: &SideTableContext<'_>,
    type_ref: syntax_trees::types::TypeReferenceHandle,
) -> bool {
    let Some(constraints) = unwrap_constrained_type_reference(context, type_ref) else {
        return false;
    };
    context
        .syntax
        .type_references
        .constraints(constraints)
        .iter()
        .enumerate()
        .any(|(ordinal, _)| {
            context.constraint_definition(type_ref, ordinal).is_some()
                && context.policy_for_constraint(type_ref, ordinal).is_none()
        })
}

fn expand_domain_constraints_on_scope(
    context: &SideTableContext<'_>,
    base_scope: &ClauseScope<'_>,
    type_ref: syntax_trees::types::TypeReferenceHandle,
    self_scalar: Option<(ScalarTerm, ScalarType)>,
    self_structural: Option<(PlaceId, StructuralTypeId)>,
    qualified: Option<ValueType>,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    let Some(constraints) = unwrap_constrained_type_reference(context, type_ref) else {
        return Ok(());
    };
    let constraint_list: Vec<_> = context
        .syntax
        .type_references
        .constraints(constraints)
        .to_vec();
    for (ordinal, constraint) in constraint_list.into_iter().enumerate() {
        let Some(domain_def) = context.constraint_definition(type_ref, ordinal) else {
            continue;
        };
        if context.policy_for_constraint(type_ref, ordinal).is_some() {
            continue;
        }
        let domain_symbol = super::access::domain_symbol(context, domain_def);
        if let Some((_, record)) = self_structural {
            let carrier = match context.records.get(record).map(|row| &row.shape) {
                Some(StorageShape::Reference { referent, .. }) => *referent,
                _ => record,
            };
            if context.views.iter().any(|view| {
                view.carrier == carrier && Some(view.domain.identity.0) == domain_symbol
            }) {
                continue;
            }
        }
        let issued = super::access::declared_domains(context, base_scope.machine_id, domain_def)?;
        if domain_def.facts.is_empty() {
            if !issued.is_empty() {
                continue;
            }
            let has_domain_operator = context.syntax.roots.items.iter().any(|&item_handle| {
                let syntax_trees::item::Item::Machine(machine) =
                    context.syntax.items.item(item_handle)
                else {
                    return false;
                };
                machine.spelling.is_some()
                    && domain_symbol.is_some()
                    && context
                        .syntax
                        .items
                        .state_handles(machine.states)
                        .iter()
                        .any(|&state| {
                            let parameters = context.syntax.items.state(state).parameters;
                            context
                                .syntax
                                .items
                                .state_parameters(parameters)
                                .iter()
                                .any(|&parameter| {
                                    let reference = context
                                        .syntax
                                        .items
                                        .state_parameter(parameter)
                                        .type_reference;
                                    let Some(constraints) =
                                        unwrap_constrained_type_reference(context, reference)
                                    else {
                                        return false;
                                    };
                                    (0..context
                                        .syntax
                                        .type_references
                                        .constraints(constraints)
                                        .len())
                                        .any(|ordinal| {
                                            context
                                                .constraint_definition(reference, ordinal)
                                                .and_then(|domain| {
                                                    super::access::domain_symbol(context, domain)
                                                })
                                                == domain_symbol
                                        })
                                })
                        })
            });
            let declared_on_carrier = self_structural.is_some_and(|(_, carrier)| {
                context.nominal.iter().any(|application| {
                    application.carrier == carrier
                        && qualified.is_some_and(|ty| {
                            ty.qualification().domains.contains(application.instance)
                        })
                        && Some(application.instance.declaration.arena_index()) == domain_symbol
                })
            });
            if !declared_on_carrier && !has_domain_operator {
                return Err(refuse(
                    base_scope.machine_id,
                    Construct::Machine,
                    Unserved::Contract(
                        "nominal domain qualification without lowered carrier facts",
                    ),
                ));
            }
            continue;
        }
        let mut domain_scope = if let Some((place_id, record_id)) = self_structural {
            base_scope.with_self_structural(place_id, Vec::new(), record_id)
        } else if let Some((term, scalar_ty)) = self_scalar.clone() {
            base_scope.with_self_scalar(term, scalar_ty)
        } else {
            continue;
        };
        bind_domain_constraint_arguments(
            context,
            base_scope,
            domain_def,
            constraint.arguments,
            &mut domain_scope,
        );
        lower_qualified_facts(context, &domain_scope, domain_def, qualified, out)?;
    }
    Ok(())
}

// A refinement's generated self-membership has two obligations. The lowered
// qualification carries the issuer requirement, and the predicates still apply
// to the same self slot. Conditional and authored facts use lower_proof_fact.
fn lower_qualified_facts(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    definition: &DomainDefinition,
    qualified: Option<ValueType>,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    let mut current = definition;
    loop {
        let facts = context.syntax.items.proof_facts(current.facts);
        let parent = super::access::refinement_parent(context, scope.machine_id, current)?;
        let Some(parent) = parent else {
            for fact in facts {
                lower_proof_fact(context, scope, fact.clone(), out)?;
            }
            return Ok(());
        };
        let issued = super::access::declared_domains(context, scope.machine_id, parent)?;
        if !issued.is_empty()
            && !qualified.is_some_and(|ty| issued.is_subset_of(&ty.qualification().domains))
        {
            return Err(super::access::unsupported(scope.machine_id));
        }
        for fact in &facts[1..] {
            lower_proof_fact(context, scope, fact.clone(), out)?;
        }
        current = parent;
    }
}

fn bind_domain_constraint_arguments(
    context: &SideTableContext<'_>,
    base_scope: &ClauseScope<'_>,
    domain_def: &DomainDefinition,
    arguments: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    domain_scope: &mut ClauseScope<'_>,
) {
    let type_params = context
        .syntax
        .items
        .type_parameters(domain_def.type_parameters);
    let domain_args = context
        .syntax
        .type_references
        .type_reference_handles(arguments);
    for (param, &arg_ref) in type_params.iter().zip(domain_args.iter()) {
        match param.kind {
            syntax_trees::item::TypeParameterKind::Const { type_reference } => {
                let expected_scalar = context
                    .type_reference_type(type_reference)
                    .and_then(|ty| context.integer_type(ty))
                    .map(ScalarType::Integer);
                match context.syntax.type_references.type_reference(arg_ref) {
                    syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) => {
                        if let Ok((term, scalar_ty)) =
                            lower_scalar_term(context, base_scope, *expr_handle, expected_scalar)
                        {
                            domain_scope.const_bindings.push((
                                param.name.as_str(context.syntax).to_owned(),
                                term,
                                scalar_ty,
                            ));
                        }
                    }
                    syntax_trees::types::TypeReferenceNode::Named(ident) => {
                        let arg_name = ident.as_str(context.syntax);
                        if let Some((_, term, scalar_ty)) = base_scope
                            .const_bindings
                            .iter()
                            .find(|(name, _, _)| name == arg_name)
                            .cloned()
                            .or_else(|| {
                                let symbol =
                                    context.resolved.type_symbol(context.dense_index, arg_ref)?;
                                lookup_const_item_scalar(context, base_scope, symbol)
                                    .map(|(t, ty)| (String::new(), t, ty))
                            })
                        {
                            domain_scope.const_bindings.push((
                                param.name.as_str(context.syntax).to_owned(),
                                term,
                                scalar_ty,
                            ));
                        }
                    }
                    _ => {}
                }
            }
            syntax_trees::item::TypeParameterKind::Type => {
                let Some(param_symbol) =
                    context.resolved.parameter_symbol(param.name.source_span())
                else {
                    continue;
                };
                let resolved_arg = context
                    .resolved
                    .type_symbol(context.dense_index, arg_ref)
                    .and_then(|sym| {
                        base_scope
                            .type_param_bindings
                            .iter()
                            .find(|(p, _)| *p == sym)
                            .map(|&(_, ty)| ty)
                    })
                    .or_else(|| {
                        context.type_reference_type(arg_ref).map(|raw| {
                            substitute_generic_param_type(context, raw, base_scope.spec_type_args)
                        })
                    });
                if let Some(arg_ty) = resolved_arg {
                    domain_scope
                        .type_param_bindings
                        .push((param_symbol, arg_ty));
                }
            }
            _ => {}
        }
    }
}

fn expand_formal_domain_predicates(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    position: usize,
    type_ref: syntax_trees::types::TypeReferenceHandle,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    if !type_reference_has_non_policy_domain(context, type_ref) {
        return Ok(());
    }
    let Some(&formal_ty) = scope.formal_types.get(position) else {
        return Ok(());
    };
    let (self_scalar, self_structural) = match formal_ty {
        ValueType::Scalar(scalar_type, _) => {
            if let Some(Some(value_id)) = scope.formal_values.get(position) {
                (
                    Some((ScalarTerm::value(*value_id, scalar_type), scalar_type)),
                    None,
                )
            } else if let Some(Some(place_id)) = scope.formal_places.get(position) {
                (
                    Some((
                        ScalarTerm::StructuralRead {
                            root: *place_id,
                            path: Vec::new(),
                            scalar_type,
                        },
                        scalar_type,
                    )),
                    None,
                )
            } else {
                (None, None)
            }
        }
        ValueType::Record(record_id, _, _) => {
            if let Some(Some(place_id)) = scope.formal_places.get(position) {
                (None, Some((*place_id, record_id)))
            } else {
                (None, None)
            }
        }
        ValueType::Rigid(_) => (None, None),
    };
    expand_domain_constraints_on_scope(
        context,
        scope,
        type_ref,
        self_scalar,
        self_structural,
        Some(formal_ty),
        out,
    )
}

fn expand_result_domain_predicates(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    type_ref: syntax_trees::types::TypeReferenceHandle,
    result: Option<ValueType>,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    if !type_reference_has_non_policy_domain(context, type_ref) {
        return Ok(());
    }
    let self_scalar = scope
        .result_value
        .map(|(value_id, scalar_ty)| (ScalarTerm::value(value_id, scalar_ty), scalar_ty));
    let self_structural = scope.result_place;
    expand_domain_constraints_on_scope(
        context,
        scope,
        type_ref,
        self_scalar,
        self_structural,
        result,
        out,
    )
}

fn lower_inherited_guarantee(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    fact: ProofFact,
    signature: &mut Signature,
    clauses: &mut Vec<Proposition>,
    texts: &mut Vec<Option<crate::ClauseText>>,
) -> Checked<()> {
    let text = clause_text_from_proof_fact(
        context.syntax,
        &scope.formal_names,
        &scope.const_bindings,
        &[],
        true,
        &fact,
    );
    texts.resize(clauses.len(), None);
    lower_signature_fact(context, scope, fact, signature, true, clauses)?;
    texts.resize(clauses.len(), Some(text));
    Ok(())
}

fn inherit_satisfies_trait_contracts(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    machine_decl: &Machine,
    requires_scope: &ClauseScope<'_>,
    ensures_scope: &ClauseScope<'_>,
    signature: &mut Signature,
    requires_clauses: &mut Vec<Proposition>,
    ensures_clauses: &mut Vec<Proposition>,
    ensures_texts: &mut Vec<Option<crate::ClauseText>>,
    authored_crash_routes: &mut Vec<terminal_psi::CrashRouteBucket>,
) -> Checked<()> {
    let satisfies_list: Vec<_> = context
        .syntax
        .items
        .satisfies_clauses(machine_decl.satisfies)
        .to_vec();
    let machine_name = machine_decl.name.as_str(context.syntax);
    for sat in satisfies_list {
        let requirement = sat
            .requirement
            .as_ref()
            .map(|name| name.as_str(context.syntax))
            .unwrap_or(machine_name);
        let invalid = || {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Contract("satisfies requires a resolved trait method"),
            )
        };
        let owner = context
            .resolved
            .satisfied_traits
            .iter()
            .find_map(|&(span, symbol)| (span == sat.trait_name.source_span()).then_some(symbol))
            .and_then(|symbol| context.item_for_symbol(symbol.raw()))
            .ok_or_else(invalid)?;
        let Item::Trait(definition) = context.syntax.items.item(owner) else {
            return Err(invalid());
        };
        let mut matches = context
            .syntax
            .items
            .state_signatures(definition.machines)
            .iter()
            .copied()
            .filter(|&signature| {
                context
                    .syntax
                    .items
                    .state_signature(signature)
                    .name
                    .as_str(context.syntax)
                    == requirement
            });
        let (Some(sig_handle), None) = (matches.next(), matches.next()) else {
            return Err(invalid());
        };
        let state_sig = context.syntax.items.state_signature(sig_handle);
        let sig_contracts: Vec<CapabilityContract> = context
            .syntax
            .items
            .capability_contracts(state_sig.contracts)
            .to_vec();
        if sig_contracts.is_empty() {
            continue;
        }
        let mut sat_req_scope = requires_scope.clone();
        let mut sat_ens_scope = ensures_scope.clone();
        let mut sig_param_names: Vec<String> = context
            .syntax
            .items
            .state_parameters(state_sig.parameters)
            .iter()
            .map(|&param_handle| {
                context
                    .syntax
                    .items
                    .state_parameter(param_handle)
                    .name
                    .as_str(context.syntax)
                    .to_owned()
            })
            .collect();
        sig_param_names.extend(
            context
                .syntax
                .items
                .type_parameters(state_sig.type_parameters)
                .iter()
                .filter(|parameter| matches!(parameter.kind, TypeParameterKind::Value { .. }))
                .map(|parameter| parameter.name.as_str(context.syntax).to_owned()),
        );
        let bindings = const_bindings_from_type_params(
            context,
            state_sig.type_parameters,
            sat_req_scope.spec_type_args,
        );
        sat_req_scope.const_bindings.extend_from_slice(&bindings);
        sat_ens_scope.const_bindings.extend(bindings);
        if sig_param_names.len() == sat_req_scope.formal_names.len() {
            sat_req_scope.formal_names = sig_param_names.clone();
            sat_ens_scope.formal_names = sig_param_names;
        }
        for contract in sig_contracts {
            let facts: Vec<ProofFact> = context.syntax.items.proof_facts(contract.facts).to_vec();
            match contract.kind {
                CapabilityContractKind::Requires => {
                    for fact in facts {
                        lower_signature_fact(
                            context,
                            &sat_req_scope,
                            fact,
                            signature,
                            false,
                            requires_clauses,
                        )?;
                    }
                }
                CapabilityContractKind::Ensures => {
                    for fact in facts {
                        lower_inherited_guarantee(
                            context,
                            &sat_ens_scope,
                            fact,
                            signature,
                            ensures_clauses,
                            ensures_texts,
                        )?;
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
                            lower_proof_fact(context, &sat_req_scope, fact, &mut guard_clauses)?;
                        }
                        let guard = crash_guard_from_clauses(guard_clauses, machine_id)?;
                        push_crash_route(authored_crash_routes, cause, guard);
                    } else {
                        push_crash_route(
                            authored_crash_routes,
                            cause,
                            terminal_psi::CrashRouteGuard::Truth,
                        );
                    }
                }
                CapabilityContractKind::EnsuresForResultCase { result_case } => {
                    lower_ensures_for_result_case(
                        context,
                        machine_id,
                        &sat_ens_scope,
                        result_case,
                        facts,
                        ensures_clauses,
                    )?;
                }
            }
        }
    }
    Ok(())
}

fn lower_ensures_for_result_case(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    ensures_scope: &ClauseScope<'_>,
    result_case: arena::HandleSpan<syntax_trees::identifier::Identifier>,
    facts: Vec<ProofFact>,
    ensures_clauses: &mut Vec<Proposition>,
) -> Checked<()> {
    let Some((result_place, record_id)) = ensures_scope.result_place else {
        return Err(refuse(
            machine_id,
            Construct::Machine,
            Unserved::Contract("outcome-specific ensures on a result without cases"),
        ));
    };
    let Some(case_ident) = context
        .syntax
        .items
        .identifier_path_members(result_case)
        .last()
    else {
        return Err(refuse(
            machine_id,
            Construct::Machine,
            Unserved::Contract("outcome-specific ensures missing result case name"),
        ));
    };
    let case_name = case_ident.as_str(context.syntax);
    let selected = context.proof_symbol(case_ident.source_span());
    if selected.is_none()
        && context
            .syntax
            .items
            .identifier_path_members(result_case)
            .len()
            > 1
    {
        return Err(refuse(
            machine_id,
            Construct::Machine,
            Unserved::Contract("unresolved qualified result case"),
        ));
    }
    let case_index = context
        .case_index(record_id, selected, case_name)
        .ok_or_else(|| {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Contract("outcome-specific ensures names an unknown result case"),
            )
        })?;
    let record = context.records.get(record_id).ok_or_else(|| {
        refuse(
            machine_id,
            Construct::Machine,
            Unserved::Contract("outcome-specific ensures missing record definition"),
        )
    })?;
    let StorageShape::Sum(cases) = &record.shape else {
        return Err(refuse(
            machine_id,
            Construct::Machine,
            Unserved::Contract("outcome-specific ensures on a non-sum result"),
        ));
    };
    let case = cases.get(case_index).ok_or_else(|| {
        refuse(
            machine_id,
            Construct::Machine,
            Unserved::Contract("outcome-specific ensures case index out of bounds"),
        )
    })?;
    let membership = Proposition::StructuralCaseMembership {
        subject: semantic_vocabulary::StructuralCaseSubject::new(result_place, Vec::new()),
        case: case.id,
    };
    let arm_scope = ensures_scope.with_active_case(case.id);
    for fact in facts {
        let mut arm_clauses = Vec::new();
        lower_proof_fact(context, &arm_scope, fact, &mut arm_clauses)?;
        for clause in arm_clauses {
            ensures_clauses.push(Proposition::Implication {
                premise: Box::new(membership.clone()),
                conclusion: Box::new(clause),
            });
        }
    }
    Ok(())
}

/// Propagates trait requirement contracts (including `crashes?` routes, `requires`,
/// `ensures`, and outcome-specific `ensures`) from generic `const Implementation: Trait<Args>`
/// bounds on specialized callers onto the supplied conformance's lowered method signatures.
pub(crate) fn propagate_conformance_trait_bound_contracts(
    context: &SideTableContext<'_>,
    signatures: &mut terminal_check_tables::IdTable<MachineId, Signature>,
) -> Checked<()> {
    for caller_plan in &context.machine_plans {
        if caller_plan.state_index != 0 {
            continue;
        }
        let spec_type_args = context.plan_type_args(caller_plan);
        if spec_type_args.is_empty() {
            continue;
        }
        let Some(caller_decl) = context.machine_decl(caller_plan.source) else {
            continue;
        };
        let caller_params = context
            .syntax
            .items
            .type_parameters(caller_decl.type_parameters);
        for (type_param, &raw_arg) in caller_params.iter().zip(spec_type_args.iter()) {
            let TypeParameterKind::Const { type_reference } = type_param.kind else {
                continue;
            };
            if !type_reference.is_valid() {
                continue;
            }
            let Some(implementation) = context.static_conformance(raw_arg) else {
                continue;
            };
            let Some(trait_symbol) = context
                .resolved
                .type_symbol(context.dense_index, type_reference)
            else {
                continue;
            };
            let Some(trait_def) = context.trait_definition(trait_symbol) else {
                continue;
            };
            if !context.conformance_satisfies_trait(implementation, trait_symbol) {
                return Err(crate::refuse(
                    caller_plan.machine_id,
                    Construct::Machine,
                    crate::Unserved::Contract("static argument does not implement the bound trait"),
                ));
            }
            let trait_args_handles = match context
                .syntax
                .type_references
                .type_reference(type_reference)
            {
                syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } => context
                    .syntax
                    .type_references
                    .type_reference_handles(*arguments)
                    .to_vec(),
                syntax_trees::types::TypeReferenceNode::Named(_) => Vec::new(),
                _ => continue,
            };
            let caller_const_bindings = const_bindings_from_type_params(
                context,
                caller_decl.type_parameters,
                spec_type_args,
            );
            let caller_composite_bindings = composite_const_bindings_from_type_params(
                context,
                caller_decl.type_parameters,
                spec_type_args,
            );
            let trait_params = context
                .syntax
                .items
                .type_parameters(trait_def.type_parameters);
            for &sig_handle in context.syntax.items.state_signatures(trait_def.machines) {
                let state_sig = context.syntax.items.state_signature(sig_handle);
                let sig_contracts: Vec<CapabilityContract> = context
                    .syntax
                    .items
                    .capability_contracts(state_sig.contracts)
                    .to_vec();
                if sig_contracts.is_empty() {
                    continue;
                }
                let Some(method_machine) =
                    static_conformance_method(context, raw_arg, trait_symbol, sig_handle)
                else {
                    continue;
                };
                let target_span = method_machine.name.source_span();
                let target_machine_ids: Vec<MachineId> = context
                    .machine_plans
                    .iter()
                    .filter(|plan| {
                        plan.state_index == 0
                            && context
                                .machine_decl(plan.source)
                                .is_some_and(|decl| decl.name.source_span() == target_span)
                    })
                    .map(|plan| plan.machine_id)
                    .collect();
                for target_machine_id in target_machine_ids {
                    let plan_info = context
                        .machine_plans
                        .iter()
                        .find(|plan| plan.machine_id == target_machine_id)
                        .copied();
                    let plan_spec_args: Vec<u32> = plan_info
                        .map(|plan| context.plan_type_args(&plan).to_vec())
                        .unwrap_or_default();
                    let Some(signature) = signatures.get_mut(target_machine_id) else {
                        continue;
                    };
                    let mut sat_req_scope = ClauseScope::from_signature(
                        context,
                        target_machine_id,
                        &plan_spec_args,
                        None,
                        signature,
                        false,
                    );
                    let mut sat_ens_scope = ClauseScope::from_signature(
                        context,
                        target_machine_id,
                        &plan_spec_args,
                        None,
                        signature,
                        true,
                    );
                    if let Some(plan) = plan_info
                        && let Some(member_decl) = context.machine_decl(plan.source)
                    {
                        sat_req_scope.conformance = plan.source.conformance();
                        sat_ens_scope.conformance = plan.source.conformance();
                        let conf_params = match plan.source {
                            super::context::MachineSource::ConformanceMember {
                                conformance_item,
                                ..
                            } => match context.syntax.items.item(conformance_item) {
                                syntax_trees::item::Item::Conformance(c) => Some(c.type_parameters),
                                _ => None,
                            },
                            _ => None,
                        };
                        if let Some(conf_params) = conf_params {
                            let conf_count =
                                context.syntax.items.type_parameters(conf_params).len();
                            let conf_args = &plan_spec_args[..plan_spec_args.len().min(conf_count)];
                            let mach_args = plan_spec_args.get(conf_count..).unwrap_or(&[]);
                            let conf_const =
                                const_bindings_from_type_params(context, conf_params, conf_args);
                            let conf_comp = composite_const_bindings_from_type_params(
                                context,
                                conf_params,
                                conf_args,
                            );
                            sat_req_scope.const_bindings.extend(conf_const.clone());
                            sat_ens_scope.const_bindings.extend(conf_const);
                            sat_req_scope
                                .composite_const_bindings
                                .extend(conf_comp.clone());
                            sat_ens_scope.composite_const_bindings.extend(conf_comp);
                            let mach_const = const_bindings_from_type_params(
                                context,
                                member_decl.type_parameters,
                                mach_args,
                            );
                            let mach_comp = composite_const_bindings_from_type_params(
                                context,
                                member_decl.type_parameters,
                                mach_args,
                            );
                            sat_req_scope.const_bindings.extend(mach_const.clone());
                            sat_ens_scope.const_bindings.extend(mach_const);
                            sat_req_scope
                                .composite_const_bindings
                                .extend(mach_comp.clone());
                            sat_ens_scope.composite_const_bindings.extend(mach_comp);
                            let sig_const = const_bindings_from_type_params(
                                context,
                                state_sig.type_parameters,
                                mach_args,
                            );
                            let sig_comp = composite_const_bindings_from_type_params(
                                context,
                                state_sig.type_parameters,
                                mach_args,
                            );
                            let sig_types = type_param_bindings_from_type_params(
                                context,
                                state_sig.type_parameters,
                                mach_args,
                            );
                            sat_req_scope.const_bindings.extend(sig_const.clone());
                            sat_ens_scope.const_bindings.extend(sig_const);
                            sat_req_scope
                                .composite_const_bindings
                                .extend(sig_comp.clone());
                            sat_ens_scope.composite_const_bindings.extend(sig_comp);
                            sat_req_scope.type_param_bindings.extend(sig_types.clone());
                            sat_ens_scope.type_param_bindings.extend(sig_types);
                        } else {
                            let mach_const = const_bindings_from_type_params(
                                context,
                                member_decl.type_parameters,
                                &plan_spec_args,
                            );
                            let mach_comp = composite_const_bindings_from_type_params(
                                context,
                                member_decl.type_parameters,
                                &plan_spec_args,
                            );
                            sat_req_scope.const_bindings.extend(mach_const.clone());
                            sat_ens_scope.const_bindings.extend(mach_const);
                            sat_req_scope
                                .composite_const_bindings
                                .extend(mach_comp.clone());
                            sat_ens_scope.composite_const_bindings.extend(mach_comp);
                            let sig_const = const_bindings_from_type_params(
                                context,
                                state_sig.type_parameters,
                                &plan_spec_args,
                            );
                            let sig_comp = composite_const_bindings_from_type_params(
                                context,
                                state_sig.type_parameters,
                                &plan_spec_args,
                            );
                            let sig_types = type_param_bindings_from_type_params(
                                context,
                                state_sig.type_parameters,
                                &plan_spec_args,
                            );
                            sat_req_scope.const_bindings.extend(sig_const.clone());
                            sat_ens_scope.const_bindings.extend(sig_const);
                            sat_req_scope
                                .composite_const_bindings
                                .extend(sig_comp.clone());
                            sat_ens_scope.composite_const_bindings.extend(sig_comp);
                            sat_req_scope.type_param_bindings.extend(sig_types.clone());
                            sat_ens_scope.type_param_bindings.extend(sig_types);
                        }
                    }
                    let mut sig_param_names: Vec<String> = context
                        .syntax
                        .items
                        .state_parameters(state_sig.parameters)
                        .iter()
                        .map(|&param_handle| {
                            context
                                .syntax
                                .items
                                .state_parameter(param_handle)
                                .name
                                .as_str(context.syntax)
                                .to_owned()
                        })
                        .collect();
                    sig_param_names.extend(
                        context
                            .syntax
                            .items
                            .type_parameters(state_sig.type_parameters)
                            .iter()
                            .filter(|parameter| {
                                matches!(parameter.kind, TypeParameterKind::Value { .. })
                            })
                            .map(|parameter| parameter.name.as_str(context.syntax).to_owned()),
                    );
                    if sig_param_names.len() == signature.parameters.len() {
                        sat_req_scope.formal_names = sig_param_names.clone();
                        sat_ens_scope.formal_names = sig_param_names;
                    }
                    for (trait_param, &arg_handle) in
                        trait_params.iter().zip(trait_args_handles.iter())
                    {
                        let param_name = trait_param.name.as_str(context.syntax).to_owned();
                        match context.syntax.type_references.type_reference(arg_handle) {
                            syntax_trees::types::TypeReferenceNode::Named(arg_ident) => {
                                let arg_name = arg_ident.as_str(context.syntax);
                                if let Some((_, term, ty)) = caller_const_bindings
                                    .iter()
                                    .chain(sat_req_scope.const_bindings.iter())
                                    .find(|(n, _, _)| n == arg_name)
                                    .cloned()
                                    .or_else(|| {
                                        lookup_const_item_scalar(
                                            context,
                                            &sat_req_scope,
                                            context
                                                .resolved
                                                .type_symbol(context.dense_index, arg_handle)?,
                                        )
                                        .map(|(t, ty)| (String::new(), t, ty))
                                    })
                                {
                                    sat_req_scope.const_bindings.push((
                                        param_name.clone(),
                                        term.clone(),
                                        ty,
                                    ));
                                    sat_ens_scope.const_bindings.push((
                                        param_name.clone(),
                                        term,
                                        ty,
                                    ));
                                }
                                if let Some(&(_, const_id)) = caller_composite_bindings
                                    .iter()
                                    .chain(sat_req_scope.composite_const_bindings.iter())
                                    .find(|(n, _)| n == arg_name)
                                {
                                    sat_req_scope
                                        .composite_const_bindings
                                        .push((param_name.clone(), const_id));
                                    sat_ens_scope
                                        .composite_const_bindings
                                        .push((param_name, const_id));
                                }
                            }
                            syntax_trees::types::TypeReferenceNode::ConstExpression(
                                expr_handle,
                            ) => {
                                let resolved_pair =
                                    lower_scalar_term(context, &sat_req_scope, *expr_handle, None)
                                        .ok()
                                        .or_else(|| {
                                            lookup_const_item_scalar(
                                                context,
                                                &sat_req_scope,
                                                context.effective_expression_symbol(
                                                    None,
                                                    *expr_handle,
                                                )?,
                                            )
                                        });
                                if let Some((term, ty)) = resolved_pair {
                                    sat_req_scope.const_bindings.push((
                                        param_name.clone(),
                                        term.clone(),
                                        ty,
                                    ));
                                    sat_ens_scope.const_bindings.push((
                                        param_name.clone(),
                                        term,
                                        ty,
                                    ));
                                } else if let ExpressionNode::Name { members, .. } =
                                    context.syntax.expressions.expression(*expr_handle)
                                    && let Some(last_ident) = context
                                        .syntax
                                        .expressions
                                        .identifier_path_members(*members)
                                        .last()
                                {
                                    let arg_name = last_ident.as_str(context.syntax);
                                    if let Some((_, term, ty)) = caller_const_bindings
                                        .iter()
                                        .find(|(n, _, _)| n == arg_name)
                                        .cloned()
                                    {
                                        sat_req_scope.const_bindings.push((
                                            param_name.clone(),
                                            term.clone(),
                                            ty,
                                        ));
                                        sat_ens_scope.const_bindings.push((
                                            param_name.clone(),
                                            term,
                                            ty,
                                        ));
                                    }
                                    if let Some(&(_, const_id)) = caller_composite_bindings
                                        .iter()
                                        .chain(sat_req_scope.composite_const_bindings.iter())
                                        .find(|(n, _)| n == arg_name)
                                    {
                                        sat_req_scope
                                            .composite_const_bindings
                                            .push((param_name.clone(), const_id));
                                        sat_ens_scope
                                            .composite_const_bindings
                                            .push((param_name, const_id));
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    let mut requires_clauses = signature.requires.clone();
                    let mut ensures_clauses = signature.ensures.clone();
                    let mut authored_crash_routes = match &signature.crashes {
                        crate::body::CrashCeiling::Authored(routes) => routes.clone(),
                        _ => Vec::new(),
                    };
                    let mut added_crash_route = false;
                    for contract in &sig_contracts {
                        let facts: Vec<ProofFact> =
                            context.syntax.items.proof_facts(contract.facts).to_vec();
                        match contract.kind {
                            CapabilityContractKind::Requires => {
                                for fact in facts {
                                    lower_proof_fact(
                                        context,
                                        &sat_req_scope,
                                        fact,
                                        &mut requires_clauses,
                                    )?;
                                }
                            }
                            CapabilityContractKind::Ensures => {
                                for fact in facts {
                                    lower_proof_fact(
                                        context,
                                        &sat_ens_scope,
                                        fact,
                                        &mut ensures_clauses,
                                    )?;
                                }
                            }
                            CapabilityContractKind::Crashes {
                                cause, modality, ..
                            } => {
                                added_crash_route = true;
                                if modality == language_core::OperationalModality::Must {
                                    signature.operational.must_crash = true;
                                }
                                if !facts.is_empty() {
                                    let mut guard_clauses = Vec::new();
                                    for fact in facts {
                                        lower_proof_fact(
                                            context,
                                            &sat_req_scope,
                                            fact,
                                            &mut guard_clauses,
                                        )?;
                                    }
                                    let guard =
                                        crash_guard_from_clauses(guard_clauses, target_machine_id)?;
                                    push_crash_route(&mut authored_crash_routes, cause, guard);
                                } else {
                                    push_crash_route(
                                        &mut authored_crash_routes,
                                        cause,
                                        terminal_psi::CrashRouteGuard::Truth,
                                    );
                                }
                            }
                            CapabilityContractKind::EnsuresForResultCase { result_case } => {
                                lower_ensures_for_result_case(
                                    context,
                                    target_machine_id,
                                    &sat_ens_scope,
                                    result_case,
                                    facts,
                                    &mut ensures_clauses,
                                )?;
                            }
                        }
                    }
                    if added_crash_route && !authored_crash_routes.is_empty() {
                        authored_crash_routes.sort_by_key(|bucket| bucket.cause);
                        signature.crashes =
                            crate::body::CrashCeiling::Authored(authored_crash_routes);
                    }
                    if !requires_clauses.is_empty() {
                        signature.requires = crate::canonical::clauses(
                            requires_clauses,
                            crate::canonical::Repeated::Merge,
                            target_machine_id,
                        )?;
                    }
                    if !ensures_clauses.is_empty() {
                        signature.ensures = crate::canonical::clauses(
                            ensures_clauses,
                            crate::canonical::Repeated::Merge,
                            target_machine_id,
                        )?;
                    }
                }
            }
        }
    }
    Ok(())
}

fn lookup_const_item_scalar(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    symbol: symbol_resolved_trees::side_table::SymbolId,
) -> Option<(ScalarTerm, ScalarType)> {
    let Item::Const(const_def) = context
        .syntax
        .items
        .item(context.item_for_symbol(symbol.raw())?)
    else {
        return None;
    };
    let expected = Some(const_def.type_reference)
        .filter(|handle| handle.is_valid())
        .and_then(
            |handle| match context.syntax.type_references.type_reference(handle) {
                syntax_trees::types::TypeReferenceNode::Named(ty_ident) => {
                    match ty_ident.as_str(context.syntax) {
                        "i8" => Some(ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Signed,
                                8,
                            )
                            .ok()?,
                        )),
                        "i16" => Some(ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Signed,
                                16,
                            )
                            .ok()?,
                        )),
                        "i32" => Some(ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Signed,
                                32,
                            )
                            .ok()?,
                        )),
                        "i64" => Some(ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Signed,
                                64,
                            )
                            .ok()?,
                        )),
                        "u8" => Some(ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                8,
                            )
                            .ok()?,
                        )),
                        "u16" => Some(ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                16,
                            )
                            .ok()?,
                        )),
                        "u32" => Some(ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                32,
                            )
                            .ok()?,
                        )),
                        "u64" => Some(ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                64,
                            )
                            .ok()?,
                        )),
                        _ => None,
                    }
                }
                _ => None,
            },
        );
    lower_scalar_term(context, scope, const_def.value(), expected).ok()
}

fn inherit_enclosing_conformance_trait_contracts(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    conformance: Option<syntax_trees::item::ItemHandle>,
    machine_decl: &Machine,
    requires_scope: &ClauseScope<'_>,
    ensures_scope: &ClauseScope<'_>,
    signature: &mut Signature,
    requires_clauses: &mut Vec<Proposition>,
    ensures_clauses: &mut Vec<Proposition>,
    ensures_texts: &mut Vec<Option<crate::ClauseText>>,
    authored_crash_routes: &mut Vec<terminal_psi::CrashRouteBucket>,
) -> Checked<()> {
    let machine_name = machine_decl.name.as_str(context.syntax);
    let Some(item) = conformance else {
        return Ok(());
    };
    let Item::Conformance(conf) = context.syntax.items.item(item) else {
        return Err(crate::refuse(
            machine_id,
            Construct::Machine,
            crate::Unserved::Contract("invalid conformance owner"),
        ));
    };
    let Some(trait_def) = context
        .conformance_owner(item)
        .and_then(|symbol| context.trait_definition(symbol))
    else {
        return Err(crate::refuse(
            machine_id,
            Construct::Machine,
            crate::Unserved::Contract("missing resolved trait for conformance"),
        ));
    };
    let mut matched_sig = None;
    for &sig_handle in context.syntax.items.state_signatures(trait_def.machines) {
        let state_sig = context.syntax.items.state_signature(sig_handle);
        if state_sig.name.as_str(context.syntax) == machine_name {
            matched_sig = Some(sig_handle);
            break;
        }
    }
    let Some(sig_handle) = matched_sig else {
        return Ok(());
    };
    let state_sig = context.syntax.items.state_signature(sig_handle);
    let has_static_callback_param = context
        .syntax
        .items
        .type_parameters(state_sig.type_parameters)
        .iter()
        .any(|param| {
            matches!(
                param.kind,
                syntax_trees::item::TypeParameterKind::Const { .. }
            )
        });
    if matches!(signature.reaches, crate::body::Ceiling::Inferred) {
        if !state_sig.service_reaches.is_empty() && has_static_callback_param {
            signature.reaches = crate::body::Ceiling::Authored(
                context.lower_service_reaches(state_sig.service_reaches),
            );
        } else if state_sig.service_reaches.is_empty()
            && !state_sig.service_reach_keyword_source_spans.is_empty()
        {
            signature.reaches = crate::body::Ceiling::Authored(Vec::new());
        }
    }
    let sig_contracts: Vec<CapabilityContract> = context
        .syntax
        .items
        .capability_contracts(state_sig.contracts)
        .to_vec();
    if sig_contracts.is_empty() {
        return Ok(());
    }
    let mut sat_req_scope = requires_scope.clone();
    let mut sat_ens_scope = ensures_scope.clone();
    let sig_param_names: Vec<String> = context
        .syntax
        .items
        .state_parameters(state_sig.parameters)
        .iter()
        .map(|&param_handle| {
            context
                .syntax
                .items
                .state_parameter(param_handle)
                .name
                .as_str(context.syntax)
                .to_owned()
        })
        .collect();
    if sig_param_names.len() == sat_req_scope.formal_names.len() {
        sat_req_scope.formal_names = sig_param_names.clone();
        sat_ens_scope.formal_names = sig_param_names;
    }
    let conf_param_count = context
        .syntax
        .items
        .type_parameters(conf.type_parameters)
        .len();
    let method_spec_args = requires_scope
        .spec_type_args
        .get(conf_param_count..)
        .unwrap_or(&[]);
    let sig_const =
        const_bindings_from_type_params(context, state_sig.type_parameters, method_spec_args);
    let sig_comp = composite_const_bindings_from_type_params(
        context,
        state_sig.type_parameters,
        method_spec_args,
    );
    let sig_types =
        type_param_bindings_from_type_params(context, state_sig.type_parameters, method_spec_args);
    sat_req_scope.const_bindings.extend(sig_const.clone());
    sat_ens_scope.const_bindings.extend(sig_const);
    sat_req_scope
        .composite_const_bindings
        .extend(sig_comp.clone());
    sat_ens_scope.composite_const_bindings.extend(sig_comp);
    sat_req_scope.type_param_bindings.extend(sig_types.clone());
    sat_ens_scope.type_param_bindings.extend(sig_types);
    let trait_params = context
        .syntax
        .items
        .type_parameters(trait_def.type_parameters);
    let trait_args = context
        .syntax
        .type_references
        .type_reference_handles(conf.trait_arguments);
    for (trait_param, &arg_handle) in trait_params.iter().zip(trait_args.iter()) {
        let param_name = trait_param.name.as_str(context.syntax).to_owned();
        let arg_name_opt = match context.syntax.type_references.type_reference(arg_handle) {
            syntax_trees::types::TypeReferenceNode::Named(arg_ident) => {
                Some(arg_ident.as_str(context.syntax).to_owned())
            }
            syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) => {
                if let Ok((term, ty)) =
                    lower_scalar_term(context, requires_scope, *expr_handle, None)
                {
                    sat_req_scope
                        .const_bindings
                        .push((param_name.clone(), term.clone(), ty));
                    sat_ens_scope
                        .const_bindings
                        .push((param_name.clone(), term, ty));
                    None
                } else if let ExpressionNode::Name { members, .. } =
                    context.syntax.expressions.expression(*expr_handle)
                {
                    context
                        .syntax
                        .expressions
                        .identifier_path_members(*members)
                        .last()
                        .map(|ident| ident.as_str(context.syntax).to_owned())
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some(arg_name) = arg_name_opt {
            if let Some((_, term, ty)) = requires_scope
                .const_bindings
                .iter()
                .find(|(name, _, _)| name == &arg_name)
                .cloned()
            {
                sat_req_scope
                    .const_bindings
                    .push((param_name.clone(), term.clone(), ty));
                sat_ens_scope
                    .const_bindings
                    .push((param_name.clone(), term, ty));
            }
            if let Some(&(_, const_id)) = requires_scope
                .composite_const_bindings
                .iter()
                .find(|(name, _)| name == &arg_name)
            {
                sat_req_scope
                    .composite_const_bindings
                    .push((param_name.clone(), const_id));
                sat_ens_scope
                    .composite_const_bindings
                    .push((param_name, const_id));
            }
        }
    }
    let mut trait_has_explicit_requires = false;
    let mut trait_requires_all_trivial = true;
    for contract in &sig_contracts {
        if contract.kind == CapabilityContractKind::Requires {
            trait_has_explicit_requires = true;
            for fact in context.syntax.items.proof_facts(contract.facts) {
                let is_true = matches!(
                    fact,
                    ProofFact::Expression(expr)
                        if matches!(
                            context.syntax.expressions.expression(*expr),
                            ExpressionNode::Boolean(true)
                        )
                );
                if !is_true {
                    trait_requires_all_trivial = false;
                }
            }
        }
    }
    if trait_has_explicit_requires && trait_requires_all_trivial {
        let member_has_nontrivial_requires = context
            .syntax
            .items
            .capability_contracts(machine_decl.contracts)
            .iter()
            .filter(|c| c.kind == CapabilityContractKind::Requires)
            .flat_map(|c| context.syntax.items.proof_facts(c.facts))
            .any(|fact| {
                !matches!(
                    fact,
                    ProofFact::Expression(expr)
                        if matches!(
                            context.syntax.expressions.expression(*expr),
                            ExpressionNode::Boolean(true)
                        )
                )
            });
        if member_has_nontrivial_requires {
            return Err(crate::reject(
                machine_id,
                crate::SourceOrigin::of(machine_decl.name.source_span()),
                "conformance member requires clause is stronger than its trait requirement",
            ));
        }
    }
    for contract in sig_contracts {
        let facts: Vec<ProofFact> = context.syntax.items.proof_facts(contract.facts).to_vec();
        match contract.kind {
            CapabilityContractKind::Requires => {
                for fact in facts {
                    lower_signature_fact(
                        context,
                        &sat_req_scope,
                        fact,
                        signature,
                        false,
                        requires_clauses,
                    )?;
                }
            }
            CapabilityContractKind::Ensures => {
                for fact in facts {
                    lower_inherited_guarantee(
                        context,
                        &sat_ens_scope,
                        fact,
                        signature,
                        ensures_clauses,
                        ensures_texts,
                    )?;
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
                        lower_proof_fact(context, &sat_req_scope, fact, &mut guard_clauses)?;
                    }
                    let guard = crash_guard_from_clauses(guard_clauses, machine_id)?;
                    push_crash_route(authored_crash_routes, cause, guard);
                } else {
                    push_crash_route(
                        authored_crash_routes,
                        cause,
                        terminal_psi::CrashRouteGuard::Truth,
                    );
                }
            }
            CapabilityContractKind::EnsuresForResultCase { result_case } => {
                lower_ensures_for_result_case(
                    context,
                    machine_id,
                    &sat_ens_scope,
                    result_case,
                    facts,
                    ensures_clauses,
                )?;
            }
        }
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
                if matches!(left, Proposition::Falsehood) {
                    return Ok(left);
                }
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
                if is_integer_math_expr(context, scope, bin.left)
                    || is_integer_math_expr(context, scope, bin.right)
                {
                    let left_math = lower_integer_math_term(context, scope, bin.left)?;
                    let right_math = lower_integer_math_term(context, scope, bin.right)?;
                    return lower_integer_math_comparison(
                        scope.machine_id,
                        bin.operator,
                        left_math,
                        right_math,
                    );
                }
                if matches!(
                    bin.operator,
                    BinaryOperator::Equal | BinaryOperator::NotEqual
                ) && let Some(prop) = try_lower_boundary_float_semantics_equality(
                    context,
                    scope,
                    bin.operator,
                    bin.left,
                    bin.right,
                ) {
                    return Ok(prop);
                }
                if matches!(
                    bin.operator,
                    BinaryOperator::Equal | BinaryOperator::NotEqual
                ) && let Some(prop) = try_lower_type_equality_proposition(
                    context,
                    scope,
                    bin.operator,
                    bin.left,
                    bin.right,
                ) {
                    return Ok(prop);
                }
                if matches!(
                    bin.operator,
                    BinaryOperator::Equal | BinaryOperator::NotEqual
                ) && let Some(prop) = try_lower_boolean_equality_proposition(
                    context,
                    scope,
                    bin.operator,
                    bin.left,
                    bin.right,
                )? {
                    return Ok(prop);
                }
                let left_hint = infer_operand_scalar_hint(context, scope, bin.left);
                let right_hint = infer_operand_scalar_hint(context, scope, bin.right);
                let (left_term, left_ty) =
                    lower_scalar_term(context, scope, bin.left, left_hint.or(right_hint))?;
                let (right_term, right_ty) =
                    lower_scalar_term(context, scope, bin.right, right_hint.or(Some(left_ty)))?;
                if left_ty != right_ty
                    && matches!(left_ty, ScalarType::Integer(_))
                    && matches!(right_ty, ScalarType::Integer(_))
                    && let (Some(left_math), Some(right_math)) = (
                        IntegerMathTerm::embed(left_term.clone()),
                        IntegerMathTerm::embed(right_term.clone()),
                    )
                {
                    return match bin.operator {
                        BinaryOperator::Equal => crate::canonical::canonical_clause(
                            Proposition::IntegerMathEqual(left_math, right_math),
                            scope.machine_id,
                        ),
                        BinaryOperator::NotEqual => crate::canonical::disjunction(
                            vec![
                                Proposition::IntegerMathLessThan(
                                    left_math.clone(),
                                    right_math.clone(),
                                ),
                                Proposition::IntegerMathLessThan(right_math, left_math),
                            ],
                            scope.machine_id,
                        ),
                        BinaryOperator::Less => crate::canonical::canonical_clause(
                            Proposition::IntegerMathLessThan(left_math, right_math),
                            scope.machine_id,
                        ),
                        BinaryOperator::LessOrEqual => crate::canonical::canonical_clause(
                            Proposition::IntegerMathLessOrEqual(left_math, right_math),
                            scope.machine_id,
                        ),
                        BinaryOperator::Greater => crate::canonical::canonical_clause(
                            Proposition::IntegerMathLessThan(right_math, left_math),
                            scope.machine_id,
                        ),
                        BinaryOperator::GreaterOrEqual => crate::canonical::canonical_clause(
                            Proposition::IntegerMathLessOrEqual(right_math, left_math),
                            scope.machine_id,
                        ),
                        _ => unreachable!(),
                    };
                }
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
                    let (left, right) = if kind.is_symmetric() && left > right {
                        (right, left)
                    } else {
                        (left, right)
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
            let domain_members = context
                .syntax
                .expressions
                .identifier_path_members(membership.domain);
            if let Some(domain_def) = resolve_membership_domain(
                context,
                domain_members,
                membership.value,
                Some(expr_handle),
            ) {
                let mut parts = Vec::new();
                expand_domain_facts(context, scope, membership.value, domain_def, &mut parts)?;
                return if parts.is_empty() {
                    Ok(Proposition::Truth)
                } else {
                    crate::canonical::conjunction(parts, scope.machine_id)
                };
            }
            let domain_name = domain_members
                .last()
                .map(|ident| ident.as_str(context.syntax).to_owned())
                .unwrap_or_default();
            if context.is_declared_domain_name(&domain_name) {
                return Ok(Proposition::Truth);
            }
            if let Some(prop) = try_lower_structural_case_membership(
                context,
                scope,
                membership.value,
                &domain_name,
                context
                    .resolved
                    .expression_symbol(context.dense_index, expr_handle),
            ) {
                return Ok(prop);
            }
            Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("unknown domain in contract membership expression"),
            ))
        }
        ExpressionNode::Call(call) => {
            if let Some(feature) =
                context.cpu_feature_query(scope.machine_id, expr_handle, &call)?
            {
                return Ok(match context.target.cpu_support(feature) {
                    Some(true) => Proposition::Truth,
                    Some(false) => Proposition::Falsehood,
                    None => Proposition::CpuSupports(feature),
                });
            }
            if let Some(prop) = try_eval_compile_time_contract_call(context, scope, expr_handle) {
                return Ok(prop);
            }
            if let Some(prop) = try_lower_identity_call(context, scope, expr_handle, &call)? {
                return Ok(prop);
            }
            if let Some(symbol_resolved_trees::side_table::CoreObservation::Bytes(predicate)) =
                context.core_observation(scope.machine_id, expr_handle, &call)?
                && let Some(prop) = try_lower_byte_predicate_call(context, scope, &call, predicate)?
            {
                return Ok(prop);
            }
            if let Some(prop) =
                try_lower_callback_contract_call(context, scope, expr_handle, &call)?
            {
                return Ok(prop);
            }
            if let Some(prop) = try_inline_proposition_call(context, scope, expr_handle, &call)? {
                return Ok(prop);
            }
            Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("unsupported call expression in contract proposition"),
            ))
        }
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(members);
            if idents.len() == 1
                && let Some((substituted, caller_scope)) =
                    scope.resolve_arg_substitution(idents[0].as_str(context.syntax))
            {
                return lower_proposition(context, &caller_scope, substituted);
            }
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
                if let Some((substituted, caller_scope)) = scope.resolve_arg_substitution(name) {
                    return infer_operand_scalar_hint(context, &caller_scope, substituted);
                }
                if let Some((_, _, ty)) = scope
                    .const_bindings
                    .iter()
                    .find(|(binding_name, _, _)| binding_name == name)
                {
                    return Some(*ty);
                }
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
                    && let Some(scalar) = scope.formal_types.get(pos).and_then(|ty| ty.scalar())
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
            let literal = spelling.literal(context.syntax)?;
            let (format, _) = super::context::float_constant(&literal, None);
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
    if matches!(node, ExpressionNode::Call(_))
        && let Some(value) = context.effective_expression_const(None, expr_handle)
        && let Some(term) = scalar_term_from_prepared_const(value, expected_scalar)
    {
        return Ok(term);
    }
    match node {
        ExpressionNode::Boolean(value) => Ok((ScalarTerm::Boolean(value), ScalarType::Boolean)),
        ExpressionNode::Float(spelling) => {
            let literal = spelling.literal(context.syntax).ok_or_else(|| {
                refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("invalid float literal in contract clause"),
                )
            })?;
            let (format, ieee) = super::context::float_constant(&literal, expected_scalar);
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
            if idents.len() == 1 {
                let name = idents[0].as_str(context.syntax);
                if let Some((substituted, caller_scope)) = scope.resolve_arg_substitution(name) {
                    return lower_scalar_term(context, &caller_scope, substituted, expected_scalar);
                }
            }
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
                        scalar_field_term(scope.place_version, place_id, Vec::new(), scalar_type),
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
                    scalar_field_term(scope.place_version, self_place, full_path, scalar_type),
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
                        if let Some((substituted, caller_scope)) =
                            scope.resolve_arg_substitution(name)
                        {
                            return lower_dereferenced_scalar_term(
                                context,
                                &caller_scope,
                                substituted,
                            );
                        }
                        if let Some(pos) = scope.lookup_formal(name)
                            && let Some(place_id) = scope.formal_places.get(pos).copied().flatten()
                            && let Some(scalar_type) = scope.formal_types[pos].scalar()
                        {
                            return Ok((
                                scalar_field_term(
                                    scope.place_version,
                                    place_id,
                                    Vec::new(),
                                    scalar_type,
                                ),
                                scalar_type,
                            ));
                        }
                    }
                }
                lower_dereferenced_scalar_term(context, scope, unary.operand)
            }
            UnaryOperator::BitwiseNot => {
                let (operand, operand_ty) =
                    lower_scalar_term(context, scope, unary.operand, expected_scalar)?;
                if let ScalarType::Integer(int_ty) = operand_ty {
                    let all_ones = ScalarTerm::integer_literal(
                        int_ty,
                        if int_ty.sign() == IntegerSign::Signed {
                            bignum::BigInt::from(-1)
                        } else {
                            match int_ty.maximum_value() {
                                Some(IntegerValue::Unsigned(max)) => bignum::BigInt::from(max),
                                _ => bignum::BigInt::from(0),
                            }
                        },
                    )
                    .map_err(|_| {
                        refuse(
                            scope.machine_id,
                            Construct::Machine,
                            Unserved::Expression("invalid bitwise not in contract clause"),
                        )
                    })?;
                    let inverted = ScalarTerm::integer_bitwise_xor(int_ty, operand, all_ones)
                        .map_err(|_| {
                            refuse(
                                scope.machine_id,
                                Construct::Machine,
                                Unserved::Expression("invalid bitwise not in contract clause"),
                            )
                        })?;
                    Ok((inverted, ScalarType::Integer(int_ty)))
                } else {
                    Err(refuse(
                        scope.machine_id,
                        Construct::Machine,
                        Unserved::Expression("unsupported unary operator in contract clause"),
                    ))
                }
            }
            _ => Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("unsupported unary operator in contract clause"),
            )),
        },
        ExpressionNode::Member(member) => {
            let member_name = member.member.as_str(context.syntax);
            // Erased record references have proof columns, never runtime places.
            if let ExpressionNode::Name { members, .. } =
                context.syntax.expressions.expression(member.receiver)
                && let [name] = context.syntax.expressions.identifier_path_members(*members)
                && let Some(position) = scope.lookup_formal(name.as_str(context.syntax))
                && scope.formal_is_borrowed.get(position) == Some(&true)
                && let Some(first) = scope.formal_values.get(position).copied().flatten()
                && let ValueType::Record(owner, ..) = scope.formal_types[position]
                && let Some(record) = context.records.get(owner)
                && let StorageShape::Record(fields) = &record.shape
                && let Some(metadata) = context.record_metadata_for(owner)
                && let Some(offset) = metadata
                    .field_names
                    .iter()
                    .position(|name| name == member_name)
                && let Some(scalar) = fields
                    .get(offset)
                    .and_then(|field| field.value_type.scalar())
                && let Some(id) = first
                    .get()
                    .checked_add(offset as u64)
                    .and_then(ValueId::new)
            {
                return Ok((ScalarTerm::value(id, scalar), scalar));
            }
            if let Some(pair) = try_lower_composite_const_member(
                context,
                scope,
                member.receiver,
                member_name,
                expected_scalar,
            ) {
                return Ok(pair);
            }
            if let Some(pair) = try_eval_carrier_or_bounds_member(
                context,
                scope,
                member.receiver,
                member_name,
                expected_scalar,
            ) {
                return Ok(pair);
            }
            if let Some(pair) = try_lower_inline_call_struct_member(
                context,
                scope,
                member.receiver,
                member_name,
                expected_scalar,
            )? {
                return Ok(pair);
            }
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
                        return Ok((
                            ScalarTerm::ViewExtent {
                                root: root_place,
                                path,
                                scalar_type: u64_int,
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
                scalar_field_term(scope.place_version, root_place, path, scalar_type),
                scalar_type,
            ))
        }
        ExpressionNode::Indexed(indexed) => {
            if let Some(pair) = try_lower_composite_const_indexed(
                context,
                scope,
                indexed.collection,
                indexed.index,
                expected_scalar,
            ) {
                return Ok(pair);
            }
            if let Some(((root_place, path), elem_ty)) =
                resolve_indexed_place(context, scope, indexed.collection, indexed.index)
            {
                let scalar_type = elem_ty.scalar().ok_or_else(|| {
                    refuse(
                        scope.machine_id,
                        Construct::Machine,
                        Unserved::Expression("non-scalar indexed projection in contract clause"),
                    )
                })?;
                return Ok((
                    scalar_field_term(scope.place_version, root_place, path, scalar_type),
                    scalar_type,
                ));
            }
            if let Some((term, scalar_type)) =
                try_lower_dynamic_indexed_scalar(context, scope, indexed.collection, indexed.index)?
            {
                return Ok((term, scalar_type));
            }
            Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("unresolved indexed projection in contract clause"),
            ))
        }
        ExpressionNode::Binary(bin) => {
            if matches!(bin.operator, BinaryOperator::And | BinaryOperator::Or) {
                return Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("logical operator in scalar contract term"),
                ));
            }
            let operation = super::bodies::lower_binary_operator(bin.operator);
            let is_shift = crate::policy::shifts(operation);
            // A shift count keeps its own carrier and cannot select the value's policy.
            let hint = expected_scalar
                .or_else(|| infer_operand_scalar_hint(context, scope, bin.left))
                .or_else(|| {
                    if is_shift {
                        None
                    } else {
                        infer_operand_scalar_hint(context, scope, bin.right)
                    }
                });
            let (left, left_type) = lower_scalar_term(context, scope, bin.left, hint)?;
            let right_hint = (!is_shift).then_some(left_type);
            let (right, _) = lower_scalar_term(context, scope, bin.right, right_hint)?;
            let ScalarType::Integer(carrier) = left_type else {
                return Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("non-integer binary term in contract clause"),
                ));
            };
            let policy = match bin.operator {
                BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseOr
                | BinaryOperator::BitwiseXor => None,
                _ => binary_arithmetic_policy(context, scope, &bin),
            };
            let term =
                crate::policy::term(operation, policy, carrier, left, right).ok_or_else(|| {
                    refuse(
                        scope.machine_id,
                        Construct::Machine,
                        Unserved::Expression("invalid integer arithmetic in contract clause"),
                    )
                })?;
            Ok((term, left_type))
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
                if source_int == target_int {
                    return Ok((operand, ScalarType::Integer(target_int)));
                }
                let cast_term = ScalarTerm::integer_exact_cast(source_int, target_int, operand)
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
        ExpressionNode::Call(call) => {
            if let Some((terminal_psi::StorageLocationQuery::Alignment, operand)) =
                super::storage_location_operand(context, expr_handle, &call)
                && let Some((root, path, place_type)) =
                    resolve_contract_place(context, scope, operand)
            {
                let integer = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
                let scalar_type = ScalarType::Integer(integer);
                let mut path: Vec<_> = path.into_iter().map(ScalarReadProjection::from).collect();
                if let ValueType::Record(record, _, _) = place_type {
                    let owner = context.records.get(record).ok_or_else(|| {
                        refuse(
                            scope.machine_id,
                            Construct::Machine,
                            Unserved::Expression("missing record for storage alignment"),
                        )
                    })?;
                    match owner.shape {
                        StorageShape::Reference { .. } => path.push(ScalarReadProjection::Referent),
                        StorageShape::ElementView { .. }
                        | StorageShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { .. },
                        ) => {
                            let zero = ScalarTerm::integer(integer, IntegerValue::Unsigned(0))
                                .expect("0 fits in u64");
                            path.push(ScalarReadProjection::Index(Box::new(zero)));
                        }
                        _ => {}
                    }
                }
                path.push(ScalarReadProjection::Alignment);
                return Ok((
                    ScalarTerm::StructuralRead {
                        root,
                        path,
                        scalar_type,
                    },
                    scalar_type,
                ));
            }
            if intrinsic_expression(context, expr_handle) == Some(IntrinsicDeclaration::Old) {
                let args = context
                    .syntax
                    .expressions
                    .expression_handles(call.arguments);
                if args.len() == 1 {
                    let old_scope = scope.with_place_version(ContentPlaceVersion::Entry);
                    return lower_scalar_term(context, &old_scope, args[0], expected_scalar);
                }
            }
            if let Some(pair) =
                try_inline_scalar_call(context, scope, expr_handle, &call, expected_scalar)?
            {
                return Ok(pair);
            }
            if let Some(prop) =
                try_lower_callback_contract_call(context, scope, expr_handle, &call)?
            {
                match prop {
                    Proposition::Truth => {
                        return Ok((ScalarTerm::Boolean(true), ScalarType::Boolean));
                    }
                    Proposition::Falsehood => {
                        return Ok((ScalarTerm::Boolean(false), ScalarType::Boolean));
                    }
                    _ => {}
                }
            }
            Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("unsupported expression in contract scalar term"),
            ))
        }
        _ => Err(refuse(
            scope.machine_id,
            Construct::Machine,
            Unserved::Expression("unsupported expression in contract scalar term"),
        )),
    }
}

fn binary_arithmetic_policy(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    binary: &syntax_trees::expression::TableBinaryExpression,
) -> Option<crate::body::Policy> {
    crate::body::Policy::of_domain(binary.policy)
        .or_else(|| infer_operand_arithmetic_policy(context, scope, binary.left))
        .or_else(|| match binary.operator {
            BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight => None,
            _ => infer_operand_arithmetic_policy(context, scope, binary.right),
        })
}

fn infer_operand_arithmetic_policy(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> Option<crate::body::Policy> {
    if let Some(raw_ty) = context.effective_expression_type(None, expr_handle) {
        let concrete = substitute_generic_param_type(context, raw_ty, scope.spec_type_args);
        if let Some(row) = context.typed.type_pool.row(concrete)
            && row.kind == TypeKind::PolicyInteger
        {
            return match row.data_second {
                1 => Some(crate::body::Policy::Wrapping),
                2 => Some(crate::body::Policy::Saturating),
                _ => None,
            };
        }
    }
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() != 1 {
                return None;
            }
            let name = idents[0].as_str(context.syntax);
            if let Some((substituted, caller_scope)) = scope.resolve_arg_substitution(name) {
                return infer_operand_arithmetic_policy(context, &caller_scope, substituted);
            }
            if name == "result" {
                return scope.result_policy;
            }
            if let Some(pos) = scope.lookup_formal(name)
                && let ValueType::Scalar(_, qual) = scope.formal_types[pos]
            {
                return qual.policy;
            }
            if let Some((_, _, record_id)) = &scope.self_structural
                && let Some((_, ValueType::Scalar(_, qual))) =
                    lookup_record_or_sum_field(context, *record_id, name, scope.active_case)
            {
                return qual.policy;
            }
            None
        }
        ExpressionNode::Cast(cast) => match cast.domain {
            numerics::arithmetic::ArithmeticDomain::Wrapping => Some(crate::body::Policy::Wrapping),
            numerics::arithmetic::ArithmeticDomain::Saturating => {
                Some(crate::body::Policy::Saturating)
            }
            _ => {
                super::declarations::policy_for_type_reference_qualified(context, cast.target_type)
            }
        },
        ExpressionNode::Member(member) => {
            let (_, field_ty) =
                resolve_member_place(context, scope, member.receiver, &member.member)?;
            match field_ty {
                ValueType::Scalar(_, qual) => qual.policy,
                _ => None,
            }
        }
        ExpressionNode::Binary(bin) => binary_arithmetic_policy(context, scope, bin),
        ExpressionNode::Unary(unary) => {
            infer_operand_arithmetic_policy(context, scope, unary.operand)
        }
        _ => None,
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
    let (root, path, ValueType::Record(record, _, _)) =
        resolve_contract_place(context, scope, expr_handle)?
    else {
        return None;
    };
    Some((root, path, record))
}

// A borrowed scalar has a place even when it has no record declaration.
// Keep its type through projections and let the observer choose what to read.
fn resolve_contract_place(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> Option<(PlaceId, Vec<CanonicalStructuralPathSegment>, ValueType)> {
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() != 1 {
                return None;
            }
            let name = idents[0].as_str(context.syntax);
            if let Some((substituted, caller_scope)) = scope.resolve_arg_substitution(name) {
                return resolve_contract_place(context, &caller_scope, substituted);
            }
            if name == "self"
                && let Some((place_id, ref path, record_id)) = scope.self_structural
            {
                Some((place_id, path.clone(), ValueType::record(record_id)))
            } else if name == "result"
                && let Some((place_id, record_id)) = scope.result_place
            {
                Some((place_id, Vec::new(), ValueType::record(record_id)))
            } else if let Some(pos) = scope.lookup_formal(name) {
                let place_id = scope.formal_places.get(pos).copied().flatten()?;
                Some((place_id, Vec::new(), scope.formal_types[pos]))
            } else if let Some((self_place, ref self_path, owner_record)) = scope.self_structural
                && let Some((extra_segments, field_type)) =
                    lookup_record_or_sum_field(context, owner_record, name, scope.active_case)
            {
                let mut full_path = self_path.clone();
                full_path.extend(extra_segments);
                Some((self_place, full_path, field_type))
            } else {
                None
            }
        }
        ExpressionNode::Call(call)
            if intrinsic_expression(context, expr_handle) == Some(IntrinsicDeclaration::Old) =>
        {
            let args = context
                .syntax
                .expressions
                .expression_handles(call.arguments);
            if args.len() == 1 {
                resolve_contract_place(context, scope, args[0])
            } else {
                None
            }
        }
        ExpressionNode::Borrow(borrow) => resolve_contract_place(context, scope, borrow.target),
        ExpressionNode::Member(inner) => {
            let ((root_place, inner_path), inner_ty) =
                resolve_member_place(context, scope, inner.receiver, &inner.member)?;
            Some((root_place, inner_path, inner_ty))
        }
        ExpressionNode::Indexed(indexed) => {
            if let ExpressionNode::Range(range) =
                context.syntax.expressions.expression(indexed.index)
                && !range.start.is_valid()
                && !range.end.is_valid()
            {
                return resolve_contract_place(context, scope, indexed.collection);
            }
            let ((root_place, inner_path), inner_ty) =
                resolve_indexed_place(context, scope, indexed.collection, indexed.index)?;
            Some((root_place, inner_path, inner_ty))
        }
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference => {
            resolve_contract_place(context, scope, unary.operand)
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
    let raw_index = match context.syntax.expressions.expression(index_expr) {
        ExpressionNode::Integer(literal) => literal.value_u64()?,
        _ => u64::try_from(try_eval_const_int_expr(context, scope, index_expr)?).ok()?,
    };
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

pub(super) fn lookup_record_or_sum_field(
    context: &SideTableContext<'_>,
    record_id: StructuralTypeId,
    field_name: &str,
    active_case: Option<StructuralCaseId>,
) -> Option<(Vec<CanonicalStructuralPathSegment>, ValueType)> {
    let metadata = context.record_metadata_for(record_id)?;
    let record = context.records.get(record_id)?;
    match &record.shape {
        StorageShape::Record(fields) => {
            if let Some(field) = record.erased.iter().find(|field| {
                if let Some(ordinal) = field.value_parameter {
                    context
                        .value_parameter(record_id, ordinal)
                        .is_some_and(|parameter| {
                            parameter.name.as_str(context.syntax) == field_name
                        })
                } else {
                    field.identity == field_name
                }
            }) {
                return Some((
                    vec![CanonicalStructuralPathSegment::Field(field.id)],
                    field.value_type,
                ));
            }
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
        TypeId::F32 => Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)),
        TypeId::F64 => Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)),
        _ => {
            let row = context.typed.type_pool.row(type_id)?;
            match row.kind {
                typed_trees::side_table::TypeKind::Int => {
                    context.integer_type(type_id).map(ScalarType::Integer)
                }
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
    expression: ExpressionHandle,
) -> Option<Proposition> {
    if intrinsic_expression(context, expression) == Some(IntrinsicDeclaration::FixedWidthInteger) {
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
    for (param_idx, (param, &raw_arg)) in params.iter().zip(spec_type_args.iter()).enumerate() {
        // `TypeParameterKind::Value` binders are lowered as real runtime formals in
        // `declarations.rs` / `bodies.rs` / `ClauseScope::formal_names`, not compile-time literals.
        if matches!(param.kind, TypeParameterKind::Value { .. })
            || matches!(param.kind, TypeParameterKind::Const { type_reference }
                if context.service_implementation(raw_arg, type_reference).is_some())
        {
            continue;
        }
        let carrier_from_param = match param.kind {
            TypeParameterKind::Const { type_reference } => context
                .type_reference_type(type_reference)
                .and_then(|ty| scalar_type_from_type_id(context, ty)),
            _ => None,
        };
        if let Some(&(_, override_val)) = context
            .active_const_overrides
            .iter()
            .find(|&&(ci, _)| ci == param_idx)
        {
            let int_ty = match carrier_from_param {
                Some(ScalarType::Integer(ty)) => ty,
                _ => match IntegerType::new(IntegerSign::Unsigned, 64) {
                    Ok(ty) => ty,
                    Err(_) => continue,
                },
            };
            if let Ok(term) =
                ScalarTerm::integer_literal(int_ty, bignum::BigInt::from(override_val))
            {
                bindings.push((
                    param.name.as_str(context.syntax).to_owned(),
                    term,
                    ScalarType::Integer(int_ty),
                ));
            }
            continue;
        }
        if let Some(const_id) = prepared_source::side_table::decode_spec_const_value(raw_arg) {
            if let Some(const_val) = context.prepared.const_value(const_id)
                && let Some((term, scalar_ty)) =
                    scalar_term_from_prepared_const(const_val, carrier_from_param)
            {
                bindings.push((
                    param.name.as_str(context.syntax).to_owned(),
                    term,
                    scalar_ty,
                ));
            }
            continue;
        }
        if let Some(type_id) = TypeId::new(raw_arg)
            && let Some(row) = context.typed.type_pool.row(type_id)
            && row.kind == TypeKind::ConstInteger
        {
            let carrier_from_arg = TypeId::new(row.data_first)
                .and_then(|carrier_id| scalar_type_from_type_id(context, carrier_id));
            let Some(ScalarType::Integer(int_ty)) = carrier_from_arg.or(carrier_from_param) else {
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
            continue;
        }
        // Stage 04 encodes `const_literal` static arguments directly as `(value as u32).max(1)`
        // (never setting the 0x4000_0000 symbol-tag bit).
        if matches!(
            param.kind,
            TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
        ) && (raw_arg & 0x4000_0000) == 0
        {
            let int_ty = match carrier_from_param {
                Some(ScalarType::Integer(ty)) => ty,
                _ => match IntegerType::new(IntegerSign::Unsigned, 64) {
                    Ok(ty) => ty,
                    Err(_) => continue,
                },
            };
            if let Ok(term) = ScalarTerm::integer_literal(int_ty, bignum::BigInt::from(raw_arg)) {
                bindings.push((
                    param.name.as_str(context.syntax).to_owned(),
                    term,
                    ScalarType::Integer(int_ty),
                ));
            }
        }
    }
    bindings
}

fn composite_const_bindings_from_type_params(
    context: &SideTableContext<'_>,
    type_params: arena::HandleSpan<syntax_trees::item::TypeParameter>,
    spec_type_args: &[u32],
) -> Vec<(String, prepared_source::side_table::ConstValueId)> {
    let mut bindings = Vec::new();
    let params = context.syntax.items.type_parameters(type_params);
    for (param, &raw_arg) in params.iter().zip(spec_type_args.iter()) {
        if !matches!(
            param.kind,
            TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
        ) {
            continue;
        }
        if let Some(const_id) = prepared_source::side_table::decode_spec_const_value(raw_arg)
            && matches!(
                context.prepared.const_value(const_id),
                Some(prepared_source::side_table::PreparedConstValue::EvaluatedRef { .. })
            )
        {
            bindings.push((param.name.as_str(context.syntax).to_owned(), const_id));
        }
    }
    bindings
}

fn try_lower_composite_const_member(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    receiver: ExpressionHandle,
    member_name: &str,
    expected_scalar: Option<ScalarType>,
) -> Option<(ScalarTerm, ScalarType)> {
    if scope.composite_const_bindings.is_empty() || !receiver.is_valid() {
        return None;
    }
    let ExpressionNode::Name { members, .. } = context.syntax.expressions.expression(receiver)
    else {
        return None;
    };
    let idents = context.syntax.expressions.identifier_path_members(*members);
    if idents.len() != 1 {
        return None;
    }
    let param_name = idents[0].as_str(context.syntax);
    let &(_, const_id) = scope
        .composite_const_bindings
        .iter()
        .find(|(name, _)| name == param_name)?;
    let field_val = context.prepared.const_record_field(const_id, member_name)?;
    scalar_term_from_prepared_const(field_val, expected_scalar)
}

fn try_lower_composite_const_indexed(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    collection: ExpressionHandle,
    index_expr: ExpressionHandle,
    expected_scalar: Option<ScalarType>,
) -> Option<(ScalarTerm, ScalarType)> {
    if scope.composite_const_bindings.is_empty() || !collection.is_valid() || !index_expr.is_valid()
    {
        return None;
    }
    let ExpressionNode::Name { members, .. } = context.syntax.expressions.expression(collection)
    else {
        return None;
    };
    let idents = context.syntax.expressions.identifier_path_members(*members);
    if idents.len() != 1 {
        return None;
    }
    let param_name = idents[0].as_str(context.syntax);
    let &(_, const_id) = scope
        .composite_const_bindings
        .iter()
        .find(|(name, _)| name == param_name)?;
    let index_val = match context.syntax.expressions.expression(index_expr) {
        ExpressionNode::Integer(lit) => lit.value_u64().and_then(|v| usize::try_from(v).ok()),
        _ => None,
    }?;
    let elem_val = context.prepared.const_array_element(const_id, index_val)?;
    scalar_term_from_prepared_const(elem_val, expected_scalar)
}

fn type_param_bindings_from_type_params(
    context: &SideTableContext<'_>,
    type_params: arena::HandleSpan<syntax_trees::item::TypeParameter>,
    spec_type_args: &[u32],
) -> Vec<(symbol_resolved_trees::side_table::SymbolId, TypeId)> {
    let mut bindings = Vec::new();
    let params = context.syntax.items.type_parameters(type_params);
    for (param, &raw_arg) in params.iter().zip(spec_type_args.iter()) {
        if matches!(param.kind, TypeParameterKind::Value { .. })
            || matches!(param.kind, TypeParameterKind::Const { type_reference }
                if (raw_arg & 0x4000_0000) == 0 && context.service_implementation(raw_arg, type_reference).is_none())
        {
            continue;
        }
        if let Some(type_id) = TypeId::new(raw_arg)
            && let Some(symbol) = context.resolved.parameter_symbol(param.name.source_span())
        {
            bindings.push((symbol, type_id));
        }
    }
    bindings
}

pub(super) fn is_identity(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> bool {
    intrinsic_expression(context, expression) == Some(IntrinsicDeclaration::Identity)
        || content::foundation_identity(context, call)
}

fn is_address_bound_expr(context: &SideTableContext<'_>, expr_handle: ExpressionHandle) -> bool {
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            idents.len() == 2
                && idents[0].as_str(context.syntax) == "address"
                && idents[1].as_str(context.syntax) == "Bound"
        }
        ExpressionNode::Member(member) => {
            if member.member.as_str(context.syntax) != "Bound" {
                return false;
            }
            if let ExpressionNode::Name { members, .. } =
                context.syntax.expressions.expression(member.receiver)
            {
                let idents = context.syntax.expressions.identifier_path_members(*members);
                return idents.len() == 1 && idents[0].as_str(context.syntax) == "address";
            }
            false
        }
        _ => false,
    }
}

const CORE_NAT_MODULE: &[&str] = &["language", "core", "math", "nat"];

#[derive(Clone, Copy, PartialEq, Eq)]
enum CoreNatBinaryOp {
    Add,
    Multiply,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MathIntegerCastTarget {
    Int,
    Nat,
}

fn core_nat_binary_op(
    context: &SideTableContext<'_>,
    call: &syntax_trees::expression::TableCallExpression,
) -> Option<CoreNatBinaryOp> {
    if !call.callee.is_valid() {
        return None;
    }
    let ExpressionNode::Name { members, .. } = context.syntax.expressions.expression(call.callee)
    else {
        return None;
    };
    let path = context.syntax.expressions.identifier_path_members(*members);
    if super::access::library_member(context, path, CORE_NAT_MODULE, "add") {
        Some(CoreNatBinaryOp::Add)
    } else if super::access::library_member(context, path, CORE_NAT_MODULE, "mul") {
        Some(CoreNatBinaryOp::Multiply)
    } else {
        None
    }
}

fn math_integer_cast_target(
    context: &SideTableContext<'_>,
    type_ref: syntax_trees::types::TypeReferenceHandle,
) -> Option<MathIntegerCastTarget> {
    if !type_ref.is_valid() {
        return None;
    }
    match context.syntax.type_references.type_reference(type_ref) {
        syntax_trees::types::TypeReferenceNode::Named(ident) => {
            if ident.as_str(context.syntax) == "Int" {
                Some(MathIntegerCastTarget::Int)
            } else if super::access::library_member(
                context,
                std::slice::from_ref(ident),
                CORE_NAT_MODULE,
                "Nat",
            ) {
                Some(MathIntegerCastTarget::Nat)
            } else {
                None
            }
        }
        _ => None,
    }
}

use symbol_resolved_trees::side_table::IntrinsicDeclaration;

fn intrinsic_expression(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
) -> Option<IntrinsicDeclaration> {
    let symbol = context.effective_expression_symbol(None, expression)?;
    context.resolved.intrinsic(symbol.raw())
}

fn is_non_negative_integer_math_term(term: &IntegerMathTerm) -> bool {
    match term {
        IntegerMathTerm::IntegerLiteral(literal) => !literal.negative(),
        IntegerMathTerm::MathValue { source_type, .. } => {
            source_type.sign() == IntegerSign::Unsigned
        }
        IntegerMathTerm::Embed(scalar) => matches!(
            scalar.scalar_type(),
            ScalarType::Integer(int_type) if int_type.sign() == IntegerSign::Unsigned
        ),
        IntegerMathTerm::Add(left, right) | IntegerMathTerm::Multiply(left, right) => {
            is_non_negative_integer_math_term(left) && is_non_negative_integer_math_term(right)
        }
        IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => false,
    }
}

fn is_integer_math_expr(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> bool {
    if !expr_handle.is_valid() {
        return false;
    }
    if is_address_bound_expr(context, expr_handle) {
        return true;
    }
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::Call(call) => {
            matches!(
                intrinsic_expression(context, expr_handle),
                Some(
                    IntrinsicDeclaration::Embed
                        | IntrinsicDeclaration::IntegerQuotient
                        | IntrinsicDeclaration::IntegerRemainder
                )
            ) || core_nat_binary_op(context, call).is_some()
        }
        ExpressionNode::Cast(cast) => {
            cast.domain == numerics::arithmetic::ArithmeticDomain::Exact
                && math_integer_cast_target(context, cast.target_type).is_some()
        }
        ExpressionNode::Binary(bin) => {
            // Remainder follows its operands. An exact machine remainder
            // retains the carrier's divisor and signed overflow obligations.
            is_integer_math_expr(context, scope, bin.left)
                || is_integer_math_expr(context, scope, bin.right)
        }
        ExpressionNode::Unary(unary) => is_integer_math_expr(context, scope, unary.operand),
        ExpressionNode::StructLiteral(_) => matches!(
            intrinsic_expression(context, expr_handle),
            Some(IntrinsicDeclaration::NaturalZero | IntrinsicDeclaration::NaturalSuccessor)
        ),
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() == 1
                && let Some((substituted, caller_scope)) =
                    scope.resolve_arg_substitution(idents[0].as_str(context.syntax))
            {
                return is_integer_math_expr(context, &caller_scope, substituted);
            }
            intrinsic_expression(context, expr_handle) == Some(IntrinsicDeclaration::NaturalZero)
        }
        _ => false,
    }
}

fn lower_integer_math_comparison(
    machine_id: MachineId,
    operator: BinaryOperator,
    left: IntegerMathTerm,
    right: IntegerMathTerm,
) -> Checked<Proposition> {
    match operator {
        BinaryOperator::Equal => {
            let (left, right) = if left > right {
                (right, left)
            } else {
                (left, right)
            };
            Ok(Proposition::IntegerMathEqual(left, right))
        }
        BinaryOperator::NotEqual => crate::canonical::disjunction(
            vec![
                Proposition::IntegerMathLessThan(left.clone(), right.clone()),
                Proposition::IntegerMathLessThan(right, left),
            ],
            machine_id,
        ),
        BinaryOperator::Less => Ok(Proposition::IntegerMathLessThan(left, right)),
        BinaryOperator::LessOrEqual => Ok(Proposition::IntegerMathLessOrEqual(left, right)),
        BinaryOperator::Greater => Ok(Proposition::IntegerMathLessThan(right, left)),
        BinaryOperator::GreaterOrEqual => Ok(Proposition::IntegerMathLessOrEqual(right, left)),
        _ => Err(refuse(
            machine_id,
            Construct::Machine,
            Unserved::Expression("unsupported mathematical integer comparison"),
        )),
    }
}

fn lower_integer_math_term(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> Checked<IntegerMathTerm> {
    if is_address_bound_expr(context, expr_handle) {
        return Ok(IntegerMathTerm::literal(IntegerValue::Unsigned(
            1_u128 << 64,
        )));
    }
    let node = context.syntax.expressions.expression(expr_handle).clone();
    match node {
        ExpressionNode::Call(call) => {
            let selected = intrinsic_expression(context, expr_handle);
            let args = context
                .syntax
                .expressions
                .expression_handles(call.arguments);
            if selected == Some(IntrinsicDeclaration::Embed) {
                if args.len() != 1 {
                    return Err(refuse(
                        scope.machine_id,
                        Construct::Machine,
                        Unserved::Expression("embed requires exactly one argument"),
                    ));
                }
                let (scalar_term, scalar_ty) = lower_scalar_term(context, scope, args[0], None)?;
                if !matches!(scalar_ty, ScalarType::Integer(_)) {
                    return Err(refuse(
                        scope.machine_id,
                        Construct::Machine,
                        Unserved::Expression("embed requires an integer operand"),
                    ));
                }
                return IntegerMathTerm::embed(scalar_term).ok_or_else(|| {
                    refuse(
                        scope.machine_id,
                        Construct::Machine,
                        Unserved::Expression("embed requires an integer operand"),
                    )
                });
            }
            if matches!(
                selected,
                Some(
                    IntrinsicDeclaration::IntegerQuotient | IntrinsicDeclaration::IntegerRemainder
                )
            ) && args.len() == 2
            {
                let dividend = lower_integer_math_term(context, scope, args[0])?;
                let divisor = lower_integer_math_term(context, scope, args[1])?;
                return Ok(if selected == Some(IntrinsicDeclaration::IntegerQuotient) {
                    IntegerMathTerm::Quotient(Box::new(dividend), Box::new(divisor))
                } else {
                    IntegerMathTerm::Remainder(Box::new(dividend), Box::new(divisor))
                });
            }
            if let Some(nat_op) = core_nat_binary_op(context, &call)
                && args.len() == 2
            {
                let left = lower_integer_math_term(context, scope, args[0])?;
                let right = lower_integer_math_term(context, scope, args[1])?;
                return Ok(match nat_op {
                    CoreNatBinaryOp::Add => IntegerMathTerm::Add(Box::new(left), Box::new(right)),
                    CoreNatBinaryOp::Multiply => {
                        IntegerMathTerm::Multiply(Box::new(left), Box::new(right))
                    }
                });
            }
            if let Some((params, body_expr)) =
                resolve_inline_callable_body(context, scope, expr_handle, &call)
                && params.len() == args.len()
            {
                let bindings: Vec<(String, ExpressionHandle)> =
                    params.into_iter().zip(args.iter().copied()).collect();
                if let Some(inlined_scope) = scope.push_arg_substitutions(bindings) {
                    return lower_integer_math_term(context, &inlined_scope, body_expr);
                }
            }
            Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("unsupported call in mathematical integer term"),
            ))
        }
        ExpressionNode::Cast(cast) => {
            if cast.domain != numerics::arithmetic::ArithmeticDomain::Exact {
                return Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("unsupported cast in mathematical integer term"),
                ));
            }
            let Some(target) = math_integer_cast_target(context, cast.target_type) else {
                return Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("unsupported cast in mathematical integer term"),
                ));
            };
            let term = lower_integer_math_term(context, scope, cast.value)?;
            if target == MathIntegerCastTarget::Nat && !is_non_negative_integer_math_term(&term) {
                return Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression(
                        "cast to Nat requires non-negative mathematical integer term",
                    ),
                ));
            }
            Ok(term)
        }
        ExpressionNode::StructLiteral(literal) => {
            let fields = context.syntax.expressions.struct_fields(literal.fields);
            if intrinsic_expression(context, expr_handle) == Some(IntrinsicDeclaration::NaturalZero)
                && fields.is_empty()
            {
                return Ok(IntegerMathTerm::literal(IntegerValue::Unsigned(0)));
            }
            if intrinsic_expression(context, expr_handle)
                == Some(IntrinsicDeclaration::NaturalSuccessor)
                && let [previous] = fields
                && previous.name.as_str(context.syntax) == "prev"
            {
                let inner = lower_integer_math_term(context, scope, previous.value)?;
                return Ok(IntegerMathTerm::Add(
                    Box::new(inner),
                    Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
                ));
            }
            Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("unsupported expression in mathematical integer term"),
            ))
        }
        ExpressionNode::Integer(literal) => {
            if literal.landing().is_some() {
                return Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("typed literal in mathematical term requires embed"),
                ));
            }
            let magnitude = literal.magnitude_u128().ok_or_else(|| {
                refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("mathematical integer literal exceeds 128 bits"),
                )
            })?;
            let math_lit =
                IntegerMathLiteral::new(literal.is_negative() && magnitude != 0, magnitude)
                    .map_err(|_| {
                        refuse(
                            scope.machine_id,
                            Construct::Machine,
                            Unserved::Expression("invalid mathematical integer literal"),
                        )
                    })?;
            Ok(IntegerMathTerm::IntegerLiteral(math_lit))
        }
        ExpressionNode::Binary(bin) => {
            let left = lower_integer_math_term(context, scope, bin.left)?;
            let right = lower_integer_math_term(context, scope, bin.right)?;
            match bin.operator {
                BinaryOperator::Add => Ok(IntegerMathTerm::Add(Box::new(left), Box::new(right))),
                BinaryOperator::Subtract => {
                    Ok(IntegerMathTerm::Subtract(Box::new(left), Box::new(right)))
                }
                BinaryOperator::Multiply => {
                    Ok(IntegerMathTerm::Multiply(Box::new(left), Box::new(right)))
                }
                BinaryOperator::Modulo => {
                    Ok(IntegerMathTerm::Remainder(Box::new(left), Box::new(right)))
                }
                _ => Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("unsupported operator in mathematical integer term"),
                )),
            }
        }
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(members);
            if intrinsic_expression(context, expr_handle) == Some(IntrinsicDeclaration::NaturalZero)
            {
                return Ok(IntegerMathTerm::literal(IntegerValue::Unsigned(0)));
            }
            if idents.len() == 1 {
                let name = idents[0].as_str(context.syntax);
                if let Some((substituted, caller_scope)) = scope.resolve_arg_substitution(name) {
                    return lower_integer_math_term(context, &caller_scope, substituted);
                }
                if let Some((_, term, ScalarType::Integer(_))) = scope
                    .const_bindings
                    .iter()
                    .find(|(binding_name, _, _)| binding_name == name)
                    && let Some(embedded) = IntegerMathTerm::embed(term.clone())
                {
                    return Ok(embedded);
                }
            }
            if let Some(symbol_id) = context.effective_expression_symbol(None, expr_handle)
                && let Some(const_val) = context.prepared.symbol_const_value(symbol_id.raw())
            {
                match const_val {
                    prepared_source::side_table::PreparedConstValue::Uint(v) => {
                        return Ok(IntegerMathTerm::literal(IntegerValue::Unsigned(
                            u128::from(v),
                        )));
                    }
                    prepared_source::side_table::PreparedConstValue::Int(v) => {
                        return Ok(IntegerMathTerm::literal(IntegerValue::Signed(i128::from(
                            v,
                        ))));
                    }
                    _ => {}
                }
            }
            Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("runtime value in mathematical term without embed"),
            ))
        }
        _ => Err(refuse(
            scope.machine_id,
            Construct::Machine,
            Unserved::Expression("unsupported expression in mathematical integer term"),
        )),
    }
}

fn negate_proposition(prop: Proposition) -> Proposition {
    match prop {
        Proposition::Truth => Proposition::Falsehood,
        Proposition::Falsehood => Proposition::Truth,
        other => Proposition::Implication {
            premise: Box::new(other),
            conclusion: Box::new(Proposition::Falsehood),
        },
    }
}

fn is_proposition_like_expr(context: &SideTableContext<'_>, expr_handle: ExpressionHandle) -> bool {
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::Call(_) | ExpressionNode::Membership(_) => true,
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => true,
        ExpressionNode::Binary(bin) => matches!(
            bin.operator,
            BinaryOperator::And
                | BinaryOperator::Or
                | BinaryOperator::Equal
                | BinaryOperator::NotEqual
                | BinaryOperator::Less
                | BinaryOperator::LessOrEqual
                | BinaryOperator::Greater
                | BinaryOperator::GreaterOrEqual
        ),
        _ => false,
    }
}

fn try_lower_boolean_equality_proposition(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    operator: BinaryOperator,
    left: ExpressionHandle,
    right: ExpressionHandle,
) -> Checked<Option<Proposition>> {
    let left_bool = match context.syntax.expressions.expression(left) {
        ExpressionNode::Boolean(value) => Some(*value),
        _ => None,
    };
    let right_bool = match context.syntax.expressions.expression(right) {
        ExpressionNode::Boolean(value) => Some(*value),
        _ => None,
    };
    let (bool_val, other_expr) = match (left_bool, right_bool) {
        (Some(val), None) if is_proposition_like_expr(context, right) => (val, right),
        (None, Some(val)) if is_proposition_like_expr(context, left) => (val, left),
        _ => return Ok(None),
    };
    let prop = lower_proposition(context, scope, other_expr)?;
    let keep_positive = match operator {
        BinaryOperator::Equal => bool_val,
        BinaryOperator::NotEqual => !bool_val,
        _ => return Ok(None),
    };
    Ok(Some(if keep_positive {
        prop
    } else {
        negate_proposition(prop)
    }))
}

fn lower_dereferenced_scalar_term(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    operand: ExpressionHandle,
) -> Checked<(ScalarTerm, ScalarType)> {
    if let ExpressionNode::Cast(cast) = context.syntax.expressions.expression(operand)
        && let ExpressionNode::Borrow(borrow) = context.syntax.expressions.expression(cast.value)
        && borrow.access == language_core::ReferenceAccess::Shared
        && let Some(target_type_id) = context.type_reference_type(
            match *context
                .syntax
                .type_references
                .type_reference(cast.target_type)
            {
                syntax_trees::types::TypeReferenceNode::Reference {
                    referee,
                    access: language_core::ReferenceAccess::Shared,
                    ..
                } => referee,
                _ => cast.target_type,
            },
        )
        && let Some(ScalarType::Integer(target_int)) = scalar_type_from_type_id(
            context,
            substitute_generic_param_type(context, target_type_id, scope.spec_type_args),
        )
    {
        let (inner_term, inner_scalar) = lower_scalar_term(context, scope, borrow.target, None)?;
        if let ScalarType::IeeeFloat(format) = inner_scalar
            && target_int == format.bits_type()
            && let Ok(term) = ScalarTerm::ieee_float_bits(format, inner_term)
        {
            return Ok((term, ScalarType::Integer(target_int)));
        }
    }
    if let ExpressionNode::Borrow(borrow) = context.syntax.expressions.expression(operand) {
        return lower_scalar_term(context, scope, borrow.target, None);
    }
    if let ExpressionNode::Name { members, .. } = context.syntax.expressions.expression(operand) {
        let idents = context.syntax.expressions.identifier_path_members(*members);
        if idents.len() == 1 {
            let name = idents[0].as_str(context.syntax);
            if let Some((subst_expr, eval_scope)) = scope.resolve_arg_substitution(name) {
                return lower_dereferenced_scalar_term(context, &eval_scope, subst_expr);
            }
            if let Some(position) = scope.lookup_formal(name)
                && scope.formal_is_borrowed.get(position) == Some(&true)
                && let Some(value) = scope.formal_values.get(position).copied().flatten()
                && let Some(scalar) = scope.formal_types[position].scalar()
            {
                return Ok((ScalarTerm::value(value, scalar), scalar));
            }
            if let Some(pos) = scope.lookup_formal(name)
                && let Some(place_id) = scope.formal_places.get(pos).copied().flatten()
                && let Some(scalar_type) = scope.formal_types[pos].scalar()
            {
                return Ok((
                    scalar_field_term(scope.place_version, place_id, Vec::new(), scalar_type),
                    scalar_type,
                ));
            }
        }
    }
    if let ExpressionNode::Call(call) = context.syntax.expressions.expression(operand)
        && intrinsic_expression(context, operand) == Some(IntrinsicDeclaration::Old)
    {
        let args = context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        if args.len() == 1 {
            let old_scope = scope.with_place_version(ContentPlaceVersion::Entry);
            return lower_dereferenced_scalar_term(context, &old_scope, args[0]);
        }
    }
    Err(refuse(
        scope.machine_id,
        Construct::Machine,
        Unserved::Expression("unsupported dereference in contract clause"),
    ))
}

fn try_lower_dynamic_indexed_scalar(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    collection_expr: ExpressionHandle,
    index_expr: ExpressionHandle,
) -> Checked<Option<(ScalarTerm, ScalarType)>> {
    let Some((root_place, path, owner_record)) =
        resolve_structural_place(context, scope, collection_expr)
    else {
        return Ok(None);
    };
    let Some(record) = context.records.get(owner_record) else {
        return Ok(None);
    };
    let elem_scalar = match record.shape {
        StorageShape::FixedArray { element, .. } | StorageShape::ElementView { element, .. } => {
            match context.records.get(element).map(|row| &row.shape) {
                Some(StorageShape::PrimitiveScalar { scalar_type, .. }) => Some(*scalar_type),
                _ => None,
            }
        }
        StorageShape::ByteSequence(_) => Some(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
        )),
        _ => None,
    };
    let Some(scalar_type) = elem_scalar else {
        return Ok(None);
    };
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"));
    let (index_term, _) = lower_scalar_term(context, scope, index_expr, Some(u64_scalar))?;
    let mut read_path: Vec<ScalarReadProjection> =
        path.into_iter().map(ScalarReadProjection::from).collect();
    read_path.push(ScalarReadProjection::Index(Box::new(index_term)));
    Ok(Some((
        ScalarTerm::StructuralRead {
            root: root_place,
            path: read_path,
            scalar_type,
        },
        scalar_type,
    )))
}

fn resolve_static_type_arg_for_call(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    call: &syntax_trees::expression::TableCallExpression,
) -> Option<TypeId> {
    let first_static_arg = call.machine_arguments.first().or_else(|| {
        call.callee.is_valid().then(|| {
            if let ExpressionNode::Name {
                application: Some(app),
                ..
            } = context.syntax.expressions.expression(call.callee)
            {
                app.arguments.first()
            } else {
                None
            }
        })?
    });
    if let Some(first_arg) = first_static_arg {
        if first_arg.type_reference.is_valid()
            && let Some(raw_ty) = context.type_reference_type(first_arg.type_reference)
        {
            return Some(substitute_generic_param_type(
                context,
                raw_ty,
                scope.spec_type_args,
            ));
        }
        if first_arg.path.len() == 1 {
            let symbol = context
                .resolved
                .static_argument_symbol(context.dense_index, first_arg)?;
            if let Some(&(_, ty)) = scope
                .type_param_bindings
                .iter()
                .find(|(parameter, _)| *parameter == symbol)
            {
                return Some(ty);
            }
        }
    }
    scope.spec_type_args.first().copied().and_then(TypeId::new)
}

fn try_eval_carrier_or_bounds_member(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    receiver_expr: ExpressionHandle,
    member_name: &str,
    expected_scalar: Option<ScalarType>,
) -> Option<(ScalarTerm, ScalarType)> {
    let ExpressionNode::Call(call) = context.syntax.expressions.expression(receiver_expr) else {
        return None;
    };
    let query = intrinsic_expression(context, receiver_expr)?;
    if !matches!(
        query,
        IntrinsicDeclaration::IntegerCarrier | IntrinsicDeclaration::IntegerBounds
    ) {
        return None;
    }
    let concrete_ty = resolve_static_type_arg_for_call(context, scope, call)?;
    let qualified = context
        .typed
        .type_pool
        .row(concrete_ty)
        .is_some_and(|row| row.kind == TypeKind::PolicyInteger);
    let scalar = scalar_type_from_type_id(context, concrete_ty);
    let int_info = match scalar {
        Some(ScalarType::Integer(int_ty)) => Some(int_ty),
        _ => None,
    };
    if query == IntrinsicDeclaration::IntegerCarrier {
        let is_integer = int_info.is_some_and(|int_ty| !int_ty.is_address());
        let is_signed = int_info.is_some_and(|int_ty| int_ty.sign() == IntegerSign::Signed);
        let is_fixed_width =
            int_info.is_some_and(|int_ty| !int_ty.is_address() && int_ty.bits().is_some());
        let width_bits = int_info
            .filter(|int_ty| !int_ty.is_address())
            .and_then(|int_ty| int_ty.bits())
            .unwrap_or(0);
        return match member_name {
            "integer" => Some((ScalarTerm::Boolean(is_integer), ScalarType::Boolean)),
            "signed" => Some((ScalarTerm::Boolean(is_signed), ScalarType::Boolean)),
            "fixed_width" => Some((ScalarTerm::Boolean(is_fixed_width), ScalarType::Boolean)),
            "qualified" => Some((ScalarTerm::Boolean(qualified), ScalarType::Boolean)),
            "width_bits" => {
                let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).ok()?;
                let term =
                    ScalarTerm::integer_literal(u64_ty, bignum::BigInt::from(width_bits)).ok()?;
                Some((term, ScalarType::Integer(u64_ty)))
            }
            _ => None,
        };
    }
    if query == IntrinsicDeclaration::IntegerBounds {
        let int_ty = int_info?;
        let target_int = match expected_scalar {
            Some(ScalarType::Integer(ty)) => ty,
            _ => int_ty,
        };
        let value_big = match member_name {
            "minimum" => match int_ty.minimum_value()? {
                IntegerValue::Unsigned(v) => bignum::BigInt::from(v),
                IntegerValue::Signed(v) => bignum::BigInt::from(v),
            },
            "maximum" => match int_ty.maximum_value()? {
                IntegerValue::Unsigned(v) => bignum::BigInt::from(v),
                IntegerValue::Signed(v) => bignum::BigInt::from(v),
            },
            _ => return None,
        };
        let term = ScalarTerm::integer_literal(target_int, value_big).ok()?;
        return Some((term, ScalarType::Integer(target_int)));
    }
    None
}

pub(super) fn static_callback<'syntax>(
    context: &SideTableContext<'syntax>,
    argument: u32,
) -> Option<&'syntax Machine> {
    context.machine_decl(context.static_machine_source(argument)?)
}

fn static_conformance_method<'syntax>(
    context: &SideTableContext<'syntax>,
    argument: u32,
    owner: symbol_resolved_trees::side_table::SymbolId,
    signature: syntax_trees::item::StateSignatureHandle,
) -> Option<&'syntax Machine> {
    let item = context.static_conformance(argument)?;
    if !context.conformance_satisfies_trait(item, owner) {
        return None;
    }
    let definition = context.trait_definition(owner)?;
    let signature_index = context
        .syntax
        .items
        .state_signatures(definition.machines)
        .iter()
        .position(|&candidate| candidate == signature)?;
    let expected = typed_trees::side_table::TraitMethodId {
        trait_symbol: owner.raw(),
        signature_index: u32::try_from(signature_index).ok()?,
    };
    conformance_method(context, item, expected)
}

fn conformance_method<'syntax>(
    context: &SideTableContext<'syntax>,
    item: syntax_trees::item::ItemHandle,
    expected: typed_trees::side_table::TraitMethodId,
) -> Option<&'syntax Machine> {
    let implementation = context.resolved.item_symbol(context.dense_index, item)?;
    let Item::Conformance(declaration) = context.syntax.items.item(item) else {
        return None;
    };
    let mut methods = context
        .syntax
        .items
        .conformance_members(declaration.members)
        .iter()
        .enumerate()
        .filter_map(|(ordinal, _)| {
            let member = context
                .resolved
                .conformance_member_symbol(implementation.raw(), ordinal)?;
            (context.typed.projected_method(member.raw()) == Some(expected)).then_some(member)
        });
    let member = methods.next()?;
    if methods.next().is_some() {
        return None;
    }
    let target = context.resolved.selected_machine(member).unwrap_or(member);
    context.machine_decl(context.machine_source_for_symbol(target.raw())?)
}

fn try_lower_callback_contract_call(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> Checked<Option<Proposition>> {
    use symbol_resolved_trees::side_table::CallRouteKind;
    let Some(route) = context
        .resolved
        .call_route_for_expression(context.dense_index, expression)
    else {
        return Ok(None);
    };
    let Some(selected) = context
        .resolved
        .expression_symbol(context.dense_index, expression)
    else {
        return Ok(None);
    };
    let parameter = match route.kind {
        CallRouteKind::Requires | CallRouteKind::Ensures => selected,
        CallRouteKind::ParameterMember(parameter) => parameter,
        _ => return Ok(None),
    };
    let Some(&(_, callback_ty)) = scope
        .type_param_bindings
        .iter()
        .find(|(symbol, _)| *symbol == parameter)
    else {
        return Ok(None);
    };
    let raw_arg = callback_ty.raw();
    if matches!(route.kind, CallRouteKind::ParameterMember(_)) {
        let Some((owner, ordinal)) = context.resolved.trait_method(selected) else {
            return Ok(None);
        };
        let Some(&signature) = context.trait_definition(owner).and_then(|definition| {
            context
                .syntax
                .items
                .state_signatures(definition.machines)
                .get(ordinal as usize)
        }) else {
            return Ok(None);
        };
        let Some(method_machine) = static_conformance_method(context, raw_arg, owner, signature)
        else {
            return Ok(None);
        };
        let call_args = context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        return lower_inlined_machine_proposition(context, scope, method_machine, call_args);
    }
    let want_ensures = route.kind == CallRouteKind::Ensures;
    let callee_machine = if (raw_arg & 0x4000_0000) != 0 {
        static_callback(context, raw_arg)
    } else if let Some(row) = context.typed.type_pool.row(callback_ty)
        && matches!(row.kind, TypeKind::Machine | TypeKind::Data)
        && let Some(machine_source) = context.machine_source_for_symbol(row.data_first)
    {
        context.machine_decl(machine_source)
    } else {
        None
    };
    let Some(callee_machine) = callee_machine else {
        return Ok(None);
    };
    let state_handles = context.syntax.items.state_handles(callee_machine.states);
    let Some(&first_state_handle) = state_handles.first() else {
        return Ok(None);
    };
    let first_state = context.syntax.items.state(first_state_handle);
    let formal_params = context
        .syntax
        .items
        .state_parameters(first_state.parameters);
    let call_args = context
        .syntax
        .expressions
        .expression_handles(call.arguments);
    let expected_args = if want_ensures {
        formal_params.len() + 1
    } else {
        formal_params.len()
    };
    if call_args.len() != expected_args && call_args.len() != formal_params.len() {
        return Ok(None);
    }
    let mut bindings = Vec::with_capacity(call_args.len());
    for (&param_handle, &arg_expr) in formal_params.iter().zip(call_args.iter()) {
        let param = context.syntax.items.state_parameter(param_handle);
        bindings.push((param.name.as_str(context.syntax).to_owned(), arg_expr));
    }
    if want_ensures && call_args.len() == formal_params.len() + 1 {
        bindings.push(("result".to_owned(), call_args[formal_params.len()]));
    }
    let Some(mut inlined_scope) = scope.push_arg_substitutions(bindings) else {
        return Ok(None);
    };
    if let Some(selected) = prepared_source::side_table::decode_spec_callable(raw_arg) {
        let arguments = context.prepared.specialization_type_args(selected);
        let parameters = callee_machine.type_parameters;
        inlined_scope.const_bindings =
            const_bindings_from_type_params(context, parameters, arguments);
        inlined_scope.composite_const_bindings =
            composite_const_bindings_from_type_params(context, parameters, arguments);
        inlined_scope.type_param_bindings =
            type_param_bindings_from_type_params(context, parameters, arguments);
    }
    let mut parts = Vec::new();
    let mut all_contracts: Vec<CapabilityContract> = context
        .syntax
        .items
        .capability_contracts(callee_machine.contracts)
        .to_vec();
    all_contracts.extend(
        context
            .syntax
            .items
            .capability_contracts(first_state.contracts)
            .iter()
            .cloned(),
    );
    for contract in all_contracts {
        let matches_kind = if want_ensures {
            matches!(contract.kind, CapabilityContractKind::Ensures)
        } else {
            matches!(contract.kind, CapabilityContractKind::Requires)
        };
        if matches_kind {
            for fact in context.syntax.items.proof_facts(contract.facts).to_vec() {
                lower_proof_fact(context, &inlined_scope, fact, &mut parts)?;
            }
        }
    }
    if parts.is_empty() {
        Ok(Some(Proposition::Truth))
    } else {
        crate::canonical::conjunction(parts, scope.machine_id).map(Some)
    }
}

fn is_float_meaning_wrapper(
    context: &SideTableContext<'_>,
    machine_decl: &Machine,
    state: Option<&State>,
) -> bool {
    let Some(state_node) = state else {
        return false;
    };
    if !state_node.return_type.is_valid() {
        return false;
    }
    context
        .resolved
        .core_float_operation_sources
        .contains(&machine_decl.name.source_span().source_id)
        && matches!(
            machine_decl.name.as_str(context.syntax),
            "Float::meaning32" | "Float::meaning64" | "F32::meaning" | "F64::meaning"
        )
        && context
            .resolved
            .type_symbol(context.dense_index, state_node.return_type)
            .and_then(|symbol| context.resolved.intrinsic(symbol.raw()))
            == Some(IntrinsicDeclaration::FloatMeaning)
}

fn is_float_semantics_int_conversion_call(
    context: &SideTableContext<'_>,
    expr_handle: ExpressionHandle,
) -> bool {
    intrinsic_expression(context, expr_handle) == Some(IntrinsicDeclaration::FloatComparison)
}

fn is_float_meaning_term(context: &SideTableContext<'_>, expr_handle: ExpressionHandle) -> bool {
    matches!(
        intrinsic_expression(context, expr_handle),
        Some(
            IntrinsicDeclaration::FloatSemantics
                | IntrinsicDeclaration::FloatComparison
                | IntrinsicDeclaration::FloatProjection32
                | IntrinsicDeclaration::FloatProjection64
        )
    )
}

fn enclosing_conformance_type_parameters(
    context: &SideTableContext<'_>,
    machine_decl: &Machine,
) -> Option<arena::HandleSpan<syntax_trees::item::TypeParameter>> {
    let target_span = machine_decl.name.source_span();
    if let Some(default) = context
        .defaults
        .iter()
        .find(|entry| entry.machine.name.source_span() == target_span)
        && let syntax_trees::item::Item::Trait(definition) =
            context.syntax.items.item(default.trait_item)
    {
        return Some(definition.type_parameters);
    }
    for &item_handle in context.syntax.root_item_handles() {
        let syntax_trees::item::Item::Conformance(conf) = context.syntax.root_item(item_handle)
        else {
            continue;
        };
        for member in context.syntax.items.conformance_members(conf.members) {
            let member_machine = match member {
                syntax_trees::item::ConformanceMember::Machine(m)
                | syntax_trees::item::ConformanceMember::TraitDefault { machine: m, .. }
                | syntax_trees::item::ConformanceMember::Synthesized(m) => Some(m),
                syntax_trees::item::ConformanceMember::Selection { .. } => None,
            };
            if let Some(member_machine) = member_machine
                && member_machine.name.source_span() == target_span
            {
                return Some(conf.type_parameters);
            }
        }
    }
    None
}

fn try_lower_boundary_float_semantics_equality(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    operator: BinaryOperator,
    left: ExpressionHandle,
    right: ExpressionHandle,
) -> Option<Proposition> {
    if !scope.is_boundary_ensures || operator != BinaryOperator::Equal {
        return None;
    }
    if is_float_semantics_int_conversion_call(context, left)
        || is_float_semantics_int_conversion_call(context, right)
    {
        return Some(Proposition::Truth);
    }
    None
}

fn resolve_type_expr_to_type_id(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> Option<(TypeId, bool)> {
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::TypeExpression(type_ref) => {
            let raw = context.type_reference_type(*type_ref)?;
            Some((
                substitute_generic_param_type(context, raw, scope.spec_type_args),
                true,
            ))
        }
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() == 1 {
                let name = idents[0].as_str(context.syntax);
                if let Some(symbol) = context
                    .resolved
                    .expression_symbol(context.dense_index, expr_handle)
                    && let Some(&(_, bound_ty)) = scope
                        .type_param_bindings
                        .iter()
                        .find(|(parameter, _)| *parameter == symbol)
                {
                    return Some((bound_ty, true));
                }
                let primitive = match name {
                    "bool" => Some(TypeId::BOOL),
                    "i8" => Some(TypeId::I8),
                    "i16" => Some(TypeId::I16),
                    "i32" => Some(TypeId::I32),
                    "i64" => Some(TypeId::I64),
                    "u8" => Some(TypeId::U8),
                    "u16" => Some(TypeId::U16),
                    "u32" => Some(TypeId::U32),
                    "u64" => Some(TypeId::U64),
                    "f32" => Some(TypeId::F32),
                    "f64" => Some(TypeId::F64),
                    "address" => Some(TypeId::ADDRESS),
                    _ => None,
                };
                if let Some(prim_ty) = primitive {
                    return Some((prim_ty, false));
                }
            }
            if let Some(symbol) = context
                .resolved
                .expression_symbol(context.dense_index, expr_handle)
                && let Some(operand) = context.data_type_for_symbol(symbol)
            {
                return Some((operand, true));
            }
            if let Some(raw) = context.effective_expression_type(None, expr_handle) {
                return Some((
                    substitute_generic_param_type(context, raw, scope.spec_type_args),
                    false,
                ));
            }
            None
        }
        ExpressionNode::Borrow(borrow) => {
            if let Some(raw) = context.effective_expression_type(None, expr_handle) {
                return Some((
                    substitute_generic_param_type(context, raw, scope.spec_type_args),
                    true,
                ));
            }
            let (inner_ty, _) = resolve_type_expr_to_type_id(context, scope, borrow.target)?;
            // Match a Reference row in type_pool pointing to `inner_ty` if present.
            for idx in 1..=context.typed.type_pool.len() as u32 {
                if let Some(tid) = TypeId::new(idx)
                    && let Some(row) = context.typed.type_pool.row(tid)
                    && row.kind == TypeKind::Reference
                    && row.data_first == inner_ty.raw()
                {
                    return Some((tid, true));
                }
            }
            None
        }
        _ => None,
    }
}

fn resolve_array_extent_u64(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    type_id: TypeId,
) -> Option<u64> {
    use prepared_source::side_table::PreparedConstValue;
    use typed_trees::side_table::FixedArrayExtent;

    match context.typed.type_pool.array_extent(type_id) {
        FixedArrayExtent::Literal(length) => Some(length),
        FixedArrayExtent::ConstParameter { symbol_slot } => context.extent_for_symbol(
            scope.machine_id,
            symbol_resolved_trees::side_table::SymbolId::new(symbol_slot)?,
            scope.spec_type_args,
        ),
        FixedArrayExtent::Expression {
            expression_slot, ..
        } => match context.prepared.expression_const_value(expression_slot)? {
            PreparedConstValue::Uint(length) => Some(length),
            PreparedConstValue::Int(length) => u64::try_from(length).ok(),
            _ => None,
        },
        FixedArrayExtent::Missing => None,
    }
}

/// Resolve the argument at its declared position. A prepared constant and
/// the type of its carrier occupy different namespaces.
fn specialized_type_argument(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    raw: u32,
) -> Option<u32> {
    let row = context.typed.type_pool.row(TypeId::new(raw)?)?;
    match row.kind {
        TypeKind::GenericParam => scope.spec_type_args.get(row.data_second as usize).copied(),
        TypeKind::Data => Some(
            context
                .prepared
                .symbol_const_id(row.data_first)
                .map(prepared_source::side_table::encode_spec_const_value)
                .unwrap_or(raw),
        ),
        _ => Some(raw),
    }
}

fn type_ids_equivalent(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    left: TypeId,
    right: TypeId,
    depth: usize,
) -> Option<bool> {
    if depth >= 32 {
        return None;
    }
    let pool = &context.typed.type_pool;
    let left_row = pool.row(left)?;
    let right_row = pool.row(right)?;
    if left == right {
        return Some(true);
    }
    if left_row.kind != right_row.kind {
        return Some(false);
    }
    let compare_inner = |left, right| {
        type_ids_equivalent(
            context,
            scope,
            TypeId::new(left)?,
            TypeId::new(right)?,
            depth + 1,
        )
    };
    match left_row.kind {
        TypeKind::Reference => Some(
            left_row.data_second == right_row.data_second
                && compare_inner(left_row.data_first, right_row.data_first)?,
        ),
        TypeKind::Array => Some(
            compare_inner(left_row.data_first, right_row.data_first)?
                && resolve_array_extent_u64(context, scope, left)?
                    == resolve_array_extent_u64(context, scope, right)?,
        ),
        TypeKind::GenericInstance => {
            if left_row.data_first != right_row.data_first
                || left_row.data_third != right_row.data_third
            {
                return Some(false);
            }
            let left_arguments = pool.arguments_slice(left_row.data_second, left_row.data_third);
            let right_arguments = pool.arguments_slice(right_row.data_second, right_row.data_third);
            if left_arguments.len() != left_row.data_third as usize
                || right_arguments.len() != left_arguments.len()
            {
                return None;
            }
            for (&left_argument, &right_argument) in left_arguments.iter().zip(right_arguments) {
                let left = specialized_type_argument(context, scope, left_argument)?;
                let right = specialized_type_argument(context, scope, right_argument)?;
                let equal = match (
                    prepared_source::side_table::decode_spec_const_value(left),
                    prepared_source::side_table::decode_spec_const_value(right),
                ) {
                    (Some(left_value), Some(right_value)) => {
                        context.prepared.const_value(left_value)?;
                        context.prepared.const_value(right_value)?;
                        context.prepared.const_values_equal(left_value, right_value)
                    }
                    (None, None) => compare_inner(left, right)?,
                    _ => {
                        context.resolve_raw_const_arg_u64(left)?
                            == context.resolve_raw_const_arg_u64(right)?
                    }
                };
                if !equal {
                    return Some(false);
                }
            }
            Some(true)
        }
        TypeKind::Data | TypeKind::Machine => Some(left_row.data_first == right_row.data_first),
        _ => Some(left_row == right_row),
    }
}

fn try_lower_type_equality_proposition(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    operator: BinaryOperator,
    left: ExpressionHandle,
    right: ExpressionHandle,
) -> Option<Proposition> {
    if scope.type_param_bindings.is_empty() {
        return None;
    }
    if let Some(equal) = try_compare_fixed_array_type_expr(context, scope, left, right)
        .or_else(|| try_compare_fixed_array_type_expr(context, scope, right, left))
    {
        let holds = match operator {
            BinaryOperator::Equal => equal,
            BinaryOperator::NotEqual => !equal,
            _ => return None,
        };
        return Some(if holds {
            Proposition::Truth
        } else {
            Proposition::Falsehood
        });
    }
    let (left_ty, left_is_type) = resolve_type_expr_to_type_id(context, scope, left)?;
    let (right_ty, right_is_type) = resolve_type_expr_to_type_id(context, scope, right)?;
    if !left_is_type && !right_is_type {
        return None;
    }
    let equal = type_ids_equivalent(context, scope, left_ty, right_ty, 0)?;
    let holds = match operator {
        BinaryOperator::Equal => equal,
        BinaryOperator::NotEqual => !equal,
        _ => return None,
    };
    Some(if holds {
        Proposition::Truth
    } else {
        Proposition::Falsehood
    })
}

fn array_equation_mismatch(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    fact: &ProofFact,
) -> Option<String> {
    let ProofFact::Expression(expression) = fact else {
        return None;
    };
    let ExpressionNode::Binary(binary) = context.syntax.expressions.expression(*expression) else {
        return None;
    };
    if binary.operator != BinaryOperator::Equal {
        return None;
    }
    use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};
    for (subject, array) in [(binary.left, binary.right), (binary.right, binary.left)] {
        let ExpressionNode::TypeExpression(reference) =
            context.syntax.expressions.expression(array)
        else {
            continue;
        };
        let TypeReferenceNode::FixedArray {
            length: FixedArrayLength::ConstParameter(parameter),
            ..
        } = context.syntax.type_references.type_reference(*reference)
        else {
            continue;
        };
        let (carrier, true) = resolve_type_expr_to_type_id(context, scope, subject)? else {
            continue;
        };
        let required = resolve_array_extent_u64(context, scope, carrier)?;
        let symbol = context
            .resolved
            .type_symbol(context.dense_index, *reference)?;
        let supplied = context.extent_for_symbol(scope.machine_id, symbol, scope.spec_type_args)?;
        if required != supplied {
            return Some(format!(
                "requires equation binds `{}` to {required} but its explicit argument is {supplied}",
                parameter.as_str(context.syntax)
            ));
        }
    }
    None
}

fn try_compare_fixed_array_type_expr(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    type_side: ExpressionHandle,
    array_expr_side: ExpressionHandle,
) -> Option<bool> {
    let ExpressionNode::TypeExpression(array_ref) =
        context.syntax.expressions.expression(array_expr_side)
    else {
        return None;
    };
    let syntax_trees::types::TypeReferenceNode::FixedArray {
        element_type,
        length,
    } = context.syntax.type_references.type_reference(*array_ref)
    else {
        return None;
    };
    let (lhs_ty, lhs_is_type) = resolve_type_expr_to_type_id(context, scope, type_side)?;
    if !lhs_is_type {
        return None;
    }
    let lhs_row = context.typed.type_pool.row(lhs_ty)?;
    if lhs_row.kind != TypeKind::Array {
        return Some(false);
    }
    let lhs_elem = TypeId::new(lhs_row.data_first)?;
    let rhs_elem = context
        .type_reference_type(*element_type)
        .map(|raw| substitute_generic_param_type(context, raw, scope.spec_type_args))
        .or_else(|| {
            let syntax_trees::types::TypeReferenceNode::Named(ident) =
                context.syntax.type_references.type_reference(*element_type)
            else {
                return None;
            };
            let name = ident.as_str(context.syntax);
            if let Some(symbol) = context
                .resolved
                .type_symbol(context.dense_index, *element_type)
                && let Some(&(_, bound_ty)) = scope
                    .type_param_bindings
                    .iter()
                    .find(|(parameter, _)| *parameter == symbol)
            {
                return Some(bound_ty);
            }
            match name {
                "bool" => Some(TypeId::BOOL),
                "i8" => Some(TypeId::I8),
                "i16" => Some(TypeId::I16),
                "i32" => Some(TypeId::I32),
                "i64" => Some(TypeId::I64),
                "u8" => Some(TypeId::U8),
                "u16" => Some(TypeId::U16),
                "u32" => Some(TypeId::U32),
                "u64" => Some(TypeId::U64),
                "f32" => Some(TypeId::F32),
                "f64" => Some(TypeId::F64),
                "address" => Some(TypeId::ADDRESS),
                _ => None,
            }
        })?;
    if !type_ids_equivalent(context, scope, lhs_elem, rhs_elem, 0)? {
        return Some(false);
    }
    let lhs_len = resolve_array_extent_u64(context, scope, lhs_ty)?;
    let rhs_len = match length {
        syntax_trees::types::FixedArrayLength::Literal(n) => u64::try_from(*n).ok()?,
        syntax_trees::types::FixedArrayLength::ConstParameter(_) => context.extent_for_symbol(
            scope.machine_id,
            context
                .resolved
                .type_symbol(context.dense_index, *array_ref)?,
            scope.spec_type_args,
        )?,
        syntax_trees::types::FixedArrayLength::Expression(len_ref) => {
            match context.syntax.type_references.type_reference(*len_ref) {
                syntax_trees::types::TypeReferenceNode::ConstExpression(len_expr) => {
                    let (term, _) = lower_scalar_term(context, scope, *len_expr, None).ok()?;
                    match term {
                        ScalarTerm::Integer {
                            value: IntegerValue::Unsigned(v),
                            ..
                        } => u64::try_from(v).ok()?,
                        ScalarTerm::Integer {
                            value: IntegerValue::Signed(v),
                            ..
                        } if v >= 0 => u64::try_from(v).ok()?,
                        _ => return None,
                    }
                }
                syntax_trees::types::TypeReferenceNode::Named(_) => context.extent_for_symbol(
                    scope.machine_id,
                    context
                        .resolved
                        .type_symbol(context.dense_index, *len_ref)?,
                    scope.spec_type_args,
                )?,
                _ => return None,
            }
        }
        syntax_trees::types::FixedArrayLength::ConstCall(_) => return None,
    };
    Some(lhs_len == rhs_len)
}

fn can_narrow_generic_callback_crash(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    state: Option<&State>,
    cause: syntax_trees::item::CrashCause,
) -> bool {
    let mut found_callback = false;
    for &(_, ty_id) in &scope.type_param_bindings {
        let raw = ty_id.raw();
        if (raw & 0x4000_0000) == 0 {
            continue;
        }
        let Some(callback_machine) = static_callback(context, raw) else {
            return false;
        };
        found_callback = true;
        let callback_declares_cause = context
            .syntax
            .items
            .capability_contracts(callback_machine.contracts)
            .iter()
            .any(|contract| {
                matches!(
                    contract.kind,
                    CapabilityContractKind::Crashes { cause: c, .. } if c == cause
                )
            });
        if callback_declares_cause {
            return false;
        }
    }
    if !found_callback {
        return false;
    }
    // Only narrow when the specialized machine's own body does not directly `crash <cause>`.
    if let Some(state_node) = state {
        for &stmt_handle in context.syntax.items.statements(state_node.statements) {
            if let StatementNode::Transition(transition) =
                context.syntax.statements.statement(stmt_handle)
                && matches!(transition.exit, TransitionExit::Crash(c) if c == cause)
            {
                return false;
            }
        }
    }
    true
}

fn try_lower_inline_call_struct_member(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    receiver_expr: ExpressionHandle,
    member_name: &str,
    expected_scalar: Option<ScalarType>,
) -> Checked<Option<(ScalarTerm, ScalarType)>> {
    let ExpressionNode::Call(call) = context.syntax.expressions.expression(receiver_expr) else {
        return Ok(None);
    };
    let Some((params, body_expr)) =
        resolve_inline_callable_body(context, scope, receiver_expr, call)
    else {
        return Ok(None);
    };
    let ExpressionNode::StructLiteral(struct_lit) =
        context.syntax.expressions.expression(body_expr)
    else {
        return Ok(None);
    };
    let field_expr = context
        .syntax
        .expressions
        .struct_fields(struct_lit.fields)
        .iter()
        .find_map(|field| {
            (field.name.as_str(context.syntax) == member_name).then_some(field.value)
        });
    let Some(field_expr) = field_expr else {
        return Ok(None);
    };
    let args = context
        .syntax
        .expressions
        .expression_handles(call.arguments);
    if params.len() != args.len() {
        return Ok(None);
    }
    let bindings: Vec<(String, ExpressionHandle)> =
        params.into_iter().zip(args.iter().copied()).collect();
    let Some(inlined_scope) = scope.push_arg_substitutions(bindings) else {
        return Ok(None);
    };
    lower_scalar_term(context, &inlined_scope, field_expr, expected_scalar).map(Some)
}

pub(super) fn resolved_inline_machine<'a>(
    context: &'a SideTableContext<'a>,
    conformance: Option<syntax_trees::item::ItemHandle>,
    spec_type_args: &[u32],
    call_expr: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> Option<&'a Machine> {
    // Typing selects an overload after name resolution. Inline the same
    // declaration as the executable call, including its exact operand widths.
    if let Some(slot) = context.dense_index.expression_slot(call_expr)
        && let Some(symbol) = context.typed.call_target_for_expression(slot)
        && let Some(item) = context.item_for_symbol(symbol)
        && let Item::Machine(machine) = context.syntax.items.item(item)
    {
        // An abstract operand (such as the result of a generic machine)
        // only selects a concrete overload after specialization.
        let arguments = context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        if !spec_type_args.is_empty()
            && let Some(selected) = symbol_resolved_trees::side_table::SymbolId::new(symbol)
            && let Some(overload) = context.resolved.machine_overload(selected)
            && arguments.iter().any(|&argument| {
                context
                    .effective_expression_type(None, argument)
                    .is_some_and(|ty| {
                        context.typed.type_pool.kind(ty)
                            == Some(typed_trees::side_table::TypeKind::GenericParam)
                    })
            })
        {
            let mut matches = context
                .resolved
                .machine_overloads
                .iter()
                .filter(|entry| entry.group == overload.group)
                .filter_map(|entry| {
                    let item = context.item_for_symbol(entry.machine_symbol.raw())?;
                    let Item::Machine(candidate) = context.syntax.items.item(item) else {
                        return None;
                    };
                    let state = context.syntax.items.state(
                        *context
                            .syntax
                            .items
                            .state_handles(candidate.states)
                            .first()?,
                    );
                    let parameters = context.syntax.items.state_parameters(state.parameters);
                    (parameters.len() == arguments.len()
                        && parameters
                            .iter()
                            .zip(arguments)
                            .all(|(&parameter, &argument)| {
                                let formal = context.syntax.items.state_parameter(parameter);
                                let Some(actual) =
                                    context.effective_expression_type(None, argument)
                                else {
                                    return false;
                                };
                                context.type_reference_type(formal.type_reference)
                                    == Some(substitute_generic_param_type(
                                        context,
                                        actual,
                                        spec_type_args,
                                    ))
                            }))
                    .then_some(candidate)
                });
            let unique = matches.next()?;
            return matches.next().is_none().then_some(unique);
        }
        return Some(machine);
    }
    if let Some(sym) = context
        .effective_expression_symbol(None, call_expr)
        .or_else(|| {
            call.callee
                .is_valid()
                .then(|| context.effective_expression_symbol(None, call.callee))
                .flatten()
        })
        && let Some(item_handle) = context.item_for_symbol(sym.raw())
        && let Item::Machine(machine) = context.syntax.items.item(item_handle)
    {
        return Some(machine);
    }
    let symbol = context.effective_expression_symbol(None, call_expr)?;
    if let Some((owner, signature_index)) = context.resolved.trait_method(symbol) {
        let item = conformance
            .filter(|&item| context.conformance_satisfies_trait(item, owner))
            .or_else(|| {
                // Only the target-consistent Build binding can supply an external body.
                let binding = context.prepared.provider_binding(owner.raw(), None)?;
                if binding.kind
                    != prepared_source::side_table::ProviderBindingKind::BoundaryRequirement
                {
                    return None;
                }
                context.item_for_symbol(binding.provider_symbol_id)
            })?;
        if !context.conformance_satisfies_trait(item, owner) {
            return None;
        }
        return conformance_method(
            context,
            item,
            typed_trees::side_table::TraitMethodId {
                trait_symbol: owner.raw(),
                signature_index,
            },
        );
    }
    context.machine_decl(context.machine_source_for_symbol(symbol.raw())?)
}

fn try_eval_const_int_expr(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> Option<i128> {
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::Integer(lit) => {
            let mag = lit.magnitude_u128()?;
            if lit.is_negative() {
                i128::try_from(mag).ok().map(|v| -v)
            } else {
                i128::try_from(mag).ok()
            }
        }
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() == 1 {
                let name = idents[0].as_str(context.syntax);
                if let Some((substituted, caller_scope)) = scope.resolve_arg_substitution(name) {
                    return try_eval_const_int_expr(context, &caller_scope, substituted);
                }
            }
            let symbol = context.effective_expression_symbol(None, expr_handle)?;
            match context.prepared.symbol_const_value(symbol.raw())? {
                prepared_source::side_table::PreparedConstValue::Uint(value) => {
                    Some(i128::from(value))
                }
                prepared_source::side_table::PreparedConstValue::Int(value) => Some(value.into()),
                _ => None,
            }
        }
        ExpressionNode::Binary(bin) => {
            let l = try_eval_const_int_expr(context, scope, bin.left)?;
            let r = try_eval_const_int_expr(context, scope, bin.right)?;
            match bin.operator {
                BinaryOperator::Add => l.checked_add(r),
                BinaryOperator::Subtract => l.checked_sub(r),
                BinaryOperator::Multiply => l.checked_mul(r),
                BinaryOperator::Divide if r != 0 => l.checked_div(r),
                BinaryOperator::Modulo if r != 0 => l.checked_rem(r),
                _ => None,
            }
        }
        _ => None,
    }
}

fn try_eval_const_bool_expr(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> Option<bool> {
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::Boolean(b) => Some(*b),
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() == 1
                && let Some((substituted, caller_scope)) =
                    scope.resolve_arg_substitution(idents[0].as_str(context.syntax))
            {
                return try_eval_const_bool_expr(context, &caller_scope, substituted);
            }
            None
        }
        ExpressionNode::Binary(bin) => match bin.operator {
            BinaryOperator::Equal
            | BinaryOperator::NotEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual => {
                let l = try_eval_const_int_expr(context, scope, bin.left)?;
                let r = try_eval_const_int_expr(context, scope, bin.right)?;
                Some(match bin.operator {
                    BinaryOperator::Equal => l == r,
                    BinaryOperator::NotEqual => l != r,
                    BinaryOperator::Less => l < r,
                    BinaryOperator::LessOrEqual => l <= r,
                    BinaryOperator::Greater => l > r,
                    BinaryOperator::GreaterOrEqual => l >= r,
                    _ => unreachable!(),
                })
            }
            BinaryOperator::And => Some(
                try_eval_const_bool_expr(context, scope, bin.left)?
                    && try_eval_const_bool_expr(context, scope, bin.right)?,
            ),
            BinaryOperator::Or => Some(
                try_eval_const_bool_expr(context, scope, bin.left)?
                    || try_eval_const_bool_expr(context, scope, bin.right)?,
            ),
            _ => None,
        },
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
            try_eval_const_bool_expr(context, scope, unary.operand).map(|b| !b)
        }
        _ => None,
    }
}

fn lower_inlined_machine_proposition(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    machine: &Machine,
    call_args: &[ExpressionHandle],
) -> Checked<Option<Proposition>> {
    let state_handles = context.syntax.items.state_handles(machine.states);
    if state_handles.len() != 1 {
        return Ok(None);
    }
    let state = context.syntax.items.state(state_handles[0]);
    let formal_params = context.syntax.items.state_parameters(state.parameters);
    if formal_params.len() != call_args.len() {
        return Ok(None);
    }
    let bindings: Vec<(String, ExpressionHandle)> = formal_params
        .iter()
        .zip(call_args.iter().copied())
        .map(|(&param_handle, arg_expr)| {
            (
                context
                    .syntax
                    .items
                    .state_parameter(param_handle)
                    .name
                    .as_str(context.syntax)
                    .to_owned(),
                arg_expr,
            )
        })
        .collect();
    let Some(mut inlined_scope) = scope.push_arg_substitutions(bindings) else {
        return Ok(None);
    };
    let stmts = context.syntax.items.statements(state.statements);
    if stmts.is_empty() {
        return Ok(None);
    }
    // Bind pure leading `let name = expr;` statements sequentially as substitutions.
    for &stmt_handle in &stmts[..stmts.len() - 1] {
        let StatementNode::LocalData(local) = context.syntax.statements.statement(stmt_handle)
        else {
            return Ok(None);
        };
        if !local.initial_value.is_valid() {
            return Ok(None);
        }
        let local_name = local.name.as_str(context.syntax).to_owned();
        let Some(next_scope) =
            inlined_scope.push_local_substitution(local_name, local.initial_value)
        else {
            return Ok(None);
        };
        inlined_scope = next_scope;
    }
    let last_stmt = stmts[stmts.len() - 1];
    match context.syntax.statements.statement(last_stmt) {
        StatementNode::Expression(expr) => {
            lower_proposition(context, &inlined_scope, *expr).map(Some)
        }
        StatementNode::Transition(transition)
            if matches!(transition.guard, TransitionGuardNode::Always)
                && transition.exit == TransitionExit::Ordinary =>
        {
            match context
                .syntax
                .statements
                .transition_target(transition.target)
            {
                TransitionTargetNode::Value(expr) | TransitionTargetNode::Named(expr) => {
                    lower_proposition(context, &inlined_scope, *expr).map(Some)
                }
                TransitionTargetNode::Terminal => Ok(None),
            }
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = context.syntax.statements.dispatch(*dispatch_handle);
            let subjects = context
                .syntax
                .statements
                .expression_handles(dispatch.subjects);
            if subjects.len() != 1 || dispatch.arms.len() != 2 {
                return Ok(None);
            }
            let subject_expr = subjects[0];
            let mut true_target: Option<ExpressionHandle> = None;
            let mut false_target: Option<ExpressionHandle> = None;
            for arm in dispatch.arms.iter() {
                if !matches!(arm.guard, TransitionGuardNode::Always) || arm.patterns.len() != 1 {
                    return Ok(None);
                }
                let target_expr = match context.syntax.statements.transition_target(arm.target) {
                    TransitionTargetNode::Value(expr) | TransitionTargetNode::Named(expr) => *expr,
                    TransitionTargetNode::Terminal => return Ok(None),
                };
                match &arm.patterns[0].pattern {
                    syntax_trees::expression::MatchPattern::Value(pat_expr) => {
                        match context.syntax.expressions.expression(*pat_expr) {
                            ExpressionNode::Boolean(true) => true_target = Some(target_expr),
                            ExpressionNode::Boolean(false) => false_target = Some(target_expr),
                            _ => return Ok(None),
                        }
                    }
                    syntax_trees::expression::MatchPattern::Wildcard => {
                        if true_target.is_none() {
                            true_target = Some(target_expr);
                        } else if false_target.is_none() {
                            false_target = Some(target_expr);
                        }
                    }
                    _ => return Ok(None),
                }
            }
            let (Some(on_true), Some(on_false)) = (true_target, false_target) else {
                return Ok(None);
            };
            if let Some(const_guard) =
                try_eval_const_bool_expr(context, &inlined_scope, subject_expr)
            {
                let chosen = if const_guard { on_true } else { on_false };
                return lower_proposition(context, &inlined_scope, chosen).map(Some);
            }
            let guard_prop = lower_proposition(context, &inlined_scope, subject_expr)?;
            let true_prop = lower_proposition(context, &inlined_scope, on_true)?;
            let false_prop = lower_proposition(context, &inlined_scope, on_false)?;
            let combined = match (true_prop, false_prop) {
                (t, Proposition::Falsehood) => {
                    let mut parts = Vec::new();
                    push_flattened_conjunction(guard_prop, &mut parts);
                    push_flattened_conjunction(t, &mut parts);
                    crate::canonical::conjunction(parts, scope.machine_id)?
                }
                (Proposition::Truth, f) => {
                    let mut parts = Vec::new();
                    push_flattened_disjunction(guard_prop, &mut parts);
                    push_flattened_disjunction(f, &mut parts);
                    crate::canonical::disjunction(parts, scope.machine_id)?
                }
                (t, f) => {
                    let pos = Proposition::Implication {
                        premise: Box::new(guard_prop.clone()),
                        conclusion: Box::new(t),
                    };
                    let neg = Proposition::Implication {
                        premise: Box::new(negate_proposition(guard_prop)),
                        conclusion: Box::new(f),
                    };
                    crate::canonical::conjunction(vec![pos, neg], scope.machine_id)?
                }
            };
            Ok(Some(combined))
        }
        _ => Ok(None),
    }
}

fn resolve_inline_callable_body(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    call_expr: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> Option<(Vec<String>, ExpressionHandle)> {
    // Build and product scopes can each contain the same mathematical source.
    // Only expand the definition selected for this occurrence by Stage 02.
    if let Some(symbol) = context
        .resolved
        .expression_symbol(context.dense_index, call_expr)
        && let Some(&(_, handle)) = context
            .resolved
            .mathematical_definitions
            .iter()
            .find(|(candidate, _)| *candidate == symbol)
    {
        let definition = context.syntax.items.mathematical_definition(handle);
        let MathematicalDefinitionBody::Definition(body) = definition.body else {
            return None;
        };
        if !body.is_valid() {
            return None;
        }
        let parameters = context
            .syntax
            .items
            .mathematical_parameters(definition.parameters)
            .iter()
            .map(|&parameter| {
                context
                    .syntax
                    .items
                    .mathematical_parameter(parameter)
                    .name
                    .as_str(context.syntax)
                    .to_owned()
            })
            .collect();
        return Some((parameters, body));
    }
    // Check pure single-expression helpers (root, conformance member, or nested).
    let machine = resolved_inline_machine(
        context,
        scope.conformance,
        scope.spec_type_args,
        call_expr,
        call,
    )?;
    let state_handles = context.syntax.items.state_handles(machine.states);
    if state_handles.len() != 1 {
        return None;
    }
    let state = context.syntax.items.state(state_handles[0]);
    let expression = inline_state_expression(context, state, None)?;
    Some((inline_parameter_names(context, state), expression))
}

fn inline_parameter_names(context: &SideTableContext<'_>, state: &State) -> Vec<String> {
    context
        .syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .map(|&param_handle| {
            context
                .syntax
                .items
                .state_parameter(param_handle)
                .name
                .as_str(context.syntax)
                .to_owned()
        })
        .collect()
}

fn inline_state_expression(
    context: &SideTableContext<'_>,
    state: &State,
    scalar_scope: Option<&ClauseScope<'_>>,
) -> Option<ExpressionHandle> {
    let stmts = context.syntax.items.statements(state.statements);
    if stmts.len() != 1 {
        return None;
    }
    let body_expr = match context.syntax.statements.statement(stmts[0]) {
        StatementNode::Expression(expr) => *expr,
        StatementNode::Transition(transition)
            if matches!(transition.guard, TransitionGuardNode::Always)
                && transition.exit == TransitionExit::Ordinary =>
        {
            match context
                .syntax
                .statements
                .transition_target(transition.target)
            {
                TransitionTargetNode::Value(expr) => *expr,
                _ => return None,
            }
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = context.syntax.statements.dispatch(*dispatch_handle);
            let arm = if let [arm] = dispatch.arms.as_ref()
                && matches!(arm.guard, TransitionGuardNode::Always)
                && arm.patterns.iter().all(|pattern| {
                    matches!(
                        pattern.pattern,
                        syntax_trees::expression::MatchPattern::Wildcard
                    )
                }) {
                arm
            } else {
                let [subject] = context
                    .syntax
                    .statements
                    .expression_handles(dispatch.subjects)
                else {
                    return None;
                };
                let selected = try_eval_const_bool_expr(context, scalar_scope?, *subject)?;
                let index =
                    super::bodies::constant_boolean_arm(context.syntax, &dispatch.arms, selected)?;
                &dispatch.arms[index]
            };
            match context.syntax.statements.transition_target(arm.target) {
                TransitionTargetNode::Value(expr) => *expr,
                _ => return None,
            }
        }
        _ => return None,
    };
    Some(body_expr)
}

pub(super) fn carrier_name_for_type_reference(
    context: &SideTableContext<'_>,
    mut type_reference: syntax_trees::types::TypeReferenceHandle,
) -> Option<String> {
    while type_reference.is_valid() {
        match context
            .syntax
            .type_references
            .type_reference(type_reference)
        {
            syntax_trees::types::TypeReferenceNode::Reference { referee, .. } => {
                type_reference = *referee;
            }
            syntax_trees::types::TypeReferenceNode::Constrained { base_type, .. } => {
                type_reference = *base_type;
            }
            syntax_trees::types::TypeReferenceNode::Named(ident) => {
                let raw = ident.as_str(context.syntax);
                return Some(raw.to_owned());
            }
            syntax_trees::types::TypeReferenceNode::Generic {
                base_name,
                arguments,
                ..
            } if arguments.is_empty() => {
                return Some(base_name.as_str(context.syntax).to_owned());
            }
            _ => return None,
        }
    }
    None
}

fn inlined_argument_semantic_domain(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> Option<symbol_resolved_trees::side_table::SymbolId> {
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::Cast(cast) => {
            if !cast.semantic_domain.is_empty()
                && matches!(
                    cast.form,
                    language_core::cast_form::CastForm::Entry(entry)
                        if entry.kind == language_core::cast_form::CastEntryKind::Add
                )
            {
                return context.semantic_domain_for_expression(expr_handle);
            }
            None
        }
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() == 1 {
                let name = idents[0].as_str(context.syntax);
                if let Some((substituted, caller_scope)) = scope.resolve_arg_substitution(name) {
                    return inlined_argument_semantic_domain(context, &caller_scope, substituted);
                }
                if let Some(pos) = scope.formal_names.iter().position(|n| n == name) {
                    return scope.formal_domains.get(pos).cloned().flatten();
                }
            } else if idents.len() == 2
                && idents[0].as_str(context.syntax) == "self"
                && let Some(data_def) = scope.self_data_definition
            {
                let field_name = idents[1].as_str(context.syntax);
                for member in context.syntax.items.data_members(data_def.members) {
                    if let syntax_trees::item::DataMember::Field(field) = member
                        && field.name.as_str(context.syntax) == field_name
                    {
                        return context.semantic_domain_for_type_reference(field.type_reference);
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn check_inlined_machine_argument_domains(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    machine: &Machine,
    args: &[ExpressionHandle],
) -> Checked<()> {
    let state_handles = context.syntax.items.state_handles(machine.states);
    let Some(&entry_state) = state_handles.first() else {
        return Ok(());
    };
    let state = context.syntax.items.state(entry_state);
    let params = context.syntax.items.state_parameters(state.parameters);
    for (&param_handle, &arg_expr) in params.iter().zip(args.iter()) {
        let param = context.syntax.items.state_parameter(param_handle);
        let Some(expected_domain) =
            context.semantic_domain_for_type_reference(param.type_reference)
        else {
            continue;
        };
        let actual_domain = inlined_argument_semantic_domain(context, scope, arg_expr);
        if actual_domain == Some(expected_domain) {
            continue;
        }
        let carrier = carrier_name_for_type_reference(context, param.type_reference)
            .unwrap_or_else(|| "value".to_owned());
        let display = |domain: symbol_resolved_trees::side_table::SymbolId| {
            context.qualified_domain_name(domain.raw(), &carrier)
        };
        let expected_domain = display(expected_domain);
        let detail = match actual_domain.map(display) {
            None => format!(
                "this value's type carries no domain and the parameter it is passed for declares `{expected_domain}`"
            ),
            Some(found) => format!(
                "this value's type carries `{found}` and the parameter it is passed for declares `{expected_domain}`"
            ),
        };
        return Err(crate::reject(
            scope.machine_id,
            crate::SourceOrigin::of(context.syntax.expressions.source_span(arg_expr)),
            detail,
        ));
    }
    Ok(())
}

fn try_inline_proposition_call(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    call_expr: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> Checked<Option<Proposition>> {
    if let Some((params, body_expr)) = resolve_inline_callable_body(context, scope, call_expr, call)
    {
        let args = context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        if params.len() == args.len() {
            if let Some(machine) = resolved_inline_machine(
                context,
                scope.conformance,
                scope.spec_type_args,
                call_expr,
                call,
            ) {
                check_inlined_machine_argument_domains(context, scope, machine, args)?;
            }
            let bindings: Vec<(String, ExpressionHandle)> =
                params.into_iter().zip(args.iter().copied()).collect();
            if let Some(inlined_scope) = scope.push_arg_substitutions(bindings) {
                return lower_proposition(context, &inlined_scope, body_expr).map(Some);
            }
        }
    }
    if let Some(machine) = resolved_inline_machine(
        context,
        scope.conformance,
        scope.spec_type_args,
        call_expr,
        call,
    ) {
        let args = context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        check_inlined_machine_argument_domains(context, scope, machine, args)?;
        return lower_inlined_machine_proposition(context, scope, machine, args);
    }
    Ok(None)
}

fn try_inline_scalar_call(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    call_expr: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
    expected_scalar: Option<ScalarType>,
) -> Checked<Option<(ScalarTerm, ScalarType)>> {
    let args = context
        .syntax
        .expressions
        .expression_handles(call.arguments);
    enum ScalarBody<'a> {
        Machine(&'a Machine, &'a State),
        Definition(ExpressionHandle),
    }
    let (params, body) = if let Some(machine) = resolved_inline_machine(
        context,
        scope.conformance,
        scope.spec_type_args,
        call_expr,
        call,
    ) {
        let [entry] = context.syntax.items.state_handles(machine.states) else {
            return Ok(None);
        };
        let state = context.syntax.items.state(*entry);
        (
            inline_parameter_names(context, state),
            ScalarBody::Machine(machine, state),
        )
    } else if let Some((params, expression)) =
        resolve_inline_callable_body(context, scope, call_expr, call)
    {
        (params, ScalarBody::Definition(expression))
    } else {
        return Ok(None);
    };
    if params.len() != args.len() {
        return Ok(None);
    }
    let bindings = params.into_iter().zip(args.iter().copied()).collect();
    let Some(inlined_scope) = scope.push_arg_substitutions(bindings) else {
        return Ok(None);
    };
    let expression = match body {
        ScalarBody::Definition(expression) => expression,
        ScalarBody::Machine(machine, state) => {
            check_inlined_machine_argument_domains(context, scope, machine, args)?;
            // Admission precedes branch selection. Each route is a conjunction,
            // so at least one fact on every possible route must be disproved.
            for contract in context
                .syntax
                .items
                .capability_contracts(machine.contracts)
                .iter()
                .chain(context.syntax.items.capability_contracts(state.contracts))
            {
                if let CapabilityContractKind::Crashes { modality, .. } = contract.kind {
                    let facts = context.syntax.items.proof_facts(contract.facts);
                    if modality == language_core::OperationalModality::Must
                        || !facts.iter().any(|fact| {
                            matches!(fact, ProofFact::Expression(guard)
                        if try_eval_const_bool_expr(context, &inlined_scope, *guard) == Some(false))
                        })
                    {
                        return Err(crate::reject(
                            scope.machine_id,
                            crate::SourceOrigin::of(
                                context.syntax.expressions.source_span(call_expr),
                            ),
                            format!(
                                "call `{}` has no observation-free, reach-free, crash-free value denotation",
                                machine.name.as_str(context.syntax)
                            ),
                        ));
                    }
                }
            }
            let Some(expression) = inline_state_expression(context, state, Some(&inlined_scope))
            else {
                return Ok(None);
            };
            expression
        }
    };
    lower_scalar_term(context, &inlined_scope, expression, expected_scalar).map(Some)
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
                IeeeFloatFormat::Binary32 => {
                    IeeeFloatValue::Binary32((f64::from_bits(bits) as f32).to_bits())
                }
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

/// Keep the scalar source of each projection so substituting a call's
/// arguments also substitutes the captured inputs of its IEEE equation.
fn float_projection(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression: ExpressionHandle,
) -> Checked<Option<(ScalarTerm, IeeeFloatFormat)>> {
    let ExpressionNode::Call(call) = context.syntax.expressions.expression(expression) else {
        return Ok(None);
    };
    let [argument] = context
        .syntax
        .expressions
        .expression_handles(call.arguments)
    else {
        return Ok(None);
    };
    let format = match intrinsic_expression(context, expression) {
        Some(IntrinsicDeclaration::FloatProjection32) => IeeeFloatFormat::Binary32,
        Some(IntrinsicDeclaration::FloatProjection64) => IeeeFloatFormat::Binary64,
        _ => return Ok(None),
    };
    let expected = ScalarType::IeeeFloat(format);
    let (term, actual) = lower_scalar_term(context, scope, *argument, Some(expected))?;
    if actual != expected {
        return Err(refuse(
            scope.machine_id,
            Construct::Machine,
            Unserved::Expression("float projection has the wrong carrier"),
        ));
    }
    Ok(Some((term, format)))
}

fn float_meaning_row(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression: ExpressionHandle,
    rows: &mut Vec<semantic_vocabulary::FloatMeaningClauseValue>,
    depth: usize,
) -> Checked<Option<semantic_vocabulary::FloatMeaningSlot>> {
    use numerics::float_projection::FloatProjectionOperation;
    use numerics::float_semantics::{FloatSemanticOperation, FloatSemanticValueKind};
    use semantic_vocabulary::{
        FloatMeaningClauseOperand as Operand, FloatMeaningClauseValue as Value, FloatMeaningSlot,
    };

    let invalid = || {
        refuse(
            scope.machine_id,
            Construct::Machine,
            Unserved::Expression("invalid float meaning equation"),
        )
    };
    if depth >= 64 {
        return Err(invalid());
    }
    let row = if let Some((source, format)) = float_projection(context, scope, expression)? {
        let operation = match format {
            IeeeFloatFormat::Binary32 => FloatProjectionOperation::Meaning32,
            IeeeFloatFormat::Binary64 => FloatProjectionOperation::Meaning64,
        };
        Value::Projection {
            source,
            contract: operation.contract_identity(),
        }
    } else {
        let ExpressionNode::Call(call) = context.syntax.expressions.expression(expression) else {
            return Ok(None);
        };
        if !matches!(
            intrinsic_expression(context, expression),
            Some(IntrinsicDeclaration::FloatSemantics | IntrinsicDeclaration::FloatComparison)
        ) {
            return Ok(None);
        }
        let arguments = context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        let Some(operation) = FloatSemanticOperation::for_float_operands(
            call.target.as_str(context.syntax),
            arguments.len(),
            FloatSemanticValueKind::Meaning,
        ) else {
            return Ok(None);
        };
        if operation.parameters().first() == Some(&FloatSemanticValueKind::Format) {
            return Ok(None);
        }
        let mut format = None;
        let mut operands = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            let slot = float_meaning_row(context, scope, argument, rows, depth + 1)?
                .ok_or_else(invalid)?;
            let supplied = rows[slot.0 as usize].format().ok_or_else(invalid)?;
            if format
                .replace(supplied)
                .is_some_and(|previous| previous != supplied)
            {
                return Err(invalid());
            }
            operands.push(Operand::Meaning(slot));
        }
        Value::Application {
            contract: operation.contract_identity(),
            format: format.ok_or_else(invalid)?,
            operands,
        }
    };
    let index = rows
        .iter()
        .position(|known| *known == row)
        .unwrap_or_else(|| {
            rows.push(row);
            rows.len() - 1
        });
    Ok(Some(FloatMeaningSlot(
        u32::try_from(index).map_err(|_| invalid())?,
    )))
}

fn float_identity(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    left: ExpressionHandle,
    right: ExpressionHandle,
) -> Checked<Option<Proposition>> {
    let mut rows = Vec::new();
    let Some(left) = float_meaning_row(context, scope, left, &mut rows, 0)? else {
        return Ok(None);
    };
    let Some(right) = float_meaning_row(context, scope, right, &mut rows, 0)? else {
        return Ok(None);
    };
    let equation = semantic_vocabulary::ClauseIdentity::float_meaning(
        rows,
        left.min(right).0,
        left.max(right).0,
    );
    equation.validate_float_meaning().map_err(|_| {
        refuse(
            scope.machine_id,
            Construct::Machine,
            Unserved::Expression("invalid float meaning identity"),
        )
    })?;
    Ok(Some(Proposition::DeclarationIdentity(equation)))
}

fn try_lower_identity_call(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> Checked<Option<Proposition>> {
    if !is_identity(context, expression, call) {
        return Ok(None);
    }
    let args = context
        .syntax
        .expressions
        .expression_handles(call.arguments);
    if args.len() != 2 {
        return Ok(None);
    }
    let static_args: &[syntax_trees::expression::StaticMachineArgument] =
        if !call.machine_arguments.is_empty() {
            &call.machine_arguments
        } else if let ExpressionNode::Name {
            application: Some(app),
            ..
        } = context.syntax.expressions.expression(call.callee)
        {
            &app.arguments
        } else {
            &[]
        };
    if let Some(first_type_arg) = static_args.first() {
        let intrinsic = context
            .resolved
            .static_argument_symbol(context.dense_index, first_type_arg)
            .and_then(|symbol| context.resolved.intrinsic(symbol.raw()));
        if matches!(
            intrinsic,
            Some(IntrinsicDeclaration::IntervalSet | IntrinsicDeclaration::CountedQuantity)
        ) {
            return Ok(None);
        }
        if matches!(
            intrinsic,
            Some(IntrinsicDeclaration::FloatMeaning | IntrinsicDeclaration::FloatClass)
        ) {
            if intrinsic == Some(IntrinsicDeclaration::FloatMeaning)
                && let Some(identity) = float_identity(context, scope, args[0], args[1])?
            {
                return Ok(Some(identity));
            }
            if scope.is_boundary_ensures
                || scope.is_state_signature
                || ((scope.result_value.is_some() || scope.result_place.is_some())
                    && (is_float_meaning_term(context, args[0])
                        || is_float_meaning_term(context, args[1])))
            {
                return Ok(Some(Proposition::Truth));
            }
            return Ok(None);
        }
        if matches!(
            intrinsic,
            Some(IntrinsicDeclaration::MathematicalInteger | IntrinsicDeclaration::Natural)
        ) {
            let left_math = lower_integer_math_term(context, scope, args[0])?;
            let right_math = lower_integer_math_term(context, scope, args[1])?;
            return lower_integer_math_comparison(
                scope.machine_id,
                BinaryOperator::Equal,
                left_math,
                right_math,
            )
            .map(Some);
        }
        // A primitive float argument may have no static type slot. Generic
        // substitutions and direct arguments must use the same bit identity.
        let scalar = match intrinsic {
            Some(IntrinsicDeclaration::Binary32) => {
                Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32))
            }
            Some(IntrinsicDeclaration::Binary64) => {
                Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64))
            }
            _ if first_type_arg.type_reference.is_valid() => context
                .type_reference_type(first_type_arg.type_reference)
                .and_then(|raw_type| {
                    let concrete =
                        substitute_generic_param_type(context, raw_type, scope.spec_type_args);
                    scalar_type_from_type_id(context, concrete)
                }),
            _ => None,
        };
        if let Some(expected) = scalar {
            if matches!(expected, ScalarType::IeeeFloat(_))
                && (static_args.len() != 1 || !content::foundation_identity(context, call))
            {
                return Ok(None);
            }
            let (left, left_type) = lower_scalar_term(context, scope, args[0], Some(expected))?;
            let (right, right_type) = lower_scalar_term(context, scope, args[1], Some(expected))?;
            if left_type != expected || right_type != expected {
                return Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Contract("scalar identity requires matching carriers"),
                ));
            }
            return crate::canonical::equal(left, right, scope.machine_id).map(Some);
        }
        if static_args.len() == 1
            && let Some(expected_owner) =
                resolve_record_identity_owner(context, scope, first_type_arg)
            && let Some(proposition) =
                try_lower_record_identity(context, scope, expected_owner, args[0], args[1])?
        {
            return Ok(Some(proposition));
        }
    }
    if is_integer_math_expr(context, scope, args[0])
        || is_integer_math_expr(context, scope, args[1])
    {
        let left_math = lower_integer_math_term(context, scope, args[0])?;
        let right_math = lower_integer_math_term(context, scope, args[1])?;
        return lower_integer_math_comparison(
            scope.machine_id,
            BinaryOperator::Equal,
            left_math,
            right_math,
        )
        .map(Some);
    }
    Ok(None)
}

fn resolve_structural_place_with_version(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> Option<(
    ContentPlaceVersion,
    PlaceId,
    Vec<CanonicalStructuralPathSegment>,
    StructuralTypeId,
)> {
    if let ExpressionNode::Call(call) = context.syntax.expressions.expression(expr_handle)
        && intrinsic_expression(context, expr_handle) == Some(IntrinsicDeclaration::Old)
    {
        let args = context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        if args.len() == 1 {
            let old_scope = scope.with_place_version(ContentPlaceVersion::Entry);
            return resolve_structural_place_with_version(context, &old_scope, args[0]);
        }
        return None;
    }
    let (root, path, record_id) = resolve_structural_place(context, scope, expr_handle)?;
    Some((scope.place_version, root, path, record_id))
}

fn collect_record_identity_propositions(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    left_version: ContentPlaceVersion,
    left_root: PlaceId,
    left_path: &[CanonicalStructuralPathSegment],
    right_version: ContentPlaceVersion,
    right_root: PlaceId,
    right_path: &[CanonicalStructuralPathSegment],
    record_id: StructuralTypeId,
    depth: usize,
    propositions: &mut Vec<Proposition>,
) -> Checked<bool> {
    if depth >= 32 {
        return Ok(false);
    }
    let Some(record) = context.records.get(record_id) else {
        return Ok(false);
    };
    if !record.erased.is_empty() {
        return Ok(false);
    }
    let StorageShape::Record(fields) = &record.shape else {
        return Ok(false);
    };
    for field in fields {
        let mut next_left_path = left_path.to_vec();
        next_left_path.push(CanonicalStructuralPathSegment::Field(field.id));
        let mut next_right_path = right_path.to_vec();
        next_right_path.push(CanonicalStructuralPathSegment::Field(field.id));
        match field.value_type {
            ValueType::Scalar(
                scalar_type @ (ScalarType::Integer(_)
                | ScalarType::Boolean
                | ScalarType::IeeeFloat(_)),
                _,
            ) => {
                let left_term =
                    scalar_field_term(left_version, left_root, next_left_path, scalar_type);
                let right_term =
                    scalar_field_term(right_version, right_root, next_right_path, scalar_type);
                propositions.push(crate::canonical::equal(left_term, right_term, machine_id)?);
            }
            ValueType::Record(nested_record_id, _, _) => {
                if !collect_record_identity_propositions(
                    context,
                    machine_id,
                    left_version,
                    left_root,
                    &next_left_path,
                    right_version,
                    right_root,
                    &next_right_path,
                    nested_record_id,
                    depth + 1,
                    propositions,
                )? {
                    return Ok(false);
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

fn resolve_record_identity_owner(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    type_arg: &syntax_trees::expression::StaticMachineArgument,
) -> Option<u32> {
    if type_arg.type_reference.is_valid()
        && let Some(raw_type) = context.type_reference_type(type_arg.type_reference)
    {
        let concrete = substitute_generic_param_type(context, raw_type, scope.spec_type_args);
        let type_row = context.typed.type_pool.row(concrete)?;
        return matches!(type_row.kind, TypeKind::Data | TypeKind::GenericInstance)
            .then_some(type_row.data_first);
    }
    let symbol = context
        .resolved
        .static_argument_symbol(context.dense_index, type_arg)?;
    if let Some(&(_, bound_type)) = scope
        .type_param_bindings
        .iter()
        .find(|(parameter, _)| *parameter == symbol)
    {
        let concrete = substitute_generic_param_type(context, bound_type, scope.spec_type_args);
        let type_row = context.typed.type_pool.row(concrete)?;
        return matches!(type_row.kind, TypeKind::Data | TypeKind::GenericInstance)
            .then_some(type_row.data_first);
    }
    Some(symbol.raw())
}

fn try_lower_record_identity(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expected_owner: u32,
    left_expr: ExpressionHandle,
    right_expr: ExpressionHandle,
) -> Checked<Option<Proposition>> {
    let Some((left_version, left_root, left_path, left_record_id)) =
        resolve_structural_place_with_version(context, scope, left_expr)
    else {
        return Ok(None);
    };
    let Some((right_version, right_root, right_path, right_record_id)) =
        resolve_structural_place_with_version(context, scope, right_expr)
    else {
        return Ok(None);
    };
    if left_record_id != right_record_id {
        return Ok(None);
    }
    let actual_owner = context
        .record_metadata_for(left_record_id)
        .and_then(|metadata| metadata.owner)
        .map(symbol_resolved_trees::side_table::SymbolId::raw);
    if actual_owner != Some(expected_owner) {
        return Ok(None);
    }
    let mut propositions = Vec::new();
    if !collect_record_identity_propositions(
        context,
        scope.machine_id,
        left_version,
        left_root,
        &left_path,
        right_version,
        right_root,
        &right_path,
        left_record_id,
        0,
        &mut propositions,
    )? {
        return Ok(None);
    }
    if propositions.is_empty() {
        return Ok(Some(Proposition::Truth));
    }
    crate::canonical::conjunction(propositions, scope.machine_id).map(Some)
}

fn try_lower_byte_predicate_call(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    call: &syntax_trees::expression::TableCallExpression,
    predicate: ByteSequencePredicate,
) -> Checked<Option<Proposition>> {
    let args = context
        .syntax
        .expressions
        .expression_handles(call.arguments);
    if args.len() != 1 {
        return Err(refuse(
            scope.machine_id,
            Construct::Machine,
            Unserved::Expression("byte predicate requires exactly one argument"),
        ));
    }
    let arg = args[0];
    if let ExpressionNode::Borrow(borrow) = context.syntax.expressions.expression(arg) {
        if borrow.access != language_core::ReferenceAccess::Shared {
            return Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("logical byte observation requires a shared borrow"),
            ));
        }
        if let ExpressionNode::Indexed(indexed) =
            context.syntax.expressions.expression(borrow.target)
            && let ExpressionNode::Range(range) =
                context.syntax.expressions.expression(indexed.index)
            && (range.start.is_valid() || range.end.is_valid())
        {
            return Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("logical byte observation requires a shared exact whole view"),
            ));
        }
    }
    let Some((root_place, path, record_id)) = resolve_structural_place(context, scope, arg) else {
        return Err(refuse(
            scope.machine_id,
            Construct::Machine,
            Unserved::Expression("byte predicate of something that is not storage"),
        ));
    };
    let Some(record) = context.records.get(record_id) else {
        return Err(refuse(
            scope.machine_id,
            Construct::Machine,
            Unserved::Expression("byte predicate of unknown record type"),
        ));
    };
    match record.shape {
        StorageShape::ByteSequence(_) => crate::canonical::equal(
            ScalarTerm::byte_sequence_predicate(predicate, root_place, path),
            ScalarTerm::Boolean(true),
            scope.machine_id,
        )
        .map(Some),
        StorageShape::FixedArray {
            element,
            length: ArrayExtent::Literal(length),
            ..
        } => {
            let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
            let is_u8 = matches!(
                context.records.get(element).map(|row| &row.shape),
                Some(StorageShape::PrimitiveScalar {
                    scalar_type: ScalarType::Integer(int_ty),
                    ..
                }) if *int_ty == u8_ty
            );
            if !is_u8 {
                return Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("byte predicate requires a byte view or fixed u8 array"),
                ));
            }
            lower_fixed_byte_predicate(scope.machine_id, root_place, path, length, predicate)
                .map(Some)
        }
        _ => Err(refuse(
            scope.machine_id,
            Construct::Machine,
            Unserved::Expression("byte predicate requires a byte view or fixed u8 array"),
        )),
    }
}

fn lower_fixed_byte_predicate(
    machine_id: MachineId,
    root: PlaceId,
    path: Vec<CanonicalStructuralPathSegment>,
    length: u64,
    predicate: ByteSequencePredicate,
) -> Checked<Proposition> {
    let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
    let byte_at = |position: u64| {
        let mut full = Vec::with_capacity(path.len() + 1);
        full.extend_from_slice(&path);
        full.push(CanonicalStructuralPathSegment::FixedIndex(position));
        ScalarTerm::IntegerField {
            version: ContentPlaceVersion::Current,
            root,
            path: full,
            scalar_type: u8_ty,
        }
    };
    let lit = |value: u8| ScalarTerm::Integer {
        scalar_type: u8_ty,
        value: IntegerValue::Unsigned(u128::from(value)),
    };
    let within = |position: u64, low: u8, high: u8| -> Checked<Proposition> {
        if position >= length {
            return Ok(Proposition::Falsehood);
        }
        if low == u8::MIN && high == u8::MAX {
            return Ok(Proposition::Truth);
        }
        let b = byte_at(position);
        if low == high {
            return crate::canonical::equal(b, lit(low), machine_id);
        }
        if low == u8::MIN {
            return Ok(Proposition::LessOrEqual(b, lit(high)));
        }
        if high == u8::MAX {
            return Ok(Proposition::LessOrEqual(lit(low), b));
        }
        crate::canonical::conjunction(
            vec![
                Proposition::LessOrEqual(lit(low), b.clone()),
                Proposition::LessOrEqual(b, lit(high)),
            ],
            machine_id,
        )
    };
    let all = |mut conjuncts: Vec<Proposition>| -> Checked<Proposition> {
        if conjuncts.contains(&Proposition::Falsehood) {
            return Ok(Proposition::Falsehood);
        }
        conjuncts.retain(|c| *c != Proposition::Truth);
        match conjuncts.len() {
            0 => Ok(Proposition::Truth),
            1 if !matches!(conjuncts[0], Proposition::Conjunction(_)) => {
                Ok(conjuncts.pop().expect("single conjunct"))
            }
            _ => crate::canonical::conjunction(conjuncts, machine_id),
        }
    };
    let any = |mut disjuncts: Vec<Proposition>| -> Checked<Proposition> {
        if disjuncts.contains(&Proposition::Truth) {
            return Ok(Proposition::Truth);
        }
        disjuncts.retain(|d| *d != Proposition::Falsehood);
        match disjuncts.len() {
            0 => Ok(Proposition::Falsehood),
            1 => Ok(disjuncts.pop().expect("single disjunct")),
            _ => {
                crate::canonical::clauses(disjuncts, crate::canonical::Repeated::Merge, machine_id)
                    .map(Proposition::Disjunction)
            }
        }
    };
    let implies = |premise: Proposition, conclusion: Proposition| -> Proposition {
        if premise == Proposition::Falsehood || conclusion == Proposition::Truth {
            return Proposition::Truth;
        }
        Proposition::Implication {
            premise: Box::new(premise),
            conclusion: Box::new(conclusion),
        }
    };
    let byte_range = |low: u8, high: u8| -> Checked<Proposition> {
        match length {
            0 => Ok(Proposition::Truth),
            1 => within(0, low, high),
            _ => {
                let mut bounds = Vec::with_capacity(length as usize);
                for pos in 0..length {
                    bounds.push(within(pos, low, high)?);
                }
                crate::canonical::conjunction(bounds, machine_id)
            }
        }
    };
    match predicate {
        ByteSequencePredicate::AsciiOnly => byte_range(0x00, 0x7F),
        ByteSequencePredicate::NoNul => byte_range(0x01, 0xFF),
        ByteSequencePredicate::NonEmpty => Ok(if length > 0 {
            Proposition::Truth
        } else {
            Proposition::Falsehood
        }),
        ByteSequencePredicate::ValidUtf8 => {
            if length == 0 {
                return Ok(Proposition::Truth);
            }
            let continuation = |pos: u64| within(pos, 0x80, 0xBF);
            let continuations = |start: u64, count: u64| -> Checked<Proposition> {
                if count == 0 {
                    return Ok(Proposition::Truth);
                }
                if start.saturating_add(count) > length {
                    return Ok(Proposition::Falsehood);
                }
                let mut bytes = Vec::with_capacity(count as usize);
                for pos in start..start + count {
                    bytes.push(continuation(pos)?);
                }
                all(bytes)
            };
            let mut rules = Vec::new();
            let push_rule = |rules: &mut Vec<Proposition>, rule: Proposition| {
                if rule != Proposition::Truth {
                    rules.push(rule);
                }
            };
            for pos in 0..length {
                let legal = any(vec![within(pos, 0x00, 0xBF)?, within(pos, 0xC2, 0xF4)?])?;
                push_rule(&mut rules, legal);
                push_rule(
                    &mut rules,
                    implies(within(pos, 0xC2, 0xDF)?, continuations(pos + 1, 1)?),
                );
                push_rule(
                    &mut rules,
                    implies(
                        within(pos, 0xE0, 0xE0)?,
                        all(vec![within(pos + 1, 0xA0, 0xBF)?, continuation(pos + 2)?])?,
                    ),
                );
                push_rule(
                    &mut rules,
                    implies(
                        any(vec![within(pos, 0xE1, 0xEC)?, within(pos, 0xEE, 0xEF)?])?,
                        continuations(pos + 1, 2)?,
                    ),
                );
                push_rule(
                    &mut rules,
                    implies(
                        within(pos, 0xED, 0xED)?,
                        all(vec![within(pos + 1, 0x80, 0x9F)?, continuation(pos + 2)?])?,
                    ),
                );
                push_rule(
                    &mut rules,
                    implies(
                        within(pos, 0xF0, 0xF0)?,
                        all(vec![
                            within(pos + 1, 0x90, 0xBF)?,
                            continuations(pos + 2, 2)?,
                        ])?,
                    ),
                );
                push_rule(
                    &mut rules,
                    implies(within(pos, 0xF1, 0xF3)?, continuations(pos + 1, 3)?),
                );
                push_rule(
                    &mut rules,
                    implies(
                        within(pos, 0xF4, 0xF4)?,
                        all(vec![
                            within(pos + 1, 0x80, 0x8F)?,
                            continuations(pos + 2, 2)?,
                        ])?,
                    ),
                );
                let claimed = match pos {
                    0 => Proposition::Falsehood,
                    1 => within(0, 0xC2, 0xF4)?,
                    _ => {
                        let mut candidates = Vec::with_capacity(if pos >= 3 { 3 } else { 2 });
                        candidates.push(within(pos - 1, 0xC2, 0xF4)?);
                        candidates.push(all(vec![
                            within(pos - 2, 0xE0, 0xF4)?,
                            continuation(pos - 1)?,
                        ])?);
                        if pos >= 3 {
                            candidates.push(all(vec![
                                within(pos - 3, 0xF0, 0xF4)?,
                                continuations(pos - 2, 2)?,
                            ])?);
                        }
                        any(candidates)?
                    }
                };
                push_rule(&mut rules, implies(continuation(pos)?, claimed));
            }
            all(rules)
        }
    }
}

#[cfg(test)]
mod contract_tests {
    use super::super::{SideTableLoweringInput, lower_from_side_tables};
    use super::lower_fixed_byte_predicate;
    use arena::HandleSpan;
    use numeric_literals::IntegerLiteral;
    use prepared_source::side_table::PreparedSideTable;
    use semantic_vocabulary::{
        ByteSequencePredicate, IeeeFloatComparisonKind, MachineId, PlaceId, Proposition, ScalarTerm,
    };
    use source_text::{SourceId, SourceSpan};
    use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
    use syntax_trees::expression::{
        BinaryOperator, ExpressionHandle, ExpressionNode, TableBinaryExpression,
        TableCallExpression,
    };
    use syntax_trees::identifier::Identifier;
    use syntax_trees::item::{
        CapabilityContract, CapabilityContractKind, Item, Machine, ProofFact, State, StateHandle,
        StateParameterHandle, StateParameterNode,
    };
    use syntax_trees::statement::{StatementHandle, StatementNode};
    use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
    use typed_trees::side_table::{TypeId, TypedSideTable, TypedSideTableCounts};

    fn span(start: usize, end: usize) -> SourceSpan {
        SourceSpan {
            source_id: SourceId(1),
            span: source_text::Span { start, end },
        }
    }

    fn ident(name: &str, pos: usize) -> Identifier {
        Identifier::new(name.to_owned(), span(pos, pos + name.len()))
    }

    fn make_name_expr(syntax: &mut SyntaxTrees, name: &str, pos: usize) -> ExpressionHandle {
        let h = syntax
            .expressions
            .append_identifier_path_member(ident(name, pos));
        syntax.expressions.insert(ExpressionNode::Name {
            members: HandleSpan::from_parts(h, 1),
            application: None,
        })
    }

    fn make_call_expr(
        syntax: &mut SyntaxTrees,
        callee_name: &str,
        args: &[ExpressionHandle],
        pos: usize,
    ) -> ExpressionHandle {
        let callee = make_name_expr(syntax, callee_name, pos);
        let mut arg_span = HandleSpan::empty();
        for &arg in args {
            let h = syntax.expressions.append_expression_handle(arg);
            arg_span = if arg_span.is_empty() {
                HandleSpan::from_parts(h, 1)
            } else {
                HandleSpan::from_parts(arg_span.start(), (arg_span.len() as u32) + 1)
            };
        }
        syntax
            .expressions
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                callee,
                receiver: ExpressionHandle::invalid(),
                target: ident(callee_name, pos),
                target_is_static: false,
                lifetime_arguments: Box::new([]),
                machine_arguments: Box::new([]),
                arguments: arg_span,
                evidence_arguments: HandleSpan::empty(),
                operational_acknowledgement: Default::default(),
            })))
    }

    fn push_params(
        syntax: &mut SyntaxTrees,
        params: &[StateParameterHandle],
    ) -> HandleSpan<StateParameterHandle> {
        let mut s = HandleSpan::empty();
        for &param in params {
            let h = syntax.items.append_state_parameter_handle(param);
            s = if s.is_empty() {
                HandleSpan::from_parts(h, 1)
            } else {
                HandleSpan::from_parts(s.start(), (s.len() as u32) + 1)
            };
        }
        s
    }

    fn push_states(syntax: &mut SyntaxTrees, states: &[StateHandle]) -> HandleSpan<StateHandle> {
        let mut s = HandleSpan::empty();
        for &st in states {
            let h = syntax.items.append_state_handle(st);
            s = if s.is_empty() {
                HandleSpan::from_parts(h, 1)
            } else {
                HandleSpan::from_parts(s.start(), (s.len() as u32) + 1)
            };
        }
        s
    }

    fn push_statements(
        syntax: &mut SyntaxTrees,
        stmts: &[StatementHandle],
    ) -> HandleSpan<StatementHandle> {
        let mut s = HandleSpan::empty();
        for &st in stmts {
            let h = syntax.items.append_statement_handle(st);
            s = if s.is_empty() {
                HandleSpan::from_parts(h, 1)
            } else {
                HandleSpan::from_parts(s.start(), (s.len() as u32) + 1)
            };
        }
        s
    }

    fn build_tables(
        syntax: &SyntaxTrees,
    ) -> (
        DenseSyntaxIndex,
        ResolvedSideTable,
        TypedSideTable,
        PreparedSideTable,
    ) {
        let dense_index = DenseSyntaxIndex::from_trees(syntax);
        let counts = dense_index.table_counts();
        let resolved = ResolvedSideTable::from_counts(counts);
        let typed = TypedSideTable::from_counts(TypedSideTableCounts {
            item_count: counts.item_count,
            expression_count: counts.expression_count,
            statement_count: counts.statement_count,
            type_reference_count: counts.type_reference_count,
            symbol_count: 32,
        });
        let prepared = PreparedSideTable::new();
        (dense_index, resolved, typed, prepared)
    }

    #[test]
    fn lowers_integer_math_embed_and_refuses_non_embed_runtime_value() {
        let build_case = |wrap_rhs_in_embed: bool| {
            let mut syntax = SyntaxTrees::new(SourceId(1));
            let u64_ty = syntax.type_references.insert_named(ident("u64", 1));
            let p_offset = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("offset", 10),
                    type_reference: u64_ty,
                    ..Default::default()
                });
            let p_limit = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("limit", 20),
                    type_reference: u64_ty,
                    ..Default::default()
                });
            let params = push_params(&mut syntax, &[p_offset, p_limit]);

            let offset_arg = make_name_expr(&mut syntax, "offset", 30);
            let embed_offset = make_call_expr(&mut syntax, "embed", &[offset_arg], 28);
            let four = syntax
                .expressions
                .insert(ExpressionNode::Integer(IntegerLiteral::from_value(4)));
            let sum = syntax
                .expressions
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::Add,
                    left: embed_offset,
                    right: four,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    negation: false,
                }));
            let limit_arg = make_name_expr(&mut syntax, "limit", 50);
            let rhs_term = if wrap_rhs_in_embed {
                make_call_expr(&mut syntax, "embed", &[limit_arg], 48)
            } else {
                limit_arg
            };
            let cmp = syntax
                .expressions
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::LessOrEqual,
                    left: sum,
                    right: rhs_term,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    negation: false,
                }));
            let fact_h = syntax.items.append_proof_fact(ProofFact::Expression(cmp));
            let contract_h = syntax.items.append_capability_contract(CapabilityContract {
                kind: CapabilityContractKind::Requires,
                facts: HandleSpan::from_parts(fact_h, 1),
                ..Default::default()
            });

            let body_expr = make_name_expr(&mut syntax, "offset", 70);
            let body_stmt = syntax
                .statements
                .insert(StatementNode::Expression(body_expr));
            let stmts = push_statements(&mut syntax, &[body_stmt]);
            let state = syntax.items.insert_state(&State {
                name: ident("entry", 5),
                parameters: params,
                return_type: u64_ty,
                contracts: HandleSpan::from_parts(contract_h, 1),
                statements: stmts,
                ..Default::default()
            });
            let states = push_states(&mut syntax, &[state]);
            let machine_item = syntax.push_root_item(Item::Machine(Machine {
                name: ident("entry", 5),
                is_public: true,
                declares_no_crash_route: true,
                states,
                ..Default::default()
            }));

            let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
            let sym = SymbolId::new(2).unwrap();
            resolved.bind_item_symbol(&dense_index, machine_item, sym);
            let embed = SymbolId::new(3).unwrap();
            resolved.intrinsics.push((
                embed,
                symbol_resolved_trees::side_table::IntrinsicDeclaration::Embed,
            ));
            resolved.bind_expression_symbol(&dense_index, embed_offset, embed);
            if wrap_rhs_in_embed {
                resolved.bind_expression_symbol(&dense_index, rhs_term, embed);
            }
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(u64_ty).unwrap(),
                TypeId::U64,
            );
            typed
                .bind_expression_type(dense_index.expression_slot(body_expr).unwrap(), TypeId::U64);
            prepared.register_monomorphic_specialization(
                sym.raw(),
                0,
                false,
                0,
                dense_index.expressions.len() as u32,
            );
            lower_from_side_tables(SideTableLoweringInput {
                syntax: &syntax,
                dense_index: &dense_index,
                resolved: &resolved,
                typed: &typed,
                prepared: &prepared,
                entry_specialization: None,
            })
        };

        let positive = build_case(true).expect("embed(offset) + 4 <= embed(limit) should lower");
        assert!(
            positive.module.machines[0]
                .contract
                .requires
                .iter()
                .any(|prop| matches!(prop, Proposition::IntegerMathLessOrEqual(_, _))),
            "expected IntegerMathLessOrEqual proposition"
        );

        let negative =
            build_case(false).expect_err("bare runtime formal in math term must fail closed");
        assert!(
            negative
                .detail
                .contains("runtime value in mathematical term without embed"),
            "unexpected refusal: {}",
            negative.detail
        );
    }

    #[test]
    fn lowers_pure_helper_predicate_and_preserves_false_negative_twin() {
        let build_case = |helper_returns_true: bool| {
            let mut syntax = SyntaxTrees::new(SourceId(1));
            let bool_ty = syntax.type_references.insert_named(ident("bool", 1));
            let p_kept = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("kept", 10),
                    type_reference: bool_ty,
                    ..Default::default()
                });
            let helper_params = push_params(&mut syntax, &[p_kept]);
            let helper_body_expr = if helper_returns_true {
                make_name_expr(&mut syntax, "kept", 20)
            } else {
                syntax.expressions.insert(ExpressionNode::Boolean(false))
            };
            let helper_stmt = syntax
                .statements
                .insert(StatementNode::Expression(helper_body_expr));
            let helper_stmts = push_statements(&mut syntax, &[helper_stmt]);
            let helper_state = syntax.items.insert_state(&State {
                name: ident("premise", 6),
                parameters: helper_params,
                return_type: bool_ty,
                statements: helper_stmts,
                ..Default::default()
            });
            let helper_states = push_states(&mut syntax, &[helper_state]);
            let helper_item = syntax.push_root_item(Item::Machine(Machine {
                name: ident("premise", 6),
                is_public: true,
                declares_no_crash_route: true,
                states: helper_states,
                ..Default::default()
            }));

            let entry_param = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("flag", 40),
                    type_reference: bool_ty,
                    ..Default::default()
                });
            let entry_params = push_params(&mut syntax, &[entry_param]);
            let flag_arg = make_name_expr(&mut syntax, "flag", 55);
            let call_premise = make_call_expr(&mut syntax, "premise", &[flag_arg], 48);
            let fact_h = syntax
                .items
                .append_proof_fact(ProofFact::Expression(call_premise));
            let contract_h = syntax.items.append_capability_contract(CapabilityContract {
                kind: CapabilityContractKind::Requires,
                facts: HandleSpan::from_parts(fact_h, 1),
                ..Default::default()
            });
            let ret_expr = make_name_expr(&mut syntax, "flag", 70);
            let ret_stmt = syntax
                .statements
                .insert(StatementNode::Expression(ret_expr));
            let entry_stmts = push_statements(&mut syntax, &[ret_stmt]);
            let entry_state = syntax.items.insert_state(&State {
                name: ident("entry", 35),
                parameters: entry_params,
                return_type: bool_ty,
                contracts: HandleSpan::from_parts(contract_h, 1),
                statements: entry_stmts,
                ..Default::default()
            });
            let entry_states = push_states(&mut syntax, &[entry_state]);
            let entry_item = syntax.push_root_item(Item::Machine(Machine {
                name: ident("entry", 35),
                is_public: true,
                declares_no_crash_route: true,
                states: entry_states,
                ..Default::default()
            }));

            let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
            let helper_sym = SymbolId::new(2).unwrap();
            let entry_sym = SymbolId::new(3).unwrap();
            resolved.bind_item_symbol(&dense_index, helper_item, helper_sym);
            resolved.bind_expression_symbol(&dense_index, call_premise, helper_sym);
            resolved.bind_item_symbol(&dense_index, entry_item, entry_sym);
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(bool_ty).unwrap(),
                TypeId::BOOL,
            );
            typed.bind_expression_type(
                dense_index.expression_slot(helper_body_expr).unwrap(),
                TypeId::BOOL,
            );
            typed
                .bind_expression_type(dense_index.expression_slot(ret_expr).unwrap(), TypeId::BOOL);
            prepared.register_monomorphic_specialization(
                entry_sym.raw(),
                0,
                false,
                0,
                dense_index.expressions.len() as u32,
            );
            lower_from_side_tables(SideTableLoweringInput {
                syntax: &syntax,
                dense_index: &dense_index,
                resolved: &resolved,
                typed: &typed,
                prepared: &prepared,
                entry_specialization: None,
            })
        };

        let positive = build_case(true).expect("pure helper premise(flag) should lower");
        assert!(
            positive.module.machines.iter().any(|machine| {
                machine.contract.requires.iter().any(|prop| {
                    matches!(
                        prop,
                        Proposition::Equal(_, ScalarTerm::Boolean(true))
                            | Proposition::Equal(ScalarTerm::Boolean(true), _)
                    )
                })
            }),
            "expected flag == true in entry requires"
        );

        let negative = build_case(false).expect("negative twin should lower to Falsehood");
        assert!(
            negative.module.machines.iter().any(|machine| {
                machine
                    .contract
                    .requires
                    .iter()
                    .any(|prop| matches!(prop, Proposition::Falsehood))
            }),
            "negative twin must preserve Proposition::Falsehood rather than weakening"
        );
    }

    #[test]
    fn lowers_fixed_byte_predicates_and_canonical_float_equality_order() {
        let machine_id = MachineId::new(1).expect("machine 1");
        let root = PlaceId::new(1).expect("place 1");
        let ascii = lower_fixed_byte_predicate(
            machine_id,
            root,
            Vec::new(),
            3,
            ByteSequencePredicate::AsciiOnly,
        )
        .expect("ascii_only on [u8; 3] should lower");
        assert!(matches!(ascii, Proposition::Conjunction(ref parts) if parts.len() == 3));

        let empty_non_empty = lower_fixed_byte_predicate(
            machine_id,
            root,
            Vec::new(),
            0,
            ByteSequencePredicate::NonEmpty,
        )
        .expect("non_empty on [u8; 0] should lower to Falsehood");
        assert_eq!(empty_non_empty, Proposition::Falsehood);

        let utf8 = lower_fixed_byte_predicate(
            machine_id,
            root,
            Vec::new(),
            2,
            ByteSequencePredicate::ValidUtf8,
        )
        .expect("valid_utf8 on [u8; 2] should lower");
        assert!(matches!(utf8, Proposition::Conjunction(_)));

        // Verify symmetric IEEE float equality operands are ordered canonically.
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let f64_ty = syntax.type_references.insert_named(ident("f64", 1));
        let p_x = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("x", 10),
                type_reference: f64_ty,
                ..Default::default()
            });
        let params = push_params(&mut syntax, &[p_x]);
        let res_expr = make_name_expr(&mut syntax, "result", 20);
        let x_expr = make_name_expr(&mut syntax, "x", 30);
        let eq_expr = syntax
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::Equal,
                left: res_expr,
                right: x_expr,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                negation: false,
            }));
        let fact_h = syntax
            .items
            .append_proof_fact(ProofFact::Expression(eq_expr));
        let contract_h = syntax.items.append_capability_contract(CapabilityContract {
            kind: CapabilityContractKind::Ensures,
            facts: HandleSpan::from_parts(fact_h, 1),
            ..Default::default()
        });
        let body_expr = make_name_expr(&mut syntax, "x", 40);
        let body_stmt = syntax
            .statements
            .insert(StatementNode::Expression(body_expr));
        let stmts = push_statements(&mut syntax, &[body_stmt]);
        let state = syntax.items.insert_state(&State {
            name: ident("entry", 5),
            parameters: params,
            return_type: f64_ty,
            contracts: HandleSpan::from_parts(contract_h, 1),
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("entry", 5),
            is_public: true,
            declares_no_crash_route: true,
            states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
        let sym = SymbolId::new(2).unwrap();
        resolved.bind_item_symbol(&dense_index, machine_item, sym);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(f64_ty).unwrap(),
            TypeId::F64,
        );
        typed.bind_expression_type(dense_index.expression_slot(body_expr).unwrap(), TypeId::F64);
        prepared.register_monomorphic_specialization(
            sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );
        let compiled = lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
        .expect("f64 ensures result == x should lower");
        assert!(
            compiled.module.machines[0]
                .contract
                .ensures
                .iter()
                .any(|clause| {
                    matches!(
                        &clause.proposition,
                        Proposition::ScalarIeeeFloatComparison {
                            kind: IeeeFloatComparisonKind::Equal,
                            left,
                            right,
                            ..
                        } if left <= right
                    )
                }),
            "expected canonically ordered ScalarIeeeFloatComparison(Equal)"
        );
    }

    #[test]
    fn lowers_exact_and_identity_integer_cast_and_refuses_narrowing_cast() {
        let build_case = |src_name: &str, src_id: TypeId, dst_name: &str, dst_id: TypeId| {
            let mut syntax = SyntaxTrees::new(SourceId(1));
            let src_ty = syntax.type_references.insert_named(ident(src_name, 1));
            let dst_ty = syntax.type_references.insert_named(ident(dst_name, 5));
            let p_val = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("value", 10),
                    type_reference: src_ty,
                    ..Default::default()
                });
            let params = push_params(&mut syntax, &[p_val]);
            let val_ref = make_name_expr(&mut syntax, "value", 20);
            let cast_expr = syntax.expressions.insert(ExpressionNode::Cast(
                syntax_trees::expression::TableCastExpression {
                    value: val_ref,
                    target_type: dst_ty,
                    target_label: HandleSpan::empty(),
                    domain: numerics::arithmetic::ArithmeticDomain::Exact,
                    semantic_domain: HandleSpan::empty(),
                    semantic_domain_arguments: HandleSpan::empty(),
                    form: language_core::cast_form::CastForm::default(),
                },
            ));
            let bound = syntax
                .expressions
                .insert(ExpressionNode::Integer(IntegerLiteral::from_value(60)));
            let cmp = syntax
                .expressions
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::LessOrEqual,
                    left: cast_expr,
                    right: bound,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    negation: false,
                }));
            let fact_h = syntax.items.append_proof_fact(ProofFact::Expression(cmp));
            let contract_h = syntax.items.append_capability_contract(CapabilityContract {
                kind: CapabilityContractKind::Requires,
                facts: HandleSpan::from_parts(fact_h, 1),
                ..Default::default()
            });
            let body_expr = make_name_expr(&mut syntax, "value", 40);
            let body_stmt = syntax
                .statements
                .insert(StatementNode::Expression(body_expr));
            let stmts = push_statements(&mut syntax, &[body_stmt]);
            let state = syntax.items.insert_state(&State {
                name: ident("entry", 35),
                parameters: params,
                return_type: src_ty,
                contracts: HandleSpan::from_parts(contract_h, 1),
                statements: stmts,
                ..Default::default()
            });
            let states = push_states(&mut syntax, &[state]);
            let machine_item = syntax.push_root_item(Item::Machine(Machine {
                name: ident("entry", 35),
                is_public: true,
                declares_no_crash_route: true,
                states,
                ..Default::default()
            }));

            let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
            let sym = SymbolId::new(2).unwrap();
            resolved.bind_item_symbol(&dense_index, machine_item, sym);
            typed
                .bind_type_reference_type(dense_index.type_reference_slot(src_ty).unwrap(), src_id);
            typed
                .bind_type_reference_type(dense_index.type_reference_slot(dst_ty).unwrap(), dst_id);
            typed.bind_expression_type(dense_index.expression_slot(body_expr).unwrap(), src_id);
            prepared.register_monomorphic_specialization(
                sym.raw(),
                0,
                false,
                0,
                dense_index.expressions.len() as u32,
            );
            lower_from_side_tables(SideTableLoweringInput {
                syntax: &syntax,
                dense_index: &dense_index,
                resolved: &resolved,
                typed: &typed,
                prepared: &prepared,
                entry_specialization: None,
            })
        };

        let widened = build_case("i32", TypeId::I32, "i64", TypeId::I64)
            .expect("widening i32 -> i64 exact cast in contract should lower");
        assert!(
            widened.module.machines[0]
                .contract
                .requires
                .iter()
                .any(|prop| matches!(
                    prop,
                    Proposition::LessOrEqual(ScalarTerm::IntegerExactCast { .. }, _)
                )),
            "expected ScalarTerm::IntegerExactCast for widening i32 -> i64"
        );

        let identity = build_case("i32", TypeId::I32, "i32", TypeId::I32)
            .expect("identity i32 -> i32 cast in contract should lower cleanly");
        assert!(
            identity.module.machines[0]
                .contract
                .requires
                .iter()
                .any(|prop| matches!(prop, Proposition::LessOrEqual(_, _))),
            "expected lowered LessOrEqual for identity cast"
        );

        let narrowing = build_case("i64", TypeId::I64, "i8", TypeId::I8).expect(
            "narrowing i64 -> i8 exact cast should lower to IntegerExactCast for Stage 06 proof",
        );
        assert!(
            narrowing.module.machines[0]
                .contract
                .requires
                .iter()
                .any(|prop| matches!(
                    prop,
                    Proposition::LessOrEqual(ScalarTerm::IntegerExactCast { .. }, _)
                )),
            "expected ScalarTerm::IntegerExactCast for narrowing i64 -> i8"
        );
    }

    #[test]
    fn lowers_const_generic_literal_and_type_param_equality_fail_closed() {
        let build_case = |kind_arg: TypeId| {
            let mut syntax = SyntaxTrees::new(SourceId(1));
            let u64_ty = syntax.type_references.insert_named(ident("u64", 1));
            let base_param =
                syntax
                    .items
                    .append_type_parameter(syntax_trees::item::TypeParameter {
                        name: ident("Base", 10),
                        kind: super::TypeParameterKind::Const {
                            type_reference: u64_ty,
                        },
                        ..Default::default()
                    });
            let _kind_param =
                syntax
                    .items
                    .append_type_parameter(syntax_trees::item::TypeParameter {
                        name: ident("Kind", 16),
                        kind: super::TypeParameterKind::Type,
                        ..Default::default()
                    });
            let type_params = HandleSpan::from_parts(base_param, 2);

            let p_x = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("x", 22),
                    type_reference: u64_ty,
                    ..Default::default()
                });
            let params = push_params(&mut syntax, &[p_x]);

            // requires Base <= 100 && Kind == u64
            let base_ref = make_name_expr(&mut syntax, "Base", 30);
            let hundred = syntax
                .expressions
                .insert(ExpressionNode::Integer(IntegerLiteral::from_value(100)));
            let base_cmp =
                syntax
                    .expressions
                    .insert(ExpressionNode::Binary(TableBinaryExpression {
                        operator: BinaryOperator::LessOrEqual,
                        left: base_ref,
                        right: hundred,
                        policy: numerics::arithmetic::ArithmeticDomain::Exact,
                        negation: false,
                    }));
            let kind_ref = make_name_expr(&mut syntax, "Kind", 40);
            let u64_name = make_name_expr(&mut syntax, "u64", 46);
            let kind_eq =
                syntax
                    .expressions
                    .insert(ExpressionNode::Binary(TableBinaryExpression {
                        operator: BinaryOperator::Equal,
                        left: kind_ref,
                        right: u64_name,
                        policy: numerics::arithmetic::ArithmeticDomain::Exact,
                        negation: false,
                    }));
            let both = syntax
                .expressions
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::And,
                    left: base_cmp,
                    right: kind_eq,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    negation: false,
                }));
            let fact_h = syntax.items.append_proof_fact(ProofFact::Expression(both));
            let contract_h = syntax.items.append_capability_contract(CapabilityContract {
                kind: CapabilityContractKind::Requires,
                facts: HandleSpan::from_parts(fact_h, 1),
                ..Default::default()
            });
            let body_expr = make_name_expr(&mut syntax, "x", 60);
            let body_stmt = syntax
                .statements
                .insert(StatementNode::Expression(body_expr));
            let stmts = push_statements(&mut syntax, &[body_stmt]);
            let state = syntax.items.insert_state(&State {
                name: ident("entry", 55),
                parameters: params,
                return_type: u64_ty,
                contracts: HandleSpan::from_parts(contract_h, 1),
                statements: stmts,
                ..Default::default()
            });
            let states = push_states(&mut syntax, &[state]);
            let machine_item = syntax.push_root_item(Item::Machine(Machine {
                name: ident("entry", 55),
                is_public: true,
                declares_no_crash_route: true,
                type_parameters: type_params,
                states,
                ..Default::default()
            }));

            let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
            let sym = SymbolId::new(2).unwrap();
            resolved.bind_item_symbol(&dense_index, machine_item, sym);
            let parameter = SymbolId::new(3).unwrap();
            resolved
                .parameter_symbols
                .push((ident("Kind", 16).source_span(), parameter));
            resolved.bind_expression_symbol(&dense_index, kind_ref, parameter);
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(u64_ty).unwrap(),
                TypeId::U64,
            );
            typed
                .bind_expression_type(dense_index.expression_slot(body_expr).unwrap(), TypeId::U64);
            let spec_id = prepared
                .register_specialization(
                    sym.raw(),
                    0,
                    false,
                    &[3, kind_arg.raw()],
                    0,
                    dense_index.expressions.len() as u32,
                )
                .expect("spec id");
            lower_from_side_tables(SideTableLoweringInput {
                syntax: &syntax,
                dense_index: &dense_index,
                resolved: &resolved,
                typed: &typed,
                prepared: &prepared,
                entry_specialization: Some(spec_id),
            })
        };

        let positive = build_case(TypeId::U64).expect("Base=3 && Kind==u64 should lower");
        assert!(
            !positive.module.machines[0]
                .contract
                .requires
                .contains(&Proposition::Falsehood),
            "positive Kind == u64 must not produce Falsehood"
        );

        let negative = build_case(TypeId::BOOL).expect("Kind==bool should lower to Falsehood");
        assert!(
            negative.module.machines[0]
                .contract
                .requires
                .contains(&Proposition::Falsehood),
            "negative Kind == u64 with Kind=bool must fail closed as Proposition::Falsehood"
        );
    }

    #[test]
    fn lowers_resolved_conformance_method_holds_and_preserves_false_twin() {
        let build_case = |selected: u32| {
            let mut syntax = SyntaxTrees::new(SourceId(1));
            let bool_ty = syntax.type_references.insert_named(ident("bool", 1));

            let make_conf = |syntax: &mut SyntaxTrees, alias: &str, ret_bool: bool, off: usize| {
                let p = syntax
                    .items
                    .insert_state_parameter_node(StateParameterNode {
                        name: ident("v", off + 1),
                        type_reference: bool_ty,
                        ..Default::default()
                    });
                let params = push_params(syntax, &[p]);
                let ret_expr = syntax.expressions.insert(ExpressionNode::Boolean(ret_bool));
                let stmt = syntax
                    .statements
                    .insert(StatementNode::Expression(ret_expr));
                let stmts = push_statements(syntax, &[stmt]);
                let st = syntax.items.insert_state(&State {
                    name: ident("holds", off + 4),
                    parameters: params,
                    return_type: bool_ty,
                    statements: stmts,
                    ..Default::default()
                });
                let states = push_states(syntax, &[st]);
                let member_h = syntax.items.append_conformance_member(
                    syntax_trees::item::ConformanceMember::Machine(Machine {
                        name: ident("holds", off + 4),
                        states,
                        ..Default::default()
                    }),
                );
                syntax.push_root_item(Item::Conformance(syntax_trees::item::ConformanceItem {
                    trait_name: ident("Kept", off + 10),
                    alias: Some(ident(alias, off + 15)),
                    members: HandleSpan::from_parts(member_h, 1),
                    ..Default::default()
                }));
            };
            make_conf(&mut syntax, "YesKept", true, 10);
            make_conf(&mut syntax, "NoKept", false, 40);
            let trait_item = super::super::tests::test_trait(
                &mut syntax,
                ident("Kept", 65),
                ident("holds", 70),
                bool_ty,
            );

            let proof_param =
                syntax
                    .items
                    .append_type_parameter(syntax_trees::item::TypeParameter {
                        name: ident("Proof", 80),
                        kind: super::TypeParameterKind::Type,
                        ..Default::default()
                    });
            let type_params = HandleSpan::from_parts(proof_param, 1);
            let p_flag = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("flag", 90),
                    type_reference: bool_ty,
                    ..Default::default()
                });
            let params = push_params(&mut syntax, &[p_flag]);
            let proof_recv = make_name_expr(&mut syntax, "Proof", 100);
            let flag_arg = make_name_expr(&mut syntax, "flag", 106);
            let args_span = syntax.expressions.insert_expression_handles([flag_arg]);
            let holds_call = syntax.expressions.insert(ExpressionNode::Call(Box::new(
                syntax_trees::expression::TableCallExpression {
                    callee: ExpressionHandle::invalid(),
                    receiver: proof_recv,
                    target: ident("holds", 112),
                    target_is_static: true,
                    lifetime_arguments: Box::new([]),
                    machine_arguments: Box::new([]),
                    arguments: args_span,
                    evidence_arguments: HandleSpan::empty(),
                    operational_acknowledgement:
                        language_core::CallOperationalAcknowledgement::default(),
                },
            )));
            let fact_h = syntax
                .items
                .append_proof_fact(ProofFact::Expression(holds_call));
            let contract_h = syntax.items.append_capability_contract(CapabilityContract {
                kind: CapabilityContractKind::Requires,
                facts: HandleSpan::from_parts(fact_h, 1),
                ..Default::default()
            });
            let body_expr = make_name_expr(&mut syntax, "flag", 125);
            let body_stmt = syntax
                .statements
                .insert(StatementNode::Expression(body_expr));
            let stmts = push_statements(&mut syntax, &[body_stmt]);
            let state = syntax.items.insert_state(&State {
                name: ident("project", 120),
                parameters: params,
                return_type: bool_ty,
                contracts: HandleSpan::from_parts(contract_h, 1),
                statements: stmts,
                ..Default::default()
            });
            let states = push_states(&mut syntax, &[state]);
            let machine_item = syntax.push_root_item(Item::Machine(Machine {
                name: ident("project", 120),
                is_public: true,
                declares_no_crash_route: true,
                type_parameters: type_params,
                states,
                ..Default::default()
            }));

            let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
            let sym = SymbolId::new(2).unwrap();
            resolved.bind_item_symbol(&dense_index, machine_item, sym);
            resolved.bind_item_symbol(
                &dense_index,
                syntax.root_item_handles()[0],
                SymbolId::new(3).unwrap(),
            );
            resolved.bind_item_symbol(
                &dense_index,
                syntax.root_item_handles()[1],
                SymbolId::new(4).unwrap(),
            );
            let trait_symbol = SymbolId::new(5).unwrap();
            resolved.bind_item_symbol(&dense_index, trait_item, trait_symbol);
            use symbol_resolved_trees::side_table::{CallRoute, CallRouteKind};
            let parameter = SymbolId::new(6).unwrap();
            let requirement = SymbolId::new(7).unwrap();
            resolved
                .parameter_symbols
                .push((ident("Proof", 80).source_span(), parameter));
            resolved.bind_expression_symbol(&dense_index, proof_recv, parameter);
            resolved.trait_members.push((requirement, trait_symbol, 0));
            resolved.bind_expression_symbol(&dense_index, holds_call, requirement);
            resolved.record_call_route(
                &dense_index,
                holds_call,
                CallRoute {
                    kind: CallRouteKind::ParameterMember(parameter),
                    operation: 0,
                },
            );
            for implementation in [3, 4] {
                let member = SymbolId::new(implementation + 5).unwrap();
                resolved.bind_conformance_member(SymbolId::new(implementation).unwrap(), 0, member);
                typed.bind_projected_method(
                    member.raw(),
                    typed_trees::side_table::TraitMethodId {
                        trait_symbol: trait_symbol.raw(),
                        signature_index: 0,
                    },
                );
            }
            for symbol in [3, 4] {
                resolved
                    .conformance_traits
                    .push((SymbolId::new(symbol).unwrap(), trait_symbol));
            }
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(bool_ty).unwrap(),
                TypeId::BOOL,
            );
            typed.bind_expression_type(
                dense_index.expression_slot(body_expr).unwrap(),
                TypeId::BOOL,
            );
            let spec_id = prepared
                .register_specialization(
                    sym.raw(),
                    0,
                    false,
                    &[prepared_source::side_table::encode_spec_symbol(selected).unwrap()],
                    0,
                    dense_index.expressions.len() as u32,
                )
                .expect("spec id");
            lower_from_side_tables(SideTableLoweringInput {
                syntax: &syntax,
                dense_index: &dense_index,
                resolved: &resolved,
                typed: &typed,
                prepared: &prepared,
                entry_specialization: Some(spec_id),
            })
        };

        let positive = build_case(3).expect("YesKept::holds(flag) should lower to Truth");
        assert!(
            positive.module.machines[0].contract.requires.is_empty(),
            "Truth requires should flatten cleanly"
        );

        let negative = build_case(4).expect("NoKept::holds(flag) should lower to Falsehood");
        assert!(
            negative.module.machines[0]
                .contract
                .requires
                .contains(&Proposition::Falsehood),
            "NoKept::holds(flag) must fail closed as Proposition::Falsehood"
        );
    }

    #[test]
    fn lowers_inline_call_struct_member_projection_soundly() {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let bool_ty = syntax.type_references.insert_named(ident("bool", 1));
        let p_v = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("v", 10),
                type_reference: bool_ty,
                ..Default::default()
            });
        let helper_params = push_params(&mut syntax, &[p_v]);
        let v_expr = make_name_expr(&mut syntax, "v", 14);
        let struct_fields = syntax.expressions.insert_struct_fields([
            syntax_trees::expression::TableStructLiteralField {
                qualifier: None,
                name: ident("kept", 18),
                value: v_expr,
            },
        ]);
        let lit_expr = syntax.expressions.insert(ExpressionNode::StructLiteral(
            syntax_trees::expression::TableStructLiteral {
                constructor_name: ident("Mark", 12),
                fields: struct_fields,
                ..Default::default()
            },
        ));
        let helper_stmt = syntax
            .statements
            .insert(StatementNode::Expression(lit_expr));
        let helper_stmts = push_statements(&mut syntax, &[helper_stmt]);
        let helper_state = syntax.items.insert_state(&State {
            name: ident("project", 6),
            parameters: helper_params,
            return_type: bool_ty,
            statements: helper_stmts,
            ..Default::default()
        });
        let helper_states = push_states(&mut syntax, &[helper_state]);
        let helper_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("project", 6),
            is_public: true,
            declares_no_crash_route: true,
            states: helper_states,
            ..Default::default()
        }));

        let p_flag = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("flag", 40),
                type_reference: bool_ty,
                ..Default::default()
            });
        let entry_params = push_params(&mut syntax, &[p_flag]);
        let flag_arg = make_name_expr(&mut syntax, "flag", 50);
        let call_project = make_call_expr(&mut syntax, "project", &[flag_arg], 45);
        let kept_member = syntax.expressions.insert(ExpressionNode::Member(
            syntax_trees::expression::TableMemberExpression {
                receiver: call_project,
                access_source_span: span(56, 62),
                qualifier: None,
                member: ident("kept", 58),
                position: None,
                case_variant: None,
            },
        ));
        let fact_h = syntax
            .items
            .append_proof_fact(ProofFact::Expression(kept_member));
        let contract_h = syntax.items.append_capability_contract(CapabilityContract {
            kind: CapabilityContractKind::Requires,
            facts: HandleSpan::from_parts(fact_h, 1),
            ..Default::default()
        });
        let body_expr = make_name_expr(&mut syntax, "flag", 70);
        let body_stmt = syntax
            .statements
            .insert(StatementNode::Expression(body_expr));
        let entry_stmts = push_statements(&mut syntax, &[body_stmt]);
        let entry_state = syntax.items.insert_state(&State {
            name: ident("entry", 65),
            parameters: entry_params,
            return_type: bool_ty,
            contracts: HandleSpan::from_parts(contract_h, 1),
            statements: entry_stmts,
            ..Default::default()
        });
        let entry_states = push_states(&mut syntax, &[entry_state]);
        let entry_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("entry", 65),
            is_public: true,
            declares_no_crash_route: true,
            states: entry_states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
        let helper_sym = SymbolId::new(2).unwrap();
        let entry_sym = SymbolId::new(3).unwrap();
        resolved.bind_item_symbol(&dense_index, helper_item, helper_sym);
        resolved.bind_expression_symbol(&dense_index, call_project, helper_sym);
        resolved.bind_item_symbol(&dense_index, entry_item, entry_sym);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(bool_ty).unwrap(),
            TypeId::BOOL,
        );
        typed.bind_expression_type(
            dense_index.expression_slot(body_expr).unwrap(),
            TypeId::BOOL,
        );
        prepared.register_monomorphic_specialization(
            entry_sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );
        let compiled = lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
        .expect("project(flag).kept should inline to flag == true");
        assert!(
            compiled.module.machines[0]
                .contract
                .requires
                .iter()
                .any(|prop| matches!(
                    prop,
                    Proposition::Equal(_, ScalarTerm::Boolean(true))
                        | Proposition::Equal(ScalarTerm::Boolean(true), _)
                )),
            "expected flag == true from project(flag).kept"
        );
    }

    #[test]
    fn inlined_local_let_preserves_enclosing_formals() {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_ty = syntax.type_references.insert_named(ident("u64", 1));
        let bool_ty = syntax.type_references.insert_named(ident("bool", 5));

        // machine pred(x: u64) -> bool { let prev: u64 = x - 1; prev < x }
        let p_x = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("x", 10),
                type_reference: u64_ty,
                ..Default::default()
            });
        let helper_params = push_params(&mut syntax, &[p_x]);
        let x_ref1 = make_name_expr(&mut syntax, "x", 14);
        let one_lit = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
        let x_minus_1 = syntax
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::Subtract,
                left: x_ref1,
                right: one_lit,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                negation: false,
            }));
        let let_prev = syntax.statements.insert(StatementNode::LocalData(
            syntax_trees::statement::TableLocalData {
                name: ident("prev", 20),
                type_reference: u64_ty,
                initial_value: x_minus_1,
                ..Default::default()
            },
        ));
        let prev_ref = make_name_expr(&mut syntax, "prev", 26);
        let x_ref2 = make_name_expr(&mut syntax, "x", 32);
        let prev_lt_x = syntax
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::Less,
                left: prev_ref,
                right: x_ref2,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                negation: false,
            }));
        let tail_stmt = syntax
            .statements
            .insert(StatementNode::Expression(prev_lt_x));
        let helper_stmts = push_statements(&mut syntax, &[let_prev, tail_stmt]);
        let helper_state = syntax.items.insert_state(&State {
            name: ident("pred", 8),
            parameters: helper_params,
            return_type: bool_ty,
            statements: helper_stmts,
            ..Default::default()
        });
        let helper_states = push_states(&mut syntax, &[helper_state]);
        let helper_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("pred", 8),
            is_public: true,
            declares_no_crash_route: true,
            states: helper_states,
            ..Default::default()
        }));

        // machine entry(n: u64) -> u64 requires pred(n) { n }
        let p_n = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("n", 40),
                type_reference: u64_ty,
                ..Default::default()
            });
        let entry_params = push_params(&mut syntax, &[p_n]);
        let n_arg = make_name_expr(&mut syntax, "n", 48);
        let call_pred = make_call_expr(&mut syntax, "pred", &[n_arg], 44);
        let fact_h = syntax
            .items
            .append_proof_fact(ProofFact::Expression(call_pred));
        let contract_h = syntax.items.append_capability_contract(CapabilityContract {
            kind: CapabilityContractKind::Requires,
            facts: HandleSpan::from_parts(fact_h, 1),
            ..Default::default()
        });
        let body_expr = make_name_expr(&mut syntax, "n", 56);
        let body_stmt = syntax
            .statements
            .insert(StatementNode::Expression(body_expr));
        let entry_stmts = push_statements(&mut syntax, &[body_stmt]);
        let entry_state = syntax.items.insert_state(&State {
            name: ident("entry", 52),
            parameters: entry_params,
            return_type: u64_ty,
            contracts: HandleSpan::from_parts(contract_h, 1),
            statements: entry_stmts,
            ..Default::default()
        });
        let entry_states = push_states(&mut syntax, &[entry_state]);
        let entry_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("entry", 52),
            is_public: true,
            declares_no_crash_route: true,
            states: entry_states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
        let helper_sym = SymbolId::new(2).unwrap();
        let entry_sym = SymbolId::new(3).unwrap();
        resolved.bind_item_symbol(&dense_index, helper_item, helper_sym);
        resolved.bind_expression_symbol(&dense_index, call_pred, helper_sym);
        resolved.bind_item_symbol(&dense_index, entry_item, entry_sym);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(u64_ty).unwrap(),
            TypeId::U64,
        );
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(bool_ty).unwrap(),
            TypeId::BOOL,
        );
        typed.bind_expression_type(dense_index.expression_slot(body_expr).unwrap(), TypeId::U64);
        prepared.register_monomorphic_specialization(
            entry_sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );
        let compiled = lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
        .expect("inlined `let prev = x - 1; prev < x` must preserve enclosing formal `x`");
        assert!(
            !compiled.module.machines[0].contract.requires.is_empty(),
            "expected lowered requires proposition from pred(n)"
        );
    }

    #[test]
    fn float_meaning_identity_retains_projected_sources_in_both_contracts() {
        let build_case = |kind: CapabilityContractKind| {
            let mut syntax = SyntaxTrees::new(SourceId(1));
            let f64_ty = syntax.type_references.insert_named(ident("f64", 1));
            let p_x = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("x", 10),
                    type_reference: f64_ty,
                    ..Default::default()
                });
            let params = push_params(&mut syntax, &[p_x]);
            let lhs_arg = make_name_expr(&mut syntax, "x", 20);
            let m0 = syntax
                .expressions
                .append_identifier_path_member(ident("F64", 16));
            let _m1 = syntax
                .expressions
                .append_identifier_path_member(ident("meaning", 20));
            let f64_meaning_callee = syntax.expressions.insert(ExpressionNode::Name {
                members: HandleSpan::from_parts(m0, 2),
                application: None,
            });
            let lhs_a0 = syntax.expressions.append_expression_handle(lhs_arg);
            let lhs_call =
                syntax
                    .expressions
                    .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                        callee: f64_meaning_callee,
                        receiver: ExpressionHandle::invalid(),
                        target: ident("meaning", 20),
                        target_is_static: false,
                        lifetime_arguments: Box::new([]),
                        machine_arguments: Box::new([]),
                        arguments: HandleSpan::from_parts(lhs_a0, 1),
                        evidence_arguments: HandleSpan::empty(),
                        operational_acknowledgement: Default::default(),
                    })));
            let rhs_arg = make_name_expr(&mut syntax, "x", 34);
            let rhs_a0 = syntax.expressions.append_expression_handle(rhs_arg);
            let rhs_call =
                syntax
                    .expressions
                    .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                        callee: f64_meaning_callee,
                        receiver: ExpressionHandle::invalid(),
                        target: ident("meaning", 30),
                        target_is_static: false,
                        lifetime_arguments: Box::new([]),
                        machine_arguments: Box::new([]),
                        arguments: HandleSpan::from_parts(rhs_a0, 1),
                        evidence_arguments: HandleSpan::empty(),
                        operational_acknowledgement: Default::default(),
                    })));
            let id_m0 = syntax
                .expressions
                .append_identifier_path_member(ident("proof", 40));
            let _id_m1 = syntax
                .expressions
                .append_identifier_path_member(ident("Identity", 46));
            let id_callee = syntax.expressions.insert(ExpressionNode::Name {
                members: HandleSpan::from_parts(id_m0, 2),
                application: Some(Box::new(
                    syntax_trees::expression::StaticSymbolApplication {
                        member: arena::Handle::invalid(),
                        lifetime_arguments: Box::new([]),
                        arguments: vec![syntax_trees::expression::StaticMachineArgument {
                            path: vec![ident("float_meaning", 55), ident("FloatMeaning", 70)]
                                .into(),
                            ..Default::default()
                        }]
                        .into(),
                    },
                )),
            });
            let id_a0 = syntax.expressions.append_expression_handle(lhs_call);
            let _id_a1 = syntax.expressions.append_expression_handle(rhs_call);
            let id_call =
                syntax
                    .expressions
                    .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                        callee: id_callee,
                        receiver: ExpressionHandle::invalid(),
                        target: ident("Identity", 46),
                        target_is_static: false,
                        lifetime_arguments: Box::new([]),
                        machine_arguments: Box::new([]),
                        arguments: HandleSpan::from_parts(id_a0, 2),
                        evidence_arguments: HandleSpan::empty(),
                        operational_acknowledgement: Default::default(),
                    })));
            let fact_h = syntax
                .items
                .append_proof_fact(ProofFact::Expression(id_call));
            let contract_h = syntax.items.append_capability_contract(CapabilityContract {
                kind,
                facts: HandleSpan::from_parts(fact_h, 1),
                ..Default::default()
            });
            let body_expr = make_name_expr(&mut syntax, "x", 100);
            let body_stmt = syntax
                .statements
                .insert(StatementNode::Expression(body_expr));
            let stmts = push_statements(&mut syntax, &[body_stmt]);
            let state = syntax.items.insert_state(&State {
                name: ident("wrap", 96),
                parameters: params,
                return_type: f64_ty,
                contracts: HandleSpan::from_parts(contract_h, 1),
                statements: stmts,
                ..Default::default()
            });
            let states = push_states(&mut syntax, &[state]);
            let item = syntax.push_root_item(Item::Machine(Machine {
                name: ident("wrap", 96),
                is_public: true,
                declares_no_crash_route: true,
                states,
                ..Default::default()
            }));
            let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
            let sym = SymbolId::new(2).unwrap();
            resolved.bind_item_symbol(&dense_index, item, sym);
            use symbol_resolved_trees::side_table::{IntrinsicDeclaration, StaticDescriptor};
            let projection = SymbolId::new(3).unwrap();
            let meaning = SymbolId::new(4).unwrap();
            let identity = SymbolId::new(5).unwrap();
            resolved.bind_expression_symbol(&dense_index, id_call, identity);
            resolved.intrinsics.extend([
                (projection, IntrinsicDeclaration::FloatProjection64),
                (meaning, IntrinsicDeclaration::FloatMeaning),
                (identity, IntrinsicDeclaration::Identity),
            ]);
            for expression in [lhs_call, rhs_call] {
                resolved.bind_expression_symbol(&dense_index, expression, projection);
            }
            assert!(resolved.bind_static_descriptor(
                ident("FloatMeaning", 70).source_span(),
                StaticDescriptor::Data(meaning),
            ));
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(f64_ty).unwrap(),
                TypeId::F64,
            );
            typed
                .bind_expression_type(dense_index.expression_slot(body_expr).unwrap(), TypeId::F64);
            prepared.register_monomorphic_specialization(
                sym.raw(),
                0,
                false,
                0,
                dense_index.expressions.len() as u32,
            );
            lower_from_side_tables(SideTableLoweringInput {
                syntax: &syntax,
                dense_index: &dense_index,
                resolved: &resolved,
                typed: &typed,
                prepared: &prepared,
                entry_specialization: None,
            })
        };

        assert!(
            build_case(CapabilityContractKind::Ensures).is_ok(),
            "FloatMeaning Identity ensures with callee application path must lower"
        );
        assert!(
            build_case(CapabilityContractKind::Requires).is_ok(),
            "FloatMeaning Identity requires must lower to an equation"
        );
    }

    #[test]
    fn lowers_wrapping_contract_arithmetic_while_keeping_plain_integers_exact() {
        let build_case = |wrapping_policy: bool| {
            let mut syntax = SyntaxTrees::new(SourceId(1));
            let base_i32 = syntax.type_references.insert_named(ident("i32", 1));
            let param_ty = if wrapping_policy {
                let constraint = syntax.type_references.insert_constraints([
                    syntax_trees::types::DomainConstraint {
                        name: ident("|numeric_policy|::Wrapping", 8),
                        arguments: HandleSpan::empty(),
                    },
                ]);
                syntax
                    .type_references
                    .insert_constrained(base_i32, constraint)
            } else {
                base_i32
            };
            let p_a = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("a", 20),
                    type_reference: param_ty,
                    ..Default::default()
                });
            let params = push_params(&mut syntax, &[p_a]);
            let a_ref = make_name_expr(&mut syntax, "a", 30);
            let twenty = syntax
                .expressions
                .insert(ExpressionNode::Integer(IntegerLiteral::from_value(20)));
            let mul = syntax
                .expressions
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::Multiply,
                    left: a_ref,
                    right: twenty,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    negation: false,
                }));
            let zero = syntax
                .expressions
                .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
            let cmp = syntax
                .expressions
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::GreaterOrEqual,
                    left: mul,
                    right: zero,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    negation: false,
                }));
            let fact_h = syntax.items.append_proof_fact(ProofFact::Expression(cmp));
            let contract_h = syntax.items.append_capability_contract(CapabilityContract {
                kind: CapabilityContractKind::Requires,
                facts: HandleSpan::from_parts(fact_h, 1),
                ..Default::default()
            });
            let body_stmt = syntax
                .statements
                .insert(StatementNode::Expression(ExpressionHandle::invalid()));
            let stmts = push_statements(&mut syntax, &[body_stmt]);
            let state = syntax.items.insert_state(&State {
                name: ident("entry", 45),
                parameters: params,
                return_type: syntax_trees::types::TypeReferenceHandle::invalid(),
                contracts: HandleSpan::from_parts(contract_h, 1),
                statements: stmts,
                ..Default::default()
            });
            let states = push_states(&mut syntax, &[state]);
            let machine_item = syntax.push_root_item(Item::Machine(Machine {
                name: ident("entry", 45),
                is_public: true,
                declares_no_crash_route: true,
                states,
                ..Default::default()
            }));
            let policy_item =
                syntax.push_root_item(Item::Domain(syntax_trees::item::DomainDefinition {
                    name: ident("Wrapping", 2),
                    target_type: base_i32,
                    ..Default::default()
                }));

            let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
            let sym = SymbolId::new(2).unwrap();
            if wrapping_policy {
                let wrapping = SymbolId::new(3).unwrap();
                resolved.bind_item_symbol(&dense_index, policy_item, wrapping);
                resolved.intrinsics.push((
                    wrapping,
                    symbol_resolved_trees::side_table::IntrinsicDeclaration::Wrapping,
                ));
                assert!(resolved.bind_constraint_domain(&dense_index, param_ty, 0, wrapping));
            }
            resolved.bind_item_symbol(&dense_index, machine_item, sym);
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(param_ty).unwrap(),
                TypeId::I32,
            );
            prepared.register_monomorphic_specialization(
                sym.raw(),
                0,
                false,
                0,
                dense_index.expressions.len() as u32,
            );
            lower_from_side_tables(SideTableLoweringInput {
                syntax: &syntax,
                dense_index: &dense_index,
                resolved: &resolved,
                typed: &typed,
                prepared: &prepared,
                entry_specialization: None,
            })
        };

        let wrapping = build_case(true).expect("wrapping formal arithmetic should lower");
        assert!(
            wrapping.module.machines[0]
                .contract
                .requires
                .iter()
                .any(|prop| matches!(
                    prop,
                    Proposition::LessOrEqual(_, ScalarTerm::WrappingIntegerMultiply { .. })
                )),
            "expected ScalarTerm::WrappingIntegerMultiply for `i32 in Wrapping` formal"
        );

        let exact = build_case(false).expect("plain exact formal arithmetic should lower");
        assert!(
            exact.module.machines[0]
                .contract
                .requires
                .iter()
                .any(|prop| matches!(
                    prop,
                    Proposition::LessOrEqual(_, ScalarTerm::ExactIntegerMultiply { .. })
                )),
            "plain `i32` formal must remain ExactIntegerMultiply (fail-closed)"
        );
    }

    #[test]
    fn sets_boundary_termination_envelope_from_terminates_guarantee() {
        let build_case = |terminates_guarantee: bool| {
            let mut syntax = SyntaxTrees::new(SourceId(1));
            let sig_node =
                syntax
                    .items
                    .insert_state_signature(&syntax_trees::item::StateSignature {
                        name: ident("write_line", 10),
                        terminates_guarantee,
                        ..Default::default()
                    });
            let sig = syntax.items.append_state_signature_handle(sig_node);
            syntax.push_root_item(Item::Trait(syntax_trees::item::TraitDefinition {
                is_boundary: true,
                is_public: true,
                name: ident("Console", 1),
                lifetime_parameters: Vec::new(),
                type_parameters: HandleSpan::empty(),
                conformance_bounds: Vec::new(),
                parents: HandleSpan::empty(),
                requires: HandleSpan::empty(),
                machines: HandleSpan::from_parts(sig, 1),
                fields: HandleSpan::empty(),
                requires_facts: HandleSpan::empty(),
                refines: None,
                refinement_clauses: Vec::new(),
            }));

            let body_stmt = syntax
                .statements
                .insert(StatementNode::Expression(ExpressionHandle::invalid()));
            let stmts = push_statements(&mut syntax, &[body_stmt]);
            let state = syntax.items.insert_state(&State {
                name: ident("main", 30),
                statements: stmts,
                ..Default::default()
            });
            let states = push_states(&mut syntax, &[state]);
            let machine_item = syntax.push_root_item(Item::Machine(Machine {
                name: ident("main", 30),
                is_public: true,
                declares_no_crash_route: true,
                terminates_guarantee: true,
                states,
                ..Default::default()
            }));

            let (dense_index, mut resolved, typed, mut prepared) = build_tables(&syntax);
            let sym = SymbolId::new(2).unwrap();
            resolved.bind_item_symbol(&dense_index, machine_item, sym);
            prepared.register_monomorphic_specialization(
                sym.raw(),
                0,
                false,
                0,
                dense_index.expressions.len() as u32,
            );
            let mut context =
                super::SideTableContext::new(&syntax, &dense_index, &resolved, &typed, &prepared);
            let _ = super::super::declarations::lower_declarations_and_signatures(
                &mut context,
                None,
                &[],
                &[],
                &[],
                true,
            )
            .expect("declarations should lower");
            context
                .boundaries
                .rows
                .iter()
                .map(|(_, row)| row.envelope.termination.clone())
                .collect::<Vec<_>>()
        };

        assert_eq!(
            build_case(true),
            vec![terminal_psi::TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            }],
            "boundary trait method without `terminates?` must register Terminates"
        );
        assert_eq!(
            build_case(false),
            vec![terminal_psi::TerminalCallableTermination::NotGuaranteed],
            "boundary trait method with `terminates?` must remain NotGuaranteed"
        );
    }

    #[test]
    fn deref_shared_float_bits_cast_lowers_and_refuses_wrong_width() {
        let build_case = |target_name: &str, target_type_id: TypeId| {
            let mut syntax = SyntaxTrees::new(SourceId(1));
            let f64_ty = syntax.type_references.insert_named(ident("f64", 1));
            let target_scalar_ty = syntax.type_references.insert_named(ident(target_name, 5));
            let target_ref_ty =
                syntax
                    .type_references
                    .insert(syntax_trees::types::TypeReferenceNode::Reference {
                        lifetime: None,
                        access: language_core::ReferenceAccess::Shared,
                        referee: target_scalar_ty,
                    });
            let p_val = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("value", 10),
                    type_reference: f64_ty,
                    ..Default::default()
                });
            let params = push_params(&mut syntax, &[p_val]);
            let val_ref = make_name_expr(&mut syntax, "value", 20);
            let borrow_val = syntax.expressions.insert(ExpressionNode::Borrow(
                syntax_trees::expression::TableBorrowExpression {
                    access: language_core::ReferenceAccess::Shared,
                    target: val_ref,
                },
            ));
            let cast_expr = syntax.expressions.insert(ExpressionNode::Cast(
                syntax_trees::expression::TableCastExpression {
                    value: borrow_val,
                    target_type: target_ref_ty,
                    target_label: HandleSpan::empty(),
                    domain: numerics::arithmetic::ArithmeticDomain::Exact,
                    semantic_domain: HandleSpan::empty(),
                    semantic_domain_arguments: HandleSpan::empty(),
                    form: language_core::cast_form::CastForm::Recast(
                        language_core::ReferenceAccess::Shared,
                    ),
                },
            ));
            let deref_expr = syntax.expressions.insert(ExpressionNode::Unary(
                syntax_trees::expression::TableUnaryExpression {
                    operator: super::UnaryOperator::Dereference,
                    operand: cast_expr,
                },
            ));
            let result_ref = make_name_expr(&mut syntax, "result", 30);
            let eq_expr =
                syntax
                    .expressions
                    .insert(ExpressionNode::Binary(TableBinaryExpression {
                        operator: BinaryOperator::Equal,
                        left: result_ref,
                        right: deref_expr,
                        policy: numerics::arithmetic::ArithmeticDomain::Exact,
                        negation: false,
                    }));
            let fact_h = syntax
                .items
                .append_proof_fact(ProofFact::Expression(eq_expr));
            let contract_h = syntax.items.append_capability_contract(CapabilityContract {
                kind: CapabilityContractKind::Ensures,
                facts: HandleSpan::from_parts(fact_h, 1),
                ..Default::default()
            });
            let body_lit = syntax
                .expressions
                .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
            let body_stmt = syntax
                .statements
                .insert(StatementNode::Expression(body_lit));
            let stmts = push_statements(&mut syntax, &[body_stmt]);
            let state = syntax.items.insert_state(&State {
                name: ident("to_bits", 40),
                parameters: params,
                return_type: target_scalar_ty,
                contracts: HandleSpan::from_parts(contract_h, 1),
                statements: stmts,
                ..Default::default()
            });
            let states = push_states(&mut syntax, &[state]);
            let item = syntax.push_root_item(Item::Machine(Machine {
                name: ident("to_bits", 40),
                is_public: true,
                declares_no_crash_route: true,
                states,
                ..Default::default()
            }));
            let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
            let sym = SymbolId::new(2).unwrap();
            resolved.bind_item_symbol(&dense_index, item, sym);
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(f64_ty).unwrap(),
                TypeId::F64,
            );
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(target_scalar_ty).unwrap(),
                target_type_id,
            );
            typed.bind_expression_type(
                dense_index.expression_slot(body_lit).unwrap(),
                target_type_id,
            );
            prepared.register_monomorphic_specialization(
                sym.raw(),
                0,
                false,
                0,
                dense_index.expressions.len() as u32,
            );
            lower_from_side_tables(SideTableLoweringInput {
                syntax: &syntax,
                dense_index: &dense_index,
                resolved: &resolved,
                typed: &typed,
                prepared: &prepared,
                entry_specialization: None,
            })
        };

        assert!(
            build_case("u64", TypeId::U64).is_ok(),
            "$(@f64_val as @u64) must lower to ScalarTerm::ieee_float_bits"
        );
        assert!(
            build_case("u32", TypeId::U32).is_err(),
            "$(@f64_val as @u32) mismatched width must stay fail-closed"
        );
    }

    #[test]
    fn specializes_generic_callback_termination_and_suspension_fail_closed() {
        let build_case = |callback_terminates: bool, callback_suspends: bool| {
            let mut syntax = SyntaxTrees::new(SourceId(1));
            let u32_ty = syntax.type_references.insert_named(ident("u32", 1));
            let cb_param = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("v", 10),
                    type_reference: u32_ty,
                    ..Default::default()
                });
            let cb_params = push_params(&mut syntax, &[cb_param]);
            let cb_body_expr = make_name_expr(&mut syntax, "v", 14);
            let cb_stmt = syntax
                .statements
                .insert(StatementNode::Expression(cb_body_expr));
            let cb_stmts = push_statements(&mut syntax, &[cb_stmt]);
            let cb_state = syntax.items.insert_state(&State {
                name: ident("step_cb", 5),
                parameters: cb_params,
                return_type: u32_ty,
                statements: cb_stmts,
                ..Default::default()
            });
            let cb_states = push_states(&mut syntax, &[cb_state]);
            let cb_item = syntax.push_root_item(Item::Machine(Machine {
                name: ident("step_cb", 5),
                terminates_guarantee: callback_terminates,
                suspends: callback_suspends,
                states: cb_states,
                ..Default::default()
            }));

            let f_param = syntax
                .items
                .append_type_parameter(syntax_trees::item::TypeParameter {
                    name: ident("F", 30),
                    kind: super::TypeParameterKind::Type,
                    ..Default::default()
                });
            let apply_param = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("x", 35),
                    type_reference: u32_ty,
                    ..Default::default()
                });
            let apply_params = push_params(&mut syntax, &[apply_param]);
            let apply_body_expr = make_name_expr(&mut syntax, "x", 40);
            let apply_stmt = syntax
                .statements
                .insert(StatementNode::Expression(apply_body_expr));
            let apply_stmts = push_statements(&mut syntax, &[apply_stmt]);
            let apply_state = syntax.items.insert_state(&State {
                name: ident("apply", 25),
                parameters: apply_params,
                return_type: u32_ty,
                statements: apply_stmts,
                ..Default::default()
            });
            let apply_states = push_states(&mut syntax, &[apply_state]);
            let apply_item = syntax.push_root_item(Item::Machine(Machine {
                name: ident("apply", 25),
                type_parameters: HandleSpan::from_parts(f_param, 1),
                terminates_guarantee: false,
                suspends: true,
                states: apply_states,
                ..Default::default()
            }));

            let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
            let cb_sym = SymbolId::new(2).unwrap();
            let apply_sym = SymbolId::new(3).unwrap();
            resolved.bind_item_symbol(&dense_index, cb_item, cb_sym);
            resolved.bind_item_symbol(&dense_index, apply_item, apply_sym);
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(u32_ty).unwrap(),
                TypeId::U32,
            );
            let spec_id = prepared
                .register_specialization(
                    apply_sym.raw(),
                    0,
                    false,
                    &[prepared_source::side_table::encode_spec_symbol(cb_sym.raw()).unwrap()],
                    0,
                    dense_index.expressions.len() as u32,
                )
                .expect("spec id");
            let mut context =
                super::SideTableContext::new(&syntax, &dense_index, &resolved, &typed, &prepared);
            let signatures = super::super::declarations::lower_declarations_and_signatures(
                &mut context,
                Some(spec_id),
                &[],
                &[],
                &[],
                true,
            )
            .expect("declarations should lower");
            let (_, sig) = signatures.iter().next().expect("apply signature");
            (sig.termination, sig.operational.suspension)
        };

        assert_eq!(
            build_case(true, false),
            (crate::body::Termination::Promised, Some(false)),
            "terminating, non-suspending callback must promote wrapper termination and clear suspension"
        );
        assert_eq!(
            build_case(false, true),
            (crate::body::Termination::Silent, Some(true)),
            "non-terminating, suspending callback must keep wrapper Silent and suspending (fail-closed)"
        );
    }

    #[test]
    fn synthesizes_pure_boolean_literal_helper_ensures_for_both_true_and_false() {
        let build_case = |literal_bool: bool| {
            let mut syntax = SyntaxTrees::new(SourceId(1));
            let bool_ty = syntax.type_references.insert_named(ident("bool", 1));
            let p_kept = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("kept", 10),
                    type_reference: bool_ty,
                    ..Default::default()
                });
            let params = push_params(&mut syntax, &[p_kept]);
            let body_expr = syntax
                .expressions
                .insert(ExpressionNode::Boolean(literal_bool));
            let body_stmt = syntax
                .statements
                .insert(StatementNode::Expression(body_expr));
            let stmts = push_statements(&mut syntax, &[body_stmt]);
            let state = syntax.items.insert_state(&State {
                name: ident("premise", 5),
                parameters: params,
                return_type: bool_ty,
                statements: stmts,
                ..Default::default()
            });
            let states = push_states(&mut syntax, &[state]);
            let machine_item = syntax.push_root_item(Item::Machine(Machine {
                name: ident("premise", 5),
                is_public: false,
                declares_no_crash_route: true,
                states,
                ..Default::default()
            }));

            let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
            let sym = SymbolId::new(2).unwrap();
            resolved.bind_item_symbol(&dense_index, machine_item, sym);
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(bool_ty).unwrap(),
                TypeId::BOOL,
            );
            typed.bind_expression_type(
                dense_index.expression_slot(body_expr).unwrap(),
                TypeId::BOOL,
            );
            prepared.register_monomorphic_specialization(
                sym.raw(),
                0,
                false,
                0,
                dense_index.expressions.len() as u32,
            );
            lower_from_side_tables(SideTableLoweringInput {
                syntax: &syntax,
                dense_index: &dense_index,
                resolved: &resolved,
                typed: &typed,
                prepared: &prepared,
                entry_specialization: None,
            })
            .expect("pure boolean helper should lower")
        };

        let positive = build_case(true);
        assert!(
            positive.module.machines[0]
                .contract
                .ensures
                .iter()
                .any(|clause| matches!(
                    clause.proposition,
                    Proposition::Equal(_, ScalarTerm::Boolean(true))
                        | Proposition::Equal(ScalarTerm::Boolean(true), _)
                )),
            "private `{{ true }}` helper must synthesize `result == true`"
        );

        let negative = build_case(false);
        assert!(
            negative.module.machines[0]
                .contract
                .ensures
                .iter()
                .any(|clause| matches!(
                    clause.proposition,
                    Proposition::Equal(_, ScalarTerm::Boolean(false))
                        | Proposition::Equal(ScalarTerm::Boolean(false), _)
                )),
            "private `{{ false }}` helper must synthesize `result == false` (never weakening)"
        );
    }

    #[test]
    fn access_policy_domain_membership_refuses_direct_and_inherited_contracts_while_plain_domain_expands()
     {
        use crate::side_table_lowering::{SideTableLoweringInput, lower_from_side_tables};
        use syntax_trees::expression::StaticMachineArgument;
        use syntax_trees::item::{
            DomainDefinition, ProofMembershipFact, SatisfiesClause, StateSignature, TraitDefinition,
        };
        use syntax_trees::types::TypeReferenceNode;

        let build_case = |has_access_policy: bool, inherited_via_satisfies: bool| {
            let mut syntax = SyntaxTrees::new(SourceId(1));
            let u64_target = syntax
                .type_references
                .insert(TypeReferenceNode::Named(ident("u64", 1)));
            let u64_param_ty = syntax
                .type_references
                .insert(TypeReferenceNode::Named(ident("u64", 1)));
            let u64_ret_ty = syntax
                .type_references
                .insert(TypeReferenceNode::Named(ident("u64", 1)));

            let domain_fact = if has_access_policy {
                HandleSpan::empty()
            } else {
                let self_expr = make_name_expr(&mut syntax, "self", 1);
                let zero_expr = syntax
                    .expressions
                    .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
                let gt_zero =
                    syntax
                        .expressions
                        .insert(ExpressionNode::Binary(TableBinaryExpression {
                            left: self_expr,
                            operator: BinaryOperator::Greater,
                            right: zero_expr,
                            policy: numerics::arithmetic::ArithmeticDomain::Exact,
                            negation: false,
                        }));
                let fact_h = syntax
                    .items
                    .append_proof_fact(ProofFact::Expression(gt_zero));
                HandleSpan::from_parts(fact_h, 1)
            };
            let access_policy =
                has_access_policy.then(|| Box::new(StaticMachineArgument::default()));
            let domain_item = syntax.push_root_item(Item::Domain(DomainDefinition {
                name: ident("Fair", 1),
                target_type: u64_target,
                is_public: true,
                access_policy,
                facts: domain_fact,
                ..Default::default()
            }));

            let req_val = make_name_expr(&mut syntax, "value", 2);
            let req_domain_h = syntax.items.append_identifier_path_member(ident("Fair", 2));
            let req_domain_path = HandleSpan::from_parts(req_domain_h, 1);
            let req_fact_h =
                syntax
                    .items
                    .append_proof_fact(ProofFact::Membership(ProofMembershipFact {
                        value: req_val,
                        domain: req_domain_path,
                        domain_arguments: HandleSpan::empty(),
                    }));
            let req_facts = HandleSpan::from_parts(req_fact_h, 1);
            let req_contract_h = syntax.items.append_capability_contract(CapabilityContract {
                kind: CapabilityContractKind::Requires,
                facts: req_facts,
                ..Default::default()
            });
            let req_contract = HandleSpan::from_parts(req_contract_h, 1);

            let mut inherited_trait = None;
            let (machine_contracts, satisfies_span) = if inherited_via_satisfies {
                let sig_param_ty = syntax
                    .type_references
                    .insert(TypeReferenceNode::Named(ident("u64", 3)));
                let sig_ret_ty = syntax
                    .type_references
                    .insert(TypeReferenceNode::Named(ident("u64", 3)));
                let sig_param = syntax
                    .items
                    .insert_state_parameter_node(StateParameterNode {
                        name: ident("value", 3),
                        type_reference: sig_param_ty,
                        ..Default::default()
                    });
                let sig_params = push_params(&mut syntax, &[sig_param]);
                let sig_handle = syntax.items.insert_state_signature(&StateSignature {
                    name: ident("step", 3),
                    parameters: sig_params,
                    return_type: sig_ret_ty,
                    contracts: req_contract,
                    ..Default::default()
                });
                let sig_slot = syntax.items.append_state_signature_handle(sig_handle);
                let contract_item = syntax.push_root_item(Item::Trait(TraitDefinition {
                    is_boundary: false,
                    is_public: true,
                    name: ident("StepContract", 3),
                    lifetime_parameters: Vec::new(),
                    type_parameters: HandleSpan::empty(),
                    conformance_bounds: Vec::new(),
                    parents: HandleSpan::empty(),
                    requires: HandleSpan::empty(),
                    machines: HandleSpan::from_parts(sig_slot, 1),
                    fields: HandleSpan::empty(),
                    requires_facts: HandleSpan::empty(),
                    refines: None,
                    refinement_clauses: Vec::new(),
                }));
                let trait_name = ident("StepContract", 4);
                inherited_trait = Some((contract_item, trait_name.source_span()));
                let sat_h = syntax.items.append_satisfies_clause(SatisfiesClause {
                    trait_name,
                    requirement: Some(ident("step", 4)),
                    ..Default::default()
                });
                (HandleSpan::empty(), HandleSpan::from_parts(sat_h, 1))
            } else {
                (req_contract, HandleSpan::empty())
            };

            let param = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("value", 5),
                    type_reference: u64_param_ty,
                    ..Default::default()
                });
            let params = push_params(&mut syntax, &[param]);
            let body_expr = make_name_expr(&mut syntax, "value", 5);
            let body_stmt = syntax
                .statements
                .insert(StatementNode::Expression(body_expr));
            let stmts = push_statements(&mut syntax, &[body_stmt]);
            let state = syntax.items.insert_state(&State {
                name: ident("consume", 5),
                parameters: params,
                return_type: u64_ret_ty,
                statements: stmts,
                ..Default::default()
            });
            let states = push_states(&mut syntax, &[state]);
            let machine_item = syntax.push_root_item(Item::Machine(Machine {
                name: ident("consume", 5),
                is_public: true,
                terminates_guarantee: true,
                declares_no_crash_route: true,
                satisfies: satisfies_span,
                contracts: machine_contracts,
                states,
                ..Default::default()
            }));

            let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
            let domain_sym = SymbolId::new(2).unwrap();
            let machine_sym = SymbolId::new(3).unwrap();
            resolved.bind_item_symbol(&dense_index, domain_item, domain_sym);
            resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);
            if let Some((contract_item, span)) = inherited_trait {
                let trait_symbol = SymbolId::new(4).unwrap();
                resolved.bind_item_symbol(&dense_index, contract_item, trait_symbol);
                resolved.satisfied_traits.push((span, trait_symbol));
            }
            for ty_ref in [u64_target, u64_param_ty, u64_ret_ty] {
                typed.bind_type_reference_type(
                    dense_index.type_reference_slot(ty_ref).unwrap(),
                    TypeId::U64,
                );
            }
            for expr in [req_val, body_expr] {
                typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::U64);
            }
            prepared.register_monomorphic_specialization(
                machine_sym.raw(),
                0,
                false,
                0,
                dense_index.expressions.len() as u32,
            );
            lower_from_side_tables(SideTableLoweringInput {
                syntax: &syntax,
                dense_index: &dense_index,
                resolved: &resolved,
                typed: &typed,
                prepared: &prepared,
                entry_specialization: None,
            })
        };

        // Positive: plain predicate domain expands cleanly on both direct and inherited contracts.
        let direct_ok = build_case(false, false).expect("plain domain direct requires must lower");
        assert!(
            !direct_ok.module.machines[0].contract.requires.is_empty(),
            "plain domain predicate must populate signature.requires"
        );
        let inherited_ok =
            build_case(false, true).expect("plain domain inherited satisfies requires must lower");
        assert!(
            !inherited_ok.module.machines[0].contract.requires.is_empty(),
            "inherited satisfies trait requires must populate signature.requires"
        );

        // Negative twins: access-policy-governed domains must fail closed on both direct and inherited contracts.
        assert!(
            build_case(true, false).is_err(),
            "access-policy domain membership in direct requires must refuse fail-closed"
        );
        assert!(
            build_case(true, true).is_err(),
            "access-policy domain membership inherited via `satisfies` must refuse fail-closed"
        );
    }

    #[test]
    fn mixed_width_integer_contract_comparison_embeds_into_integer_math() {
        use crate::side_table_lowering::{SideTableLoweringInput, lower_from_side_tables};
        use syntax_trees::types::TypeReferenceNode;

        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_ty = syntax
            .type_references
            .insert(TypeReferenceNode::Named(ident("u64", 1)));
        let u16_ty = syntax
            .type_references
            .insert(TypeReferenceNode::Named(ident("u16", 2)));

        let param = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("count", 3),
                type_reference: u64_ty,
                ..Default::default()
            });
        let params = push_params(&mut syntax, &[param]);

        // `ensures result == count` where `result: u16` and `count: u64`
        let res_expr = make_name_expr(&mut syntax, "result", 4);
        let cnt_expr = make_name_expr(&mut syntax, "count", 5);
        let eq_expr = syntax
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                left: res_expr,
                operator: BinaryOperator::Equal,
                right: cnt_expr,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                negation: false,
            }));
        let fact_h = syntax
            .items
            .append_proof_fact(ProofFact::Expression(eq_expr));
        let contract_h = syntax.items.append_capability_contract(CapabilityContract {
            kind: CapabilityContractKind::Ensures,
            facts: HandleSpan::from_parts(fact_h, 1),
            ..Default::default()
        });

        let zero_u16 = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
        let body_stmt = syntax
            .statements
            .insert(StatementNode::Expression(zero_u16));
        let stmts = push_statements(&mut syntax, &[body_stmt]);
        let state = syntax.items.insert_state(&State {
            name: ident("produce", 6),
            parameters: params,
            return_type: u16_ty,
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("produce", 6),
            is_public: true,
            terminates_guarantee: true,
            declares_no_crash_route: true,
            contracts: HandleSpan::from_parts(contract_h, 1),
            states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
        let machine_sym = SymbolId::new(2).unwrap();
        resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(u64_ty).unwrap(),
            TypeId::U64,
        );
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(u16_ty).unwrap(),
            TypeId::U16,
        );
        typed.bind_expression_type(dense_index.expression_slot(res_expr).unwrap(), TypeId::U16);
        typed.bind_expression_type(dense_index.expression_slot(cnt_expr).unwrap(), TypeId::U64);
        typed.bind_expression_type(dense_index.expression_slot(eq_expr).unwrap(), TypeId::BOOL);
        typed.bind_expression_type(dense_index.expression_slot(zero_u16).unwrap(), TypeId::U16);
        prepared.register_monomorphic_specialization(
            machine_sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );

        let elaboration = lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
        .expect("mixed-width integer comparison in ensures must lower");
        assert!(
            elaboration.module.machines[0]
                .contract
                .ensures
                .iter()
                .any(|clause| matches!(clause.proposition, Proposition::IntegerMathEqual(_, _))),
            "u16 == u64 in contract must embed both operands into IntegerMathEqual"
        );
    }

    #[test]
    fn pure_boolean_literal_body_synthesizes_ensures_for_transition_and_call_bodies() {
        use crate::side_table_lowering::{SideTableLoweringInput, lower_from_side_tables};
        use syntax_trees::expression::TableCallExpression;
        use syntax_trees::statement::{
            TableCall, TableTransition, TransitionExit, TransitionGuardNode,
            TransitionTargetHandle, TransitionTargetNode,
        };
        use syntax_trees::types::TypeReferenceNode;

        let build_bool_machine = |use_constant_true: bool, use_transition_tail: bool| {
            let mut syntax = SyntaxTrees::new(SourceId(1));
            let bool_ty = syntax
                .type_references
                .insert(TypeReferenceNode::Named(ident("bool", 1)));
            let param = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("flag", 2),
                    type_reference: bool_ty,
                    ..Default::default()
                });
            let params = push_params(&mut syntax, &[param]);

            let helper_body_expr = if use_constant_true {
                syntax.expressions.insert(ExpressionNode::Boolean(true))
            } else {
                make_name_expr(&mut syntax, "flag", 3)
            };
            let helper_stmt = if use_transition_tail {
                let target_h = syntax
                    .statements
                    .insert_transition_target(TransitionTargetNode::Value(helper_body_expr));
                syntax
                    .statements
                    .insert(StatementNode::Transition(TableTransition {
                        patterns: HandleSpan::empty(),
                        target: target_h,
                        continuation: TransitionTargetHandle::invalid(),
                        guard: TransitionGuardNode::Always,
                        proof_selectors: HandleSpan::empty(),
                        exit: TransitionExit::Ordinary,
                        subject_count: 0,
                        ends_dispatch: true,
                        source_span: SourceSpan::default(),
                    }))
            } else {
                syntax
                    .statements
                    .insert(StatementNode::Expression(helper_body_expr))
            };
            let helper_stmts = push_statements(&mut syntax, &[helper_stmt]);
            let helper_state = syntax.items.insert_state(&State {
                name: ident("always_holds", 4),
                parameters: params,
                return_type: bool_ty,
                statements: helper_stmts,
                ..Default::default()
            });
            let helper_states = push_states(&mut syntax, &[helper_state]);
            let helper_item = syntax.push_root_item(Item::Machine(Machine {
                name: ident("always_holds", 4),
                is_public: false,
                terminates_guarantee: true,
                declares_no_crash_route: true,
                states: helper_states,
                ..Default::default()
            }));

            let wrapper_param = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: ident("flag", 5),
                    type_reference: bool_ty,
                    ..Default::default()
                });
            let wrapper_params = push_params(&mut syntax, &[wrapper_param]);
            let call_arg = make_name_expr(&mut syntax, "flag", 6);
            let call_args = syntax.expressions.insert_expression_handles([call_arg]);
            let call_expr =
                syntax
                    .expressions
                    .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                        callee: ExpressionHandle::invalid(),
                        receiver: ExpressionHandle::invalid(),
                        target: ident("always_holds", 7),
                        target_is_static: false,
                        lifetime_arguments: Box::new([]),
                        machine_arguments: Box::new([]),
                        arguments: call_args,
                        evidence_arguments: HandleSpan::empty(),
                        operational_acknowledgement:
                            language_core::CallOperationalAcknowledgement::default(),
                    })));
            let call_stmt = syntax.statements.insert(StatementNode::Call(TableCall {
                expression: call_expr,
                discards_result: false,
            }));
            let wrapper_stmts = push_statements(&mut syntax, &[call_stmt]);
            let wrapper_state = syntax.items.insert_state(&State {
                name: ident("wrapper", 8),
                parameters: wrapper_params,
                return_type: bool_ty,
                statements: wrapper_stmts,
                ..Default::default()
            });
            let wrapper_states = push_states(&mut syntax, &[wrapper_state]);
            let wrapper_item = syntax.push_root_item(Item::Machine(Machine {
                name: ident("wrapper", 8),
                is_public: false,
                terminates_guarantee: true,
                declares_no_crash_route: true,
                states: wrapper_states,
                ..Default::default()
            }));

            let (dense_index, mut resolved, mut typed, mut prepared) = build_tables(&syntax);
            let helper_sym = SymbolId::new(2).unwrap();
            let wrapper_sym = SymbolId::new(3).unwrap();
            resolved.bind_item_symbol(&dense_index, helper_item, helper_sym);
            resolved.bind_expression_symbol(&dense_index, call_expr, helper_sym);
            resolved.bind_item_symbol(&dense_index, wrapper_item, wrapper_sym);
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(bool_ty).unwrap(),
                TypeId::BOOL,
            );
            typed.bind_expression_type(
                dense_index.expression_slot(helper_body_expr).unwrap(),
                TypeId::BOOL,
            );
            typed
                .bind_expression_type(dense_index.expression_slot(call_arg).unwrap(), TypeId::BOOL);
            typed.bind_expression_type(
                dense_index.expression_slot(call_expr).unwrap(),
                TypeId::BOOL,
            );
            prepared.register_monomorphic_specialization(
                helper_sym.raw(),
                0,
                false,
                0,
                dense_index.expressions.len() as u32,
            );
            prepared.register_monomorphic_specialization(
                wrapper_sym.raw(),
                0,
                false,
                0,
                dense_index.expressions.len() as u32,
            );

            lower_from_side_tables(SideTableLoweringInput {
                syntax: &syntax,
                dense_index: &dense_index,
                resolved: &resolved,
                typed: &typed,
                prepared: &prepared,
                entry_specialization: None,
            })
            .expect("boolean helper/wrapper program must lower")
        };

        // Positive: Transition-tail `{ true }` and 1-hop Call-statement wrapper both synthesize `ensures result == true`.
        let pos = build_bool_machine(true, true);
        assert!(
            pos.module.machines[0]
                .contract
                .ensures
                .iter()
                .any(|clause| matches!(clause.proposition, Proposition::Equal(_, _))),
            "transition-tail `true` helper must synthesize `ensures result == true`"
        );
        assert!(
            pos.module.machines[1]
                .contract
                .ensures
                .iter()
                .any(|clause| matches!(clause.proposition, Proposition::Equal(_, _))),
            "1-hop non-discarded call-statement wrapper must inherit synthesized `ensures result == true`"
        );

        // Negative twin: non-constant `{ flag }` must NOT synthesize a constant boolean ensures.
        let neg = build_bool_machine(false, true);
        assert!(
            neg.module.machines[0].contract.ensures.is_empty(),
            "non-constant boolean body must not synthesize a constant ensures"
        );
        assert!(
            neg.module.machines[1].contract.ensures.is_empty(),
            "wrapper calling non-constant boolean helper must not synthesize a constant ensures"
        );
    }

    #[test]
    fn generic_callback_crash_narrowing_narrows_safe_and_preserves_aborting() {
        use syntax_trees::item::CrashCause;
        use syntax_trees::types::TypeReferenceNode;

        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_ty = syntax
            .type_references
            .insert(TypeReferenceNode::Named(ident("u64", 1)));

        let safe_lit = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
        let safe_stmt = syntax
            .statements
            .insert(StatementNode::Expression(safe_lit));
        let safe_stmts = push_statements(&mut syntax, &[safe_stmt]);
        let safe_state = syntax.items.insert_state(&State {
            name: ident("safe_step", 2),
            return_type: u64_ty,
            statements: safe_stmts,
            ..Default::default()
        });
        let safe_states = push_states(&mut syntax, &[safe_state]);
        let safe_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("safe_step", 2),
            is_public: false,
            declares_no_crash_route: true,
            states: safe_states,
            ..Default::default()
        }));

        let abort_contract = syntax.items.append_capability_contract(CapabilityContract {
            kind: CapabilityContractKind::Crashes {
                cause: CrashCause::Abort,
                modality: language_core::OperationalModality::May,
            },
            ..Default::default()
        });
        let abort_lit = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(2)));
        let abort_stmt = syntax
            .statements
            .insert(StatementNode::Expression(abort_lit));
        let abort_stmts = push_statements(&mut syntax, &[abort_stmt]);
        let abort_state = syntax.items.insert_state(&State {
            name: ident("aborting_step", 3),
            return_type: u64_ty,
            statements: abort_stmts,
            ..Default::default()
        });
        let abort_states = push_states(&mut syntax, &[abort_state]);
        let abort_item = syntax.push_root_item(Item::Machine(Machine {
            name: ident("aborting_step", 3),
            is_public: false,
            contracts: HandleSpan::from_parts(abort_contract, 1),
            states: abort_states,
            ..Default::default()
        }));

        let (dense_index, resolved, typed, prepared) = build_tables(&syntax);
        let mut context =
            super::SideTableContext::new(&syntax, &dense_index, &resolved, &typed, &prepared);
        context.bind_symbol_item(1, safe_item);
        context.bind_symbol_item(2, abort_item);
        let safe_tag =
            TypeId::new(prepared_source::side_table::encode_spec_symbol(1).unwrap()).unwrap();
        let abort_tag =
            TypeId::new(prepared_source::side_table::encode_spec_symbol(2).unwrap()).unwrap();

        let safe_args = [safe_tag.raw()];
        let mut safe_scope = super::ClauseScope::for_domain_entry(
            MachineId::new(1).unwrap(),
            &safe_args,
            super::ScalarType::Boolean,
            Vec::new(),
        );
        safe_scope
            .type_param_bindings
            .push((SymbolId::new(3).unwrap(), safe_tag));
        assert!(
            super::can_narrow_generic_callback_crash(
                &context,
                &safe_scope,
                None,
                CrashCause::Abort
            ),
            "safe callback without crashes? Abort must allow narrowing crashes? Abort"
        );

        let abort_args = [abort_tag.raw()];
        let mut abort_scope = super::ClauseScope::for_domain_entry(
            MachineId::new(1).unwrap(),
            &abort_args,
            super::ScalarType::Boolean,
            Vec::new(),
        );
        abort_scope
            .type_param_bindings
            .push((SymbolId::new(3).unwrap(), abort_tag));
        assert!(
            !super::can_narrow_generic_callback_crash(
                &context,
                &abort_scope,
                None,
                CrashCause::Abort
            ),
            "aborting callback declaring crashes? Abort must fail closed and preserve crashes? Abort"
        );
    }

    #[test]
    fn inlined_predicate_helper_checks_qualified_formal_domain_twins() {
        use semantic_vocabulary::StructuralTypeId;
        use syntax_trees::item::{
            DataDefinition, DataField, DataMember, DataProperties, StateParameterNode,
        };
        use syntax_trees::types::{DomainConstraint, TypeReferenceNode};

        let mut syntax = SyntaxTrees::new(SourceId(1));
        let i32_ref = syntax
            .type_references
            .insert(TypeReferenceNode::Named(ident("i32", 1)));
        let nonneg_constraints = syntax
            .type_references
            .insert_constraints([DomainConstraint {
                name: ident("Nonnegative", 2),
                arguments: HandleSpan::empty(),
            }]);
        let i32_nonneg_ref = syntax
            .type_references
            .insert(TypeReferenceNode::Constrained {
                base_type: i32_ref,
                constraints: nonneg_constraints,
            });
        let bool_ref = syntax
            .type_references
            .insert(TypeReferenceNode::Named(ident("bool", 3)));

        let helper_param = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: ident("value", 4),
                type_reference: i32_nonneg_ref,
                ..Default::default()
            });
        let helper_params = push_params(&mut syntax, &[helper_param]);
        let true_expr = syntax.expressions.insert(ExpressionNode::Boolean(true));
        let helper_stmt = syntax
            .statements
            .insert(StatementNode::Expression(true_expr));
        let helper_stmts = push_statements(&mut syntax, &[helper_stmt]);
        let helper_state = syntax.items.insert_state(&State {
            name: ident("bounded", 5),
            parameters: helper_params,
            return_type: bool_ref,
            statements: helper_stmts,
            ..Default::default()
        });
        let helper_states = push_states(&mut syntax, &[helper_state]);
        let helper_machine = Machine {
            name: ident("bounded", 5),
            states: helper_states,
            ..Default::default()
        };

        let plain_field = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                name: ident("value", 10),
                type_reference: i32_ref,
                ..Default::default()
            }));
        let plain_data = DataDefinition {
            name: ident("PlainCounter", 11),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: Default::default(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: DataProperties {
                multiplicity: language_core::Multiplicity::Unrestricted,
            },
            quotient: None,
            cleanup_selection: None,
            requires_facts: Default::default(),
            members: HandleSpan::from_parts(plain_field, 1),
        };

        let qualified_field = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                name: ident("value", 20),
                type_reference: i32_nonneg_ref,
                ..Default::default()
            }));
        let qualified_data = DataDefinition {
            name: ident("QualifiedCounter", 21),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: Default::default(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: DataProperties {
                multiplicity: language_core::Multiplicity::Unrestricted,
            },
            quotient: None,
            cleanup_selection: None,
            requires_facts: Default::default(),
            members: HandleSpan::from_parts(qualified_field, 1),
        };

        let self_member = syntax
            .expressions
            .append_identifier_path_member(ident("self", 30));
        let _value_member = syntax
            .expressions
            .append_identifier_path_member(ident("value", 35));
        let self_value_expr = syntax.expressions.insert(ExpressionNode::Name {
            members: HandleSpan::from_parts(self_member, 2),
            application: None,
        });

        let domain_item =
            syntax.push_root_item(Item::Domain(syntax_trees::item::DomainDefinition {
                name: ident("Nonnegative", 2),
                target_type: i32_ref,
                ..Default::default()
            }));
        let (dense_index, resolved, typed, prepared) = build_tables(&syntax);
        let mut resolved = resolved;
        let domain = SymbolId::new(4).unwrap();
        resolved.bind_item_symbol(&dense_index, domain_item, domain);
        assert!(resolved.bind_constraint_domain(&dense_index, i32_nonneg_ref, 0, domain));
        let context =
            super::SideTableContext::new(&syntax, &dense_index, &resolved, &typed, &prepared);
        let mut context = context;
        context.bind_symbol_item(domain.raw(), domain_item);
        context.bind_domain(domain.raw(), "Nonnegative", domain_item);

        // Positive twin: qualified field `i32 in Nonnegative` matches `bounded(value: i32 in Nonnegative)`.
        let mut positive_scope = super::ClauseScope::for_data_record(
            MachineId::new(1).unwrap(),
            &[],
            StructuralTypeId::new(1).unwrap(),
        );
        positive_scope.self_data_definition = Some(&qualified_data);
        super::check_inlined_machine_argument_domains(
            &context,
            &positive_scope,
            &helper_machine,
            &[self_value_expr],
        )
        .expect("qualified field must satisfy qualified predicate-helper formal");

        // Fail-closed negative twin: plain `i32` field must be rejected.
        let mut negative_scope = super::ClauseScope::for_data_record(
            MachineId::new(1).unwrap(),
            &[],
            StructuralTypeId::new(2).unwrap(),
        );
        negative_scope.self_data_definition = Some(&plain_data);
        let err = super::check_inlined_machine_argument_domains(
            &context,
            &negative_scope,
            &helper_machine,
            &[self_value_expr],
        )
        .expect_err("plain i32 field must be rejected for i32 in Nonnegative formal");
        assert!(
            err.detail.contains(
                "this value's type carries no domain and the parameter it is passed for declares `i32::Nonnegative`"
            ),
            "unexpected rejection detail: {}",
            err.detail
        );
    }
}
