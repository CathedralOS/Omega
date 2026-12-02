//! Shared same-family record and requirement-bound selection compatibility
//! (`wiki/spec/proofs/contracts.md#exact-matching-and-evidence-transport`).
//!
//! When an explicitly supplied record (ordinary data or operation record) or a
//! requirement-bound selection crosses between two applications of the same
//! originating declaration, this module checks declaration identity, matching
//! non-index arguments, and representation compatibility, then records each
//! index equality as a `RecordIndexCompatibility` obligation for Stage 06 to
//! discharge from the owning machine's dominating premises before
//! specialization.

use crate::SourceOrigin;
use crate::body::{DomainInstance, Qualification, ValueType};
use crate::read::Program;
use crate::source_state::SourceTypeScope;
use crate::source_state::data::TypeParameterKind;
use crate::source_state::domain::DomainIssuance;
use crate::source_state::expression::{BinaryOperator, ExpressionHandle, ExpressionNode};
use crate::source_state::signature::SignatureContractKind;
use crate::source_state::trait_definition::SameFamilyIndexDifference;
use crate::source_state::types::{PrimitiveType, TypeReferenceHandle, TypeReferenceNode};
use semantic_vocabulary::{
    ClauseCarrier, ClauseDeclaration, IntegerType, IntegerValue, MachineId, Proposition,
    ScalarTerm, ScalarType,
};
use symbols::SymbolHandle;

impl Program<'_> {
    fn resolve_scoped_symbol(
        &self,
        scope: &SourceTypeScope,
        mut symbol: SymbolHandle,
    ) -> SymbolHandle {
        for _ in 0..16 {
            let Some(reference) = scope_lookup(scope, symbol) else {
                break;
            };
            if !reference.is_valid()
                || !self
                    .typed
                    .type_reference_table
                    .contains_type_reference(reference)
            {
                break;
            }
            match self.typed.type_reference_table.type_reference(reference) {
                TypeReferenceNode::Named { symbol: next, .. } if next.is_valid() && *next != symbol => {
                    symbol = *next;
                }
                _ => break,
            }
        }
        symbol
    }

    fn lower_const_symbol(
        &self,
        id: MachineId,
        symbol: SymbolHandle,
        expected: PrimitiveType,
    ) -> Option<ScalarTerm> {
        if let Some(input) = self
            .const_scope
            .iter()
            .find(|input| input.owner == id && input.symbol == symbol)
            .or_else(|| {
                self.machine_context(id)
                    .map(|row| &row.const_scope)
                    .and_then(|inputs| {
                        inputs
                            .iter()
                            .find(|input| input.owner == id && input.symbol == symbol)
                    })
            })
        {
            return Some(ScalarTerm::value(input.value, input.scalar_type));
        }
        let arg = crate::source_state::expression::StaticMachineArgument {
            symbol,
            ..Default::default()
        };
        let decoded = self.typed.callable_scalar_value(expected, &arg).ok()?;
        match decoded {
            application_identity::const_value::DecodedCanonicalConstValue::Boolean(value) => {
                Some(ScalarTerm::Boolean(value))
            }
            application_identity::const_value::DecodedCanonicalConstValue::Integer {
                integer_type,
                value,
            } => {
                let int_ty = landed_to_integer_type(integer_type)?;
                let integer_value = bignum_to_integer_value(integer_type, &value)?;
                ScalarTerm::integer(int_ty, integer_value).ok()
            }
            _ => None,
        }
    }

    fn lower_index_type_ref(
        &mut self,
        id: MachineId,
        reference: TypeReferenceHandle,
        scope: &std::sync::Arc<SourceTypeScope>,
        expected: PrimitiveType,
        depth: usize,
    ) -> Option<ScalarTerm> {
        if depth > 64
            || !reference.is_valid()
            || !self
                .typed
                .type_reference_table
                .contains_type_reference(reference)
        {
            return None;
        }
        let supplied = scope.supplied_type_reference(self.typed, reference).ok()?;
        match self
            .typed
            .type_reference_table
            .type_reference(supplied.reference)
        {
            TypeReferenceNode::Named { symbol, .. } => {
                if !symbol.is_valid() {
                    return None;
                }
                let symbol = *symbol;
                self.lower_const_symbol(id, symbol, expected)
            }
            TypeReferenceNode::ConstExpression(expression) => {
                let expression = *expression;
                self.lower_index_expr(id, expression, &supplied.scope, expected, depth + 1)
            }
            _ => None,
        }
    }

    fn index_operation_is_pure_total(
        &self,
        id: MachineId,
        signature: &crate::source_state::signature::StateSignature,
    ) -> bool {
        let Ok(envelope) = self.static_envelope(id, signature, false) else {
            return false;
        };
        let pure_reach = matches!(
            envelope.service_reach,
            crate::callables::static_contracts::SourceServiceCeiling::Closed(ref row)
                if row.is_empty()
        );
        let unconditional_terminates = matches!(
            envelope.termination,
            terminal_psi::TerminalCallableTermination::Terminates { ref premises }
                if premises.is_empty()
        );
        let only_ensures = self
            .typed
            .signature_contracts
            .span(signature.contracts)
            .is_some_and(|contracts| {
                contracts
                    .iter()
                    .all(|contract| matches!(contract.kind, SignatureContractKind::Ensures))
            });
        pure_reach
            && envelope.invocations.is_empty()
            && signature.contract_axes.declares_no_crash_route()
            && unconditional_terminates
            && !envelope.suspends
            && !envelope.blocks
            && only_ensures
    }

    fn lower_index_expr(
        &mut self,
        id: MachineId,
        expression: ExpressionHandle,
        scope: &std::sync::Arc<SourceTypeScope>,
        expected: PrimitiveType,
        depth: usize,
    ) -> Option<ScalarTerm> {
        if depth > 64 || !self.typed.expression_table.expression_is_valid(expression) {
            return None;
        }
        match self.typed.expression_table.expression(expression) {
            ExpressionNode::Boolean(value) if expected == PrimitiveType::Bool => {
                Some(ScalarTerm::Boolean(*value))
            }
            ExpressionNode::Integer(literal) => {
                let landed = expected.computational_integer()?;
                let int_ty = landed_to_integer_type(landed)?;
                let value = literal.value_bignum()?;
                let integer_value = bignum_to_integer_value(landed, &value)?;
                ScalarTerm::integer(int_ty, integer_value).ok()
            }
            ExpressionNode::Name(path) => {
                let symbol = path.resolved_symbol()?;
                if let Some(replacement) = scope_lookup(scope, symbol) {
                    self.lower_index_type_ref(id, replacement, scope, expected, depth + 1)
                } else {
                    self.lower_const_symbol(id, symbol, expected)
                }
            }
            ExpressionNode::Binary(binary) => {
                let int_ty = landed_to_integer_type(expected.computational_integer()?)?;
                let operator = binary.operator;
                let left_handle = binary.left;
                let right_handle = binary.right;
                if !matches!(
                    operator,
                    BinaryOperator::Add | BinaryOperator::Subtract | BinaryOperator::Multiply
                ) {
                    return None;
                }
                let left = Box::new(self.lower_index_expr(
                    id,
                    left_handle,
                    scope,
                    expected,
                    depth + 1,
                )?);
                let right = Box::new(self.lower_index_expr(
                    id,
                    right_handle,
                    scope,
                    expected,
                    depth + 1,
                )?);
                match operator {
                    BinaryOperator::Add => Some(ScalarTerm::ExactIntegerAdd {
                        scalar_type: int_ty,
                        left,
                        right,
                    }),
                    BinaryOperator::Subtract => Some(ScalarTerm::ExactIntegerSubtract {
                        scalar_type: int_ty,
                        left,
                        right,
                    }),
                    BinaryOperator::Multiply => Some(ScalarTerm::ExactIntegerMultiply {
                        scalar_type: int_ty,
                        left,
                        right,
                    }),
                    _ => None,
                }
            }
            ExpressionNode::Call(call) => {
                if !call.machine_arguments.is_empty()
                    || !call.evidence_arguments.is_empty()
                    || call.runtime_call.is_some()
                    || call.build_selection.is_valid()
                {
                    return None;
                }
                let target_symbol = call.target_symbol;
                let receiver_handle = call.receiver;
                let static_dispatch = call.static_requirement_dispatch.clone();
                let arg_handles: Vec<ExpressionHandle> = self
                    .typed
                    .expression_table
                    .expression_handles(call.arguments)
                    .to_vec();

                let (supplier, member) = if receiver_handle.is_valid() {
                    let name = self.typed.expression_table.name_path_node(receiver_handle)?;
                    let raw = name.resolved_symbol().unwrap_or(name.symbol);
                    let resolved = self.resolve_scoped_symbol(scope, raw);
                    let member = self
                        .typed
                        .closed_requirement_application(target_symbol)
                        .map_or(target_symbol, |row| row.template);
                    (Some(resolved), member)
                } else if let Some(dispatch) = &static_dispatch {
                    let (conformance, row) = self
                        .typed
                        .owned_conformance_realization(dispatch.realization_machine)?;
                    (Some(conformance.symbol), row.requirement)
                } else {
                    (None, target_symbol)
                };

                let (signature, declaration, realization_member) = if let Some(supplier) = supplier
                {
                    if self.record_parameter(supplier).is_some() {
                        let (_, sig) = self
                            .record_requirement_signature(id, supplier, target_symbol)
                            .ok()
                            .flatten()?;
                        let declaration = ClauseDeclaration::Source {
                            member: (member.arena_index(), member.generation()),
                            supplier: Some((supplier.arena_index(), supplier.generation())),
                        };
                        (sig, declaration, None)
                    } else if let Some(Ok(realization)) =
                        self.closed_conformance_requirement(supplier, member)
                    {
                        let declaration = self
                            .selected_clause_declaration(id, supplier, member, realization.symbol)
                            .ok()?;
                        let realization_symbol = realization.symbol;
                        (realization, declaration, Some(realization_symbol))
                    } else {
                        return None;
                    }
                } else {
                    return None;
                };

                if !self.index_operation_is_pure_total(id, &signature) {
                    return None;
                }
                if self.typed.primitive_type_reference(signature.return_type) != Some(expected) {
                    return None;
                }
                let scalar_type = primitive_to_scalar_type(expected)?;
                let param_primitives: Vec<PrimitiveType> = self
                    .typed
                    .state_parameters
                    .span(signature.parameters)?
                    .iter()
                    .map(|param| self.typed.primitive_type_reference(param.type_reference))
                    .collect::<Option<Vec<_>>>()?;
                if param_primitives.len() != arg_handles.len() {
                    return None;
                }
                let mut arguments = Vec::with_capacity(arg_handles.len());
                let mut carriers = Vec::with_capacity(arg_handles.len());
                for (arg_handle, param_prim) in arg_handles.into_iter().zip(param_primitives) {
                    let arg_term =
                        self.lower_index_expr(id, arg_handle, scope, param_prim, depth + 1)?;
                    carriers.push(ClauseCarrier::Scalar(arg_term.scalar_type()));
                    arguments.push(arg_term);
                }
                if let (Some(supplier), Some(realization_symbol)) = (supplier, realization_member) {
                    self.record_applied_operation(
                        id,
                        (supplier, member, realization_symbol),
                        declaration,
                        &carriers,
                        ValueType::plain(scalar_type),
                    )
                    .ok()?;
                } else if let Some(supplier) = supplier
                    && let Some(binding) = self.static_contracts.record_binding_mut(supplier)
                {
                    let operation = terminal_check_tables::mathematics::IdentityOperation {
                        declaration,
                        domains: carriers,
                        result: ClauseCarrier::Scalar(scalar_type),
                    };
                    if !binding.account.applied.contains(&operation) {
                        binding.account.applied.push(operation);
                    }
                }
                Some(ScalarTerm::DeclarationApplication {
                    declaration,
                    arguments,
                    scalar_type,
                })
            }
            _ => None,
        }
    }

    /// Lower two same-family const/value index type references into an optional
    /// equality proposition over the owning machine's `const_scope`. Returns
    /// `None` if either index cannot be formed, `Some(None)` if both lower to
    /// the identical term, or `Some(Some(Proposition::Equal(..)))` when Stage 06
    /// must discharge their equality.
    fn record_index_equality(
        &mut self,
        id: MachineId,
        actual_ref: TypeReferenceHandle,
        actual_scope: &std::sync::Arc<SourceTypeScope>,
        expected_ref: TypeReferenceHandle,
        expected_scope: &std::sync::Arc<SourceTypeScope>,
        expected: PrimitiveType,
    ) -> Option<Option<Proposition>> {
        let actual_term = self.lower_index_type_ref(id, actual_ref, actual_scope, expected, 0)?;
        let expected_term =
            self.lower_index_type_ref(id, expected_ref, expected_scope, expected, 0)?;
        Some(
            (actual_term != expected_term)
                .then_some(Proposition::Equal(actual_term, expected_term)),
        )
    }

    fn same_family_domain_pair_equalities(
        &mut self,
        id: MachineId,
        src_domain: DomainInstance,
        dst_domain: DomainInstance,
        expected_substitutions: &[(SymbolHandle, TypeReferenceHandle)],
    ) -> Option<Vec<Proposition>> {
        if src_domain.declaration != dst_domain.declaration {
            return None;
        }
        let definition = self.typed.domain_definition(src_domain.declaration)?;
        if definition.issuance() != DomainIssuance::Unrestricted
            || !definition.facts.is_empty()
            || definition.access_policy.is_some()
            || definition.alias.is_some()
            || definition.classification.is_some()
        {
            return None;
        }
        let src_app = self
            .typed
            .domain_application(src_domain.declaration, src_domain.identity)?;
        let dst_app = self
            .typed
            .domain_application(dst_domain.declaration, dst_domain.identity)?;
        let parameters: Vec<_> = self.typed.domain_type_parameters(definition).to_vec();
        let src_args = src_app.arguments.clone();
        let dst_args = dst_app.arguments.clone();
        if parameters.len() != src_args.len() || parameters.len() != dst_args.len() {
            return None;
        }
        let src_scope = self.source_scope.clone();
        let dst_scope = if expected_substitutions.is_empty() {
            self.source_scope.clone()
        } else {
            std::sync::Arc::new(SourceTypeScope {
                parent: Some(self.source_scope.clone()),
                substitutions: expected_substitutions.to_vec(),
                rigid_parameters: Vec::new(),
            })
        };
        let mut equalities = Vec::new();
        for (parameter, (left_arg, right_arg)) in
            parameters.iter().zip(src_args.into_iter().zip(dst_args))
        {
            let left_id = src_scope.index_identity(self.typed, left_arg);
            let right_id = dst_scope.index_identity(self.typed, right_arg);
            if left_id.is_some() && left_id == right_id {
                continue;
            }
            match parameter.kind {
                TypeParameterKind::Type => {
                    let left_type = src_scope.type_identity(self.typed, left_arg);
                    let right_type = dst_scope.type_identity(self.typed, right_arg);
                    if !left_type.is_valid() || left_type != right_type {
                        return None;
                    }
                }
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } => {
                    let primitive = self.typed.primitive_type_reference(type_reference)?;
                    let equality = self.record_index_equality(
                        id,
                        left_arg,
                        &src_scope,
                        right_arg,
                        &dst_scope,
                        primitive,
                    )?;
                    if let Some(proposition) = equality {
                        equalities.push(proposition);
                    }
                }
                _ => return None,
            }
        }
        Some(equalities)
    }

    /// Check whether two qualifications have the same arithmetic policy and
    /// differ only in same-family parameterized domain applications whose
    /// non-index arguments match, returning the index equalities Stage 06 must
    /// discharge.
    pub(in crate::read) fn same_family_domain_equalities(
        &mut self,
        id: MachineId,
        actual: Qualification,
        expected: Qualification,
        expected_substitutions: &[(SymbolHandle, TypeReferenceHandle)],
    ) -> Option<Vec<Proposition>> {
        if actual == expected {
            return Some(Vec::new());
        }
        if actual.policy != expected.policy {
            return None;
        }
        let actual_only: Vec<DomainInstance> = actual
            .domains
            .members()
            .filter(|domain| !expected.domains.contains(*domain))
            .collect();
        let expected_only: Vec<DomainInstance> = expected
            .domains
            .members()
            .filter(|domain| !actual.domains.contains(*domain))
            .collect();
        if actual_only.is_empty() || actual_only.len() != expected_only.len() {
            return None;
        }
        let mut used = vec![false; actual_only.len()];
        let mut equalities = Vec::new();
        for dst_domain in expected_only {
            let mut matched = None;
            for (index, &src_domain) in actual_only.iter().enumerate() {
                if used[index] {
                    continue;
                }
                if let Some(pair_eq) = self.same_family_domain_pair_equalities(
                    id,
                    src_domain,
                    dst_domain,
                    expected_substitutions,
                ) {
                    matched = Some((index, pair_eq));
                    break;
                }
            }
            let (index, pair_eq) = matched?;
            used[index] = true;
            equalities.extend(pair_eq);
        }
        Some(equalities)
    }

    /// Collect index equality propositions for same-family record transport
    /// between `actual` and `expected`. Returns `None` if the types are not
    /// compatible same-family record applications (rolling back any region
    /// unification on failure).
    pub(in crate::read) fn same_family_record_equalities(
        &mut self,
        id: MachineId,
        actual: Option<ValueType>,
        expected: ValueType,
        expected_substitutions: &[(SymbolHandle, TypeReferenceHandle)],
    ) -> Option<Vec<Proposition>> {
        let (Some(ValueType::Record(src, aq, ar)), ValueType::Record(dst, eq, er)) =
            (actual, expected)
        else {
            return None;
        };
        if src == dst {
            return None;
        }
        let saved_regions = self.region_variables.clone();
        let Some(mut equalities) =
            self.same_family_domain_equalities(id, aq, eq, expected_substitutions)
        else {
            self.region_variables = saved_regions;
            return None;
        };
        if ar != er
            && !self.same_type(
                Some(ValueType::Record(dst, eq, ar)),
                ValueType::Record(dst, eq, er),
            )
        {
            self.region_variables = saved_regions;
            return None;
        }
        let (Some(src_source), Some(dst_source)) =
            (self.record_sources.get(src), self.record_sources.get(dst))
        else {
            self.region_variables = saved_regions;
            return None;
        };
        if src_source.declaration != dst_source.declaration {
            self.region_variables = saved_regions;
            return None;
        }
        let declaration = src_source.declaration;
        let (Some(src_app), Some(dst_app)) = (
            src_source.application.clone(),
            dst_source.application.clone(),
        ) else {
            self.region_variables = saved_regions;
            return None;
        };
        if src_app.substitutions.len() != dst_app.substitutions.len()
            || src_app.substitutions.is_empty()
        {
            self.region_variables = saved_regions;
            return None;
        }
        let (Some(src_record), Some(dst_record)) = (self.records.get(src), self.records.get(dst))
        else {
            self.region_variables = saved_regions;
            return None;
        };
        if !self.compatible_record_shapes(&src_record.shape, &dst_record.shape, 0) {
            self.region_variables = saved_regions;
            return None;
        }
        let Some(template) = self.typed.unique_data_definition_by_symbol(declaration) else {
            self.region_variables = saved_regions;
            return None;
        };
        let parameters: Vec<_> = self.typed.data_type_parameters(template).to_vec();
        if parameters.len() != src_app.substitutions.len() {
            self.region_variables = saved_regions;
            return None;
        }
        let dst_scope = if expected_substitutions.is_empty() {
            dst_app.scope.clone()
        } else {
            std::sync::Arc::new(SourceTypeScope {
                parent: Some(dst_app.scope.clone()),
                substitutions: expected_substitutions.to_vec(),
                rigid_parameters: Vec::new(),
            })
        };
        for (parameter, ((left_binder, left_arg), (right_binder, right_arg))) in parameters
            .iter()
            .zip(src_app.substitutions.iter().zip(&dst_app.substitutions))
        {
            if parameter.symbol != *left_binder || left_binder != right_binder {
                self.region_variables = saved_regions;
                return None;
            }
            let left_id = src_app.scope.index_identity(self.typed, *left_arg);
            let right_id = dst_scope.index_identity(self.typed, *right_arg);
            if left_id.is_some() && left_id == right_id {
                continue;
            }
            let (TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference }) = parameter.kind
            else {
                self.region_variables = saved_regions;
                return None;
            };
            let Some(primitive) = self.typed.primitive_type_reference(type_reference) else {
                self.region_variables = saved_regions;
                return None;
            };
            let Some(equality) = self.record_index_equality(
                id,
                *left_arg,
                &src_app.scope,
                *right_arg,
                &dst_scope,
                primitive,
            ) else {
                self.region_variables = saved_regions;
                return None;
            };
            if let Some(proposition) = equality {
                equalities.push(proposition);
            }
        }
        Some(equalities)
    }

    /// Record index equality obligations for a same-family trait application
    /// transport (static operation record argument or requirement-bound
    /// selection crossing). Returns `true` when every differing index pair was
    /// lowered into a Stage 06 equality obligation.
    pub(in crate::read) fn admit_same_family_trait_differences(
        &mut self,
        id: MachineId,
        differences: &[SameFamilyIndexDifference],
        expected_scope: &std::sync::Arc<SourceTypeScope>,
        actual_scope: &std::sync::Arc<SourceTypeScope>,
        source: SourceOrigin,
    ) -> bool {
        let mut pending = Vec::with_capacity(differences.len());
        for diff in differences {
            let Some(equality) = self.record_index_equality(
                id,
                diff.actual,
                actual_scope,
                diff.expected,
                expected_scope,
                diff.carrier,
            ) else {
                return false;
            };
            if let Some(proposition) = equality {
                pending.push((id, proposition, source));
            }
        }
        self.record_index_compatibilities.extend(pending);
        true
    }

    pub(in crate::read) fn structural_callable_widens_from(
        &self,
        destination: semantic_vocabulary::CallableContractId,
        actual: semantic_vocabulary::CallableContractId,
    ) -> bool {
        if destination == actual {
            return false;
        }
        let (Some(dst), Some(src)) = (
            self.callables.contracts.get(destination),
            self.callables.contracts.get(actual),
        ) else {
            return false;
        };
        if dst.requirement.is_some() {
            return false;
        }
        // Only widen when both contracts have no uncompared proof clauses or
        // lifetime binder mismatches.
        let source_contracts_empty = |contract_id| {
            self.callables
                .source_for_contract(contract_id)
                .is_some_and(|handle| {
                    let sig = &self.typed.runtime_callable_contract(handle).signature;
                    self.typed
                        .signature_contracts
                        .span(sig.contracts)
                        .is_some_and(|clauses| {
                            clauses.iter().all(|clause| {
                                !matches!(
                                    clause.kind,
                                    crate::source_state::signature::SignatureContractKind::Requires
                                        | crate::source_state::signature::SignatureContractKind::Ensures
                                )
                            })
                        })
                })
        };
        src.lifetimes.is_empty()
            && dst.lifetimes.is_empty()
            && src.signature == dst.signature
            && source_contracts_empty(actual)
            && source_contracts_empty(destination)
            && src
                .envelope
                .service_reach
                .iter()
                .all(|service| dst.envelope.service_reach.contains(service))
            && src
                .envelope
                .invocations
                .iter()
                .all(|invocation| dst.envelope.invocations.contains(invocation))
            && (!src.envelope.suspends || dst.envelope.suspends)
            && (!src.envelope.blocks || dst.envelope.blocks)
            && (src.envelope.termination == dst.envelope.termination
                || matches!(
                    dst.envelope.termination,
                    terminal_psi::TerminalCallableTermination::NotGuaranteed
                ))
    }

    /// Transport a scalar or record value expression across two same-family
    /// applications of the same originating record or parameterized domain
    /// declaration, anchoring each index equality at the expression's program
    /// point for Stage 06 to prove.
    pub(in crate::read) fn transport_record_expression(
        &mut self,
        id: MachineId,
        value: crate::body::Expression,
        expected: ValueType,
    ) -> Result<crate::body::Expression, crate::body::Expression> {
        self.transport_record_expression_with_substitutions(id, value, expected, &[])
    }

    pub(in crate::read) fn transport_record_expression_with_substitutions(
        &mut self,
        id: MachineId,
        value: crate::body::Expression,
        expected: ValueType,
        expected_substitutions: &[(SymbolHandle, TypeReferenceHandle)],
    ) -> Result<crate::body::Expression, crate::body::Expression> {
        if let (
            Some(ValueType::Scalar(semantic_vocabulary::ScalarType::Callable(src), src_qual)),
            ValueType::Scalar(semantic_vocabulary::ScalarType::Callable(dst), dst_qual),
        ) = (value.result, expected)
            && src != dst
            && src_qual == dst_qual
            && self.structural_callable_widens_from(dst, src)
        {
            return Ok(value);
        }
        if let (
            Some(ValueType::Scalar(src_scalar, src_qual)),
            ValueType::Scalar(dst_scalar, dst_qual),
        ) = (value.result, expected)
            && src_scalar == dst_scalar
            && src_qual != dst_qual
            && let Some(equalities) =
                self.same_family_domain_equalities(id, src_qual, dst_qual, expected_substitutions)
        {
            let source = value.source;
            return Ok(crate::body::Expression {
                call_context: None,
                kind: crate::body::ExpressionKind::CheckIndexCompatibility {
                    operand: Box::new(value),
                    equalities,
                },
                result: Some(expected),
                source,
            });
        }
        let (Some(ValueType::Record(src, aq, ar)), ValueType::Record(dst, eq, er)) =
            (value.result, expected)
        else {
            return Err(value);
        };
        if src == dst && aq != eq {
            let saved_regions = self.region_variables.clone();
            if ar != er
                && !self.same_type(
                    Some(ValueType::Record(dst, eq, ar)),
                    ValueType::Record(dst, eq, er),
                )
            {
                self.region_variables = saved_regions;
                return Err(value);
            }
            if let Some(equalities) =
                self.same_family_domain_equalities(id, aq, eq, expected_substitutions)
            {
                let source = value.source;
                return Ok(crate::body::Expression {
                    call_context: None,
                    kind: crate::body::ExpressionKind::CheckIndexCompatibility {
                        operand: Box::new(value),
                        equalities,
                    },
                    result: Some(expected),
                    source,
                });
            }
            self.region_variables = saved_regions;
            return Err(value);
        }
        let is_repeatable_place = matches!(
            value.kind,
            crate::body::ExpressionKind::Slot(_) | crate::body::ExpressionKind::Field { .. }
        );
        let field_pairs: Vec<(ValueType, ValueType)> = match (
            self.records.get(src).map(|row| &row.shape),
            self.records.get(dst).map(|row| &row.shape),
        ) {
            (
                Some(crate::StorageShape::Record(src_fields)),
                Some(crate::StorageShape::Record(dst_fields)),
            ) if src_fields.len() == dst_fields.len() => {
                if !is_repeatable_place && dst_fields.len() > 1 {
                    return Err(value);
                }
                src_fields
                    .iter()
                    .zip(dst_fields)
                    .map(|(src_field, dst_field)| (src_field.value_type, dst_field.value_type))
                    .collect()
            }
            _ => return Err(value),
        };
        let Some(equalities) =
            self.same_family_record_equalities(id, value.result, expected, expected_substitutions)
        else {
            return Err(value);
        };
        let source = value.source;
        let mut fields = Vec::with_capacity(field_pairs.len());
        for (index, (src_field_type, dst_field_type)) in field_pairs.into_iter().enumerate() {
            let field_expr = crate::body::Expression {
                call_context: None,
                kind: crate::body::ExpressionKind::Field {
                    base: Box::new(value.clone()),
                    field: index,
                },
                result: Some(src_field_type),
                source,
            };
            let field_expr = if src_field_type == dst_field_type {
                field_expr
            } else {
                match self.transport_record_expression_with_substitutions(
                    id,
                    field_expr,
                    dst_field_type,
                    expected_substitutions,
                ) {
                    Ok(transported) => transported,
                    Err(_) => return Err(value),
                }
            };
            fields.push((index, field_expr));
        }
        let reconstructed = crate::body::Expression {
            call_context: None,
            kind: crate::body::ExpressionKind::Record {
                package_witnesses: Vec::new(),
                fields,
                erased: Vec::new(),
            },
            result: Some(expected),
            source,
        };
        Ok(crate::body::Expression {
            call_context: None,
            kind: crate::body::ExpressionKind::CheckIndexCompatibility {
                operand: Box::new(reconstructed),
                equalities,
            },
            result: Some(expected),
            source,
        })
    }

    fn compatible_record_shapes(
        &self,
        left: &crate::StorageShape,
        right: &crate::StorageShape,
        depth: usize,
    ) -> bool {
        if depth > 16 {
            return false;
        }
        match (left, right) {
            (
                crate::StorageShape::Record(left_fields),
                crate::StorageShape::Record(right_fields),
            ) => {
                left_fields.len() == right_fields.len()
                    && left_fields.iter().zip(right_fields).all(|(a, b)| {
                        if a.identity != b.identity {
                            return false;
                        }
                        if a.value_type == b.value_type {
                            return true;
                        }
                        if let (
                            ValueType::Scalar(left_scalar, left_qual),
                            ValueType::Scalar(right_scalar, right_qual),
                        ) = (a.value_type, b.value_type)
                        {
                            return left_scalar == right_scalar
                                && left_qual.policy == right_qual.policy;
                        }
                        let (ValueType::Record(left_id, _, _), ValueType::Record(right_id, _, _)) =
                            (a.value_type, b.value_type)
                        else {
                            return false;
                        };
                        let (Some(left_src), Some(right_src)) = (
                            self.record_sources.get(left_id),
                            self.record_sources.get(right_id),
                        ) else {
                            return false;
                        };
                        let (Some(left_rec), Some(right_rec)) =
                            (self.records.get(left_id), self.records.get(right_id))
                        else {
                            return false;
                        };
                        left_src.declaration == right_src.declaration
                            && self.compatible_record_shapes(
                                &left_rec.shape,
                                &right_rec.shape,
                                depth + 1,
                            )
                    })
            }
            _ => false,
        }
    }
}

fn primitive_to_scalar_type(expected: PrimitiveType) -> Option<ScalarType> {
    if expected == PrimitiveType::Bool {
        return Some(ScalarType::Boolean);
    }
    landed_to_integer_type(expected.computational_integer()?).map(ScalarType::Integer)
}

fn scope_lookup(scope: &SourceTypeScope, symbol: SymbolHandle) -> Option<TypeReferenceHandle> {
    let mut current = Some(scope);
    while let Some(frame) = current {
        if let Some((_, reference)) = frame
            .substitutions
            .iter()
            .rev()
            .find(|(candidate, _)| *candidate == symbol)
        {
            return Some(*reference);
        }
        current = frame.parent.as_deref();
    }
    None
}

fn landed_to_integer_type(landed: numeric_literals::LandedIntegerType) -> Option<IntegerType> {
    let width = u16::try_from(landed.bit_width()?).ok()?;
    let sign = if landed.is_signed() {
        semantic_vocabulary::IntegerSign::Signed
    } else {
        semantic_vocabulary::IntegerSign::Unsigned
    };
    IntegerType::new(sign, width).ok()
}

fn bignum_to_integer_value(
    landed: numeric_literals::LandedIntegerType,
    value: &bignum::BigInt,
) -> Option<IntegerValue> {
    if !landed.admits(value) {
        return None;
    }
    if landed.is_signed() {
        value.to_i128().map(IntegerValue::Signed)
    } else {
        value.to_u128().map(IntegerValue::Unsigned)
    }
}
