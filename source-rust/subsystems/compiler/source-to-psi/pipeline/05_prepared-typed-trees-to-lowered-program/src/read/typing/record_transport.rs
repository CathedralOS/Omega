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
use crate::body::ValueType;
use crate::read::Program;
use crate::source_state::SourceTypeScope;
use crate::source_state::data::TypeParameterKind;
use crate::source_state::expression::{BinaryOperator, ExpressionHandle, ExpressionNode};
use crate::source_state::trait_definition::SameFamilyIndexDifference;
use crate::source_state::types::{PrimitiveType, TypeReferenceHandle, TypeReferenceNode};
use semantic_vocabulary::{IntegerType, IntegerValue, MachineId, Proposition, ScalarTerm};
use symbols::SymbolHandle;

impl Program<'_> {
    pub(crate) fn index_arguments(&self, id: MachineId) -> terminal_check_tables::IndexArguments {
        use crate::source_state::static_applications::StaticMachineBindingValue;
        use semantic_vocabulary::ClauseDeclaration;

        let mut arguments = terminal_check_tables::IndexArguments::default();
        if let Some(context) = self.machine_context(id) {
            for input in &context.const_scope {
                if input.owner == id {
                    arguments.scalars.push((
                        input.symbol,
                        ScalarTerm::value(input.value, input.scalar_type),
                    ));
                }
            }
        }
        let Some(instance) = self
            .machine_symbol(id)
            .ok()
            .and_then(|symbol| self.typed.machine_instantiation(symbol).ok().flatten())
        else {
            return arguments;
        };
        for binding in self
            .typed
            .expression_table
            .static_machine_application_bindings(instance.binding_application())
        {
            let operand = match &binding.value {
                StaticMachineBindingValue::Const(reference) => {
                    let Ok(operand) = self.typed.static_operand_from_type_reference(*reference)
                    else {
                        continue;
                    };
                    if let Some(parameter) =
                        self.typed.data_type_parameter_by_symbol(binding.parameter)
                        && let TypeParameterKind::Const { type_reference }
                        | TypeParameterKind::Value { type_reference } = parameter.kind
                        && let Some(primitive) = self.typed.primitive_type_reference(type_reference)
                        && let Ok(decoded) = self.typed.callable_scalar_value(primitive, &operand)
                        && let Some(term) = index_literal(decoded)
                    {
                        arguments.scalars.push((binding.parameter, term));
                        continue;
                    }
                    operand
                }
                StaticMachineBindingValue::Conformance(operand) => operand.clone(),
                _ => continue,
            };
            // An applied or projected supplier needs the operation of that exact
            // application. A symbol alone identifies only a closed named supplier.
            if operand.application.is_some()
                || operand.evidence_projection.is_some()
                || !self
                    .typed
                    .conformance_by_symbol(operand.symbol)
                    .is_some_and(|supplier| {
                        supplier.type_parameters.is_empty()
                            && supplier.lifetime_parameters.is_empty()
                    })
            {
                continue;
            }
            let binder = binding.parameter;
            for applied in self
                .applied_operations
                .iter()
                .filter(|applied| applied.owner == id && applied.supplier == operand.symbol)
            {
                let member = applied.requirement;
                let open = ClauseDeclaration::Source {
                    supplier: Some((binder.arena_index(), binder.generation())),
                    member: (member.arena_index(), member.generation()),
                };
                let pair = (open, applied.declaration);
                if !arguments.operations.contains(&pair) {
                    arguments.operations.push(pair);
                }
            }
        }
        arguments
    }

    /// Lower two same-family const/value index type references into an optional
    /// equality proposition over the owning machine's `const_scope`. Returns
    /// `None` if either index cannot be formed, `Some(None)` if both lower to
    /// the identical term, or `Some(Some(Proposition::Equal(..)))` when Stage 06
    /// must discharge their equality.
    fn record_index_equality(
        &self,
        id: MachineId,
        actual_ref: TypeReferenceHandle,
        actual_scope: &std::sync::Arc<SourceTypeScope>,
        expected_ref: TypeReferenceHandle,
        expected_scope: &std::sync::Arc<SourceTypeScope>,
        expected: PrimitiveType,
    ) -> Option<Option<Proposition>> {
        enum Work {
            TypeRef(TypeReferenceHandle, std::sync::Arc<SourceTypeScope>, usize),
            Expr(ExpressionHandle, std::sync::Arc<SourceTypeScope>, usize),
            Combine(BinaryOperator, IntegerType),
        }

        let lower_one = |root: TypeReferenceHandle,
                         root_scope: &std::sync::Arc<SourceTypeScope>| {
            let mut work = vec![Work::TypeRef(root, root_scope.clone(), 0)];
            let mut values: Vec<ScalarTerm> = Vec::new();
            while let Some(item) = work.pop() {
                match item {
                    Work::TypeRef(reference, scope, depth) => {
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
                                if let Some(input) = self
                                    .const_scope
                                    .iter()
                                    .find(|input| input.owner == id && input.symbol == *symbol)
                                    .or_else(|| {
                                        self.machine_context(id)
                                            .map(|row| &row.const_scope)
                                            .and_then(|inputs| {
                                                inputs.iter().find(|input| {
                                                    input.owner == id && input.symbol == *symbol
                                                })
                                            })
                                    })
                                {
                                    values.push(ScalarTerm::value(input.value, input.scalar_type));
                                } else {
                                    let arg =
                                        crate::source_state::expression::StaticMachineArgument {
                                            symbol: *symbol,
                                            ..Default::default()
                                        };
                                    let decoded =
                                        self.typed.callable_scalar_value(expected, &arg).ok()?;
                                    values.push(index_literal(decoded)?);
                                }
                            }
                            TypeReferenceNode::ConstExpression(expression) => {
                                work.push(Work::Expr(*expression, supplied.scope, depth + 1));
                            }
                            _ => return None,
                        }
                    }
                    Work::Expr(expression, scope, depth) => {
                        if depth > 64
                            || !self.typed.expression_table.expression_is_valid(expression)
                        {
                            return None;
                        }
                        match self.typed.expression_table.expression(expression) {
                            ExpressionNode::Boolean(value) if expected == PrimitiveType::Bool => {
                                values.push(ScalarTerm::Boolean(*value));
                            }
                            ExpressionNode::Integer(literal) => {
                                let landed = expected.computational_integer()?;
                                let int_ty = landed_to_integer_type(landed)?;
                                let value = literal.value_bignum()?;
                                let integer_value = bignum_to_integer_value(landed, &value)?;
                                values.push(ScalarTerm::integer(int_ty, integer_value).ok()?);
                            }
                            ExpressionNode::Name(path) => {
                                let symbol = path.resolved_symbol()?;
                                if let Some(replacement) = scope_lookup(&scope, symbol) {
                                    work.push(Work::TypeRef(replacement, scope, depth + 1));
                                } else if let Some(input) = self
                                    .const_scope
                                    .iter()
                                    .find(|input| input.owner == id && input.symbol == symbol)
                                    .or_else(|| {
                                        self.machine_context(id)
                                            .map(|row| &row.const_scope)
                                            .and_then(|inputs| {
                                                inputs.iter().find(|input| {
                                                    input.owner == id && input.symbol == symbol
                                                })
                                            })
                                    })
                                {
                                    values.push(ScalarTerm::value(input.value, input.scalar_type));
                                } else {
                                    let arg =
                                        crate::source_state::expression::StaticMachineArgument {
                                            symbol,
                                            ..Default::default()
                                        };
                                    let decoded =
                                        self.typed.callable_scalar_value(expected, &arg).ok()?;
                                    values.push(index_literal(decoded)?);
                                }
                            }
                            ExpressionNode::Binary(binary) => {
                                let int_ty =
                                    landed_to_integer_type(expected.computational_integer()?)?;
                                if !matches!(
                                    binary.operator,
                                    BinaryOperator::Add
                                        | BinaryOperator::Subtract
                                        | BinaryOperator::Multiply
                                ) {
                                    return None;
                                }
                                work.push(Work::Combine(binary.operator, int_ty));
                                work.push(Work::Expr(binary.right, scope.clone(), depth + 1));
                                work.push(Work::Expr(binary.left, scope, depth + 1));
                            }
                            _ => return None,
                        }
                    }
                    Work::Combine(op, int_ty) => {
                        let right = Box::new(values.pop()?);
                        let left = Box::new(values.pop()?);
                        let combined = match op {
                            BinaryOperator::Add => ScalarTerm::ExactIntegerAdd {
                                scalar_type: int_ty,
                                left,
                                right,
                            },
                            BinaryOperator::Subtract => ScalarTerm::ExactIntegerSubtract {
                                scalar_type: int_ty,
                                left,
                                right,
                            },
                            BinaryOperator::Multiply => ScalarTerm::ExactIntegerMultiply {
                                scalar_type: int_ty,
                                left,
                                right,
                            },
                            _ => return None,
                        };
                        values.push(combined);
                    }
                }
            }
            (values.len() == 1).then(|| values.pop()).flatten()
        };

        let scalar_pair =
            lower_one(actual_ref, actual_scope).zip(lower_one(expected_ref, expected_scope));
        if let Some((actual_term, expected_term)) = scalar_pair {
            return Some(
                (actual_term != expected_term)
                    .then_some(Proposition::Equal(actual_term, expected_term)),
            );
        }
        None
    }

    /// Lower two same-family index expressions (which may apply user-selected
    /// trait operations such as `Algebra::add` / `Algebra::multiply`) into an
    /// optional `Proposition::Equal` or `Proposition::DeclarationIdentity`.
    fn record_index_compatibility_proposition(
        &mut self,
        id: MachineId,
        actual_ref: TypeReferenceHandle,
        actual_scope: &std::sync::Arc<SourceTypeScope>,
        expected_ref: TypeReferenceHandle,
        expected_scope: &std::sync::Arc<SourceTypeScope>,
        expected: PrimitiveType,
    ) -> Option<Option<Proposition>> {
        if let Some(scalar) = self.record_index_equality(
            id,
            actual_ref,
            actual_scope,
            expected_ref,
            expected_scope,
            expected,
        ) {
            return Some(scalar);
        }
        let scalar_type = match expected {
            PrimitiveType::Bool => semantic_vocabulary::ScalarType::Boolean,
            other => semantic_vocabulary::ScalarType::Integer(landed_to_integer_type(
                other.computational_integer()?,
            )?),
        };
        let mut bound: Vec<(SymbolHandle, ScalarTerm)> = Vec::new();
        for input in &self.const_scope {
            if input.owner == id {
                bound.push((
                    input.symbol,
                    ScalarTerm::value(input.value, input.scalar_type),
                ));
            }
        }
        if let Some(row) = self.machine_context(id) {
            for input in &row.const_scope {
                if input.owner == id && !bound.iter().any(|(sym, _)| *sym == input.symbol) {
                    bound.push((
                        input.symbol,
                        ScalarTerm::value(input.value, input.scalar_type),
                    ));
                }
            }
        }
        let owner = self.machine_symbol(id).unwrap_or_default();
        let clause_scope = crate::read::clauses::contracts::ClauseScope {
            slots: &[],
            values: &[],
            bound: &bound,
            owner,
            result: crate::read::clauses::contracts::ResultTerm::Absent(
                "index compatibility proposition has no result",
            ),
            subject: None,
            formal_fields: false,
            logical: None,
        };
        let carrier_value_type = ValueType::Scalar(scalar_type, crate::body::Qualification::NONE);
        let mut values: Vec<semantic_vocabulary::ClauseValue> = Vec::new();
        let lower_clause_ref = |this: &mut Self,
                                reference: TypeReferenceHandle,
                                scope: &std::sync::Arc<SourceTypeScope>,
                                values: &mut Vec<semantic_vocabulary::ClauseValue>|
         -> Option<u32> {
            let supplied = scope.supplied_type_reference(this.typed, reference).ok()?;
            match this
                .typed
                .type_reference_table
                .type_reference(supplied.reference)
            {
                TypeReferenceNode::ConstExpression(expression) => this
                    .clause_term(
                        id,
                        &clause_scope,
                        *expression,
                        crate::read::clauses::clause_terms::ClauseUse::Operand(
                            carrier_value_type,
                            values,
                        ),
                    )
                    .ok()?
                    .operand(id)
                    .ok(),
                TypeReferenceNode::Named { symbol, .. } if symbol.is_valid() => {
                    let term = if let Some((_, term)) =
                        bound.iter().find(|(candidate, _)| *candidate == *symbol)
                    {
                        term.clone()
                    } else {
                        let arg = crate::source_state::expression::StaticMachineArgument {
                            symbol: *symbol,
                            ..Default::default()
                        };
                        index_literal(this.typed.callable_scalar_value(expected, &arg).ok()?)?
                    };
                    let position = u32::try_from(values.len()).ok()?;
                    values.push(semantic_vocabulary::ClauseValue {
                        carrier: semantic_vocabulary::ClauseCarrier::Scalar(scalar_type),
                        operand: semantic_vocabulary::ClauseOperand::Scalar(term),
                    });
                    Some(position)
                }
                _ => None,
            }
        };
        let left = lower_clause_ref(self, actual_ref, actual_scope, &mut values)?;
        let right = lower_clause_ref(self, expected_ref, expected_scope, &mut values)?;
        self.materialize_record_law_instances(owner);
        Some(Some(Proposition::DeclarationIdentity(
            semantic_vocabulary::ClauseIdentity {
                left,
                right,
                values,
            },
        )))
    }

    /// Materialize unconditional law-requirement instances of `owner`'s const
    /// record parameters so Stage 06's `IdentityTable` sees every algebraic
    /// law declared on those parameters without requiring an explicit body
    /// call.
    fn materialize_record_law_instances(&mut self, owner: SymbolHandle) {
        if !owner.is_valid() {
            return;
        }
        let parent_machine = self
            .typed
            .machine_holding_state(owner)
            .map(|machine| machine.symbol);
        let mut pending = Vec::new();
        for schema in &self.static_contracts.schemas {
            for binding in &schema.bindings {
                if binding.account.owner != owner && parent_machine != Some(binding.account.owner) {
                    continue;
                }
                for (position, signature) in binding.signatures.iter().enumerate() {
                    let Some(member) = binding.account.members.get(position) else {
                        continue;
                    };
                    if !member.instances.is_empty() {
                        continue;
                    }
                    let is_unit_return = !signature.return_type.is_valid()
                        || matches!(
                            self.typed
                                .type_reference_table
                                .type_reference(signature.return_type),
                            TypeReferenceNode::Unit
                        );
                    if !is_unit_return {
                        continue;
                    }
                    let Some(contracts) = self.typed.signature_contracts.span(signature.contracts)
                    else {
                        continue;
                    };
                    let has_ensures = contracts.iter().any(|contract| {
                        matches!(
                            contract.kind,
                            crate::source_state::signature::SignatureContractKind::Ensures
                        )
                    });
                    let has_requires = contracts.iter().any(|contract| {
                        matches!(
                            contract.kind,
                            crate::source_state::signature::SignatureContractKind::Requires
                        )
                    });
                    if has_ensures && !has_requires {
                        pending.push((binding.account.parameter, position, signature.clone()));
                    }
                }
            }
        }
        for (parameter, position, signature) in pending {
            let _ = self.record_requirement(parameter, position, &signature, &[]);
        }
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
            let Some(equality) = self.record_index_compatibility_proposition(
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

    /// Admit value transport between two domain sets when every required domain
    /// in `expected_domains` is either already present in `actual_domains` or
    /// matched by an application of the exact same originating domain family
    /// whose non-index arguments agree and whose differing const/value indices
    /// lower to Stage 06 `RecordIndexCompatibility` obligations.
    pub(in crate::read) fn admit_same_family_domain_transport(
        &mut self,
        id: MachineId,
        actual_domains: crate::body::DomainSet,
        expected_domains: crate::body::DomainSet,
        expected_substitutions: &[(SymbolHandle, TypeReferenceHandle)],
        source: SourceOrigin,
    ) -> bool {
        if expected_domains.is_empty() {
            return false;
        }
        let src_scope = self.source_scope.clone();
        let dst_scope = if expected_substitutions.is_empty() {
            src_scope.clone()
        } else {
            std::sync::Arc::new(SourceTypeScope {
                parent: Some(src_scope.clone()),
                substitutions: expected_substitutions.to_vec(),
                rigid_parameters: Vec::new(),
            })
        };
        let mut pending = Vec::new();
        let mut transported_any = false;
        for dst_dom in expected_domains.members() {
            if actual_domains.contains(dst_dom) {
                continue;
            }
            let Some(dst_app) = self
                .typed
                .domain_application(dst_dom.declaration, dst_dom.identity)
            else {
                return false;
            };
            let dst_args = dst_app.arguments.clone();
            let Some(definition) = self.typed.domain_definition(dst_dom.declaration) else {
                return false;
            };
            let parameters: Vec<_> = self
                .typed
                .domain_type_parameters(definition)
                .iter()
                .map(|parameter| parameter.kind.clone())
                .collect();
            if parameters.len() != dst_args.len() {
                return false;
            }
            let mut matched_src = false;
            for src_dom in actual_domains.members() {
                if src_dom.declaration != dst_dom.declaration {
                    continue;
                }
                let Some(src_app) = self
                    .typed
                    .domain_application(src_dom.declaration, src_dom.identity)
                else {
                    continue;
                };
                if src_app.arguments.len() != parameters.len() {
                    continue;
                }
                let src_args = src_app.arguments.clone();
                let mut local_pending = Vec::new();
                let mut all_ok = true;
                for (kind, (&left_arg, &right_arg)) in
                    parameters.iter().zip(src_args.iter().zip(dst_args.iter()))
                {
                    let left_id = src_scope.index_identity(self.typed, left_arg);
                    let right_id = dst_scope.index_identity(self.typed, right_arg);
                    if left_id.is_some() && left_id == right_id {
                        continue;
                    }
                    let (TypeParameterKind::Const { type_reference }
                    | TypeParameterKind::Value { type_reference }) = *kind
                    else {
                        all_ok = false;
                        break;
                    };
                    let Some(primitive) = self.typed.primitive_type_reference(type_reference)
                    else {
                        all_ok = false;
                        break;
                    };
                    let Some(equality) = self.record_index_compatibility_proposition(
                        id, left_arg, &src_scope, right_arg, &dst_scope, primitive,
                    ) else {
                        all_ok = false;
                        break;
                    };
                    if let Some(proposition) = equality {
                        local_pending.push((id, proposition, source));
                    }
                }
                if all_ok {
                    pending.extend(local_pending);
                    matched_src = true;
                    transported_any = true;
                    break;
                }
            }
            if !matched_src {
                return false;
            }
        }
        if !transported_any {
            return false;
        }
        self.record_index_compatibilities.extend(pending);
        true
    }

    /// Check whether two runtime record types (`actual` and `expected`) are
    /// same-family applications of the exact same originating record
    /// declaration with compatible field shapes and matching non-index
    /// arguments, recording their index equalities for Stage 06 to prove.
    pub(in crate::read) fn admit_same_family_record_transport(
        &mut self,
        id: MachineId,
        actual: Option<ValueType>,
        expected: ValueType,
        source: SourceOrigin,
    ) -> bool {
        self.admit_same_family_record_transport_with_substitutions(
            id,
            actual,
            expected,
            &[],
            source,
        )
    }

    pub(in crate::read) fn admit_same_family_record_transport_with_substitutions(
        &mut self,
        id: MachineId,
        actual: Option<ValueType>,
        expected: ValueType,
        expected_substitutions: &[(SymbolHandle, TypeReferenceHandle)],
        source: SourceOrigin,
    ) -> bool {
        if let (
            Some(ValueType::Scalar(src_scalar, src_qual)),
            ValueType::Scalar(dst_scalar, dst_qual),
        ) = (actual, expected)
            && src_scalar == dst_scalar
            && src_qual.policy == dst_qual.policy
            && src_qual.domains != dst_qual.domains
        {
            return self.admit_same_family_domain_transport(
                id,
                src_qual.domains,
                dst_qual.domains,
                expected_substitutions,
                source,
            );
        }
        let (Some(ValueType::Record(src, aq, ar)), ValueType::Record(dst, eq, er)) =
            (actual, expected)
        else {
            return false;
        };
        if src == dst {
            if aq.policy != eq.policy || aq.domains == eq.domains {
                return false;
            }
            let saved_regions = self.region_variables.clone();
            if ar != er
                && !self.same_type(
                    Some(ValueType::Record(dst, aq, ar)),
                    ValueType::Record(dst, aq, er),
                )
            {
                self.region_variables = saved_regions;
                return false;
            }
            if self.admit_same_family_domain_transport(
                id,
                aq.domains,
                eq.domains,
                expected_substitutions,
                source,
            ) {
                return true;
            }
            self.region_variables = saved_regions;
            return false;
        }
        if aq != eq {
            return false;
        }
        // Unify regions using the same rule as `same_type`, rolling back if
        // compatibility fails.
        let saved_regions = self.region_variables.clone();
        if ar != er
            && !self.same_type(
                Some(ValueType::Record(dst, aq, ar)),
                ValueType::Record(dst, eq, er),
            )
        {
            self.region_variables = saved_regions;
            return false;
        }
        let Some(src_source) = self.record_sources.get(src) else {
            self.region_variables = saved_regions;
            return false;
        };
        let Some(dst_source) = self.record_sources.get(dst) else {
            self.region_variables = saved_regions;
            return false;
        };
        if src_source.declaration != dst_source.declaration {
            self.region_variables = saved_regions;
            return false;
        }
        let (Some(src_app), Some(dst_app)) = (
            src_source.application.as_ref(),
            dst_source.application.as_ref(),
        ) else {
            self.region_variables = saved_regions;
            return false;
        };
        if src_app.substitutions.len() != dst_app.substitutions.len()
            || src_app.substitutions.is_empty()
        {
            self.region_variables = saved_regions;
            return false;
        }
        // Check structural field compatibility: same originating fields and
        // identical representation types (no layout/calling-shape change).
        let (Some(src_record), Some(dst_record)) = (self.records.get(src), self.records.get(dst))
        else {
            self.region_variables = saved_regions;
            return false;
        };
        if !self.compatible_record_shapes(&src_record.shape, &dst_record.shape, 0) {
            self.region_variables = saved_regions;
            return false;
        }
        let Some(template) = self
            .typed
            .unique_data_definition_by_symbol(src_source.declaration)
        else {
            self.region_variables = saved_regions;
            return false;
        };
        let parameters = self.typed.data_type_parameters(template);
        if parameters.len() != src_app.substitutions.len() {
            self.region_variables = saved_regions;
            return false;
        }
        let src_scope = src_app.scope.clone();
        let src_substitutions = src_app.substitutions.clone();
        let dst_substitutions = dst_app.substitutions.clone();
        let dst_scope = if expected_substitutions.is_empty() {
            dst_app.scope.clone()
        } else {
            std::sync::Arc::new(SourceTypeScope {
                parent: Some(dst_app.scope.clone()),
                substitutions: expected_substitutions.to_vec(),
                rigid_parameters: Vec::new(),
            })
        };
        let mut pending = Vec::new();
        for (parameter, ((left_binder, left_arg), (right_binder, right_arg))) in parameters
            .iter()
            .zip(src_substitutions.iter().zip(&dst_substitutions))
        {
            if parameter.symbol != *left_binder || left_binder != right_binder {
                self.region_variables = saved_regions;
                return false;
            }
            let left_id = src_scope.index_identity(self.typed, *left_arg);
            let right_id = dst_scope.index_identity(self.typed, *right_arg);
            if left_id.is_some() && left_id == right_id {
                continue;
            }
            let (TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference }) = parameter.kind
            else {
                self.region_variables = saved_regions;
                return false;
            };
            let Some(primitive) = self.typed.primitive_type_reference(type_reference) else {
                self.region_variables = saved_regions;
                return false;
            };
            let Some(equality) = self.record_index_compatibility_proposition(
                id, *left_arg, &src_scope, *right_arg, &dst_scope, primitive,
            ) else {
                self.region_variables = saved_regions;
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

    /// Transport a record value expression across two same-family applications
    /// of the same originating record declaration by reconstructing the
    /// destination record from its exact corresponding fields after recording
    /// every index equality for Stage 06.
    pub(in crate::read) fn transport_record_expression(
        &mut self,
        id: MachineId,
        value: crate::body::Expression,
        expected: ValueType,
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
            && src_qual.policy == dst_qual.policy
            && src_qual.domains != dst_qual.domains
            && self.admit_same_family_domain_transport(
                id,
                src_qual.domains,
                dst_qual.domains,
                &[],
                value.source,
            )
        {
            return Ok(crate::body::Expression {
                result: Some(expected),
                source: value.source,
                call_context: None,
                kind: crate::body::ExpressionKind::Requalify(Box::new(value)),
            });
        }
        if let (
            Some(ValueType::Record(src, src_qual, src_regions)),
            ValueType::Record(dst, dst_qual, dst_regions),
        ) = (value.result, expected)
            && src == dst
            && src_qual.policy == dst_qual.policy
            && src_qual.domains != dst_qual.domains
        {
            let saved_regions = self.region_variables.clone();
            let regions_ok = src_regions == dst_regions
                || self.same_type(
                    Some(ValueType::Record(dst, src_qual, src_regions)),
                    ValueType::Record(dst, src_qual, dst_regions),
                );
            if regions_ok
                && self.admit_same_family_domain_transport(
                    id,
                    src_qual.domains,
                    dst_qual.domains,
                    &[],
                    value.source,
                )
            {
                return Ok(crate::body::Expression {
                    result: Some(expected),
                    ..value
                });
            }
            self.region_variables = saved_regions;
            return Err(value);
        }
        let (Some(ValueType::Record(src, _, _)), ValueType::Record(dst, _, _)) =
            (value.result, expected)
        else {
            return Err(value);
        };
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
        if !self.admit_same_family_record_transport(id, value.result, expected, value.source) {
            return Err(value);
        }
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
                match self.transport_record_expression(id, field_expr, dst_field_type) {
                    Ok(transported) => transported,
                    Err(_) => return Err(value),
                }
            };
            fields.push((index, field_expr));
        }
        Ok(crate::body::Expression {
            call_context: None,
            kind: crate::body::ExpressionKind::Record {
                mutable_omission: None,
                package_witnesses: Vec::new(),
                fields,
                erased: Vec::new(),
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

fn index_literal(
    decoded: application_identity::const_value::DecodedCanonicalConstValue,
) -> Option<ScalarTerm> {
    use application_identity::const_value::DecodedCanonicalConstValue;
    match decoded {
        DecodedCanonicalConstValue::Boolean(value) => Some(ScalarTerm::Boolean(value)),
        DecodedCanonicalConstValue::Integer {
            integer_type,
            value,
        } => ScalarTerm::integer(
            landed_to_integer_type(integer_type)?,
            bignum_to_integer_value(integer_type, &value)?,
        )
        .ok(),
        _ => None,
    }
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
