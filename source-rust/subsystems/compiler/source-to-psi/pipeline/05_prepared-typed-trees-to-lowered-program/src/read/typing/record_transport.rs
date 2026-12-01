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
                                    let term = match decoded {
                                        application_identity::const_value::DecodedCanonicalConstValue::Boolean(value) => {
                                            ScalarTerm::Boolean(value)
                                        }
                                        application_identity::const_value::DecodedCanonicalConstValue::Integer {
                                            integer_type,
                                            value,
                                        } => {
                                            let int_ty = landed_to_integer_type(integer_type)?;
                                            let integer_value =
                                                bignum_to_integer_value(integer_type, &value)?;
                                            ScalarTerm::integer(int_ty, integer_value).ok()?
                                        }
                                        _ => return None,
                                    };
                                    values.push(term);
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
                                    let term = match decoded {
                                        application_identity::const_value::DecodedCanonicalConstValue::Boolean(value) => {
                                            ScalarTerm::Boolean(value)
                                        }
                                        application_identity::const_value::DecodedCanonicalConstValue::Integer {
                                            integer_type,
                                            value,
                                        } => {
                                            let int_ty = landed_to_integer_type(integer_type)?;
                                            let integer_value =
                                                bignum_to_integer_value(integer_type, &value)?;
                                            ScalarTerm::integer(int_ty, integer_value).ok()?
                                        }
                                        _ => return None,
                                    };
                                    values.push(term);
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

        let actual_term = lower_one(actual_ref, actual_scope)?;
        let expected_term = lower_one(expected_ref, expected_scope)?;
        Some(
            (actual_term != expected_term)
                .then_some(Proposition::Equal(actual_term, expected_term)),
        )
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
        let (Some(ValueType::Record(src, aq, ar)), ValueType::Record(dst, eq, er)) =
            (actual, expected)
        else {
            return false;
        };
        if src == dst || aq != eq {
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
            .zip(src_app.substitutions.iter().zip(&dst_app.substitutions))
        {
            if parameter.symbol != *left_binder || left_binder != right_binder {
                self.region_variables = saved_regions;
                return false;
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
                return false;
            };
            let Some(primitive) = self.typed.primitive_type_reference(type_reference) else {
                self.region_variables = saved_regions;
                return false;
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
