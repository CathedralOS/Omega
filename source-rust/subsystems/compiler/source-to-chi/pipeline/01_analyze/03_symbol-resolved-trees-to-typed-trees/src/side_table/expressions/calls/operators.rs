// Declared operator lookup, comparison arguments, and binary expression typing for Stage 03.

use super::*;

impl<'input> SideTableTyper<'input> {
    fn lookup_declared_operator(
        &mut self,
        operator: BinaryOperator,
        left_type: TypeId,
        right_type: TypeId,
        operands: [ExpressionHandle; 2],
        span: SourceSpan,
    ) -> Result<Option<(TypeId, Option<SymbolId>)>, ()> {
        use language_core::OperatorSpelling;
        let expected_spelling = match operator {
            BinaryOperator::Add => OperatorSpelling::Add,
            BinaryOperator::Subtract => OperatorSpelling::Subtract,
            BinaryOperator::Multiply => OperatorSpelling::Multiply,
            BinaryOperator::Divide => OperatorSpelling::Divide,
            BinaryOperator::Modulo => OperatorSpelling::Modulo,
            BinaryOperator::Equal => OperatorSpelling::Equal,
            BinaryOperator::NotEqual => OperatorSpelling::NotEqual,
            BinaryOperator::Less => OperatorSpelling::Less,
            BinaryOperator::LessOrEqual => OperatorSpelling::LessEqual,
            BinaryOperator::Greater => OperatorSpelling::Greater,
            BinaryOperator::GreaterOrEqual => OperatorSpelling::GreaterEqual,
            BinaryOperator::BitwiseAnd => OperatorSpelling::BitAnd,
            BinaryOperator::BitwiseOr => OperatorSpelling::BitOr,
            BinaryOperator::BitwiseXor => OperatorSpelling::BitXor,
            BinaryOperator::ShiftLeft => OperatorSpelling::ShiftLeft,
            BinaryOperator::ShiftRight => OperatorSpelling::ShiftRight,
            BinaryOperator::And | BinaryOperator::Or => return Ok(None),
        };
        let pool = &self.typed.type_pool;
        let source = self.ast.expressions.source_span(operands[0]).source_id;
        let actual = operands.map(|value| {
            self.known_supplied_domains(value).or_else(|| {
                self.known_supplied_domain(value)
                    .map(|domain| domain.into_iter().collect())
            })
        });
        // Count matching declarations, even when both signatures interned
        // to the same machine type. Result context cannot break a tie.
        let mut selected = None;
        for candidate in self.operator_machines.iter() {
            let machine_type = candidate.machine_type;
            if candidate.spelling != expected_spelling
                || candidate
                    .private_declaration
                    .is_some_and(|span| span.source_id != source)
                || actual
                    .iter()
                    .zip(&candidate.domains)
                    .any(|(known, expected)| {
                        known.as_ref().is_some_and(|domains| {
                            domains.len() != expected.len()
                                || !expected.iter().all(|domain| domains.contains(domain))
                        })
                    })
            {
                continue;
            }
            let Some(row) = pool.row(machine_type) else {
                continue;
            };
            if row.kind != TypeKind::Machine || row.data_second != 2 {
                continue;
            }
            let parameters = pool.arguments_slice(row.data_first, 2);
            if TypeId::new(parameters[0]) != Some(left_type)
                || TypeId::new(parameters[1]) != Some(right_type)
            {
                continue;
            }
            if selected.is_some() {
                self.record_diagnostic(
                    TypeRefusalKind::DomainAmbiguous,
                    span,
                    Some(left_type),
                    Some(right_type),
                    format!(
                        "ambiguous operator `{}`: multiple declarations match both operands",
                        expected_spelling.symbol()
                    ),
                );
                return Err(());
            }
            selected = TypeId::new(row.data_third).map(|ty| (ty, candidate.symbol));
        }
        if self.in_transition && selected.is_some() {
            use syntax_trees::dispatch::{Rule, Violation};
            let violation = Violation {
                rule: Rule::OperatorCall,
                span,
            };
            self.record_diagnostic(
                TypeRefusalKind::ContractMismatch,
                span,
                None,
                None,
                violation.to_string(),
            );
        }
        Ok(selected)
    }

    pub(super) fn declared_operator_result(
        &mut self,
        expression: ExpressionHandle,
        operator: BinaryOperator,
        left_type: TypeId,
        right_type: TypeId,
        operands: [ExpressionHandle; 2],
        span: SourceSpan,
        missing: MissingOperator,
    ) -> Option<TypeId> {
        let selected =
            match self.lookup_declared_operator(operator, left_type, right_type, operands, span) {
                Ok(selected) => selected,
                Err(()) => return None,
            };
        if let Some((result, symbol)) = selected {
            if let Some(symbol) = symbol
                && let Some(slot) = self.dense_index.expression_slot(expression)
            {
                self.write_call_target(slot, symbol.raw());
            }
            return Some(result);
        }
        let op_text = match operator {
            BinaryOperator::Add => "+",
            BinaryOperator::Subtract => "-",
            BinaryOperator::Multiply => "*",
            BinaryOperator::Divide => "/",
            BinaryOperator::Modulo => "%",
            BinaryOperator::Equal => "==",
            BinaryOperator::NotEqual => "!=",
            BinaryOperator::Less => "<",
            BinaryOperator::LessOrEqual => "<=",
            BinaryOperator::Greater => ">",
            BinaryOperator::GreaterOrEqual => ">=",
            BinaryOperator::BitwiseAnd => "&",
            BinaryOperator::BitwiseOr => "|",
            BinaryOperator::BitwiseXor => "^",
            BinaryOperator::ShiftLeft => "<<",
            BinaryOperator::ShiftRight => ">>",
            BinaryOperator::And | BinaryOperator::Or => return None,
        };
        let message = match missing {
            MissingOperator::Builtin(reason) => {
                self.record_refusal(reason, span, Some(left_type), Some(right_type));
                return None;
            }
            MissingOperator::QualifiedComparison => {
                "cannot apply builtin comparison operator to domain-qualified operands with no declared overload".to_owned()
            }
            MissingOperator::QualifiedArithmetic => {
                format!(
                    "cannot apply operator `{op_text}` to domain-qualified operands with no declared `{op_text}` overload"
                )
            }
        };
        self.record_diagnostic(
            TypeRefusalKind::TypeMismatch,
            span,
            Some(left_type),
            Some(right_type),
            message,
        );
        None
    }

    // The core accepts one policy with a plain carrier, or two equal policies.
    // Shift counts are independent. Other combinations need a declared overload.
    pub(super) fn needs_declared_operator(
        &self,
        operator: BinaryOperator,
        left: ExpressionHandle,
        right: ExpressionHandle,
    ) -> bool {
        let left_domains = self.known_supplied_domains(left);
        let right_domains = self.known_supplied_domains(right);
        if [&left_domains, &right_domains].into_iter().any(|domains| {
            domains
                .as_ref()
                .is_some_and(|domains| domains.iter().any(|&domain| !self.is_policy_domain(domain)))
        }) {
            return true;
        }
        let left_policy = left_domains
            .as_ref()
            .and_then(|domains| {
                domains
                    .iter()
                    .copied()
                    .find(|&domain| self.is_policy_domain(domain))
            })
            .or_else(|| {
                self.supplied_domain(left)
                    .filter(|&domain| self.is_policy_domain(domain))
            });
        let right_policy = right_domains
            .as_ref()
            .and_then(|domains| {
                domains
                    .iter()
                    .copied()
                    .find(|&domain| self.is_policy_domain(domain))
            })
            .or_else(|| {
                self.supplied_domain(right)
                    .filter(|&domain| self.is_policy_domain(domain))
            });
        !matches!(
            operator,
            BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
        ) && left_policy
            .zip(right_policy)
            .is_some_and(|(first, second)| first != second)
    }

    pub(super) fn comparison_argument(
        &mut self,
        expression: ExpressionHandle,
        left_handle: ExpressionHandle,
        operator: BinaryOperator,
        right_handle: ExpressionHandle,
        span: SourceSpan,
    ) -> Option<OverloadArgument> {
        let left = self.type_argument(left_handle, ArgumentUse::ComparisonOperand)?;
        let right = self.type_argument(right_handle, ArgumentUse::ComparisonOperand)?;
        let left_type = left.inferred_type();
        let right_type = right.inferred_type();
        if self.refuse_implicit_read(left_handle, left_type, right_type)
            || self.refuse_implicit_read(right_handle, right_type, left_type)
        {
            return None;
        }
        let literal_comparison = self.typed.type_pool.is_integer(left_type)
            && self.typed.type_pool.is_integer(right_type)
            && [left_handle, right_handle].into_iter().any(|operand| {
                matches!(
                    self.ast.expressions.expression(operand),
                    ExpressionNode::Integer(_)
                )
            });
        if self.needs_declared_operator(operator, left_handle, right_handle) {
            if !literal_comparison {
                return self
                    .declared_operator_result(
                        expression,
                        operator,
                        left_type,
                        right_type,
                        [left_handle, right_handle],
                        span,
                        MissingOperator::QualifiedComparison,
                    )
                    .map(OverloadArgument::Fixed);
            }
            if let Ok(Some((result, symbol))) = self.lookup_declared_operator(
                operator,
                left_type,
                right_type,
                [left_handle, right_handle],
                span,
            ) {
                if let Some(symbol) = symbol
                    && let Some(slot) = self.dense_index.expression_slot(expression)
                {
                    self.write_call_target(slot, symbol.raw());
                }
                return Some(OverloadArgument::Fixed(result));
            }
        }
        // Only a fresh truth can take its peer's width. The comparison
        // result has its own destination, independent of both operands.
        if matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual)
            && let Some((operand, peer)) = match (left, right) {
                (OverloadArgument::Truth, OverloadArgument::Fixed(ty)) => Some((left_handle, ty)),
                (OverloadArgument::Fixed(ty), OverloadArgument::Truth) => Some((right_handle, ty)),
                _ => None,
            }
            && self.is_boolean_carrier(peer)
        {
            if let Some(slot) = self.dense_index.expression_slot(operand) {
                self.write_expression_type(slot, peer);
            }
            return Some(OverloadArgument::Truth);
        }
        if let Some(classified_result) = self.try_type_classified_comparison(
            left_handle,
            operator,
            right_handle,
            span,
            left_type,
            right_type,
        ) {
            return classified_result
                .ok()
                .map(OverloadArgument::ClassifiedTruth);
        }
        if let Some(unified) = self.unify_binary_types(left_type, right_type) {
            let _ = self.apply_expected_type(left_handle, unified, left_type);
            let _ = self.apply_expected_type(right_handle, unified, right_type);
            Some(OverloadArgument::Truth)
        } else if self.is_generic_parameter_type(left_type)
            || self.is_generic_parameter_type(right_type)
            || (self.typed.type_pool.is_integer(left_type)
                && self.typed.type_pool.is_integer(right_type))
            || (left_type == TypeId::STR && self.is_shared_u8_slice(right_type))
            || (right_type == TypeId::STR && self.is_shared_u8_slice(left_type))
            || (matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual)
                && self.typed.type_pool.peel_references(left_type)
                    == self.typed.type_pool.peel_references(right_type))
        {
            Some(OverloadArgument::Truth)
        } else {
            self.declared_operator_result(
                expression,
                operator,
                left_type,
                right_type,
                [left_handle, right_handle],
                span,
                MissingOperator::Builtin(TypeRefusalKind::TypeMismatch),
            )
            .map(OverloadArgument::Fixed)
        }
    }

    pub(in crate::side_table) fn inferred_constant_type(
        &mut self,
        handle: ExpressionHandle,
    ) -> Option<TypeId> {
        match self.type_argument(handle, ArgumentUse::InferredConstant)? {
            OverloadArgument::Fixed(carrier) => Some(carrier),
            OverloadArgument::Truth | OverloadArgument::ClassifiedTruth(_) => None,
        }
    }

    pub(super) fn type_argument(
        &mut self,
        handle: ExpressionHandle,
        usage: ArgumentUse,
    ) -> Option<OverloadArgument> {
        if !handle.is_valid() {
            return None;
        }
        let node = self.ast.expressions.expression(handle);
        if Self::is_intrinsic_truth(node) {
            if !matches!(usage, ArgumentUse::OverloadCandidate) {
                self.type_expression(handle, None)?;
            }
            return Some(OverloadArgument::Truth);
        }
        // A comparison may invoke an operator machine. Resolve it before
        // treating the result as an input to another overload.
        if let ExpressionNode::Binary(binary) = node
            && matches!(
                binary.operator,
                BinaryOperator::Equal
                    | BinaryOperator::NotEqual
                    | BinaryOperator::Less
                    | BinaryOperator::LessOrEqual
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterOrEqual
            )
        {
            let result = self.comparison_argument(
                handle,
                binary.left,
                binary.operator,
                binary.right,
                self.ast.expressions.source_span(handle),
            )?;
            if !matches!(usage, ArgumentUse::OverloadCandidate) {
                let recorded = match result {
                    OverloadArgument::ClassifiedTruth(modality) => {
                        self.classified_truth_type(modality, None)
                    }
                    other @ (OverloadArgument::Truth | OverloadArgument::Fixed(_)) => {
                        other.inferred_type()
                    }
                };
                self.record_expression_type(handle, recorded);
            }
            return Some(result);
        }
        let destination = match usage {
            ArgumentUse::InferredConstant => Destination::Result,
            ArgumentUse::OverloadCandidate | ArgumentUse::ComparisonOperand => Destination::Value,
        };
        self.type_expression_in_context(handle, None, destination)
            .map(OverloadArgument::Fixed)
    }

    pub(in crate::side_table) fn type_binary_expression(
        &mut self,
        expression: ExpressionHandle,
        left_handle: ExpressionHandle,
        operator: BinaryOperator,
        right_handle: ExpressionHandle,
        span: SourceSpan,
        expected_type: Option<TypeId>,
    ) -> Option<TypeId> {
        match operator {
            BinaryOperator::And | BinaryOperator::Or => {
                self.check_bool_condition(left_handle);
                self.check_bool_condition(right_handle);
                Some(self.truth_type(expected_type))
            }
            BinaryOperator::Equal
            | BinaryOperator::NotEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual => {
                match self.comparison_argument(
                    expression,
                    left_handle,
                    operator,
                    right_handle,
                    span,
                )? {
                    OverloadArgument::Fixed(ty) => Some(ty),
                    OverloadArgument::ClassifiedTruth(modality) => {
                        Some(self.classified_truth_type(modality, expected_type))
                    }
                    OverloadArgument::Truth => {
                        if expected_type.is_none() {
                            self.last_builtin_truth_comparison = Some(expression);
                        }
                        Some(self.truth_type(expected_type))
                    }
                }
            }
            BinaryOperator::Add
            | BinaryOperator::Subtract
            | BinaryOperator::Multiply
            | BinaryOperator::Divide
            | BinaryOperator::Modulo
            | BinaryOperator::BitwiseAnd
            | BinaryOperator::BitwiseOr
            | BinaryOperator::BitwiseXor
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight => {
                let mut spine = vec![(expression, left_handle, operator, right_handle, span)];
                let mut cursor = left_handle;
                while let ExpressionNode::Binary(inner) = self.ast.expressions.expression(cursor)
                    && matches!(
                        inner.operator,
                        BinaryOperator::Add
                            | BinaryOperator::Subtract
                            | BinaryOperator::Multiply
                            | BinaryOperator::Divide
                            | BinaryOperator::Modulo
                            | BinaryOperator::BitwiseAnd
                            | BinaryOperator::BitwiseOr
                            | BinaryOperator::BitwiseXor
                            | BinaryOperator::ShiftLeft
                            | BinaryOperator::ShiftRight
                    )
                {
                    let inner_span = self.ast.expressions.source_span(cursor);
                    spine.push((cursor, inner.left, inner.operator, inner.right, inner_span));
                    cursor = inner.left;
                }
                let mut current_left_type = self.type_expression(cursor, None)?;
                let last_index = spine.len() - 1;
                for (step, (node_handle, node_left, node_op, node_right, node_span)) in
                    spine.into_iter().rev().enumerate()
                {
                    let step_type = self.type_arithmetic_binary(
                        node_handle,
                        node_left,
                        node_op,
                        node_right,
                        node_span,
                        current_left_type,
                    )?;
                    if step < last_index {
                        self.record_expression_type(node_handle, step_type);
                    }
                    current_left_type = step_type;
                }
                Some(current_left_type)
            }
        }
    }

    fn type_arithmetic_binary(
        &mut self,
        expression: ExpressionHandle,
        left_handle: ExpressionHandle,
        operator: BinaryOperator,
        right_handle: ExpressionHandle,
        span: SourceSpan,
        left_type: TypeId,
    ) -> Option<TypeId> {
        let right_type = self.type_expression(right_handle, None)?;
        if let Some(classified_result) = self.try_type_classified_arithmetic_binary(
            left_handle,
            operator,
            right_handle,
            span,
            left_type,
            right_type,
        ) {
            return classified_result;
        }
        if self.needs_declared_operator(operator, left_handle, right_handle) {
            // Built-in operand unification and shift rules do not
            // determine the result of a selected operator machine.
            return self.declared_operator_result(
                expression,
                operator,
                left_type,
                right_type,
                [left_handle, right_handle],
                span,
                MissingOperator::QualifiedArithmetic,
            );
        }
        if (self.in_contract || self.in_mathematical_definition || self.type_argument_depth > 0)
            && operator == BinaryOperator::Add
            && matches!(
                self.ast.expressions.expression(right_handle),
                ExpressionNode::Integer(_)
            )
            && self.typed.type_pool.row(left_type).is_some_and(|row| {
                row.kind == TypeKind::Data
                    && self.resolved.intrinsic(row.data_first)
                        == Some(IntrinsicDeclaration::UniverseLevel)
            })
        {
            return Some(left_type);
        }
        let is_bitwise = matches!(
            operator,
            BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseOr
                | BinaryOperator::BitwiseXor
                | BinaryOperator::ShiftLeft
                | BinaryOperator::ShiftRight
        );
        let valid_operand = |ty: TypeId| {
            if self
                .typed
                .type_pool
                .row(ty)
                .is_some_and(|row| row.kind == TypeKind::GenericParam)
                || self.is_generic_width_integer(ty).is_some()
            {
                true
            } else if is_bitwise {
                self.typed.type_pool.is_integer(ty)
            } else {
                self.typed.type_pool.is_numeric(ty)
            }
        };
        if !valid_operand(left_type) || !valid_operand(right_type) {
            return self.declared_operator_result(
                expression,
                operator,
                left_type,
                right_type,
                [left_handle, right_handle],
                span,
                MissingOperator::Builtin(TypeRefusalKind::InvalidOperator),
            );
        }
        if matches!(
            operator,
            BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
        ) {
            return Some(left_type);
        }
        if left_type == TypeId::ADDRESS && right_type == TypeId::ADDRESS {
            if matches!(operator, BinaryOperator::Subtract) {
                return Some(TypeId::U64);
            }
            self.record_refusal(
                TypeRefusalKind::InvalidOperator,
                span,
                Some(left_type),
                Some(right_type),
            );
            return None;
        }
        if matches!(operator, BinaryOperator::Add | BinaryOperator::Subtract)
            && left_type == TypeId::ADDRESS
            && right_type == TypeId::U64
        {
            return Some(TypeId::ADDRESS);
        }
        if let Some(unified) = self.unify_binary_types(left_type, right_type) {
            let _ = self.apply_expected_type(left_handle, unified, left_type);
            let _ = self.apply_expected_type(right_handle, unified, right_type);
            Some(unified)
        } else if self.is_generic_parameter_type(left_type) {
            Some(left_type)
        } else if self.is_generic_parameter_type(right_type) {
            Some(right_type)
        } else {
            let right_span = self.ast.expressions.source_span(right_handle);
            let message = self.refusal_message(
                TypeRefusalKind::TypeMismatch,
                Some(left_type),
                Some(right_type),
                super::refusals::Destination::Value,
                Some(right_handle),
            );
            self.record_diagnostic(
                TypeRefusalKind::TypeMismatch,
                right_span,
                Some(left_type),
                Some(right_type),
                message,
            );
            None
        }
    }
}
