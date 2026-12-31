// Const-generic argument evaluation, const-array validation, and unsigned integer checks.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn is_unsigned_integer_type(&self, type_id: TypeId) -> bool {
        if matches!(type_id, TypeId::UNTYPED_INT | TypeId::ADDRESS) {
            return true;
        }
        self.typed
            .type_pool
            .row(type_id)
            .is_some_and(|row| row.kind == TypeKind::Int && row.data_first == 0)
    }

    pub(super) fn local_call_result_type(
        &self,
        expression: ExpressionHandle,
        call: &TableCallExpression,
    ) -> Option<TypeId> {
        let symbol = self
            .resolved
            .expression_symbol(self.dense_index, expression)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        self.resolved
                            .expression_symbol(self.dense_index, call.callee)
                    })
                    .flatten()
            })?;
        let signature_type = self.symbol_type(symbol)?;
        let signature = self.typed.type_pool.row(signature_type)?;
        if signature.kind != TypeKind::Machine {
            return None;
        }
        TypeId::new(signature.data_third)
    }

    pub(super) fn expression_has_non_unsigned_const_param(
        &self,
        expression: ExpressionHandle,
        depth: usize,
    ) -> bool {
        if depth >= 16 || !expression.is_valid() {
            return false;
        }
        match self.ast.expressions.expression(expression) {
            ExpressionNode::Name { .. } => self
                .resolved
                .expression_symbol(self.dense_index, expression)
                .and_then(|symbol| self.const_parameter(symbol))
                .and_then(|parameter| parameter.const_type)
                .is_some_and(|ty| !self.is_unsigned_integer_type(ty)),
            ExpressionNode::Boolean(_) | ExpressionNode::Float(_) | ExpressionNode::String(_) => {
                true
            }
            ExpressionNode::Call(call) => self
                .local_call_result_type(expression, call)
                .is_some_and(|ret_ty| !self.is_unsigned_integer_type(ret_ty)),
            ExpressionNode::Integer(literal) => literal
                .landing()
                .is_some_and(|landing| landing.landed_type.is_signed()),
            ExpressionNode::Unary(unary) => {
                self.expression_has_non_unsigned_const_param(unary.operand, depth + 1)
            }
            ExpressionNode::Binary(binary) => {
                self.expression_has_non_unsigned_const_param(binary.left, depth + 1)
                    || self.expression_has_non_unsigned_const_param(binary.right, depth + 1)
            }
            ExpressionNode::Block(block) => {
                block.tail.is_valid()
                    && self.expression_has_non_unsigned_const_param(block.tail, depth + 1)
            }
            ExpressionNode::Match(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => false,
        }
    }

    pub(super) fn unwrap_array_const_elements(
        &self,
        expression: ExpressionHandle,
    ) -> Option<Vec<ExpressionHandle>> {
        if !expression.is_valid() {
            return None;
        }
        match self.ast.expressions.expression(expression) {
            ExpressionNode::ArrayLiteral(array) => {
                Some(self.ast.expressions.expression_handles(*array).to_vec())
            }
            ExpressionNode::Block(block) => {
                if self
                    .ast
                    .statements
                    .block_statements(block.statements)
                    .is_empty()
                {
                    self.unwrap_array_const_elements(block.tail)
                } else {
                    None
                }
            }
            ExpressionNode::Match(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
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
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        }
    }

    pub(super) fn is_array_const_expression(&self, expression: ExpressionHandle) -> bool {
        self.unwrap_array_const_elements(expression).is_some()
    }

    pub(super) fn eval_closed_const_i128(
        &self,
        expression: ExpressionHandle,
        depth: u8,
    ) -> Option<i128> {
        if depth > 16 || !expression.is_valid() {
            return None;
        }
        match self.ast.expressions.expression(expression) {
            ExpressionNode::Integer(literal) => literal.value_u64().map(i128::from),
            ExpressionNode::Binary(binary) => {
                let left = self.eval_closed_const_i128(binary.left, depth + 1)?;
                let right = self.eval_closed_const_i128(binary.right, depth + 1)?;
                match binary.operator {
                    BinaryOperator::Add => left.checked_add(right),
                    BinaryOperator::Subtract => left.checked_sub(right),
                    BinaryOperator::Multiply => left.checked_mul(right),
                    BinaryOperator::And
                    | BinaryOperator::BitwiseAnd
                    | BinaryOperator::BitwiseOr
                    | BinaryOperator::BitwiseXor
                    | BinaryOperator::Divide
                    | BinaryOperator::Equal
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterOrEqual
                    | BinaryOperator::Less
                    | BinaryOperator::LessOrEqual
                    | BinaryOperator::Modulo
                    | BinaryOperator::NotEqual
                    | BinaryOperator::Or
                    | BinaryOperator::ShiftLeft
                    | BinaryOperator::ShiftRight => None,
                }
            }
            ExpressionNode::Block(block)
                if self
                    .ast
                    .statements
                    .block_statements(block.statements)
                    .is_empty() =>
            {
                self.eval_closed_const_i128(block.tail, depth + 1)
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        }
    }

    pub(super) fn const_array_element_is_valid(
        &mut self,
        expression: ExpressionHandle,
        element_type: TypeId,
        depth: u8,
    ) -> bool {
        if depth > 16 || !expression.is_valid() {
            return false;
        }
        match self.ast.expressions.expression(expression).clone() {
            ExpressionNode::Integer(literal) => {
                let Some(elem_row) = self.typed.type_pool.row(element_type) else {
                    return false;
                };
                if elem_row.kind != TypeKind::Int {
                    return false;
                }
                let expected_signed = elem_row.data_first == 1;
                let expected_width = elem_row.data_second;
                if let Some(landing) = literal.landing() {
                    let landed_type =
                        type_id_from_landed_integer(&mut self.typed.type_pool, landing.landed_type);
                    if landed_type != element_type {
                        return false;
                    }
                }
                if let Some(literal_value) = literal.value_u64() {
                    if expected_signed {
                        expected_width >= 64 || literal_value < (1u64 << (expected_width - 1))
                    } else {
                        expected_width >= 64 || literal_value < (1u64 << expected_width)
                    }
                } else {
                    false
                }
            }
            ExpressionNode::Name { .. } => true,
            ExpressionNode::Unary(unary) => {
                self.const_array_element_is_valid(unary.operand, element_type, depth + 1)
            }
            ExpressionNode::Binary(binary) => {
                if matches!(
                    binary.operator,
                    BinaryOperator::Divide | BinaryOperator::Modulo
                ) {
                    return false;
                }
                if !self.const_array_element_is_valid(binary.left, element_type, depth + 1)
                    || !self.const_array_element_is_valid(binary.right, element_type, depth + 1)
                {
                    return false;
                }
                if let Some(value) = self.eval_closed_const_i128(expression, 0)
                    && let Some(elem_row) = self.typed.type_pool.row(element_type)
                    && elem_row.kind == TypeKind::Int
                {
                    let signed = elem_row.data_first == 1;
                    let width = elem_row.data_second;
                    if signed {
                        let min = if width >= 128 {
                            i128::MIN
                        } else {
                            -(1i128 << (width - 1))
                        };
                        let max = if width >= 128 {
                            i128::MAX
                        } else {
                            (1i128 << (width - 1)) - 1
                        };
                        if value < min || value > max {
                            return false;
                        }
                    } else {
                        let max = if width >= 127 {
                            i128::MAX
                        } else {
                            (1i128 << width) - 1
                        };
                        if value < 0 || value > max {
                            return false;
                        }
                    }
                }
                true
            }
            ExpressionNode::Block(block) => {
                self.ast
                    .statements
                    .block_statements(block.statements)
                    .is_empty()
                    && self.const_array_element_is_valid(block.tail, element_type, depth + 1)
            }
            ExpressionNode::Match(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => false,
        }
    }

    pub(super) fn validate_const_array_expression(
        &mut self,
        expression: ExpressionHandle,
        expected_type: Option<TypeId>,
        span: SourceSpan,
    ) -> Option<TypeId> {
        let elements = self.unwrap_array_const_elements(expression)?;
        let Some(expected) = expected_type else {
            self.record_refusal(TypeRefusalKind::ContractMismatch, span, None, None);
            return None;
        };
        let Some(exp_row) = self.typed.type_pool.row(expected) else {
            self.record_refusal(
                TypeRefusalKind::ContractMismatch,
                span,
                Some(expected),
                None,
            );
            return None;
        };
        if exp_row.kind != TypeKind::Array {
            self.record_refusal(
                TypeRefusalKind::ContractMismatch,
                span,
                Some(expected),
                None,
            );
            return None;
        }
        let Some(elem_ty) = TypeId::new(exp_row.data_first) else {
            self.record_refusal(
                TypeRefusalKind::ContractMismatch,
                span,
                Some(expected),
                None,
            );
            return None;
        };
        match self.typed.type_pool.array_extent(expected) {
            FixedArrayExtent::Literal(expected_len) if elements.len() as u64 == expected_len => {}
            FixedArrayExtent::Missing
            | FixedArrayExtent::Literal(_)
            | FixedArrayExtent::ConstParameter { .. }
            | FixedArrayExtent::Expression { .. } => {
                self.record_refusal(
                    TypeRefusalKind::ContractMismatch,
                    span,
                    Some(expected),
                    None,
                );
                return None;
            }
        }
        let refusals_before = self.typed.refusals().len();
        for element in elements {
            if !self.const_array_element_is_valid(element, elem_ty, 0) {
                self.record_refusal(
                    TypeRefusalKind::ContractMismatch,
                    span,
                    Some(expected),
                    None,
                );
                return None;
            }
            let elem_actual = self.type_expression(element, Some(elem_ty));
            if self.typed.refusals().len() > refusals_before
                || elem_actual.is_none_or(|actual| {
                    !self.types_compatible_with_generic_expected(elem_ty, actual, 0)
                })
            {
                self.record_refusal(
                    TypeRefusalKind::ContractMismatch,
                    span,
                    Some(expected),
                    None,
                );
                return None;
            }
        }
        Some(expected)
    }

    pub(super) fn validate_const_generic_argument(
        &mut self,
        argument_ref: TypeReferenceHandle,
        expected_type: Option<TypeId>,
        is_value_parameter: bool,
        owner_name: Option<&str>,
        parameter_name: Option<&str>,
        span: SourceSpan,
    ) -> bool {
        // Even phantom indices must belong to the declared sum. Calls are
        // checked against their result type below, after signature selection.
        let reference = self.ast.type_references.type_reference(argument_ref);
        if !is_value_parameter
            && let Some(expected) = expected_type
            && let Some(row) = self.typed.type_pool.row(expected)
            && row.kind == TypeKind::Data
            && let Some(owner) = SymbolId::new(row.data_first)
            && let Some(data) = self.data_definition_by_symbol(owner)
            && self
                .ast
                .items
                .data_members(data.members)
                .iter()
                .any(|member| matches!(member, DataMember::Variant(_)))
            && !matches!(reference, TypeReferenceNode::ConstExpression(expr)
                if matches!(self.ast.expressions.expression(*expr), ExpressionNode::Call(_)))
        {
            let symbol = self
                .resolved
                .type_symbol(self.dense_index, argument_ref)
                .or_else(|| {
                    if let TypeReferenceNode::StaticSelection(selection) = reference {
                        self.resolved
                            .static_argument_symbol(self.dense_index, selection)
                    } else if let TypeReferenceNode::ConstExpression(expr) = reference {
                        self.resolved.expression_symbol(self.dense_index, *expr)
                    } else {
                        None
                    }
                });
            let valid = symbol.is_some_and(|symbol| {
                if let Some((actual, _)) = self.resolved.variant_owner(symbol) {
                    return actual == owner;
                }
                if let Some(active) = self.const_parameter(symbol) {
                    return !self.generic_params.is_value_param_symbol(symbol)
                        && active.const_type == Some(expected);
                }
                let Some(Item::Const(definition)) = self.root_declaration(symbol) else {
                    return false;
                };
                // A forward declaration may still be awaiting type registration.
                self.symbol_type(symbol).map_or_else(
                    || {
                        self.resolved
                            .expression_symbol(self.dense_index, definition.value())
                            .and_then(|variant| self.resolved.variant_owner(variant))
                            .is_some_and(|(actual, _)| actual == owner)
                    },
                    |value_type| value_type == expected,
                )
            });
            if !valid {
                self.record_diagnostic(
                    TypeRefusalKind::TypeMismatch,
                    span,
                    Some(expected),
                    None,
                    format!(
                        "static argument must belong to the declared case carrier `{}`",
                        data.name.as_str(self.ast)
                    ),
                );
                return false;
            }
        }
        // A named implementation supplies its own arguments explicitly, even
        // when its trait application or the enclosing alias erases them.
        let argument = self.ast.type_references.type_reference(argument_ref);
        let selection = match argument {
            TypeReferenceNode::Named(name) => Some((name, 0)),
            TypeReferenceNode::Generic {
                base_name,
                arguments,
                ..
            } => Some((base_name, arguments.len())),
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => None,
        };
        if !is_value_parameter
            && let Some((name, received)) = selection
            && let Some(symbol) = self.resolved.type_symbol(self.dense_index, argument_ref)
            && let Some(Item::Conformance(provider)) = self.root_declaration(symbol)
            && received != provider.type_parameters.len()
        {
            let expected = provider.type_parameters.len();
            let name_text = name.as_str(self.ast);
            let suffix = if expected == 1 { "" } else { "s" };
            self.record_diagnostic(
                TypeRefusalKind::ArityMismatch,
                name.source_span(),
                None,
                None,
                format!(
                    "implementation `{name_text}` expects {expected} static argument{suffix}, received {received}"
                ),
            );
            return false;
        }
        match argument {
            TypeReferenceNode::ConstExpression(expression) => {
                let expr = *expression;
                if !expr.is_valid() {
                    return true;
                }
                if self.is_array_const_expression(expr) {
                    return self
                        .validate_const_array_expression(expr, expected_type, span)
                        .is_some();
                }
                match self.ast.expressions.expression(expr) {
                    ExpressionNode::Integer(literal) => {
                        if let Some(landing) = literal.landing() {
                            let actual = type_id_from_landed_integer(
                                &mut self.typed.type_pool,
                                landing.landed_type,
                            );
                            if let Some(expected) = expected_type
                                && expected != TypeId::UNTYPED_INT
                                && actual != expected
                            {
                                if let (Some(owner), Some(param), Some(exp_desc), Some(act_desc)) = (
                                    owner_name,
                                    parameter_name,
                                    self.type_description(expected, 0, None),
                                    self.type_description(actual, 0, None),
                                ) {
                                    self.record_diagnostic(
                                        TypeRefusalKind::TypeMismatch,
                                        span,
                                        Some(expected),
                                        Some(actual),
                                        format!(
                                            "const argument for `{param}` of `{owner}` must be a `{exp_desc}`, found `{act_desc}`"
                                        ),
                                    );
                                } else {
                                    self.record_refusal(
                                        TypeRefusalKind::TypeMismatch,
                                        span,
                                        Some(expected),
                                        Some(actual),
                                    );
                                }
                                return false;
                            }
                        }
                    }
                    ExpressionNode::Name { .. } => {
                        let resolved = self.resolved.expression_symbol(self.dense_index, expr);
                        if let Some(active) =
                            resolved.and_then(|symbol| self.const_parameter(symbol))
                        {
                            if let (Some(expected), Some(actual)) =
                                (expected_type, active.const_type)
                                && !self.types_compatible_with_generic_expected(expected, actual, 0)
                            {
                                if let (Some(owner), Some(param)) = (owner_name, parameter_name) {
                                    self.record_diagnostic(
                                        TypeRefusalKind::TypeMismatch,
                                        span,
                                        Some(expected),
                                        Some(actual),
                                        format!(
                                            "const argument for `{param}` of `{owner}` is invalid: the argument's declared carrier differs from its receiving parameter"
                                        ),
                                    );
                                } else {
                                    self.record_refusal(
                                        TypeRefusalKind::TypeMismatch,
                                        span,
                                        Some(expected),
                                        Some(actual),
                                    );
                                }
                                return false;
                            }
                        } else if !is_value_parameter
                            && !resolved
                                .is_some_and(|symbol| self.const_symbols[symbol.zero_based_index()])
                        {
                            self.record_refusal(
                                TypeRefusalKind::TypeMismatch,
                                span,
                                expected_type,
                                None,
                            );
                            return false;
                        }
                    }
                    ExpressionNode::Call(call) => {
                        if let Some(transfer) = self.integer_supplier_exit(expr)
                            && let syntax_trees::statement::TransitionExit::Crash(cause) =
                                transfer.exit
                        {
                            self.record_diagnostic(
                                TypeRefusalKind::ContractMismatch,
                                self.ast.expressions.source_span(expr),
                                expected_type,
                                None,
                                format!("the static argument crashes with {cause:?}"),
                            );
                            return false;
                        }
                        let callee_symbol = self
                            .resolved
                            .expression_symbol(self.dense_index, expr)
                            .or_else(|| {
                                self.resolved
                                    .expression_symbol(self.dense_index, call.callee)
                            });
                        let Some((symbol, machine)) = callee_symbol.and_then(|symbol| {
                            self.find_machine_for_symbol(symbol)
                                .map(|machine| (symbol, machine))
                        }) else {
                            if self.eval_const_u64(expr, 0).is_none() {
                                self.record_refusal(
                                    TypeRefusalKind::ContractMismatch,
                                    span,
                                    expected_type,
                                    None,
                                );
                                return false;
                            }
                            return true;
                        };
                        // Alias expansions can precede machine declarations. Check the selected
                        // signature before comparing the result to the index carrier.
                        let signature = self
                            .symbol_type(symbol)
                            .unwrap_or_else(|| self.lower_machine_signature(machine, symbol.raw()));
                        let call_span = self.ast.expressions.source_span(expr);
                        let is_reflection_decl_query = (self.resolved.intrinsic(symbol.raw())
                            == Some(IntrinsicDeclaration::Reflection)
                            || self
                                .product_description_result(
                                    symbol,
                                    ReflectionDeclaration::FieldCollection,
                                )
                                .is_some()
                            || self
                                .product_description_result(symbol, ReflectionDeclaration::CaseInfo)
                                .is_some())
                            && self
                                .ast
                                .expressions
                                .expression_handles(call.arguments)
                                .len()
                                == 1
                            && self.typed.type_pool.row(signature).is_some_and(|sig_row| {
                                sig_row.kind == TypeKind::Machine
                                    && sig_row.data_second == 1
                                    && self
                                        .typed
                                        .type_pool
                                        .arguments_slice(sig_row.data_first, sig_row.data_second)
                                        .first()
                                        .copied()
                                        == Some(TypeId::UNIT.raw())
                            });
                        let actual = if is_reflection_decl_query {
                            self.typed
                                .type_pool
                                .row(signature)
                                .and_then(|sig_row| TypeId::new(sig_row.data_third))
                        } else {
                            let arguments = self.lower_explicit_call_type_arguments(
                                expr,
                                call,
                                Some(symbol.raw()),
                                call_span,
                            );
                            let mut bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                symbol.raw(),
                                &arguments,
                            );
                            let before = self.typed.refusals().len();
                            let actual = self.check_signature_call(
                                expr,
                                signature,
                                Some(symbol.raw()),
                                None,
                                self.ast.expressions.expression_handles(call.arguments),
                                &mut bindings,
                                call_span,
                            );
                            if self.typed.refusals().len() != before {
                                return false;
                            }
                            actual
                        };
                        if let (Some(expected), Some(actual)) = (expected_type, actual)
                            && !self.types_compatible_with_generic_expected(expected, actual, 0)
                        {
                            if let (Some(owner), Some(param), Some(exp_desc), Some(act_desc)) = (
                                owner_name,
                                parameter_name,
                                self.type_description(expected, 0, None),
                                self.type_description(actual, 0, None),
                            ) {
                                self.record_diagnostic(
                                    TypeRefusalKind::TypeMismatch,
                                    span,
                                    Some(expected),
                                    Some(actual),
                                    format!(
                                        "const argument for `{param}` of `{owner}` must be a `{exp_desc}`, found a call that returns a `{act_desc}` (another scalar carrier)"
                                    ),
                                );
                            } else {
                                self.record_refusal(
                                    TypeRefusalKind::TypeMismatch,
                                    span,
                                    Some(expected),
                                    Some(actual),
                                );
                            }
                            return false;
                        }
                        if let Some(sym) = callee_symbol
                            && let Some(Item::Machine(machine)) = self.root_declaration(sym)
                        {
                            let reaches_runtime_service = !machine.service_reaches.is_empty()
                                || machine.service_reach_is_installation_bound
                                || !machine.invokes.is_empty()
                                || machine.boundary;
                            if reaches_runtime_service {
                                let prefix = match (owner_name, parameter_name) {
                                    (Some(owner), Some(param)) => {
                                        format!("const argument for `{param}` of `{owner}`: ")
                                    }
                                    _ => String::new(),
                                };
                                self.record_diagnostic(
                                    TypeRefusalKind::ContractMismatch,
                                    span,
                                    expected_type,
                                    None,
                                    format!(
                                        "{prefix}source invocation requires selected target, scalar or external authority that is not supplied"
                                    ),
                                );
                                return false;
                            }
                            if let Some(expected) = expected_type
                                && !self.is_unsigned_integer_type(expected)
                                && self.typed.type_pool.is_integer(expected)
                                && let Some(signed_val) = self.eval_const_i128(expr, 0)
                                && signed_val < 0
                            {
                                let prefix = match (owner_name, parameter_name) {
                                    (Some(owner), Some(param)) => {
                                        format!("const argument for `{param}` of `{owner}`: ")
                                    }
                                    _ => String::new(),
                                };
                                self.record_diagnostic(
                                    TypeRefusalKind::InvalidArrayExtent,
                                    span,
                                    expected_type,
                                    None,
                                    format!(
                                        "{prefix}an applied array length is not a closed nonnegative integer"
                                    ),
                                );
                                return false;
                            }
                        }
                    }
                    ExpressionNode::Match(_)
                    | ExpressionNode::Block(_)
                    | ExpressionNode::SavedSubject(_)
                    | ExpressionNode::ArrayLiteral(_)
                    | ExpressionNode::Atomic(_)
                    | ExpressionNode::Binary(_)
                    | ExpressionNode::Boolean(_)
                    | ExpressionNode::Cast(_)
                    | ExpressionNode::Float(_)
                    | ExpressionNode::UndeterminedNaN(_)
                    | ExpressionNode::Indexed(_)
                    | ExpressionNode::Membership(_)
                    | ExpressionNode::Member(_)
                    | ExpressionNode::Borrow(_)
                    | ExpressionNode::Range(_)
                    | ExpressionNode::RequirementBinding(_)
                    | ExpressionNode::StructLiteral(_)
                    | ExpressionNode::String(_)
                    | ExpressionNode::Unary(_)
                    | ExpressionNode::TypeExpression(_)
                    | ExpressionNode::ZeroValue(_) => {}
                }
                true
            }
            TypeReferenceNode::Named(identifier) => {
                let resolved_sym = self.resolved.type_symbol(self.dense_index, argument_ref);
                let active_match = resolved_sym
                    .and_then(|symbol| self.const_parameter(symbol))
                    .or_else(|| {
                        let spelling = identifier.as_str(self.ast);
                        self.active_generic_params
                            .iter()
                            .rev()
                            .find(|param| param.is_const && param.param_name.as_ref() == spelling)
                    });
                if let Some(active) = active_match {
                    if let (Some(expected), Some(actual)) = (expected_type, active.const_type)
                        && !self.types_compatible_with_generic_expected(expected, actual, 0)
                    {
                        if let (Some(owner), Some(param)) = (owner_name, parameter_name) {
                            self.record_diagnostic(
                                TypeRefusalKind::TypeMismatch,
                                identifier.source_span(),
                                Some(expected),
                                Some(actual),
                                format!(
                                    "const argument for `{param}` of `{owner}` is invalid: the argument's declared carrier differs from its receiving parameter"
                                ),
                            );
                        } else {
                            self.record_refusal(
                                TypeRefusalKind::TypeMismatch,
                                identifier.source_span(),
                                Some(expected),
                                Some(actual),
                            );
                        }
                        return false;
                    }
                    return true;
                }
                if resolved_sym.is_some_and(|symbol| self.const_symbols[symbol.zero_based_index()])
                {
                    if let (Some(expected), Some(sym)) = (expected_type, resolved_sym)
                        && let Some(actual) = self.symbol_type(sym)
                        && actual != expected
                    {
                        self.record_refusal(
                            TypeRefusalKind::TypeMismatch,
                            identifier.source_span(),
                            Some(expected),
                            Some(actual),
                        );
                        return false;
                    }
                    return true;
                }
                let expected_is_proof_sort = expected_type
                    .and_then(|expected| self.typed.type_pool.row(expected))
                    .is_some_and(|row| {
                        matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                            && matches!(
                                self.resolved.intrinsic(row.data_first),
                                Some(
                                    IntrinsicDeclaration::TypeWitness
                                        | IntrinsicDeclaration::Strict
                                )
                            )
                    });
                if is_value_parameter
                    && !expected_is_proof_sort
                    && let (Some(expected), Some(sym)) = (expected_type, resolved_sym)
                    && let Some(actual) = self.symbol_type(sym)
                    && !self.types_compatible_with_generic_expected(expected, actual, 0)
                {
                    self.record_refusal(
                        TypeRefusalKind::TypeMismatch,
                        identifier.source_span(),
                        Some(expected),
                        Some(actual),
                    );
                    return false;
                }
                if !is_value_parameter
                    && let Some(expected) = expected_type
                    && self.typed.type_pool.row(expected).is_some_and(|row| {
                        matches!(
                            row.kind,
                            TypeKind::Int | TypeKind::Bool | TypeKind::Float | TypeKind::Array
                        )
                    })
                {
                    self.record_refusal(
                        TypeRefusalKind::TypeMismatch,
                        identifier.source_span(),
                        Some(expected),
                        None,
                    );
                    return false;
                }
                true
            }
            TypeReferenceNode::StaticSelection(selection) => {
                if selection.type_reference.is_valid() {
                    let inner = selection.type_reference;
                    return self.validate_const_generic_argument(
                        inner,
                        expected_type,
                        is_value_parameter,
                        owner_name,
                        parameter_name,
                        span,
                    );
                }
                let resolved_sym = self.resolved.type_symbol(self.dense_index, argument_ref);
                if let Some(sym) = resolved_sym
                    && self.const_value_for_symbol(sym).is_some()
                {
                    if let Some(expected) = expected_type
                        && let Some(actual) = self.symbol_type(sym)
                        && actual != expected
                    {
                        self.record_refusal(
                            TypeRefusalKind::TypeMismatch,
                            span,
                            Some(expected),
                            Some(actual),
                        );
                        return false;
                    }
                    return true;
                }
                if !is_value_parameter
                    && let Some(expected) = expected_type
                    && self.typed.type_pool.row(expected).is_some_and(|row| {
                        matches!(
                            row.kind,
                            TypeKind::Int | TypeKind::Bool | TypeKind::Float | TypeKind::Array
                        )
                    })
                {
                    self.record_refusal(TypeRefusalKind::TypeMismatch, span, Some(expected), None);
                    return false;
                }
                true
            }
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => {
                if !is_value_parameter
                    && let Some(expected) = expected_type
                    && self.typed.type_pool.row(expected).is_some_and(|row| {
                        matches!(
                            row.kind,
                            TypeKind::Int | TypeKind::Bool | TypeKind::Float | TypeKind::Array
                        )
                    })
                {
                    self.record_refusal(TypeRefusalKind::TypeMismatch, span, Some(expected), None);
                    return false;
                }
                true
            }
        }
    }
}
