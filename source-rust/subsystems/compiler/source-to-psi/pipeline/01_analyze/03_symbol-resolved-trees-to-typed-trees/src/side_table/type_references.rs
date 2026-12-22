// We validate const-generic arguments and lower AST type references into interned `TypePool` entries while caching context-free results in the side-table.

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

    fn local_call_result_type(&self, call: &TableCallExpression) -> Option<TypeId> {
        let source = call.target.source_span().source_id;
        let name = call.target.as_str(self.ast);
        let &index = self
            .top_level_machine_by_source_name
            .get(source.0 as u32, name)?;
        let signature = self
            .typed
            .type_pool
            .row(self.top_level_machines[index].signature)?;
        if signature.kind != TypeKind::Machine {
            return None;
        }
        TypeId::new(signature.data_third)
    }

    pub(super) fn expression_has_non_unsigned_const_param(
        &self,
        expr: ExpressionHandle,
        depth: usize,
    ) -> bool {
        if depth >= 16 || !expr.is_valid() {
            return false;
        }
        match self.ast.expressions.expression(expr) {
            ExpressionNode::Name { .. } => self
                .resolved
                .expression_symbol(self.dense_index, expr)
                .and_then(|symbol| self.const_parameter(symbol))
                .and_then(|parameter| parameter.const_type)
                .is_some_and(|ty| !self.is_unsigned_integer_type(ty)),
            ExpressionNode::Boolean(_) | ExpressionNode::Float(_) | ExpressionNode::String(_) => {
                true
            }
            ExpressionNode::Call(call) => self
                .local_call_result_type(call)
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
        expr: ExpressionHandle,
    ) -> Option<Vec<ExpressionHandle>> {
        if !expr.is_valid() {
            return None;
        }
        match self.ast.expressions.expression(expr) {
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

    pub(super) fn is_array_const_expression(&self, expr: ExpressionHandle) -> bool {
        self.unwrap_array_const_elements(expr).is_some()
    }

    pub(super) fn eval_closed_const_i128(&self, expr: ExpressionHandle, depth: u8) -> Option<i128> {
        if depth > 16 || !expr.is_valid() {
            return None;
        }
        match self.ast.expressions.expression(expr) {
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
        expr: ExpressionHandle,
        elem_ty: TypeId,
        depth: u8,
    ) -> bool {
        if depth > 16 || !expr.is_valid() {
            return false;
        }
        match self.ast.expressions.expression(expr).clone() {
            ExpressionNode::Integer(literal) => {
                let Some(elem_row) = self.typed.type_pool.row(elem_ty) else {
                    return false;
                };
                if elem_row.kind != TypeKind::Int {
                    return false;
                }
                let expected_signed = elem_row.data_first == 1;
                let expected_width = elem_row.data_second;
                if let Some(landing) = literal.landing() {
                    let landed_ty =
                        type_id_from_landed_integer(&mut self.typed.type_pool, landing.landed_type);
                    if landed_ty != elem_ty {
                        return false;
                    }
                }
                if let Some(val) = literal.value_u64() {
                    if expected_signed {
                        expected_width >= 64 || val < (1u64 << (expected_width - 1))
                    } else {
                        expected_width >= 64 || val < (1u64 << expected_width)
                    }
                } else {
                    false
                }
            }
            ExpressionNode::Name { .. } => true,
            ExpressionNode::Unary(unary) => {
                self.const_array_element_is_valid(unary.operand, elem_ty, depth + 1)
            }
            ExpressionNode::Binary(binary) => {
                if matches!(
                    binary.operator,
                    BinaryOperator::Divide | BinaryOperator::Modulo
                ) {
                    return false;
                }
                if !self.const_array_element_is_valid(binary.left, elem_ty, depth + 1)
                    || !self.const_array_element_is_valid(binary.right, elem_ty, depth + 1)
                {
                    return false;
                }
                if let Some(value) = self.eval_closed_const_i128(expr, 0)
                    && let Some(elem_row) = self.typed.type_pool.row(elem_ty)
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
                    && self.const_array_element_is_valid(block.tail, elem_ty, depth + 1)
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
        expr: ExpressionHandle,
        expected_type: Option<TypeId>,
        span: SourceSpan,
    ) -> Option<TypeId> {
        let elements = self.unwrap_array_const_elements(expr)?;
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
        for elem in elements {
            if !self.const_array_element_is_valid(elem, elem_ty, 0) {
                self.record_refusal(
                    TypeRefusalKind::ContractMismatch,
                    span,
                    Some(expected),
                    None,
                );
                return None;
            }
            let elem_actual = self.type_expression(elem, Some(elem_ty));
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
        arg_ref: TypeReferenceHandle,
        expected_type: Option<TypeId>,
        is_value_param: bool,
        owner_name: Option<&str>,
        param_name: Option<&str>,
        span: SourceSpan,
    ) -> bool {
        // A named implementation supplies its own arguments explicitly, even
        // when its trait application or the enclosing alias erases them.
        let argument = self.ast.type_references.type_reference(arg_ref);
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
        if !is_value_param
            && let Some((name, received)) = selection
            && let Some(symbol) = self.resolved.type_symbol(self.dense_index, arg_ref)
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
                                    param_name,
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
                                if let (Some(owner), Some(param)) = (owner_name, param_name) {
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
                        } else if !is_value_param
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
                                param_name,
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
                            && let Some(machine) =
                                self.ast.roots.items.iter().copied().find_map(|item| {
                                    if self.resolved.item_symbol(self.dense_index, item)
                                        != Some(sym)
                                    {
                                        return None;
                                    }
                                    let Item::Machine(machine) = self.ast.items.item(item) else {
                                        return None;
                                    };
                                    Some(machine)
                                })
                        {
                            let reaches_runtime_service = !machine.service_reaches.is_empty()
                                || machine.service_reach_is_installation_bound
                                || !machine.invokes.is_empty()
                                || machine.boundary;
                            if reaches_runtime_service {
                                let prefix = match (owner_name, param_name) {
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
                                let prefix = match (owner_name, param_name) {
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
                let resolved_sym = self.resolved.type_symbol(self.dense_index, arg_ref);
                let active_match = resolved_sym
                    .and_then(|symbol| self.const_parameter(symbol))
                    .or_else(|| {
                        let spelling = identifier.as_str(self.ast);
                        self.active_generic_params
                            .iter()
                            .rev()
                            .find(|param| param.is_const && param.param_name == spelling)
                    });
                if let Some(active) = active_match {
                    if let (Some(expected), Some(actual)) = (expected_type, active.const_type)
                        && !self.types_compatible_with_generic_expected(expected, actual, 0)
                    {
                        if let (Some(owner), Some(param)) = (owner_name, param_name) {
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
                        && let Some(actual) = self.typed.symbol_type(sym.raw().saturating_sub(1))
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
                if is_value_param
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
                if !is_value_param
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
                        is_value_param,
                        owner_name,
                        param_name,
                        span,
                    );
                }
                let resolved_sym = self.resolved.type_symbol(self.dense_index, arg_ref);
                if let Some(sym) = resolved_sym
                    && self.const_value_for_symbol(sym).is_some()
                {
                    if let Some(expected) = expected_type
                        && let Some(actual) = self.typed.symbol_type(sym.raw().saturating_sub(1))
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
                if !is_value_param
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
                if !is_value_param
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

    pub(super) fn lower_type_reference(
        &mut self,
        handle: TypeReferenceHandle,
        fallback_span: SourceSpan,
    ) -> Option<TypeId> {
        self.lower_type_reference_for_application(handle, fallback_span, false)
    }

    pub(super) fn lower_type_reference_for_application(
        &mut self,
        handle: TypeReferenceHandle,
        fallback_span: SourceSpan,
        alias_argument: bool,
    ) -> Option<TypeId> {
        const MAX_TYPE_LOWERING_DEPTH: u16 = 2048;
        if self.type_lowering_depth >= MAX_TYPE_LOWERING_DEPTH {
            self.record_refusal(TypeRefusalKind::Capacity, fallback_span, None, None);
            return None;
        }
        self.type_lowering_depth += 1;
        let result =
            self.lower_type_reference_for_application_inner(handle, fallback_span, alias_argument);
        self.type_lowering_depth -= 1;
        result
    }

    fn is_package_witness_slot(&self, owner: u32, position: usize) -> bool {
        // Type and const parameters are registered in separate passes.
        // Registration order need not be declaration order.
        if self.generic_params.iter().any(|parameter| {
            parameter.owner_symbol == owner
                && parameter.param_index as usize == position
                && parameter.public_index.is_none()
        }) {
            return true;
        }
        // Forward references can precede registration of the data binders.
        SymbolId::new(owner)
            .and_then(|symbol| self.data_definition_by_symbol(symbol))
            .is_some_and(|data| {
                self.ast
                    .items
                    .type_parameters(data.type_parameters)
                    .get(position)
                    .is_some_and(|parameter| matches!(parameter.kind, TypeParameterKind::SomeType))
            })
    }

    fn lower_type_reference_for_application_inner(
        &mut self,
        handle: TypeReferenceHandle,
        fallback_span: SourceSpan,
        alias_argument: bool,
    ) -> Option<TypeId> {
        if !handle.is_valid() {
            return Some(TypeId::UNIT);
        }
        // Only read from the side-table cache when no const-parameter substitution is active;
        // otherwise an instantiated alias expansion would observe or overwrite the generic entry.
        if self.active_const_param_values.is_empty()
            && let Some(slot) = self.dense_index.type_reference_slot(handle)
            && let Some(cached) = self.typed.type_reference_type(slot)
        {
            return Some(cached);
        }

        let lowered = match self.ast.type_references.type_reference(handle) {
            TypeReferenceNode::Unit => Some(TypeId::UNIT),
            TypeReferenceNode::Named(identifier) => {
                let spelling = identifier.as_str(self.ast);
                let resolved_symbol = self.resolved.type_symbol(self.dense_index, handle);
                let shadowed_by_user = resolved_symbol.is_some_and(|symbol| {
                    self.find_alias(symbol.raw()).is_some()
                        || self.data_names.contains_key(symbol.raw())
                        || self.active_generic_params.iter().any(|param| {
                            if param.is_const {
                                self.type_argument_depth > 0 && param.param_symbol == Some(symbol)
                            } else {
                                param.param_name == spelling
                            }
                        })
                });
                if !shadowed_by_user
                    && let Some(builtin) =
                        builtin_type_from_name(&mut self.typed.type_pool, spelling)
                {
                    Some(builtin)
                } else if let Some(method) = self.resolved_trait_method(handle) {
                    Some(method.signature_type)
                } else if let Some(symbol) = resolved_symbol {
                    if matches!(
                        spelling,
                        "AtomicBool"
                            | "AtomicU8"
                            | "AtomicU16"
                            | "AtomicU32"
                            | "AtomicU64"
                            | "AtomicU128"
                            | "AtomicI8"
                            | "AtomicI16"
                            | "AtomicI32"
                            | "AtomicI64"
                    ) && !self.data_names.contains_key(symbol.raw())
                    {
                        self.record_data_name(symbol.raw(), spelling, None);
                    }
                    if let Some(active_gp) = self
                        .active_generic_params
                        .iter()
                        .rev()
                        .find(|param| param.param_symbol == Some(symbol))
                        .or_else(|| {
                            self.active_generic_params
                                .iter()
                                .rev()
                                .find(|param| !param.is_const && param.param_name == spelling)
                        })
                        .cloned()
                    {
                        let mut canonical_sym = symbol;
                        for entry in self.generic_params.iter_mut() {
                            if entry.owner_symbol == active_gp.owner_symbol
                                && entry.param_index == active_gp.param_index
                            {
                                if let Some(existing) = entry.param_symbol {
                                    canonical_sym = existing;
                                } else {
                                    entry.param_symbol = Some(symbol);
                                }
                            }
                        }
                        // Alias expansion and type-argument positions must preserve the
                        // generic parameter for substitution; ordinary value parameters
                        // keep their runtime carrier.
                        let gp_type = if active_gp.is_const
                            && self.type_argument_depth == 0
                            && !alias_argument
                        {
                            active_gp.const_type.unwrap_or(TypeId::U64)
                        } else {
                            self.typed.type_pool.intern(
                                TypeKind::GenericParam,
                                canonical_sym.raw(),
                                active_gp.param_index,
                                0,
                            )
                        };
                        self.bind_symbol_type(symbol, active_gp.const_type.unwrap_or(gp_type));
                        // A const parameter reads as its carrier in expressions, but
                        // an implementation selection needs its binder until Stage 05
                        // substitutes the selected index. Other applications retain
                        // their ordinary carrier type for type checking.
                        if active_gp.is_const
                            && self
                                .type_argument_owner
                                .is_some_and(|owner| self.conformance_owners.contains(&owner))
                        {
                            Some(self.typed.type_pool.intern(
                                TypeKind::GenericParam,
                                canonical_sym.raw(),
                                active_gp.param_index,
                                0,
                            ))
                        } else {
                            Some(gp_type)
                        }
                    } else if self.generic_params.is_witness(symbol) {
                        let in_callable_alias =
                            self.active_alias_stack.last().is_some_and(|&alias_sym| {
                                self.find_alias(alias_sym).is_some_and(|target| {
                                    matches!(
                                        self.ast.type_references.type_reference(target),
                                        TypeReferenceNode::Callable { .. }
                                    )
                                })
                            });
                        let message = if in_callable_alias {
                            format!(
                                "unknown type `{spelling}`: a nested declaration does not inherit its owner's existential `some` witness; runtime callable has no complete structural type identity: callable identity contains an unresolved type or lifetime"
                            )
                        } else {
                            format!(
                                "unknown type `{spelling}`: a nested declaration does not inherit its owner's existential `some` witness"
                            )
                        };
                        self.record_diagnostic(
                            TypeRefusalKind::UndeclaredType,
                            identifier.source_span(),
                            None,
                            None,
                            message,
                        );
                        None
                    } else {
                        let is_data_or_alias = self.find_alias(symbol.raw()).is_some()
                            || self.data_names.contains_key(symbol.raw());
                        if is_data_or_alias
                            && self.type_argument_owner.is_some()
                            && self.generic_params.iter().any(|param| {
                                param.owner_symbol == symbol.raw() && param.public_index.is_some()
                            })
                        {
                            self.record_refusal(
                                TypeRefusalKind::ArityMismatch,
                                identifier.source_span(),
                                None,
                                None,
                            );
                            None
                        } else if is_data_or_alias
                            && self.type_argument_owner.is_some()
                            && self
                                .owner_lifetime_counts
                                .get(symbol.raw())
                                .is_some_and(|&count| count > 0)
                        {
                            self.record_refusal(
                                TypeRefusalKind::InvalidLifetimeArgument,
                                identifier.source_span(),
                                None,
                                None,
                            );
                            None
                        } else if self.type_argument_owner.is_some()
                            && let Some(value) = self.const_value_for_symbol(symbol)
                        {
                            Some(self.typed.type_pool.intern_const_u64(value))
                        } else if self.type_argument_depth > 0
                            && self.const_symbols[symbol.zero_based_index()]
                        {
                            // Keep the declaration identity until preparation evaluates the index.
                            Some(self.typed.type_pool.intern_data(symbol.raw()))
                        } else if self.type_argument_depth > 0
                            && self.find_machine_for_symbol(symbol).is_some()
                        {
                            // Keep the machine declaration identity so Stage 05 matches the tagged
                            // specialization operand (`encode_spec_symbol`) whether or not the
                            // machine's signature was already registered.
                            Some(self.typed.type_pool.intern_data(symbol.raw()))
                        } else if self.find_alias(symbol.raw()).is_some() {
                            self.resolve_alias_type(symbol.raw(), identifier.source_span())
                        } else if let Some(existing) = self.symbol_type(symbol) {
                            Some(existing)
                        } else {
                            Some(self.typed.type_pool.intern_data(symbol.raw()))
                        }
                    }
                } else if let Some(active_gp) = self
                    .active_generic_params
                    .iter()
                    .rev()
                    .find(|param| {
                        (!param.is_const || self.type_argument_depth > 0)
                            && param.param_name == spelling
                    })
                    .cloned()
                {
                    let canonical_sym = active_gp
                        .param_symbol
                        .map(SymbolId::raw)
                        .unwrap_or(active_gp.owner_symbol);
                    Some(self.typed.type_pool.intern(
                        TypeKind::GenericParam,
                        canonical_sym,
                        active_gp.param_index,
                        0,
                    ))
                } else {
                    self.record_refusal(
                        TypeRefusalKind::UndeclaredType,
                        identifier.source_span(),
                        None,
                        None,
                    );
                    None
                }
            }
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } => {
                if let Some(lt) = lifetime
                    && !self.is_lifetime_in_scope(lt.as_str(self.ast))
                {
                    let lt_name = lt.as_str(self.ast);
                    let lt_display = lt_name.strip_prefix('\'').unwrap_or(lt_name);
                    self.record_diagnostic(
                        TypeRefusalKind::InvalidLifetimeArgument,
                        lt.source_span(),
                        None,
                        None,
                        format!(
                            "this type names the lifetime `'{lt_display}`, which its declaration does not declare"
                        ),
                    );
                }
                let referent_type = self.lower_type_reference(*referee, fallback_span)?;
                let access_tag = match access {
                    ReferenceAccess::Shared => REFERENCE_ACCESS_SHARED,
                    ReferenceAccess::Mutable | ReferenceAccess::WriteOnly => {
                        REFERENCE_ACCESS_MUTABLE
                    }
                };
                Some(
                    self.typed
                        .type_pool
                        .intern_reference(referent_type, access_tag),
                )
            }
            TypeReferenceNode::Slice { element_type } => {
                let lowered_element = self.lower_type_reference(*element_type, fallback_span)?;
                Some(self.typed.type_pool.intern_slice(lowered_element))
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                let lowered_element = self.lower_type_reference(*element_type, fallback_span)?;
                let extent = match length {
                    FixedArrayLength::Literal(count) => FixedArrayExtent::Literal(*count as u64),
                    FixedArrayLength::ConstParameter(ident)
                    | FixedArrayLength::ConstCall(ident) => {
                        // Stage 02 binds the extent on the array handle, independently of
                        // the element. A same-named binder need not own this occurrence.
                        let Some(symbol) = self.resolved.type_symbol(self.dense_index, handle)
                        else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidArrayExtent,
                                ident.source_span(),
                                None,
                                None,
                            );
                            return None;
                        };
                        if matches!(length, FixedArrayLength::ConstCall(_))
                            && let Some(ret_ty) = self
                                .symbol_type(symbol)
                                .and_then(|machine| {
                                    let signature = self.typed.type_pool.row(machine)?;
                                    (signature.kind == TypeKind::Machine)
                                        .then(|| TypeId::new(signature.data_third))
                                        .flatten()
                                })
                                .or_else(|| {
                                    let machine = self.find_machine_for_symbol(symbol)?;
                                    let &entry =
                                        self.ast.items.state_handles(machine.states).first()?;
                                    let return_type = self.ast.items.state(entry).return_type;
                                    self.lower_type_reference(return_type, ident.source_span())
                                })
                            && !self.is_unsigned_integer_type(ret_ty)
                        {
                            if let Some(desc) = self.type_description(ret_ty, 0, None) {
                                self.record_diagnostic(
                                    TypeRefusalKind::InvalidArrayExtent,
                                    ident.source_span(),
                                    None,
                                    Some(ret_ty),
                                    format!(
                                        "a fixed-array extent requires an integer, found `{desc}`"
                                    ),
                                );
                            } else {
                                self.record_refusal(
                                    TypeRefusalKind::InvalidArrayExtent,
                                    ident.source_span(),
                                    None,
                                    Some(ret_ty),
                                );
                            }
                            return None;
                        }
                        if let Some(value) = self.const_value_for_symbol(symbol) {
                            FixedArrayExtent::Literal(value)
                        } else {
                            if let Some(entry) = self
                                .generic_params
                                .iter()
                                .find(|entry| entry.is_const && entry.param_symbol == Some(symbol))
                                && let Some(ty) = entry.const_type
                                && !self.is_unsigned_integer_type(ty)
                            {
                                let owner_is_data =
                                    self.data_names.contains_key(entry.owner_symbol);
                                if !owner_is_data || !self.typed.type_pool.is_integer(ty) {
                                    self.record_refusal(
                                        TypeRefusalKind::InvalidArrayExtent,
                                        ident.source_span(),
                                        None,
                                        Some(ty),
                                    );
                                    return None;
                                }
                            }
                            FixedArrayExtent::ConstParameter {
                                symbol_slot: symbol.raw(),
                            }
                        }
                    }
                    FixedArrayLength::Expression(expression_ref) => {
                        if let TypeReferenceNode::ConstExpression(expr) =
                            self.ast.type_references.type_reference(*expression_ref)
                            && self.expression_has_non_unsigned_const_param(*expr, 0)
                        {
                            let non_int_desc = if let ExpressionNode::Call(call) =
                                self.ast.expressions.expression(*expr)
                            {
                                self.local_call_result_type(call).and_then(|ret_ty| {
                                    self.type_description(ret_ty, 0, None)
                                        .map(|desc| (ret_ty, desc))
                                })
                            } else {
                                None
                            };
                            if let Some((ret_ty, desc)) = non_int_desc {
                                self.record_diagnostic(
                                    TypeRefusalKind::InvalidArrayExtent,
                                    fallback_span,
                                    None,
                                    Some(ret_ty),
                                    format!(
                                        "a fixed-array extent requires an integer, found `{desc}`"
                                    ),
                                );
                            } else {
                                self.record_refusal(
                                    TypeRefusalKind::InvalidArrayExtent,
                                    fallback_span,
                                    None,
                                    None,
                                );
                            }
                            return None;
                        }
                        let folded = if let TypeReferenceNode::ConstExpression(expr) =
                            self.ast.type_references.type_reference(*expression_ref)
                        {
                            match self.fold_const_u64(*expr, 0) {
                                Ok(value) => value,
                                Err(error) => {
                                    let (span, message) = match error {
                                        const_eval::FoldError::Overflow(span) => (
                                            span,
                                            "computed array extent: exact arithmetic may overflow `u64`",
                                        ),
                                        const_eval::FoldError::ZeroDivisor(span) => (
                                            span,
                                            "computed array extent: division or remainder by zero",
                                        ),
                                    };
                                    self.record_diagnostic(
                                        TypeRefusalKind::InvalidArrayExtent,
                                        span,
                                        None,
                                        None,
                                        message.into(),
                                    );
                                    return None;
                                }
                            }
                        } else {
                            None
                        };
                        if let Some(value) = folded {
                            FixedArrayExtent::Literal(value)
                        } else if let TypeReferenceNode::ConstExpression(expr) =
                            self.ast.type_references.type_reference(*expression_ref)
                            && self.expression_references_const_generic_param(*expr, 0)
                            && let Some(expression_slot) = self.dense_index.expression_slot(*expr)
                        {
                            FixedArrayExtent::Expression {
                                module_slot: 0,
                                expression_slot,
                            }
                        } else if let TypeReferenceNode::ConstExpression(expr) =
                            self.ast.type_references.type_reference(*expression_ref)
                        {
                            let expr_ty = self.type_expression(*expr, None).or_else(|| {
                                let ExpressionNode::Call(call) =
                                    self.ast.expressions.expression(*expr)
                                else {
                                    return None;
                                };
                                let callee_sym = self
                                    .resolved
                                    .expression_symbol(self.dense_index, *expr)
                                    .or_else(|| {
                                        call.callee
                                            .is_valid()
                                            .then(|| {
                                                self.resolved.expression_symbol(
                                                    self.dense_index,
                                                    call.callee,
                                                )
                                            })
                                            .flatten()
                                    })?;
                                self.symbol_type(callee_sym)
                                    .and_then(|machine| {
                                        let sig = self.typed.type_pool.row(machine)?;
                                        (sig.kind == TypeKind::Machine)
                                            .then(|| TypeId::new(sig.data_third))
                                            .flatten()
                                    })
                                    .or_else(|| {
                                        let return_type =
                                            self.ast.roots.items.iter().find_map(|&item| {
                                                if self.resolved.item_symbol(self.dense_index, item)
                                                    != Some(callee_sym)
                                                {
                                                    return None;
                                                }
                                                let Item::Machine(machine) =
                                                    self.ast.items.item(item)
                                                else {
                                                    return None;
                                                };
                                                let &entry = self
                                                    .ast
                                                    .items
                                                    .state_handles(machine.states)
                                                    .first()?;
                                                Some(self.ast.items.state(entry).return_type)
                                            })?;
                                        self.lower_type_reference(return_type, fallback_span)
                                    })
                            });
                            if let Some(ty) = expr_ty
                                && !self.is_unsigned_integer_type(ty)
                                && ty != TypeId::UNTYPED_INT
                            {
                                if let Some(desc) = self.type_description(ty, 0, None) {
                                    self.record_diagnostic(
                                        TypeRefusalKind::InvalidArrayExtent,
                                        fallback_span,
                                        None,
                                        Some(ty),
                                        format!(
                                            "a fixed-array extent requires an integer, found `{desc}`"
                                        ),
                                    );
                                } else {
                                    self.record_refusal(
                                        TypeRefusalKind::InvalidArrayExtent,
                                        fallback_span,
                                        None,
                                        Some(ty),
                                    );
                                }
                                return None;
                            }
                            if matches!(
                                self.ast.expressions.expression(*expr),
                                ExpressionNode::Call(_)
                            ) && let Some(expression_slot) =
                                self.dense_index.expression_slot(*expr)
                            {
                                FixedArrayExtent::Expression {
                                    module_slot: 0,
                                    expression_slot,
                                }
                            } else {
                                FixedArrayExtent::Missing
                            }
                        } else {
                            FixedArrayExtent::Missing
                        }
                    }
                };
                let interned = self.typed.type_pool.intern_array(lowered_element, extent);
                if interned.is_none() {
                    self.record_refusal(
                        TypeRefusalKind::InvalidArrayExtent,
                        fallback_span,
                        None,
                        None,
                    );
                }
                interned
            }
            // A closed index must both type as u64 and evaluate to a positive
            // value. Intern the value so spelling never affects identity.
            TypeReferenceNode::Generic {
                base_name,
                lifetime_arguments,
                arguments,
            } if base_name.as_str(self.ast) == "bool"
                && lifetime_arguments.is_empty()
                && let Some(family) = self.resolved.type_symbol(self.dense_index, handle)
                && self.find_alias(family.raw()).is_none()
                && !self.data_names.contains_key(family.raw())
                && let [arg] = self.ast.type_references.type_reference_handles(*arguments)
                && let TypeReferenceNode::ConstExpression(expr) =
                    self.ast.type_references.type_reference(*arg) =>
            {
                let index = *expr;
                self.type_at_destination(index, Some(TypeId::U64), Destination::Argument)?;
                if let Some(width) = self.eval_const_u64(index, 0).filter(|&width| width != 0) {
                    self.typed.type_pool.intern_boolean(width)
                } else {
                    self.record_refusal(
                        TypeRefusalKind::TypeMismatch,
                        base_name.source_span(),
                        Some(TypeId::U64),
                        None,
                    );
                    None
                }
            }
            TypeReferenceNode::Generic {
                base_name,
                lifetime_arguments,
                arguments,
            } if base_name.as_str(self.ast) == "bool"
                && lifetime_arguments.is_empty()
                && let Some(family) = self.resolved.type_symbol(self.dense_index, handle)
                && self.find_alias(family.raw()).is_none()
                && !self.data_names.contains_key(family.raw())
                && let [argument] = self.ast.type_references.type_reference_handles(*arguments)
                && matches!(
                    self.ast.type_references.type_reference(*argument),
                    TypeReferenceNode::Named(_)
                ) =>
            {
                // Preserve the index in both type-reference slots. Reading
                // the value as u64 here would erase the substitution key.
                if let Some(symbol) = self.resolved.type_symbol(self.dense_index, *argument)
                    && let Some(parameter) = self.const_parameter(symbol)
                    && self.positive_widths.get(symbol.raw()) == Some(&parameter.owner_symbol)
                {
                    let binder = self.lower_type_reference_for_application(
                        *argument,
                        base_name.source_span(),
                        true,
                    )?;
                    self.boolean_family = Some(family);
                    Some(
                        self.typed
                            .type_pool
                            .intern_generic_instance(family.raw(), &[binder.raw()]),
                    )
                } else {
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        base_name.source_span(),
                        None,
                        None,
                        "a symbolic Boolean width needs a const u64 parameter proven positive by its declaring machine (TypeMismatch)".to_owned(),
                    );
                    None
                }
            }
            TypeReferenceNode::Generic {
                base_name,
                lifetime_arguments,
                arguments,
            } => {
                let base_spelling = base_name.as_str(self.ast);
                let owner_symbol = self
                    .resolved
                    .type_symbol(self.dense_index, handle)
                    .map(SymbolId::raw);
                let shadowed_by_user = owner_symbol.is_some_and(|symbol_id| {
                    self.find_alias(symbol_id).is_some() || self.data_names.contains_key(symbol_id)
                });
                if !shadowed_by_user
                    && !matches!(base_spelling, "u" | "i")
                    && builtin_type_from_name(&mut self.typed.type_pool, base_spelling).is_some()
                {
                    self.record_refusal(
                        TypeRefusalKind::ArityMismatch,
                        base_name.source_span(),
                        None,
                        None,
                    );
                    return None;
                }
                let Some(owner_symbol_id) = owner_symbol else {
                    self.record_refusal(
                        TypeRefusalKind::UndeclaredType,
                        base_name.source_span(),
                        None,
                        None,
                    );
                    return None;
                };

                if let Some(name) = match self.resolved.intrinsic(owner_symbol_id) {
                    Some(IntrinsicDeclaration::Atomic) => Some("Atomic"),
                    Some(IntrinsicDeclaration::Unsigned) => Some("u"),
                    Some(IntrinsicDeclaration::Signed) => Some("i"),
                    Some(IntrinsicDeclaration::TypeWitness) => Some("Type"),
                    _ => None,
                } && !self.data_names.contains_key(owner_symbol_id)
                {
                    self.record_data_name(owner_symbol_id, name, None);
                }
                for lt in lifetime_arguments {
                    if !self.is_lifetime_in_scope(lt.as_str(self.ast)) {
                        let lt_name = lt.as_str(self.ast);
                        let lt_display = lt_name.strip_prefix('\'').unwrap_or(lt_name);
                        self.record_diagnostic(
                            TypeRefusalKind::InvalidLifetimeArgument,
                            lt.source_span(),
                            None,
                            None,
                            format!(
                                "this type names the lifetime `'{lt_display}`, which its declaration does not declare"
                            ),
                        );
                    }
                }
                if let Some(&expected_lt_count) = self.owner_lifetime_counts.get(owner_symbol_id)
                    && (self.type_argument_owner.is_some() || !lifetime_arguments.is_empty())
                    && lifetime_arguments.len() as u32 != expected_lt_count
                {
                    self.record_refusal(
                        TypeRefusalKind::InvalidLifetimeArgument,
                        base_name.source_span(),
                        None,
                        None,
                    );
                    return None;
                }
                // An opening has a syntax slot and a binding, but does not
                // consume a public parameter. Keep the authored order for
                // witness checks and use the public order for the telescope.
                let references = &self.ast.type_references;
                let authored_arguments = references.type_reference_handles(*arguments);
                let public_arguments = || {
                    authored_arguments.iter().copied().filter(|&argument| {
                        !matches!(
                            references.type_reference(argument),
                            TypeReferenceNode::SomeOpening(_)
                        )
                    })
                };
                let public_count = public_arguments().count();
                // Use stable indices across recursive typing without copying
                // the names and metadata of every public parameter.
                let mut parameter_indices: Vec<usize> = self
                    .generic_params
                    .iter()
                    .enumerate()
                    .filter(|(_, parameter)| {
                        parameter.owner_symbol == owner_symbol_id
                            && parameter.public_index.is_some()
                    })
                    .map(|(index, _)| index)
                    .collect();
                parameter_indices
                    .sort_unstable_by_key(|&index| self.generic_params[index].param_index);
                if matches!(base_spelling, "u" | "i")
                    && let [width] = authored_arguments
                {
                    // Both kinds of value parameter can read as u64. Only the
                    // const declaration can supply a static carrier width.
                    if let Some(symbol) = self.resolved.type_symbol(self.dense_index, *width)
                        && self.generic_params.iter().any(|parameter| {
                            parameter.param_symbol == Some(symbol) && parameter.is_value_param
                        })
                    {
                        self.record_diagnostic(
                            TypeRefusalKind::TypeMismatch,
                            base_name.source_span(),
                            None,
                            None,
                            "a runtime value parameter cannot supply an integer width (TypeMismatch)".to_owned(),
                        );
                        return None;
                    }
                    if !self.validate_const_generic_argument(
                        *width,
                        Some(TypeId::U64),
                        false,
                        Some(base_spelling),
                        Some("width"),
                        base_name.source_span(),
                    ) {
                        return None;
                    }
                }
                let mut inferred_trailing_const_args: Vec<TypeId> = Vec::new();
                if !parameter_indices.is_empty() {
                    if public_count < parameter_indices.len() {
                        let data_item = self.ast.roots.items.iter().copied().find(|&item| {
                            self.resolved
                                .item_symbol(self.dense_index, item)
                                .map(SymbolId::raw)
                                == Some(owner_symbol_id)
                        });
                        if let Some(item_handle) = data_item
                            && let Item::Data(data_def) = self.ast.items.item(item_handle)
                        {
                            for &index in &parameter_indices[public_count..] {
                                let trailing = &self.generic_params[index];
                                if !trailing.is_const {
                                    break;
                                }
                                let target_name = trailing.param_name.as_str();
                                let mut found_val: Option<TypeId> = None;
                                for fact in self.ast.items.proof_facts(data_def.requires_facts) {
                                    let syntax_trees::item::ProofFact::Expression(fact_expr) = fact
                                    else {
                                        continue;
                                    };
                                    let ExpressionNode::Binary(bin) =
                                        self.ast.expressions.expression(*fact_expr)
                                    else {
                                        continue;
                                    };
                                    if bin.operator != BinaryOperator::Equal {
                                        continue;
                                    }
                                    for (lhs, rhs) in [(bin.left, bin.right), (bin.right, bin.left)]
                                    {
                                        let ExpressionNode::Name {
                                            members,
                                            application: None,
                                            ..
                                        } = self.ast.expressions.expression(lhs)
                                        else {
                                            continue;
                                        };
                                        let idents =
                                            self.ast.expressions.identifier_path_members(*members);
                                        if idents.len() != 1 {
                                            continue;
                                        }
                                        let lhs_name = idents[0].as_str(self.ast);
                                        let Some(parameter_position) =
                                            parameter_indices.iter().position(|&index| {
                                                self.generic_params[index].param_name == lhs_name
                                            })
                                        else {
                                            continue;
                                        };
                                        let Some(supplied_ref) =
                                            public_arguments().nth(parameter_position)
                                        else {
                                            continue;
                                        };
                                        let ExpressionNode::TypeExpression(pat_ref) =
                                            self.ast.expressions.expression(rhs)
                                        else {
                                            continue;
                                        };
                                        if let (
                                            TypeReferenceNode::Constrained {
                                                constraints: pat_constraints,
                                                ..
                                            },
                                            TypeReferenceNode::Constrained {
                                                constraints: sup_constraints,
                                                ..
                                            },
                                        ) = (
                                            self.ast.type_references.type_reference(*pat_ref),
                                            self.ast.type_references.type_reference(supplied_ref),
                                        ) {
                                            let pat_list = self
                                                .ast
                                                .type_references
                                                .constraints(*pat_constraints);
                                            let sup_list = self
                                                .ast
                                                .type_references
                                                .constraints(*sup_constraints);
                                            for (pc, sc) in pat_list.iter().zip(sup_list.iter()) {
                                                let pc_args = self
                                                    .ast
                                                    .type_references
                                                    .type_reference_handles(pc.arguments);
                                                let sc_args = self
                                                    .ast
                                                    .type_references
                                                    .type_reference_handles(sc.arguments);
                                                for (&pa, &sa) in pc_args.iter().zip(sc_args.iter())
                                                {
                                                    let matches_target = match self
                                                        .ast
                                                        .type_references
                                                        .type_reference(pa)
                                                    {
                                                        TypeReferenceNode::Named(id) => {
                                                            id.as_str(self.ast) == target_name
                                                        }
                                                        TypeReferenceNode::ConstExpression(e) => {
                                                            matches!(
                                                                self.ast.expressions.expression(*e),
                                                                ExpressionNode::Name { members: m, .. }
                                                                    if {
                                                                        let ids = self.ast.expressions.identifier_path_members(*m);
                                                                        ids.len() == 1 && ids[0].as_str(self.ast) == target_name
                                                                    }
                                                            )
                                                        }
                                                        TypeReferenceNode::Reference { .. }
                                                        | TypeReferenceNode::Constrained {
                                                            ..
                                                        }
                                                        | TypeReferenceNode::FixedArray {
                                                            ..
                                                        }
                                                        | TypeReferenceNode::Slice { .. }
                                                        | TypeReferenceNode::Generic { .. }
                                                        | TypeReferenceNode::StaticSelection(_)
                                                        | TypeReferenceNode::ConstructorCarrier(
                                                            _,
                                                        )
                                                        | TypeReferenceNode::Callable { .. }
                                                        | TypeReferenceNode::SomeOpening(_)
                                                        | TypeReferenceNode::Unit => false,
                                                    };
                                                    if matches_target
                                                        && let TypeReferenceNode::ConstExpression(
                                                            se,
                                                        ) = self
                                                            .ast
                                                            .type_references
                                                            .type_reference(sa)
                                                        && let Some(v) = self.eval_const_u64(*se, 0)
                                                    {
                                                        found_val = Some(
                                                            self.typed
                                                                .type_pool
                                                                .intern_const_u64(v),
                                                        );
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                if let Some(val) = found_val {
                                    inferred_trailing_const_args.push(val);
                                } else {
                                    break;
                                }
                            }
                        }
                    }
                    if public_count + inferred_trailing_const_args.len() != parameter_indices.len()
                    {
                        self.record_refusal(
                            TypeRefusalKind::ArityMismatch,
                            base_name.source_span(),
                            None,
                            None,
                        );
                        return None;
                    }
                    for (&index, argument_ref) in parameter_indices.iter().zip(public_arguments()) {
                        let parameter = &self.generic_params[index];
                        if !parameter.is_const {
                            if matches!(
                                self.ast.type_references.type_reference(argument_ref),
                                TypeReferenceNode::ConstExpression(_)
                            ) {
                                self.record_refusal(
                                    TypeRefusalKind::TypeMismatch,
                                    base_name.source_span(),
                                    None,
                                    None,
                                );
                                return None;
                            }
                        } else {
                            let name = parameter.param_name.clone();
                            if !self.validate_const_generic_argument(
                                argument_ref,
                                parameter.const_type,
                                parameter.is_value_param,
                                Some(base_spelling),
                                Some(&name),
                                base_name.source_span(),
                            ) {
                                return None;
                            }
                        }
                    }
                }
                if matches!(base_spelling, "u" | "i") && authored_arguments.len() == 1 {
                    let width_arg = authored_arguments[0];
                    if !self.validate_const_generic_argument(
                        width_arg,
                        Some(TypeId::U64),
                        false,
                        Some(base_spelling),
                        Some("width"),
                        base_name.source_span(),
                    ) {
                        return None;
                    }
                    if let TypeReferenceNode::ConstExpression(expr) =
                        self.ast.type_references.type_reference(width_arg)
                        && matches!(
                            self.ast.expressions.expression(*expr),
                            ExpressionNode::Call(_)
                        )
                    {
                        match self.check_width_call_contract_positivity(*expr) {
                            Some(true) => {}
                            Some(false) => {
                                self.record_diagnostic(
                                    TypeRefusalKind::TypeMismatch,
                                    self.ast.expressions.source_span(*expr),
                                    Some(TypeId::U64),
                                    None,
                                    format!("width of `{base_spelling}` must be a positive u64"),
                                );
                                return None;
                            }
                            None => {
                                self.record_diagnostic(
                                    TypeRefusalKind::ContractMismatch,
                                    self.ast.expressions.source_span(*expr),
                                    Some(TypeId::U64),
                                    None,
                                    format!(
                                        "cannot prove integer width of `{base_spelling}` is positive"
                                    ),
                                );
                                return None;
                            }
                        }
                    }
                }
                let mut lowered_arguments =
                    Vec::with_capacity(public_count + inferred_trailing_const_args.len());
                let applies_alias = self.find_alias(owner_symbol_id).is_some();
                self.type_argument_depth += 1;
                let enclosing = self.type_argument_owner.replace(owner_symbol_id);
                for (position, &argument_ref) in authored_arguments.iter().enumerate() {
                    let parameter = parameter_indices
                        .get(lowered_arguments.len())
                        .map(|&index| &self.generic_params[index]);
                    let is_const_parameter = parameter
                        .is_some_and(|parameter| parameter.is_const && !parameter.is_value_param);
                    let expected_const_ty = parameter
                        .filter(|entry| entry.is_const)
                        .and_then(|entry| entry.const_type);
                    let argument_type = if let Some(expected_ty) = expected_const_ty
                        && let TypeReferenceNode::ConstExpression(expr) =
                            self.ast.type_references.type_reference(argument_ref)
                    {
                        if self.is_array_const_expression(*expr) {
                            expected_ty
                        } else {
                            let is_call = matches!(
                                self.ast.expressions.expression(*expr),
                                ExpressionNode::Call(_)
                            );
                            let inferred = if is_call {
                                None
                            } else {
                                self.type_expression(*expr, Some(expected_ty))
                            };
                            if let Some(actual) = inferred
                                && matches!(
                                    self.ast.expressions.expression(*expr),
                                    ExpressionNode::Binary(_)
                                )
                                && self.typed.type_pool.is_integer(expected_ty)
                                && !self.types_compatible_with_generic_expected(
                                    expected_ty,
                                    actual,
                                    0,
                                )
                            {
                                self.record_refusal(
                                    TypeRefusalKind::TypeMismatch,
                                    self.ast.expressions.source_span(*expr),
                                    Some(expected_ty),
                                    Some(actual),
                                );
                            }
                            let folded = self.check_static_arithmetic(*expr, expected_ty);
                            if !self.is_boolean_carrier(expected_ty)
                                && let Some(value) = folded
                            {
                                self.typed.type_pool.intern_const_u64(value)
                            } else if self.is_boolean_carrier(expected_ty)
                                && let ExpressionNode::Boolean(flag) =
                                    self.ast.expressions.expression(*expr)
                            {
                                self.typed.type_pool.intern_const_bool(*flag)
                            } else if let ExpressionNode::Call(call) =
                                self.ast.expressions.expression(*expr)
                                && let &[decl_arg] =
                                    self.ast.expressions.expression_handles(call.arguments)
                                && let Some(callee_sym) = self
                                    .resolved
                                    .expression_symbol(self.dense_index, *expr)
                                    .or_else(|| {
                                        call.callee
                                            .is_valid()
                                            .then(|| {
                                                self.resolved.expression_symbol(
                                                    self.dense_index,
                                                    call.callee,
                                                )
                                            })
                                            .flatten()
                                    })
                                && self.resolved.intrinsic(callee_sym.raw())
                                    == Some(IntrinsicDeclaration::Reflection)
                                && let Some(decl_sym) =
                                    self.resolved.expression_symbol(self.dense_index, decl_arg)
                            {
                                self.typed.type_pool.intern(
                                    TypeKind::ConstInteger,
                                    expected_ty.raw(),
                                    decl_sym.raw(),
                                    0,
                                )
                            } else if let Some(transfer) = self.integer_supplier_exit(*expr)
                                && let syntax_trees::statement::TransitionExit::Crash(cause) =
                                    transfer.exit
                            {
                                self.record_diagnostic(
                                    TypeRefusalKind::ContractMismatch,
                                    self.ast.expressions.source_span(*expr),
                                    None,
                                    None,
                                    format!("the static argument crashes with {cause:?}"),
                                );
                                self.type_argument_depth -= 1;
                                self.type_argument_owner = enclosing;
                                return None;
                            } else {
                                inferred.unwrap_or(expected_ty)
                            }
                        }
                    } else {
                        let Some(ty) = self.lower_type_reference_for_application(
                            argument_ref,
                            base_name.source_span(),
                            applies_alias,
                        ) else {
                            self.type_argument_depth -= 1;
                            self.type_argument_owner = enclosing;
                            return None;
                        };
                        ty
                    };
                    // The value expression has the carrier type, but a forwarded
                    // const argument in a type application names its binder.
                    let argument_type = if is_const_parameter
                        && matches!(
                            self.ast.type_references.type_reference(argument_ref),
                            TypeReferenceNode::Named(_)
                        )
                        && let Some(symbol) =
                            self.resolved.type_symbol(self.dense_index, argument_ref)
                        && let Some(binder) = self.const_parameter(symbol)
                    {
                        self.typed.type_pool.intern(
                            TypeKind::GenericParam,
                            symbol.raw(),
                            binder.param_index,
                            0,
                        )
                    } else {
                        argument_type
                    };
                    // A resolved opening names an existing witness. Keep its
                    // type-reference binding, but it supplies no public argument.
                    if let TypeReferenceNode::SomeOpening(witness_ident) =
                        self.ast.type_references.type_reference(argument_ref)
                    {
                        if !self.is_package_witness_slot(owner_symbol_id, position) {
                            self.record_diagnostic(
                                TypeRefusalKind::TypeMismatch,
                                witness_ident.source_span(),
                                None,
                                Some(argument_type),
                                "a named opening must occupy a declared `some` slot".to_owned(),
                            );
                        }
                    } else {
                        lowered_arguments.push(argument_type.raw());
                    }
                }
                lowered_arguments.extend(inferred_trailing_const_args.into_iter().map(TypeId::raw));
                self.type_argument_depth -= 1;
                self.type_argument_owner = enclosing;
                if self.resolved.intrinsic(owner_symbol_id) == Some(IntrinsicDeclaration::Run)
                    && authored_arguments.len() == 2
                {
                    self.validate_run_placement_pair(
                        authored_arguments[0],
                        authored_arguments[1],
                        &[],
                        base_name.source_span(),
                    );
                } else if !applies_alias
                    && !authored_arguments.is_empty()
                    && self.type_argument_depth < 4
                {
                    self.validate_nested_data_run_placements(
                        owner_symbol_id,
                        authored_arguments,
                        base_name.source_span(),
                    );
                }
                let span = base_name.source_span();
                let application =
                    if matches!(base_spelling, "u" | "i") && lowered_arguments.len() == 1 {
                        // Preserve the width binder until substitution. Reading it as an
                        // ordinary value here would cache its u64 carrier as the width.
                        let width_application = self
                            .typed
                            .type_pool
                            .intern_generic_instance(owner_symbol_id, &lowered_arguments);
                        self.expand_alias_instances_in_type(width_application, span, 0)
                    } else if applies_alias {
                        self.resolve_applied_alias_type(owner_symbol_id, &lowered_arguments, span)?
                    } else if lowered_arguments.is_empty() {
                        self.typed.type_pool.intern_data(owner_symbol_id)
                    } else {
                        self.typed
                            .type_pool
                            .intern_generic_instance(owner_symbol_id, &lowered_arguments)
                    };
                if !applies_alias {
                    self.validate_data_const_trait_bounds(application, span);
                }
                Some(application)
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let lowered_base = self.lower_type_reference(*base_type, fallback_span);
                let mut qualification = typed_trees::side_table::DomainQualification::default();
                let mut fully_resolved = true;
                for (ordinal, domain_constraint) in self
                    .ast
                    .type_references
                    .constraints(*constraints)
                    .iter()
                    .enumerate()
                {
                    for &arg in self
                        .ast
                        .type_references
                        .type_reference_handles(domain_constraint.arguments)
                    {
                        let _ = self.lower_type_reference(arg, fallback_span);
                    }
                    let Some(domain_sym) =
                        self.resolved
                            .constraint_domain(self.dense_index, handle, ordinal)
                    else {
                        fully_resolved = false;
                        continue;
                    };
                    let Some(domain_def) = self.domain_definition(domain_sym) else {
                        fully_resolved = false;
                        continue;
                    };
                    if matches!(
                        self.resolved.intrinsic(domain_sym.raw()),
                        Some(
                            IntrinsicDeclaration::Wrapping
                                | IntrinsicDeclaration::Saturating
                                | IntrinsicDeclaration::Trapping
                        )
                    ) {
                        qualification.policy.get_or_insert(domain_sym.raw());
                    } else {
                        qualification.semantic.get_or_insert(domain_sym.raw());
                    }
                    if let Some(base_ty) = lowered_base {
                        let dom_name = domain_def.name.as_str(self.ast);
                        if matches!(dom_name, "Wrapping" | "Saturating" | "Trapping")
                            && !domain_def.type_parameters.is_empty()
                        {
                            let eligible = match self.typed.type_pool.row(base_ty) {
                                Some(row) if row.kind == TypeKind::Int => row.data_second > 0,
                                Some(row) if row.kind == TypeKind::GenericParam => true,
                                Some(row) if row.kind == TypeKind::GenericInstance => {
                                    self.is_generic_width_integer(base_ty).is_some()
                                }
                                _ => false,
                            };
                            if !eligible {
                                self.record_diagnostic(
                                    TypeRefusalKind::TypeMismatch,
                                    domain_constraint.name.source_span(),
                                    None,
                                    Some(base_ty),
                                    format!(
                                        "domain `{dom_name}` requires a fixed-width integer carrier: an ineligible carrier application is rejected"
                                    ),
                                );
                            }
                        } else {
                            self.check_domain_carrier(
                                domain_sym,
                                domain_constraint.arguments,
                                base_ty,
                                domain_constraint.name.source_span(),
                                None,
                                None,
                            );
                        }
                    }
                }
                if fully_resolved && let Some(slot) = self.dense_index.type_reference_slot(handle) {
                    self.typed.qualifications.bind_domain(slot, qualification);
                }
                lowered_base
            }
            TypeReferenceNode::Callable { signature } => {
                let state_signature = self.ast.items.state_signature(*signature);
                // Anchor anonymous generic signatures at their declaration even
                // when the first use of an alias supplies the fallback span.
                let span = self
                    .callable_binder_span(state_signature)
                    .unwrap_or(fallback_span);
                Some(self.lower_state_signature_type(state_signature, span))
            }
            TypeReferenceNode::ConstExpression(expression) => {
                if self.is_array_const_expression(*expression) {
                    self.record_refusal(
                        TypeRefusalKind::ContractMismatch,
                        fallback_span,
                        None,
                        None,
                    );
                    return None;
                }
                let expr_ty = self.type_expression(*expression, Some(TypeId::U64));
                if let Some(value) = self.check_static_arithmetic(*expression, TypeId::U64) {
                    Some(self.typed.type_pool.intern_const_u64(value))
                } else if let ExpressionNode::Boolean(flag) =
                    self.ast.expressions.expression(*expression)
                {
                    Some(self.typed.type_pool.intern_const_bool(*flag))
                } else if let ExpressionNode::Call(call) =
                    self.ast.expressions.expression(*expression)
                    && let &[decl_arg] = self.ast.expressions.expression_handles(call.arguments)
                    && let Some(callee_sym) = self
                        .resolved
                        .expression_symbol(self.dense_index, *expression)
                        .or_else(|| {
                            call.callee
                                .is_valid()
                                .then(|| {
                                    self.resolved
                                        .expression_symbol(self.dense_index, call.callee)
                                })
                                .flatten()
                        })
                    && self.resolved.intrinsic(callee_sym.raw())
                        == Some(IntrinsicDeclaration::Reflection)
                    && let Some(decl_sym) =
                        self.resolved.expression_symbol(self.dense_index, decl_arg)
                    && let Some(ret_ty) = expr_ty
                {
                    Some(self.typed.type_pool.intern(
                        TypeKind::ConstInteger,
                        ret_ty.raw(),
                        decl_sym.raw(),
                        0,
                    ))
                } else if let Some(transfer) = self.integer_supplier_exit(*expression)
                    && let syntax_trees::statement::TransitionExit::Crash(cause) = transfer.exit
                {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        self.ast.expressions.source_span(*expression),
                        None,
                        None,
                        format!("the static argument crashes with {cause:?}"),
                    );
                    None
                } else {
                    Some(TypeId::U64)
                }
            }
            TypeReferenceNode::StaticSelection(argument)
            | TypeReferenceNode::ConstructorCarrier(argument) => {
                if argument.type_reference.is_valid() {
                    self.lower_type_reference(argument.type_reference, fallback_span)
                } else if let Some(symbol) = self.resolved.type_symbol(self.dense_index, handle) {
                    if let Some(application) = &argument.application
                        && (!application.arguments.is_empty() || application.member.is_valid())
                    {
                        for lt in &application.lifetime_arguments {
                            if !self.is_lifetime_in_scope(lt.as_str(self.ast)) {
                                self.record_diagnostic(
                                    TypeRefusalKind::InvalidLifetimeArgument,
                                    lt.source_span(),
                                    None,
                                    None,
                                    format!(
                                        "lifetime argument `'{}` must name a lifetime in its supplying declaration",
                                        lt.as_str(self.ast)
                                    ),
                                );
                            }
                        }
                        self.type_argument_depth += 1;
                        let mut lowered_args = Vec::new();
                        for arg in &application.arguments {
                            let Some(argument_type) =
                                self.lower_static_machine_argument(arg, fallback_span)
                            else {
                                self.type_argument_depth -= 1;
                                self.record_refusal(
                                    TypeRefusalKind::UndeclaredType,
                                    fallback_span,
                                    None,
                                    None,
                                );
                                return None;
                            };
                            lowered_args.push(argument_type.raw());
                        }
                        self.type_argument_depth -= 1;
                        if application.member.is_valid()
                            && let Some(schema) = self.find_trait_schema(symbol.raw())
                        {
                            let Some([name]) = self
                                .ast
                                .expressions
                                .static_member(application.member)
                                .filter(|member| member.application.is_none())
                                .map(|member| member.path.as_ref())
                            else {
                                self.record_refusal(
                                    TypeRefusalKind::NotCallable,
                                    fallback_span,
                                    None,
                                    None,
                                );
                                return None;
                            };
                            if lowered_args.len() != schema.type_param_count as usize {
                                self.record_refusal(
                                    TypeRefusalKind::ArityMismatch,
                                    name.source_span(),
                                    None,
                                    None,
                                );
                                return None;
                            }
                            let Some(signature) = self
                                .lookup_trait_method_by_symbol(symbol.raw(), name.as_str(self.ast))
                                .map(|method| method.signature_type)
                            else {
                                self.record_refusal(
                                    TypeRefusalKind::NotCallable,
                                    name.source_span(),
                                    None,
                                    None,
                                );
                                return None;
                            };
                            let bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                symbol.raw(),
                                &lowered_args,
                            );
                            // Nominal identity still includes indices that do not occur
                            // in the member signature. Reuse these exact substitutions.
                            let arguments = lowered_args
                                .iter()
                                .copied()
                                .map(TypeId::new)
                                .collect::<Option<Vec<_>>>()?;
                            self.callback_applications.push((handle, arguments));
                            Some(substitute_type(
                                &mut self.typed.type_pool,
                                signature,
                                &bindings,
                            ))
                        } else if application.member.is_valid()
                            && let Some(member) =
                                self.ast.expressions.static_member(application.member)
                            && let Some(owner_name) = self.data_names.get(symbol.raw()).copied()
                        {
                            let mut qualified = owner_name.to_owned();
                            for part in member.path.iter() {
                                qualified.push_str("::");
                                qualified.push_str(part.as_str(self.ast));
                            }
                            let lookup_nested = |name: &str| {
                                self.lookup_data_symbol_by_name_in(name, fallback_span.source_id)
                                    .or_else(|| self.lookup_data_symbol_by_name(name))
                                    .or_else(|| {
                                        self.ast.roots.items.iter().copied().find_map(|item| {
                                            if let Item::TypeAlias(alias) =
                                                self.ast.items.item(item)
                                                && alias.name.as_str(self.ast) == name
                                                && alias.name.source_span().source_id
                                                    == fallback_span.source_id
                                            {
                                                self.resolved
                                                    .item_symbol(self.dense_index, item)
                                                    .map(SymbolId::raw)
                                            } else {
                                                None
                                            }
                                        })
                                    })
                                    .or_else(|| {
                                        self.ast.roots.items.iter().copied().find_map(|item| {
                                            if let Item::TypeAlias(alias) =
                                                self.ast.items.item(item)
                                                && alias.name.as_str(self.ast) == name
                                            {
                                                self.resolved
                                                    .item_symbol(self.dense_index, item)
                                                    .map(SymbolId::raw)
                                            } else {
                                                None
                                            }
                                        })
                                    })
                            };
                            let mut nested_symbol = lookup_nested(&qualified);
                            if nested_symbol.is_none() && member.path.len() >= 2 {
                                let mut parent_qualified = owner_name.to_owned();
                                for part in &member.path[..member.path.len() - 1] {
                                    parent_qualified.push_str("::");
                                    parent_qualified.push_str(part.as_str(self.ast));
                                }
                                nested_symbol = lookup_nested(&parent_qualified);
                            }
                            if nested_symbol.is_some() {
                                let expected_owner_args = self
                                    .generic_params
                                    .iter()
                                    .filter(|param| {
                                        param.owner_symbol == symbol.raw()
                                            && param.public_index.is_some()
                                            && !param.is_value_param
                                    })
                                    .count();
                                if application.arguments.len() != expected_owner_args {
                                    let received = application.arguments.len();
                                    self.record_diagnostic(
                                        TypeRefusalKind::ArityMismatch,
                                        fallback_span,
                                        None,
                                        None,
                                        format!(
                                            "nested data path requires {expected_owner_args} argument on `{owner_name}`, received {received}"
                                        ),
                                    );
                                    return None;
                                }
                            }
                            if let Some(member_app) = &member.application {
                                for lt in &member_app.lifetime_arguments {
                                    if !self.is_lifetime_in_scope(lt.as_str(self.ast)) {
                                        self.record_diagnostic(
                                            TypeRefusalKind::InvalidLifetimeArgument,
                                            lt.source_span(),
                                            None,
                                            None,
                                            format!(
                                                "lifetime argument `{}` must name a lifetime in its supplying declaration",
                                                lt.as_str(self.ast)
                                            ),
                                        );
                                    }
                                }
                                self.type_argument_depth += 1;
                                for arg in &member_app.arguments {
                                    let Some(arg_ty) =
                                        self.lower_static_machine_argument(arg, fallback_span)
                                    else {
                                        self.type_argument_depth -= 1;
                                        self.record_refusal(
                                            TypeRefusalKind::UndeclaredType,
                                            fallback_span,
                                            None,
                                            None,
                                        );
                                        return None;
                                    };
                                    lowered_args.push(arg_ty.raw());
                                }
                                self.type_argument_depth -= 1;
                            }
                            if let Some(nested_sym) = nested_symbol {
                                if self.find_alias(nested_sym).is_some() {
                                    self.resolve_applied_alias_type(
                                        nested_sym,
                                        &lowered_args,
                                        fallback_span,
                                    )
                                } else if lowered_args.is_empty() {
                                    Some(self.typed.type_pool.intern_data(nested_sym))
                                } else {
                                    Some(
                                        self.typed
                                            .type_pool
                                            .intern_generic_instance(nested_sym, &lowered_args),
                                    )
                                }
                            } else {
                                Some(
                                    self.typed
                                        .type_pool
                                        .intern_generic_instance(symbol.raw(), &lowered_args),
                                )
                            }
                        } else if self.find_alias(symbol.raw()).is_some() {
                            self.resolve_applied_alias_type(
                                symbol.raw(),
                                &lowered_args,
                                fallback_span,
                            )
                        } else {
                            Some(
                                self.typed
                                    .type_pool
                                    .intern_generic_instance(symbol.raw(), &lowered_args),
                            )
                        }
                    } else if self.find_alias(symbol.raw()).is_some() {
                        self.resolve_alias_type(symbol.raw(), fallback_span)
                    } else {
                        Some(
                            self.symbol_type(symbol)
                                .unwrap_or_else(|| self.typed.type_pool.intern_data(symbol.raw())),
                        )
                    }
                } else {
                    self.record_refusal(TypeRefusalKind::UndeclaredType, fallback_span, None, None);
                    None
                }
            }
            TypeReferenceNode::SomeOpening(_) => {
                if let Some(symbol) = self.resolved.type_symbol(self.dense_index, handle) {
                    Some(
                        self.symbol_type(symbol)
                            .unwrap_or_else(|| self.typed.type_pool.intern_data(symbol.raw())),
                    )
                } else {
                    self.record_refusal(TypeRefusalKind::UndeclaredType, fallback_span, None, None);
                    None
                }
            }
        };

        if let Some(type_id) = lowered {
            if self.active_const_param_values.is_empty()
                && let Some(slot) = self.dense_index.type_reference_slot(handle)
            {
                let _ = self.typed.bind_type_reference_type(slot, type_id);
            }
            self.typed.metrics.lowered_type_refs =
                self.typed.metrics.lowered_type_refs.saturating_add(1);
        }
        lowered
    }

    pub(super) fn unwrap_transparent_alias_ref(
        &self,
        mut handle: TypeReferenceHandle,
    ) -> TypeReferenceHandle {
        for _ in 0..16 {
            if !handle.is_valid() {
                break;
            }
            if let TypeReferenceNode::Named(_) = self.ast.type_references.type_reference(handle)
                && let Some(sym) = self.resolved.type_symbol(self.dense_index, handle)
                && let Some(expanded) = self.find_alias(sym.raw())
                && expanded.is_valid()
                && expanded != handle
            {
                handle = expanded;
                continue;
            }
            break;
        }
        handle
    }

    pub(super) fn type_ref_domain_constraints(&self, handle: TypeReferenceHandle) -> Vec<SymbolId> {
        let mut out = Vec::new();
        let mut cur = handle;
        for _ in 0..16 {
            cur = self.unwrap_transparent_alias_ref(cur);
            if !cur.is_valid() {
                break;
            }
            if let TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } = self.ast.type_references.type_reference(cur)
            {
                let count = self.ast.type_references.constraints(*constraints).len();
                for ordinal in 0..count {
                    if let Some(sym) = self.binding_constraint(cur, ordinal) {
                        out.push(sym);
                    }
                }
                cur = *base_type;
                continue;
            }
            break;
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    pub(super) fn format_type_ref_with_domains(&self, handle: TypeReferenceHandle) -> String {
        let expanded = self.unwrap_transparent_alias_ref(handle);
        if !expanded.is_valid() {
            return String::new();
        }
        match self.ast.type_references.type_reference(expanded) {
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let base = self.format_type_ref_with_domains(*base_type);
                let mut names = Vec::new();
                for (ordinal, constraint) in self
                    .ast
                    .type_references
                    .constraints(*constraints)
                    .iter()
                    .enumerate()
                {
                    let name = self
                        .resolved
                        .constraint_domain(self.dense_index, expanded, ordinal)
                        .and_then(|sym| self.domain_display_name(sym))
                        .unwrap_or_else(|| constraint.name.as_str(self.ast).to_owned());
                    names.push(name);
                }
                if names.is_empty() {
                    base
                } else {
                    format!("{base} in {}", names.join(" & "))
                }
            }
            TypeReferenceNode::Named(ident) => ident.as_str(self.ast).to_owned(),
            TypeReferenceNode::Generic {
                base_name,
                arguments,
                ..
            } => {
                let args: Vec<String> = self
                    .ast
                    .type_references
                    .type_reference_handles(*arguments)
                    .iter()
                    .map(|&arg| self.format_type_ref_with_domains(arg))
                    .collect();
                format!("{}<{}>", base_name.as_str(self.ast), args.join(", "))
            }
            TypeReferenceNode::Reference { referee, .. } => {
                format!("@{}", self.format_type_ref_with_domains(*referee))
            }
            TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => self
                .dense_index
                .type_reference_slot(expanded)
                .and_then(|slot| self.typed.type_reference_type(slot))
                .and_then(|ty| self.type_description(ty, 0, None))
                .unwrap_or_default(),
        }
    }

    fn type_ref_short_label(&self, handle: TypeReferenceHandle) -> String {
        if !handle.is_valid() {
            return String::new();
        }
        match self.ast.type_references.type_reference(handle) {
            TypeReferenceNode::Named(ident) => ident.as_str(self.ast).to_owned(),
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => self.format_type_ref_with_domains(handle),
        }
    }

    pub(super) fn validate_run_placement_pair(
        &mut self,
        placement_ref: TypeReferenceHandle,
        value_ref: TypeReferenceHandle,
        bindings: &[(SymbolId, TypeReferenceHandle)],
        fallback_span: SourceSpan,
    ) {
        if !placement_ref.is_valid() {
            return;
        }
        let expanded_placement = self.unwrap_transparent_alias_ref(placement_ref);
        let constrained = match *self.ast.type_references.type_reference(expanded_placement) {
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => Some((base_type, constraints)),
            TypeReferenceNode::Named(_)
            | TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => None,
        };
        let (base_type, constraints) = match constrained {
            Some(pair) if !pair.1.is_empty() => pair,
            _ => {
                let placement_ty = self.lower_type_reference(placement_ref, fallback_span);
                if let Some(ty) = placement_ty
                    && self.typed.type_pool.kind(ty) == Some(TypeKind::GenericParam)
                {
                    return;
                }
                let label = self.type_ref_short_label(placement_ref);
                self.record_diagnostic(
                    TypeRefusalKind::TypeMismatch,
                    fallback_span,
                    None,
                    placement_ty,
                    format!("placement index `{label}` must name a domain-qualified type"),
                );
                return;
            }
        };
        let _ = constraints;
        if !value_ref.is_valid() {
            return;
        }
        let Some(value_ty) = self.lower_type_reference(value_ref, fallback_span) else {
            return;
        };
        if self.typed.type_pool.kind(value_ty) == Some(TypeKind::GenericParam) {
            return;
        }
        let effective_base = self.substitute_placement_type_ref(base_type, bindings);
        let Some(base_ty) = self.lower_type_reference(effective_base, fallback_span) else {
            return;
        };
        if self.typed.type_pool.kind(base_ty) == Some(TypeKind::GenericParam) {
            return;
        }
        if base_ty != value_ty {
            let p_label = self.type_ref_short_label(placement_ref);
            let v_label = self.type_ref_short_label(value_ref);
            self.record_diagnostic(
                TypeRefusalKind::TypeMismatch,
                fallback_span,
                Some(base_ty),
                Some(value_ty),
                format!(
                    "placement index `{p_label}` does not qualify the supplied value type `{v_label}`"
                ),
            );
        }
    }

    fn substitute_placement_type_ref(
        &self,
        handle: TypeReferenceHandle,
        bindings: &[(SymbolId, TypeReferenceHandle)],
    ) -> TypeReferenceHandle {
        if !handle.is_valid() {
            return handle;
        }
        if let TypeReferenceNode::Named(_) = self.ast.type_references.type_reference(handle)
            && let Some(sym) = self.resolved.type_symbol(self.dense_index, handle)
            && let Some(&(_, replacement)) = bindings.iter().find(|&&(p, _)| p == sym)
        {
            return replacement;
        }
        handle
    }

    pub(super) fn validate_nested_run_placements_in_ref(
        &mut self,
        type_ref: TypeReferenceHandle,
        bindings: &[(SymbolId, TypeReferenceHandle)],
        fallback_span: SourceSpan,
        depth: usize,
    ) {
        if depth >= 6 || !type_ref.is_valid() {
            return;
        }
        let resolved_ref = self.substitute_placement_type_ref(type_ref, bindings);
        let unwrapped = self.unwrap_transparent_alias_ref(resolved_ref);
        match *self.ast.type_references.type_reference(unwrapped) {
            TypeReferenceNode::Reference { referee, .. } => {
                self.validate_nested_run_placements_in_ref(
                    referee,
                    bindings,
                    fallback_span,
                    depth + 1,
                );
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                self.validate_nested_run_placements_in_ref(
                    base_type,
                    bindings,
                    fallback_span,
                    depth + 1,
                );
            }
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => {
                self.validate_nested_run_placements_in_ref(
                    element_type,
                    bindings,
                    fallback_span,
                    depth + 1,
                );
            }
            TypeReferenceNode::Generic { arguments, .. } => {
                let arg_handles: Vec<TypeReferenceHandle> = self
                    .ast
                    .type_references
                    .type_reference_handles(arguments)
                    .iter()
                    .map(|&arg| self.substitute_placement_type_ref(arg, bindings))
                    .collect();
                if let Some(owner_sym) = self.resolved.type_symbol(self.dense_index, unwrapped) {
                    if self.resolved.intrinsic(owner_sym.raw()) == Some(IntrinsicDeclaration::Run)
                        && arg_handles.len() == 2
                    {
                        self.validate_run_placement_pair(
                            arg_handles[0],
                            arg_handles[1],
                            bindings,
                            fallback_span,
                        );
                    } else if !arg_handles.is_empty() {
                        self.validate_nested_data_run_placements_depth(
                            owner_sym.raw(),
                            &arg_handles,
                            fallback_span,
                            depth + 1,
                        );
                    }
                }
            }
            TypeReferenceNode::Named(_)
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => {}
        }
    }

    pub(super) fn validate_nested_data_run_placements(
        &mut self,
        owner_symbol_id: u32,
        arg_handles: &[TypeReferenceHandle],
        fallback_span: SourceSpan,
    ) {
        self.validate_nested_data_run_placements_depth(
            owner_symbol_id,
            arg_handles,
            fallback_span,
            0,
        );
    }

    fn validate_nested_data_run_placements_depth(
        &mut self,
        owner_symbol_id: u32,
        arg_handles: &[TypeReferenceHandle],
        fallback_span: SourceSpan,
        depth: usize,
    ) {
        if depth >= 6 {
            return;
        }
        let Some(data) = SymbolId::new(owner_symbol_id)
            .and_then(|symbol| self.data_definition_by_symbol(symbol))
        else {
            return;
        };
        if data.type_parameters.is_empty() {
            return;
        }
        let bindings: Vec<_> = self
            .ast
            .items
            .type_parameters(data.type_parameters)
            .iter()
            .zip(arg_handles)
            .filter_map(|(parameter, &argument)| {
                let symbol = self
                    .resolved
                    .parameter_symbol(parameter.name.source_span())?;
                Some((symbol, argument))
            })
            .collect();
        if bindings.is_empty() {
            return;
        }
        let items = &self.ast.items;
        let mut validate = |reference| {
            self.validate_nested_run_placements_in_ref(
                reference,
                &bindings,
                fallback_span,
                depth + 1,
            );
        };
        for member in items.data_members(data.members) {
            match member {
                DataMember::Field(field) => validate(field.type_reference),
                DataMember::Variant(variant) => {
                    for field in items.data_payload_fields(variant.payload) {
                        validate(field.type_reference);
                    }
                }
                DataMember::Retired(_) => {}
            }
        }
    }

    pub(super) fn substitute_alias_arguments(
        &mut self,
        expansion: TypeId,
        bindings: &[(u32, TypeId)],
        span: SourceSpan,
    ) -> TypeId {
        // An alias can close an implementation argument anywhere in its expansion.
        // Finish substitution before checking bounds, which also uses the type pool.
        let mut applications = Vec::new();
        let result = super::generics::substitute_type_with_applications(
            &mut self.typed.type_pool,
            expansion,
            bindings,
            |application| applications.push(application),
        );
        // The same type can occur in multiple positions at one alias use.
        applications.sort_unstable();
        applications.dedup();
        for application in applications {
            self.validate_data_const_trait_bounds(application, span);
        }
        result
    }

    fn validate_data_const_trait_bounds(&mut self, application: TypeId, span: SourceSpan) {
        let Some(instance) = self.typed.type_pool.row(application) else {
            return;
        };
        if instance.kind != TypeKind::GenericInstance
            || SymbolId::new(instance.data_first)
                .and_then(|symbol| self.data_definition_by_symbol(symbol))
                .is_none()
        {
            return;
        }
        let owner_symbol_id = instance.data_first;
        let lowered_arguments = self
            .typed
            .type_pool
            .arguments_slice(instance.data_second, instance.data_third);
        let bounds = self.implementation_bounds(owner_symbol_id, lowered_arguments);
        if bounds.is_empty() {
            return;
        }
        let bindings =
            generic_bindings_for_owner(&self.generic_params, owner_symbol_id, lowered_arguments);
        self.check_implementation_bounds(bounds, &bindings, span);
    }

    pub(super) fn implementation_bounds(
        &self,
        owner_symbol_id: u32,
        lowered_arguments: &[u32],
    ) -> Vec<(TypeId, TypeId)> {
        // Use public positions: a hidden witness does not consume an argument.
        self.generic_params
            .for_owner(owner_symbol_id)
            .filter(|parameter| parameter.is_const && !parameter.is_value_param)
            .filter_map(|parameter| {
                let index = parameter.public_index? as usize;
                let supplied = TypeId::new(*lowered_arguments.get(index)?)?;
                let row = self.typed.type_pool.row(supplied)?;
                if !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                    || !matches!(
                        self.root_declaration(SymbolId::new(row.data_first)?),
                        Some(Item::Conformance(_))
                    )
                {
                    return None;
                }
                Some((parameter.const_type?, supplied))
            })
            .collect()
    }

    pub(super) fn check_implementation_bounds(
        &mut self,
        bounds: Vec<(TypeId, TypeId)>,
        bindings: &[(u32, TypeId)],
        span: SourceSpan,
    ) {
        for (bound, supplied) in bounds {
            let required = substitute_type(&mut self.typed.type_pool, bound, bindings);
            if let Some(pending) = &mut self.pending_data_implementations {
                pending.push((required, supplied, span));
            } else {
                self.check_data_implementation(required, supplied, span);
            }
        }
    }

    pub(super) fn check_data_implementation(
        &mut self,
        required: TypeId,
        supplied: TypeId,
        span: SourceSpan,
    ) {
        let Some(bound) = self.typed.type_pool.row(required) else {
            return;
        };
        if !matches!(bound.kind, TypeKind::Data | TypeKind::GenericInstance)
            || self.find_trait_schema(bound.data_first).is_none()
        {
            return;
        }
        let application = self.applied_conformance_trait(supplied);
        if let Some(actual) = application
            && (conformance_types_compatible(&self.typed.type_pool, required, actual, 0)
                || self.trait_application_satisfies(actual, required))
        {
            return;
        }
        // A forwarding alias and its expansion can require the same bound
        // at one use. Report that failure once, preserving distinct bounds.
        if self.typed.refusals().contains(&TypeRefusal {
            kind: TypeRefusalKind::ContractMismatch,
            span,
            expected_type: Some(required),
            found_type: Some(supplied),
        }) {
            return;
        }
        let message = match (
            self.type_description(supplied, 0, None),
            application.and_then(|actual| self.type_description(actual, 0, None)),
            self.type_description(required, 0, None),
        ) {
            (Some(name), Some(actual), Some(expected)) => format!(
                "implementation `{name}` supplies `{actual}` but this parameter requires `{expected}`"
            ),
            _ => "conformance argument does not satisfy the required trait application".to_owned(),
        };
        self.record_diagnostic(
            TypeRefusalKind::ContractMismatch,
            span,
            Some(required),
            Some(supplied),
            message,
        );
    }

    fn applied_conformance_trait(&mut self, type_id: TypeId) -> Option<TypeId> {
        let pool = &mut self.typed.type_pool;
        let row = pool.row(type_id)?;
        if !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) {
            return None;
        }
        let identity = self.conformance_identities.get(row.data_first)?;
        if identity.argument_types.is_empty() {
            return Some(pool.intern_data(identity.trait_symbol));
        }
        let raw_args: &[u32] = if row.kind == TypeKind::GenericInstance {
            pool.arguments_slice(row.data_second, row.data_third)
        } else {
            &[]
        };
        let mut conformance_bindings = Vec::with_capacity(identity.type_param_symbols.len());
        for (position, &param_symbol) in identity.type_param_symbols.iter().enumerate() {
            if param_symbol != 0
                && let Some(&raw) = raw_args.get(position)
                && let Some(arg_type) = TypeId::new(raw)
            {
                conformance_bindings.push((param_symbol, arg_type));
            }
        }
        let arguments: Vec<_> = identity
            .argument_types
            .iter()
            .map(|&argument| substitute_type(pool, argument, &conformance_bindings).raw())
            .collect();
        Some(pool.intern_generic_instance(identity.trait_symbol, &arguments))
    }
}

fn conformance_types_compatible(
    pool: &typed_trees::TypePool,
    expected: TypeId,
    actual: TypeId,
    depth: usize,
) -> bool {
    if expected == actual {
        return true;
    }
    if depth >= 16 {
        return false;
    }
    let (Some(expected_row), Some(actual_row)) = (pool.row(expected), pool.row(actual)) else {
        return false;
    };
    if expected_row.kind == TypeKind::GenericParam || actual_row.kind == TypeKind::GenericParam {
        return true;
    }
    if expected_row.kind != actual_row.kind {
        return false;
    }
    match expected_row.kind {
        TypeKind::Reference => {
            expected_row.data_second == actual_row.data_second
                && TypeId::new(expected_row.data_first).is_some_and(|expected_inner| {
                    TypeId::new(actual_row.data_first).is_some_and(|actual_inner| {
                        conformance_types_compatible(pool, expected_inner, actual_inner, depth + 1)
                    })
                })
        }
        TypeKind::Slice => TypeId::new(expected_row.data_first).is_some_and(|expected_inner| {
            TypeId::new(actual_row.data_first).is_some_and(|actual_inner| {
                conformance_types_compatible(pool, expected_inner, actual_inner, depth + 1)
            })
        }),
        TypeKind::Array => {
            let extent_matches = match (pool.array_extent(expected), pool.array_extent(actual)) {
                (FixedArrayExtent::Literal(left), FixedArrayExtent::Literal(right)) => {
                    left == right
                }
                (FixedArrayExtent::Missing, FixedArrayExtent::Missing)
                | (
                    FixedArrayExtent::ConstParameter { .. } | FixedArrayExtent::Expression { .. },
                    _,
                )
                | (
                    _,
                    FixedArrayExtent::ConstParameter { .. } | FixedArrayExtent::Expression { .. },
                ) => true,
                (FixedArrayExtent::Missing, FixedArrayExtent::Literal(_))
                | (FixedArrayExtent::Literal(_), FixedArrayExtent::Missing) => false,
            };
            extent_matches
                && TypeId::new(expected_row.data_first).is_some_and(|expected_inner| {
                    TypeId::new(actual_row.data_first).is_some_and(|actual_inner| {
                        conformance_types_compatible(pool, expected_inner, actual_inner, depth + 1)
                    })
                })
        }
        TypeKind::Tuple => {
            let expected_elems =
                pool.arguments_slice(expected_row.data_first, expected_row.data_second);
            let actual_elems = pool.arguments_slice(actual_row.data_first, actual_row.data_second);
            expected_elems.len() == actual_elems.len()
                && expected_elems
                    .iter()
                    .zip(actual_elems.iter())
                    .all(|(&e, &a)| {
                        TypeId::new(e).is_some_and(|expected_elem| {
                            TypeId::new(a).is_some_and(|actual_elem| {
                                conformance_types_compatible(
                                    pool,
                                    expected_elem,
                                    actual_elem,
                                    depth + 1,
                                )
                            })
                        })
                    })
        }
        TypeKind::GenericInstance => {
            if expected_row.data_first != actual_row.data_first {
                return false;
            }
            let expected_args =
                pool.arguments_slice(expected_row.data_second, expected_row.data_third);
            let actual_args = pool.arguments_slice(actual_row.data_second, actual_row.data_third);
            expected_args.len() == actual_args.len()
                && expected_args
                    .iter()
                    .zip(actual_args.iter())
                    .all(|(&e, &a)| {
                        TypeId::new(e).is_some_and(|expected_arg| {
                            TypeId::new(a).is_some_and(|actual_arg| {
                                conformance_types_compatible(
                                    pool,
                                    expected_arg,
                                    actual_arg,
                                    depth + 1,
                                )
                            })
                        })
                    })
        }
        TypeKind::Unit
        | TypeKind::Bool
        | TypeKind::Never
        | TypeKind::Str
        | TypeKind::Int
        | TypeKind::Float
        | TypeKind::UntypedInt
        | TypeKind::UntypedFloat
        | TypeKind::Data
        | TypeKind::GenericParam
        | TypeKind::Machine
        | TypeKind::MathematicalSort
        | TypeKind::MathematicalInteger
        | TypeKind::PolicyInteger
        | TypeKind::ConstInteger => false,
    }
}
