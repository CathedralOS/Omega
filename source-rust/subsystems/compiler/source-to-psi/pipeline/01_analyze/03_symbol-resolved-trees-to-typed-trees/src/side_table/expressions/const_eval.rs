// Evaluates compile-time `u64` constant expressions and closed integer-supplier machines, recognizes `u`/`i` generic-width integers, and extracts case-level type equations from contract conjunctions.

use super::*;

pub(super) enum FoldError {
    Overflow(SourceSpan),
    ZeroDivisor(SourceSpan),
}

impl<'input> SideTableTyper<'input> {
    // A closed index supplier may have a single unconditional result. Never
    // infer a value from the supplier's return type or the spelling of a call.
    pub(super) fn integer_supplier_exit(
        &self,
        handle: ExpressionHandle,
    ) -> Option<&syntax_trees::statement::TableTransition> {
        let ExpressionNode::Call(call) = self.ast.expressions.expression(handle) else {
            return None;
        };
        if !call.callee.is_valid()
            || !call.arguments.is_empty()
            || !call.machine_arguments.is_empty()
        {
            return None;
        }
        let symbol = self
            .resolved
            .expression_symbol(self.dense_index, handle)
            .or_else(|| {
                self.resolved
                    .expression_symbol(self.dense_index, call.callee)
            })?;
        let machine = self.find_machine_for_symbol(symbol)?;
        let &[state] = self.ast.items.state_handles(machine.states) else {
            return None;
        };
        let state = self.ast.items.state(state);
        if !state.parameters.is_empty()
            || !machine.type_parameters.is_empty()
            || !state.return_type.is_valid()
            || !matches!(self.ast.type_references.type_reference(state.return_type),
                TypeReferenceNode::Named(name) if name.as_str(self.ast) == "u64")
        {
            return None;
        }
        let &[statement] = self.ast.items.statements(state.statements) else {
            return None;
        };
        let StatementNode::Transition(transfer_handle) = self.ast.statements.statement(statement)
        else {
            return None;
        };
        let transfer = self.ast.statements.transition(*transfer_handle);
        if matches!(
            transfer.exit,
            syntax_trees::statement::TransitionExit::Ordinary
        ) && (!machine.contracts.is_empty() || !state.contracts.is_empty())
        {
            return None;
        }
        (matches!(transfer.guard, TransitionGuardNode::Always)
            && transfer.patterns.is_empty()
            && !transfer.continuation.is_valid())
        .then_some(transfer)
    }

    pub(super) fn eval_const_u64_machine_call(
        &self,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        depth: usize,
    ) -> Option<u64> {
        if depth >= 32 || !call.arguments.is_empty() {
            return None;
        }
        let static_arguments: &[syntax_trees::expression::StaticMachineArgument] =
            if !call.machine_arguments.is_empty() {
                &call.machine_arguments
            } else if call.callee.is_valid()
                && let ExpressionNode::Name {
                    application: Some(app),
                    ..
                } = self.ast.expressions.expression(call.callee)
            {
                &app.arguments
            } else {
                &[]
            };
        let symbol = self
            .resolved
            .expression_symbol(self.dense_index, handle)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        self.resolved
                            .expression_symbol(self.dense_index, call.callee)
                    })
                    .flatten()
            })?;
        let machine = self.find_machine_for_symbol(symbol)?;
        if machine.name.as_str(self.ast) == "width_bits"
            && let [arg] = static_arguments
        {
            if arg.type_reference.is_valid()
                && let Some(slot) = self.dense_index.type_reference_slot(arg.type_reference)
                && let Some(arg_ty) = self.read_type_reference_type(slot)
                && let Some(row) = self.typed.type_pool.row(arg_ty)
                && row.kind == TypeKind::Int
                && row.data_second > 0
            {
                return Some(u64::from(row.data_second));
            }
            let type_name = if arg.type_reference.is_valid()
                && let TypeReferenceNode::Named(ident) =
                    self.ast.type_references.type_reference(arg.type_reference)
            {
                Some(ident.as_str(self.ast))
            } else if let [ident] = arg.path.as_ref() {
                Some(ident.as_str(self.ast))
            } else {
                None
            };
            if let Some(name) = type_name
                && let Some(rest) = name.strip_prefix('u').or_else(|| name.strip_prefix('i'))
                && !rest.is_empty()
                && rest.bytes().all(|byte| byte.is_ascii_digit())
                && let Ok(bits) = rest.parse::<u64>()
                && bits > 0
            {
                return Some(bits);
            }
        }
        let has_requires_or_other = self
            .ast
            .items
            .capability_contracts(machine.contracts)
            .iter()
            .any(|contract| !matches!(contract.kind, CapabilityContractKind::Ensures));
        if has_requires_or_other {
            return None;
        }
        let &[state_handle] = self.ast.items.state_handles(machine.states) else {
            return None;
        };
        let state = self.ast.items.state(state_handle);
        let state_has_requires_or_other = self
            .ast
            .items
            .capability_contracts(state.contracts)
            .iter()
            .any(|contract| !matches!(contract.kind, CapabilityContractKind::Ensures));
        if !state.parameters.is_empty()
            || state_has_requires_or_other
            || !state.return_type.is_valid()
            || !matches!(
                self.ast.type_references.type_reference(state.return_type),
                TypeReferenceNode::Named(name) if name.as_str(self.ast) == "u64"
            )
        {
            return None;
        }
        if !machine.type_parameters.is_empty() {
            let has_ensures = self
                .ast
                .items
                .capability_contracts(machine.contracts)
                .iter()
                .chain(self.ast.items.capability_contracts(state.contracts).iter())
                .any(|contract| matches!(contract.kind, CapabilityContractKind::Ensures));
            if !has_ensures {
                return None;
            }
        }
        let statements = self.ast.items.statements(state.statements);
        let (&last_stmt, prefix) = statements.split_last()?;
        let result_expression = match self.ast.statements.statement(last_stmt) {
            StatementNode::Transition(transfer_handle)
                if {
                    let transfer = self.ast.statements.transition(*transfer_handle);
                    matches!(
                        transfer.exit,
                        syntax_trees::statement::TransitionExit::Ordinary
                    ) && matches!(transfer.guard, TransitionGuardNode::Always)
                        && transfer.patterns.is_empty()
                        && !transfer.continuation.is_valid()
                        && transfer.target.is_valid()
                } =>
            {
                let transfer = self.ast.statements.transition(*transfer_handle);
                let TransitionTargetNode::Value(result_expression) =
                    self.ast.statements.transition_target(transfer.target)
                else {
                    return None;
                };
                *result_expression
            }
            StatementNode::Expression(expr) => *expr,
            StatementNode::Assembly(_)
            | StatementNode::RootBinding(_)
            | StatementNode::AssemblyFact(_)
            | StatementNode::Assignment(_)
            | StatementNode::Call(_)
            | StatementNode::Dispatch(_)
            | StatementNode::LocalData(_)
            | StatementNode::ProofOutputBindingStatement(_)
            | StatementNode::Transition(_)
            | StatementNode::AuthoredAssembly(_) => return None,
        };
        let mut local_types: Vec<(SymbolId, TypeReferenceHandle)> = Vec::new();
        for &stmt_handle in prefix {
            let StatementNode::LocalData(local_handle) = self.ast.statements.statement(stmt_handle)
            else {
                return None;
            };
            let local = self.ast.statements.local_data(*local_handle);
            if local.type_reference.is_valid() {
                let symbol = self.resolved.local_symbol(self.dense_index, stmt_handle)?;
                local_types.push((symbol, local.type_reference));
            }
        }
        self.eval_const_u64_with_locals(result_expression, &local_types, depth + 1)
    }

    pub(super) fn eval_const_u64_with_locals(
        &self,
        handle: ExpressionHandle,
        local_types: &[(SymbolId, TypeReferenceHandle)],
        depth: usize,
    ) -> Option<u64> {
        if !handle.is_valid() || depth >= 32 {
            return None;
        }
        if let ExpressionNode::Member(member_handle) = self.ast.expressions.expression(handle) {
            let member = self.ast.expressions.member(*member_handle);
            if member.member.as_str(self.ast) == "length" {
                return self.eval_const_array_length_of_expr(
                    member.receiver,
                    local_types,
                    depth + 1,
                );
            }
        }
        self.eval_const_u64(handle, depth + 1)
    }

    pub(super) fn eval_const_array_length_of_expr(
        &self,
        handle: ExpressionHandle,
        local_types: &[(SymbolId, TypeReferenceHandle)],
        depth: usize,
    ) -> Option<u64> {
        if !handle.is_valid() || depth >= 32 {
            return None;
        }
        let (type_ref, subst) = self.resolve_const_expr_type_ref(handle, local_types, depth + 1)?;
        let TypeReferenceNode::FixedArray { length, .. } =
            self.ast.type_references.type_reference(type_ref)
        else {
            return None;
        };
        match length {
            FixedArrayLength::Literal(count) => Some(*count as u64),
            FixedArrayLength::ConstParameter(_) => {
                let symbol = self.resolved.type_symbol(self.dense_index, type_ref)?;
                if let Some(value) = self.const_value_for_symbol(symbol) {
                    return Some(value);
                }
                let argument_ref = subst
                    .iter()
                    .find(|(parameter, _)| *parameter == symbol)
                    .map(|(_, arg)| *arg)?;
                match self.ast.type_references.type_reference(argument_ref) {
                    TypeReferenceNode::ConstExpression(expr) => {
                        self.eval_const_u64(*expr, depth + 1)
                    }
                    TypeReferenceNode::Reference { .. }
                    | TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::FixedArray { .. }
                    | TypeReferenceNode::Slice { .. }
                    | TypeReferenceNode::Generic { .. }
                    | TypeReferenceNode::StaticSelection(_)
                    | TypeReferenceNode::ConstructorCarrier(_)
                    | TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::Named(_)
                    | TypeReferenceNode::SomeOpening(_)
                    | TypeReferenceNode::Unit => None,
                }
            }
            FixedArrayLength::Expression(expr_ref) => {
                match self.ast.type_references.type_reference(*expr_ref) {
                    TypeReferenceNode::ConstExpression(expr) => {
                        self.eval_const_u64(*expr, depth + 1)
                    }
                    TypeReferenceNode::Reference { .. }
                    | TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::FixedArray { .. }
                    | TypeReferenceNode::Slice { .. }
                    | TypeReferenceNode::Generic { .. }
                    | TypeReferenceNode::StaticSelection(_)
                    | TypeReferenceNode::ConstructorCarrier(_)
                    | TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::Named(_)
                    | TypeReferenceNode::SomeOpening(_)
                    | TypeReferenceNode::Unit => None,
                }
            }
            FixedArrayLength::ConstCall(_) => None,
        }
    }

    pub(super) fn resolve_const_expr_type_ref(
        &self,
        handle: ExpressionHandle,
        local_types: &[(SymbolId, TypeReferenceHandle)],
        depth: usize,
    ) -> Option<(TypeReferenceHandle, Vec<(SymbolId, TypeReferenceHandle)>)> {
        if !handle.is_valid() || depth >= 32 {
            return None;
        }
        match self.ast.expressions.expression(handle) {
            ExpressionNode::Name { .. } => {
                let symbol = self.resolved.expression_symbol(self.dense_index, handle)?;
                let &(_, type_ref) = local_types.iter().find(|(local, _)| *local == symbol)?;
                Some((type_ref, Vec::new()))
            }
            ExpressionNode::Member(member_handle) => {
                let member = self.ast.expressions.member(*member_handle);
                let (owner_ref, _) =
                    self.resolve_const_expr_type_ref(member.receiver, local_types, depth + 1)?;
                let (owner_sym, argument_handles) =
                    match self.ast.type_references.type_reference(owner_ref) {
                        TypeReferenceNode::Named(_) => (
                            self.resolved.type_symbol(self.dense_index, owner_ref)?,
                            &[][..],
                        ),
                        TypeReferenceNode::Generic { arguments, .. } => (
                            self.resolved.type_symbol(self.dense_index, owner_ref)?,
                            self.ast.type_references.type_reference_handles(*arguments),
                        ),
                        TypeReferenceNode::Reference { .. }
                        | TypeReferenceNode::Constrained { .. }
                        | TypeReferenceNode::FixedArray { .. }
                        | TypeReferenceNode::Slice { .. }
                        | TypeReferenceNode::StaticSelection(_)
                        | TypeReferenceNode::ConstructorCarrier(_)
                        | TypeReferenceNode::Callable { .. }
                        | TypeReferenceNode::ConstExpression(_)
                        | TypeReferenceNode::SomeOpening(_)
                        | TypeReferenceNode::Unit => return None,
                    };
                let data_item = self.root_handle(owner_sym)?;
                let Item::Data(data_def) = self.ast.items.item(data_item) else {
                    return None;
                };
                let field_name = member.member.as_str(self.ast);
                let field_type = self
                    .ast
                    .items
                    .data_members(data_def.members)
                    .iter()
                    .find_map(|member| match member {
                        DataMember::Field(field) if field.name.as_str(self.ast) == field_name => {
                            Some(field.type_reference)
                        }
                        DataMember::Field(_) | DataMember::Variant(_) | DataMember::Retired(_) => {
                            None
                        }
                    })?;
                let subst: Vec<(SymbolId, TypeReferenceHandle)> = self
                    .ast
                    .items
                    .type_parameters(data_def.type_parameters)
                    .iter()
                    .zip(argument_handles.iter())
                    .filter_map(|(parameter, &argument)| {
                        Some((
                            self.resolved
                                .parameter_symbol(parameter.name.source_span())?,
                            argument,
                        ))
                    })
                    .collect();
                Some((field_type, subst))
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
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
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        }
    }

    pub(super) fn const_value_for_symbol(&self, symbol: SymbolId) -> Option<u64> {
        self.const_values_by_symbol
            .get(symbol.zero_based_index())
            .copied()
            .flatten()
    }

    pub(super) fn const_parameter(&self, symbol: SymbolId) -> Option<&ActiveGenericParam> {
        self.active_generic_params
            .iter()
            .find(|entry| entry.is_const && entry.param_symbol == Some(symbol))
    }

    pub(super) fn eval_const_u64(&self, handle: ExpressionHandle, depth: usize) -> Option<u64> {
        self.fold_const_u64(handle, depth).ok().flatten()
    }

    pub(super) fn eval_const_i128(&self, handle: ExpressionHandle, depth: usize) -> Option<i128> {
        if !handle.is_valid() || depth >= 32 {
            return None;
        }
        match self.ast.expressions.expression(handle) {
            ExpressionNode::Integer(literal) => literal.value_u64().map(i128::from),
            ExpressionNode::Binary(binary) => {
                let left = self.eval_const_i128(binary.left, depth + 1)?;
                let right = self.eval_const_i128(binary.right, depth + 1)?;
                match binary.operator {
                    BinaryOperator::Add => left.checked_add(right),
                    BinaryOperator::Subtract => left.checked_sub(right),
                    BinaryOperator::Multiply => left.checked_mul(right),
                    BinaryOperator::Divide if right != 0 => left.checked_div(right),
                    BinaryOperator::Modulo if right != 0 => left.checked_rem(right),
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
            ExpressionNode::Cast(cast_handle) => {
                self.eval_const_i128(self.ast.expressions.cast(*cast_handle).value, depth + 1)
            }
            ExpressionNode::Block(block) => {
                if self.ast.items.statements(block.statements).is_empty() && block.tail.is_valid() {
                    self.eval_const_i128(block.tail, depth + 1)
                } else {
                    None
                }
            }
            ExpressionNode::Call(call) => {
                if !call.callee.is_valid()
                    || !self
                        .ast
                        .expressions
                        .expression_handles(call.arguments)
                        .is_empty()
                {
                    return None;
                }
                let callee_symbol = self
                    .resolved
                    .expression_symbol(self.dense_index, handle)
                    .or_else(|| {
                        self.resolved
                            .expression_symbol(self.dense_index, call.callee)
                    })?;
                let machine = self.find_machine_for_symbol(callee_symbol)?;
                let &entry_state = self.ast.items.state_handles(machine.states).first()?;
                let statements = self
                    .ast
                    .items
                    .statements(self.ast.items.state(entry_state).statements);
                let (&last, _) = statements.split_last()?;
                let StatementNode::Transition(transfer_handle) =
                    self.ast.statements.statement(last)
                else {
                    return None;
                };
                let transfer = self.ast.statements.transition(*transfer_handle);
                if !transfer.target.is_valid() {
                    return None;
                }
                let TransitionTargetNode::Value(result_expr) =
                    self.ast.statements.transition_target(transfer.target)
                else {
                    return None;
                };
                self.eval_const_i128(*result_expr, depth + 1)
            }
            ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Match(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::String(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::ZeroValue(_) => None,
        }
    }

    // A symbolic extent may be resolved by a later substitution. A known
    // overflow must survive folding even when nested in a larger expression.
    pub(super) fn fold_const_u64(
        &self,
        handle: ExpressionHandle,
        depth: usize,
    ) -> Result<Option<u64>, FoldError> {
        self.fold_unsigned(handle, depth, u64::MAX)
    }

    pub(super) fn fold_unsigned(
        &self,
        handle: ExpressionHandle,
        depth: usize,
        maximum: u64,
    ) -> Result<Option<u64>, FoldError> {
        if !handle.is_valid() || depth >= 32 {
            return Ok(None);
        }
        let value = match self.ast.expressions.expression(handle) {
            ExpressionNode::Integer(literal) => literal.value_u64(),
            ExpressionNode::Call(call) => {
                if let Some(transfer) = self.integer_supplier_exit(handle)
                    && matches!(
                        transfer.exit,
                        syntax_trees::statement::TransitionExit::Ordinary
                    )
                    && transfer.target.is_valid()
                    && let TransitionTargetNode::Value(value) =
                        self.ast.statements.transition_target(transfer.target)
                    && let ExpressionNode::Integer(literal) =
                        self.ast.expressions.expression(*value)
                {
                    return Ok(literal.value_u64());
                }
                self.eval_const_u64_machine_call(handle, call, depth + 1)
            }
            ExpressionNode::Name { .. } => {
                // A missing binding or a dependency still waiting to fold has no value yet.
                let Some(symbol) = self.resolved.expression_symbol(self.dense_index, handle) else {
                    return Ok(None);
                };
                self.const_value_for_symbol(symbol).or_else(|| {
                    self.active_const_param_values
                        .iter()
                        .find_map(|&(parameter, value)| (parameter == symbol).then_some(value))
                })
            }
            ExpressionNode::Binary(binary) => {
                let left = self.fold_unsigned(binary.left, depth + 1, maximum)?;
                let right = self.fold_unsigned(binary.right, depth + 1, maximum)?;
                if matches!(
                    binary.operator,
                    BinaryOperator::Divide | BinaryOperator::Modulo
                ) && right == Some(0)
                {
                    return Err(FoldError::ZeroDivisor(
                        self.ast.expressions.source_span(binary.right),
                    ));
                }
                let (Some(left), Some(right)) = (left, right) else {
                    return Ok(None);
                };
                let checked = |value: Option<u64>| {
                    if value.is_none()
                        && binary.policy == numerics::arithmetic::ArithmeticDomain::Exact
                    {
                        Err(FoldError::Overflow(
                            self.ast.expressions.source_span(handle),
                        ))
                    } else {
                        Ok(value)
                    }
                };
                match binary.operator {
                    BinaryOperator::Add => checked(left.checked_add(right))?,
                    BinaryOperator::Subtract => checked(left.checked_sub(right))?,
                    BinaryOperator::Multiply => checked(left.checked_mul(right))?,
                    BinaryOperator::Divide => left.checked_div(right),
                    BinaryOperator::Modulo => left.checked_rem(right),
                    BinaryOperator::BitwiseAnd => Some(left & right),
                    BinaryOperator::BitwiseOr => Some(left | right),
                    BinaryOperator::BitwiseXor => Some(left ^ right),
                    BinaryOperator::ShiftLeft => u32::try_from(right)
                        .ok()
                        .and_then(|shift| left.checked_shl(shift)),
                    BinaryOperator::ShiftRight => u32::try_from(right)
                        .ok()
                        .and_then(|shift| left.checked_shr(shift)),
                    BinaryOperator::And
                    | BinaryOperator::Equal
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterOrEqual
                    | BinaryOperator::Less
                    | BinaryOperator::LessOrEqual
                    | BinaryOperator::NotEqual
                    | BinaryOperator::Or => None,
                }
            }
            ExpressionNode::Cast(cast_handle) => {
                self.fold_const_u64(self.ast.expressions.cast(*cast_handle).value, depth + 1)?
            }
            ExpressionNode::Block(block) => {
                if self
                    .ast
                    .statements
                    .block_statements(block.statements)
                    .is_empty()
                    && block.tail.is_valid()
                {
                    self.fold_unsigned(block.tail, depth + 1, maximum)?
                } else {
                    None
                }
            }
            ExpressionNode::Match(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Boolean(_)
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
            | ExpressionNode::ZeroValue(_) => None,
        };
        if value.is_some_and(|value| value > maximum) {
            return Err(FoldError::Overflow(
                self.ast.expressions.source_span(handle),
            ));
        }
        Ok(value)
    }

    pub(super) fn expression_references_const_generic_param(
        &self,
        handle: ExpressionHandle,
        depth: usize,
    ) -> bool {
        if !handle.is_valid() || depth >= 32 {
            return false;
        }
        match self.ast.expressions.expression(handle) {
            ExpressionNode::Name { .. } => self
                .resolved
                .expression_symbol(self.dense_index, handle)
                .and_then(|symbol| self.const_parameter(symbol))
                .is_some(),
            ExpressionNode::Binary(binary) => {
                self.expression_references_const_generic_param(binary.left, depth + 1)
                    || self.expression_references_const_generic_param(binary.right, depth + 1)
            }
            ExpressionNode::Cast(cast_handle) => self.expression_references_const_generic_param(
                self.ast.expressions.cast(*cast_handle).value,
                depth + 1,
            ),
            ExpressionNode::Unary(unary) => {
                self.expression_references_const_generic_param(unary.operand, depth + 1)
            }
            ExpressionNode::Call(_) => true,
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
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
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => false,
        }
    }

    pub(super) fn is_open_boolean(&self, type_id: TypeId) -> bool {
        self.boolean_family.is_some_and(|family| {
            self.typed.type_pool.row(type_id).is_some_and(|row| {
                row.kind == TypeKind::GenericInstance
                    && row.data_first == family.raw()
                    && row.data_third == 1
            })
        })
    }

    pub(super) fn is_boolean_carrier(&self, type_id: TypeId) -> bool {
        self.typed.type_pool.kind(type_id) == Some(TypeKind::Bool) || self.is_open_boolean(type_id)
    }

    pub(super) fn is_generic_width_integer(&self, type_id: TypeId) -> Option<u32> {
        let row = self.typed.type_pool.row(type_id)?;
        if row.kind != TypeKind::GenericInstance || row.data_third != 1 {
            return None;
        }
        let name = self.data_names.get(row.data_first).copied()?;
        match name {
            "u" => Some(0),
            "i" => Some(1),
            _ => None,
        }
    }

    pub(super) fn collect_case_type_equations_from_expression(
        &mut self,
        owner_symbol: u32,
        expression: ExpressionHandle,
        depth: usize,
    ) {
        if !expression.is_valid() || depth >= 16 {
            return;
        }
        let ExpressionNode::Binary(binary) = self.ast.expressions.expression(expression) else {
            return;
        };
        match binary.operator {
            BinaryOperator::Or => {
                self.collect_case_type_equations_from_expression(
                    owner_symbol,
                    binary.left,
                    depth + 1,
                );
                self.collect_case_type_equations_from_expression(
                    owner_symbol,
                    binary.right,
                    depth + 1,
                );
            }
            BinaryOperator::And => {
                let mut variant_name: Option<String> = None;
                let mut equations: Vec<(u32, TypeId)> = Vec::new();
                self.collect_conjunction_parts(
                    owner_symbol,
                    expression,
                    &mut variant_name,
                    &mut equations,
                    0,
                );
                if let Some(var_name) = variant_name {
                    for (param_index, concrete_type) in equations {
                        self.case_type_equations.push(CaseTypeEquationEntry {
                            owner_symbol,
                            variant_name: std::sync::Arc::from(var_name.as_str()),
                            param_index,
                            concrete_type,
                        });
                    }
                }
            }
            BinaryOperator::Add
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
            | BinaryOperator::Multiply
            | BinaryOperator::NotEqual
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight
            | BinaryOperator::Subtract => {}
        }
    }

    pub(super) fn collect_conjunction_parts(
        &mut self,
        owner_symbol: u32,
        expression: ExpressionHandle,
        variant_name: &mut Option<String>,
        equations: &mut Vec<(u32, TypeId)>,
        depth: usize,
    ) {
        if !expression.is_valid() || depth >= 16 {
            return;
        }
        match self.ast.expressions.expression(expression) {
            ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::And => {
                self.collect_conjunction_parts(
                    owner_symbol,
                    binary.left,
                    variant_name,
                    equations,
                    depth + 1,
                );
                self.collect_conjunction_parts(
                    owner_symbol,
                    binary.right,
                    variant_name,
                    equations,
                    depth + 1,
                );
            }
            ExpressionNode::Membership(membership_handle) => {
                let membership = self.ast.expressions.membership(*membership_handle);
                if let ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(membership.value)
                    && self
                        .ast
                        .expressions
                        .identifier_path_members(*members)
                        .last()
                        .is_some_and(|ident| ident.as_str(self.ast) == "self")
                    && let Some(domain_leaf) = self
                        .ast
                        .expressions
                        .identifier_path_members(membership.domain)
                        .last()
                {
                    *variant_name = Some(domain_leaf.as_str(self.ast).to_owned());
                }
            }
            ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::Equal => {
                let left_name = self.simple_identifier_text(binary.left);
                let right_name = self.simple_identifier_text(binary.right);
                if let (Some(left), Some(right)) = (left_name, right_name) {
                    if let Some(param_index) = self
                        .generic_params
                        .for_owner(owner_symbol)
                        .find(|entry| entry.param_name.as_ref() == left)
                        .map(|entry| entry.param_index)
                        && let Some(concrete) =
                            builtin_type_from_name(&mut self.typed.type_pool, right)
                    {
                        equations.push((param_index, concrete));
                    } else if let Some(param_index) = self
                        .generic_params
                        .for_owner(owner_symbol)
                        .find(|entry| entry.param_name.as_ref() == right)
                        .map(|entry| entry.param_index)
                        && let Some(concrete) =
                            builtin_type_from_name(&mut self.typed.type_pool, left)
                    {
                        equations.push((param_index, concrete));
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
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => {}
        }
    }

    pub(super) fn simple_identifier_text(
        &self,
        expression: ExpressionHandle,
    ) -> Option<&'input str> {
        match self.ast.expressions.expression(expression) {
            ExpressionNode::Name { members, .. } => {
                let idents = self.ast.expressions.identifier_path_members(*members);
                (idents.len() == 1).then(|| idents[0].as_str(self.ast))
            }
            ExpressionNode::TypeExpression(type_ref) => {
                if let TypeReferenceNode::Named(ident) =
                    self.ast.type_references.type_reference(*type_ref)
                {
                    Some(ident.as_str(self.ast))
                } else {
                    None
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
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::ZeroValue(_) => None,
        }
    }

    // A reborrow can narrow access at an ordinary call. A stored machine
    // cannot require exclusive access to an argument promised as shared.
    pub(super) fn callable_access_matches(&self, promised: TypeId, required: TypeId) -> bool {
        let pool = &self.typed.type_pool;
        let (Some(input), Some(parameter)) = (pool.row(promised), pool.row(required)) else {
            return false;
        };
        input.kind != TypeKind::Reference
            || parameter.kind != TypeKind::Reference
            || input.data_second == parameter.data_second
    }

    pub(super) fn types_compatible_with_generic_expected(
        &self,
        expected_type: TypeId,
        actual_type: TypeId,
        depth: u8,
    ) -> bool {
        if depth > 12 {
            return false;
        }
        if self.is_open_boolean(expected_type) && self.is_open_boolean(actual_type) {
            return expected_type == actual_type;
        }
        if expected_type == actual_type
            || self.is_generic_parameter_type(expected_type)
            || self
                .typed
                .type_pool
                .types_compatible(expected_type, actual_type)
            || self.same_atomic_carrier(expected_type, actual_type)
        {
            return true;
        }
        let (Some(exp_row), Some(act_row)) = (
            self.typed.type_pool.row(expected_type),
            self.typed.type_pool.row(actual_type),
        ) else {
            return false;
        };
        match (exp_row.kind, act_row.kind) {
            (TypeKind::Reference, TypeKind::Reference)
                if exp_row.data_second == act_row.data_second
                    || (exp_row.data_second == REFERENCE_ACCESS_SHARED
                        && act_row.data_second == REFERENCE_ACCESS_MUTABLE) =>
            {
                match (
                    TypeId::new(exp_row.data_first),
                    TypeId::new(act_row.data_first),
                ) {
                    (Some(exp_inner), Some(act_inner)) => {
                        self.types_compatible_with_generic_expected(exp_inner, act_inner, depth + 1)
                    }
                    _ => false,
                }
            }
            (TypeKind::Machine, TypeKind::Machine)
                if exp_row.data_second == act_row.data_second =>
            {
                let exp_parameters = self
                    .typed
                    .type_pool
                    .arguments_slice(exp_row.data_first, exp_row.data_second);
                let act_parameters = self
                    .typed
                    .type_pool
                    .arguments_slice(act_row.data_first, act_row.data_second);
                let params_ok = exp_parameters.iter().zip(act_parameters.iter()).all(
                    |(&e_raw, &a_raw)| match (TypeId::new(e_raw), TypeId::new(a_raw)) {
                        (Some(expected_type), Some(actual_type)) => {
                            self.callable_access_matches(expected_type, actual_type)
                                && self.types_compatible_with_generic_expected(
                                    expected_type,
                                    actual_type,
                                    depth + 1,
                                )
                        }
                        _ => false,
                    },
                );
                let ret_ok = match (
                    TypeId::new(exp_row.data_third),
                    TypeId::new(act_row.data_third),
                ) {
                    (Some(expected_type), Some(actual_type)) => self
                        .types_compatible_with_generic_expected(
                            expected_type,
                            actual_type,
                            depth + 1,
                        ),
                    _ => false,
                };
                params_ok && ret_ok
            }
            (TypeKind::GenericInstance, TypeKind::GenericInstance)
                if exp_row.data_first == act_row.data_first
                    && exp_row.data_third == act_row.data_third =>
            {
                let exp_arguments = self
                    .typed
                    .type_pool
                    .arguments_slice(exp_row.data_second, exp_row.data_third);
                let act_arguments = self
                    .typed
                    .type_pool
                    .arguments_slice(act_row.data_second, act_row.data_third);
                exp_arguments
                    .iter()
                    .zip(act_arguments.iter())
                    .all(|(&e_raw, &a_raw)| {
                        e_raw == a_raw
                            || match (TypeId::new(e_raw), TypeId::new(a_raw)) {
                                (Some(expected_type), Some(actual_type)) => self
                                    .types_compatible_with_generic_expected(
                                        expected_type,
                                        actual_type,
                                        depth + 1,
                                    ),
                                _ => false,
                            }
                    })
            }
            _ => false,
        }
    }

    pub(super) fn push_case_type_equations_for_variant(
        &mut self,
        subject_type: TypeId,
        variant_name: &str,
    ) {
        let carrier = self.typed.type_pool.peel_references(subject_type);
        let Some(row) = self.typed.type_pool.row(carrier) else {
            return;
        };
        if row.kind == TypeKind::GenericInstance {
            let owner_symbol = row.data_first;
            let type_arguments = self
                .typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third)
                .to_vec();
            let matches: Vec<(TypeId, TypeId)> = self
                .case_type_equations
                .iter()
                .filter(|entry| {
                    entry.owner_symbol == owner_symbol
                        && entry.variant_name.as_ref() == variant_name
                })
                .filter_map(|entry| {
                    type_arguments
                        .get(entry.param_index as usize)
                        .copied()
                        .and_then(TypeId::new)
                        .map(|arg_ty| (arg_ty, entry.concrete_type))
                })
                .collect();
            self.active_type_equations.extend(matches);
        } else if row.kind == TypeKind::Data {
            let base_owner = row.data_first;
            let mut matches = Vec::new();
            for (constrained_owner, domain_sym, domain_args) in &self.state_domain_constraints {
                if *constrained_owner != base_owner {
                    continue;
                }
                for entry in &self.case_type_equations {
                    if entry.owner_symbol == *domain_sym
                        && entry.variant_name.as_ref() == variant_name
                        && let Some(&arg_ty) = domain_args.get(entry.param_index as usize)
                    {
                        matches.push((arg_ty, entry.concrete_type));
                    }
                }
            }
            self.active_type_equations.extend(matches);
        }
    }

    pub(super) fn reference_lifetime_name(&self, type_ref: TypeReferenceHandle) -> Option<&str> {
        if !type_ref.is_valid() {
            return None;
        }
        match self.ast.type_references.type_reference(type_ref) {
            TypeReferenceNode::Reference {
                lifetime: Some(ident),
                ..
            } => Some(ident.as_str(self.ast)),
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => None,
        }
    }

    pub(super) fn carrier_family_in_expr(
        &self,
        expression: ExpressionHandle,
        target_param_name: &str,
        depth: usize,
    ) -> Option<CarrierIntegerFamily> {
        if !expression.is_valid() || depth >= 16 {
            return None;
        }
        match self.ast.expressions.expression(expression) {
            ExpressionNode::Binary(binary) => match binary.operator {
                BinaryOperator::And => {
                    let left =
                        self.carrier_family_in_expr(binary.left, target_param_name, depth + 1);
                    let right =
                        self.carrier_family_in_expr(binary.right, target_param_name, depth + 1);
                    match (left, right) {
                        (Some(left_family), Some(right_family)) => {
                            Some(match (left_family, right_family) {
                                (CarrierIntegerFamily::Any, other)
                                | (other, CarrierIntegerFamily::Any) => other,
                                (first, _) => first,
                            })
                        }
                        (Some(left_family), None) | (None, Some(left_family)) => Some(left_family),
                        (None, None) => None,
                    }
                }
                BinaryOperator::Or => {
                    let left =
                        self.carrier_family_in_expr(binary.left, target_param_name, depth + 1)?;
                    let right =
                        self.carrier_family_in_expr(binary.right, target_param_name, depth + 1)?;
                    (left == right).then_some(left)
                }
                BinaryOperator::Equal
                | BinaryOperator::NotEqual
                | BinaryOperator::Less
                | BinaryOperator::LessOrEqual
                | BinaryOperator::Greater
                | BinaryOperator::GreaterOrEqual
                | BinaryOperator::Add
                | BinaryOperator::Subtract
                | BinaryOperator::Multiply
                | BinaryOperator::Divide
                | BinaryOperator::Modulo
                | BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseOr
                | BinaryOperator::BitwiseXor
                | BinaryOperator::ShiftLeft
                | BinaryOperator::ShiftRight => None,
            },
            ExpressionNode::Call(call) => {
                let static_arguments: &[syntax_trees::expression::StaticMachineArgument] =
                    if !call.machine_arguments.is_empty() {
                        &call.machine_arguments
                    } else if call.callee.is_valid()
                        && let ExpressionNode::Name {
                            application: Some(app),
                            ..
                        } = self.ast.expressions.expression(call.callee)
                    {
                        &app.arguments
                    } else {
                        &[]
                    };
                let [arg0] = static_arguments else {
                    return None;
                };
                let argument_matches = if arg0.type_reference.is_valid() {
                    matches!(
                        self.ast.type_references.type_reference(arg0.type_reference),
                        TypeReferenceNode::Named(id) if id.as_str(self.ast) == target_param_name
                    )
                } else {
                    arg0.path.len() == 1 && arg0.path[0].as_str(self.ast) == target_param_name
                };
                if !argument_matches {
                    return None;
                }
                let callee_sym = self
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
                let machine = self.find_machine_for_symbol(callee_sym)?;
                if machine.name.source_span().source_id == self.ast.source_id {
                    return None;
                }
                let helper_name = machine.name.as_str(self.ast);
                match helper_name {
                    "is_integer" => Some(CarrierIntegerFamily::Any),
                    "is_signed_integer" => Some(CarrierIntegerFamily::Signed),
                    "is_unsigned_integer" => Some(CarrierIntegerFamily::Unsigned),
                    "is_fixed_width_integer" => Some(CarrierIntegerFamily::FixedWidth),
                    _ => None,
                }
            }
            ExpressionNode::Member(member_handle) => {
                let member = self.ast.expressions.member(*member_handle);
                if let ExpressionNode::Call(call) = self.ast.expressions.expression(member.receiver)
                    && self
                        .resolved
                        .expression_symbol(self.dense_index, member.receiver)
                        .and_then(|sym| self.resolved.intrinsic(sym.raw()))
                        == Some(IntrinsicDeclaration::IntegerCarrier)
                {
                    let static_arguments: &[syntax_trees::expression::StaticMachineArgument] =
                        if !call.machine_arguments.is_empty() {
                            &call.machine_arguments
                        } else if call.callee.is_valid()
                            && let ExpressionNode::Name {
                                application: Some(app),
                                ..
                            } = self.ast.expressions.expression(call.callee)
                        {
                            &app.arguments
                        } else {
                            &[]
                        };
                    let [arg0] = static_arguments else {
                        return None;
                    };
                    let argument_matches = if arg0.type_reference.is_valid() {
                        matches!(
                            self.ast.type_references.type_reference(arg0.type_reference),
                            TypeReferenceNode::Named(id) if id.as_str(self.ast) == target_param_name
                        )
                    } else {
                        arg0.path.len() == 1 && arg0.path[0].as_str(self.ast) == target_param_name
                    };
                    if argument_matches {
                        return match member.member.as_str(self.ast) {
                            "integer" => Some(CarrierIntegerFamily::Any),
                            "fixed_width" => Some(CarrierIntegerFamily::FixedWidth),
                            _ => None,
                        };
                    }
                }
                None
            }
            ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Match(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::String(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::ZeroValue(_) => None,
        }
    }

    pub(super) fn domain_carrier_type_param(&self, domain: &DomainDefinition) -> Option<&str> {
        if !domain.target_type.is_valid() {
            return None;
        }
        let TypeReferenceNode::Named(ident) =
            self.ast.type_references.type_reference(domain.target_type)
        else {
            return None;
        };
        let target_name = ident.as_str(self.ast);
        self.ast
            .items
            .type_parameters(domain.type_parameters)
            .iter()
            .any(|param| {
                matches!(param.kind, TypeParameterKind::Type)
                    && param.name.as_str(self.ast) == target_name
            })
            .then_some(target_name)
    }

    pub(super) fn domain_carrier_integer_family(
        &self,
        domain: &DomainDefinition,
    ) -> Option<CarrierIntegerFamily> {
        let target_name = self.domain_carrier_type_param(domain)?;
        for fact in self.ast.items.proof_facts(domain.facts) {
            if let ProofFact::Expression(expr) = fact
                && let Some(family) = self.carrier_family_in_expr(*expr, target_name, 0)
            {
                return Some(family);
            }
        }
        None
    }

    pub(super) fn carrier_matches_integer_family(
        &self,
        carrier: TypeId,
        family: CarrierIntegerFamily,
    ) -> bool {
        let Some(row) = self.typed.type_pool.row(carrier) else {
            return false;
        };
        match row.kind {
            TypeKind::Int => {
                let is_address = row.data_second == 0 && row.data_third == 0;
                if is_address {
                    return false;
                }
                let is_signed = row.data_first != 0;
                let is_fixed_width = row.data_second > 0;
                match family {
                    CarrierIntegerFamily::Any => true,
                    CarrierIntegerFamily::Signed => is_signed,
                    CarrierIntegerFamily::Unsigned => !is_signed,
                    CarrierIntegerFamily::FixedWidth => is_fixed_width,
                }
            }
            TypeKind::GenericInstance => {
                let Some(signed) = self.is_generic_width_integer(carrier) else {
                    return false;
                };
                match family {
                    CarrierIntegerFamily::Any | CarrierIntegerFamily::FixedWidth => true,
                    CarrierIntegerFamily::Signed => signed != 0,
                    CarrierIntegerFamily::Unsigned => signed == 0,
                }
            }
            TypeKind::PolicyInteger => TypeId::new(row.data_first)
                .is_some_and(|inner| self.carrier_matches_integer_family(inner, family)),
            TypeKind::Unit
            | TypeKind::Bool
            | TypeKind::Float
            | TypeKind::Str
            | TypeKind::Never
            | TypeKind::UntypedInt
            | TypeKind::UntypedFloat
            | TypeKind::Reference
            | TypeKind::Slice
            | TypeKind::Array
            | TypeKind::Tuple
            | TypeKind::Data
            | TypeKind::Machine
            | TypeKind::GenericParam
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::ConstInteger => false,
        }
    }

    pub(super) fn carrier_family_satisfies(
        established: CarrierIntegerFamily,
        required: CarrierIntegerFamily,
    ) -> bool {
        match required {
            CarrierIntegerFamily::Any => true,
            CarrierIntegerFamily::Signed => established == CarrierIntegerFamily::Signed,
            CarrierIntegerFamily::Unsigned => established == CarrierIntegerFamily::Unsigned,
            CarrierIntegerFamily::FixedWidth => established == CarrierIntegerFamily::FixedWidth,
        }
    }

    pub(super) fn push_machine_carrier_families(&mut self, machine: &Machine) -> usize {
        let saved = self.active_carrier_families.len();
        let type_parameters: Vec<(u32, &str)> = self
            .ast
            .items
            .type_parameters(machine.type_parameters)
            .iter()
            .filter_map(|tp| {
                if !matches!(tp.kind, TypeParameterKind::Type) {
                    return None;
                }
                let symbol = self.resolved.parameter_symbol(tp.name.source_span())?;
                Some((symbol.raw(), tp.name.as_str(self.ast)))
            })
            .collect();
        if type_parameters.is_empty() {
            return saved;
        }
        let mut contracts = Vec::new();
        contracts.extend_from_slice(self.ast.items.capability_contracts(machine.contracts));
        if let Some(&entry_handle) = self.ast.items.state_handles(machine.states).first() {
            let entry = self.ast.items.state(entry_handle);
            contracts.extend_from_slice(self.ast.items.capability_contracts(entry.contracts));
        }
        for contract in contracts {
            if !matches!(contract.kind, CapabilityContractKind::Requires) {
                continue;
            }
            for fact in self.ast.items.proof_facts(contract.facts) {
                if let ProofFact::Expression(expr) = fact {
                    for &(sym_raw, param_name) in &type_parameters {
                        if let Some(family) = self.carrier_family_in_expr(*expr, param_name, 0) {
                            self.active_carrier_families.push((sym_raw, family));
                        }
                    }
                }
            }
        }
        saved
    }

    pub(super) fn validate_carrier_generic_domain_facts(&mut self, domain: &DomainDefinition) {
        if self.domain_carrier_type_param(domain).is_none() {
            return;
        }
        let domain_name = domain.name.as_str(self.ast);
        let short_name = domain_name.rsplit("::").next().unwrap_or(domain_name);
        let admitted = self.domain_carrier_integer_family(domain);

        fn expr_is_self(ast: &SyntaxTrees, expr: ExpressionHandle) -> bool {
            if !expr.is_valid() {
                return false;
            }
            match ast.expressions.expression(expr) {
                ExpressionNode::Name { members, .. } => {
                    let idents = ast.expressions.identifier_path_members(*members);
                    idents.len() == 1 && idents[0].as_str(ast) == "self"
                }
                ExpressionNode::Binary(binary) => {
                    expr_is_self(ast, binary.left) || expr_is_self(ast, binary.right)
                }
                ExpressionNode::Unary(unary) => expr_is_self(ast, unary.operand),
                ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Call(_)
                | ExpressionNode::Cast(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::Indexed(_)
                | ExpressionNode::Integer(_)
                | ExpressionNode::Match(_)
                | ExpressionNode::Member(_)
                | ExpressionNode::Membership(_)
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::String(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::ZeroValue(_) => false,
            }
        }

        fn expr_signed_int_literal(ast: &SyntaxTrees, expr: ExpressionHandle) -> Option<i128> {
            if !expr.is_valid() {
                return None;
            }
            match ast.expressions.expression(expr) {
                ExpressionNode::Integer(lit) => lit.decimal_value_i128(),
                ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Binary(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Call(_)
                | ExpressionNode::Cast(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::Indexed(_)
                | ExpressionNode::Match(_)
                | ExpressionNode::Member(_)
                | ExpressionNode::Membership(_)
                | ExpressionNode::Name { .. }
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::String(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::ZeroValue(_) => None,
            }
        }

        fn literal_fits_family(value: i128, family: CarrierIntegerFamily) -> bool {
            match family {
                CarrierIntegerFamily::Any | CarrierIntegerFamily::FixedWidth => value == 0,
                CarrierIntegerFamily::Signed => value == -1 || value == 0,
                CarrierIntegerFamily::Unsigned => value == 0 || value == 1,
            }
        }

        fn check_expr(
            typer: &mut SideTableTyper<'_>,
            expr: ExpressionHandle,
            admitted: Option<CarrierIntegerFamily>,
            short_name: &str,
            depth: usize,
        ) {
            if !expr.is_valid() || depth >= 32 {
                return;
            }
            let ExpressionNode::Binary(binary) = *typer.ast.expressions.expression(expr) else {
                return;
            };
            match binary.operator {
                BinaryOperator::And | BinaryOperator::Or => {
                    check_expr(typer, binary.left, admitted, short_name, depth + 1);
                    check_expr(typer, binary.right, admitted, short_name, depth + 1);
                }
                BinaryOperator::Equal
                | BinaryOperator::NotEqual
                | BinaryOperator::Less
                | BinaryOperator::LessOrEqual
                | BinaryOperator::Greater
                | BinaryOperator::GreaterOrEqual
                | BinaryOperator::Add
                | BinaryOperator::Subtract
                | BinaryOperator::Multiply
                | BinaryOperator::Divide
                | BinaryOperator::Modulo
                | BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseOr
                | BinaryOperator::BitwiseXor
                | BinaryOperator::ShiftLeft
                | BinaryOperator::ShiftRight => {
                    let left_self = expr_is_self(typer.ast, binary.left);
                    let right_self = expr_is_self(typer.ast, binary.right);
                    let left_lit = expr_signed_int_literal(typer.ast, binary.left);
                    let right_lit = expr_signed_int_literal(typer.ast, binary.right);
                    if (left_self && right_lit.is_some()) || (right_self && left_lit.is_some()) {
                        let span = typer.ast.expressions.source_span(expr);
                        let lit_val = left_lit.or(right_lit).unwrap_or(0);
                        match admitted {
                            None => {
                                typer.record_diagnostic(
                                    TypeRefusalKind::InvalidOperator,
                                    span,
                                    None,
                                    None,
                                    format!(
                                        "carrier-generic domain `{short_name}` cannot apply integer operations to `self` without an integer carrier-family admission premise"
                                    ),
                                );
                            }
                            Some(family) => {
                                if !literal_fits_family(lit_val, family) {
                                    typer.record_diagnostic(
                                        TypeRefusalKind::TypeMismatch,
                                        span,
                                        None,
                                        None,
                                        format!(
                                            "integer literal `{lit_val}` in domain `{short_name}` is not provably representable in every admitted carrier"
                                        ),
                                    );
                                }
                            }
                        }
                    } else if (left_self || right_self)
                        && !matches!(
                            binary.operator,
                            BinaryOperator::Equal | BinaryOperator::NotEqual
                        )
                        && admitted.is_none()
                    {
                        let span = typer.ast.expressions.source_span(expr);
                        typer.record_diagnostic(
                            TypeRefusalKind::InvalidOperator,
                            span,
                            None,
                            None,
                            format!(
                                "carrier-generic domain `{short_name}` cannot apply integer operations to `self` without an integer carrier-family admission premise"
                            ),
                        );
                    }
                    check_expr(typer, binary.left, admitted, short_name, depth + 1);
                    check_expr(typer, binary.right, admitted, short_name, depth + 1);
                }
            }
        }

        let facts: Vec<ProofFact> = self.ast.items.proof_facts(domain.facts).to_vec();
        for fact in facts {
            if let ProofFact::Expression(expr) = fact {
                check_expr(self, expr, admitted, short_name, 0);
            }
        }
    }

    pub(super) fn check_width_call_contract_positivity(
        &self,
        expression: ExpressionHandle,
    ) -> Option<bool> {
        let ExpressionNode::Call(call) = self.ast.expressions.expression(expression) else {
            return Some(true);
        };
        if !call.callee.is_valid() {
            return Some(true);
        }
        let symbol = self
            .resolved
            .expression_symbol(self.dense_index, expression)
            .or_else(|| {
                self.resolved
                    .expression_symbol(self.dense_index, call.callee)
            })?;
        let item = self.root_handle(symbol)?;
        let Item::Machine(machine) = self.ast.items.item(item) else {
            return Some(true);
        };
        if machine.name.as_str(self.ast) == "width_bits" {
            return Some(true);
        }
        let mut contracts = Vec::new();
        contracts.extend_from_slice(self.ast.items.capability_contracts(machine.contracts));
        if let Some(&entry_handle) = self.ast.items.state_handles(machine.states).first() {
            let entry = self.ast.items.state(entry_handle);
            contracts.extend_from_slice(self.ast.items.capability_contracts(entry.contracts));
        }
        let mut saw_positive = false;
        let mut saw_zero = false;
        for contract in contracts {
            if !matches!(contract.kind, CapabilityContractKind::Ensures) {
                continue;
            }
            for fact in self.ast.items.proof_facts(contract.facts) {
                let ProofFact::Expression(fact_expr) = fact else {
                    continue;
                };
                if let ExpressionNode::Binary(binary) = self.ast.expressions.expression(*fact_expr)
                {
                    let is_result = |expr_handle: ExpressionHandle| {
                        matches!(
                            self.ast.expressions.expression(expr_handle),
                            ExpressionNode::Name { members, .. }
                                if {
                                    let ids = self.ast.expressions.identifier_path_members(*members);
                                    ids.len() == 1 && ids[0].as_str(self.ast) == "result"
                                }
                        )
                    };
                    match binary.operator {
                        BinaryOperator::Equal => {
                            let bound_value = if is_result(binary.left) {
                                self.eval_const_u64(binary.right, 0)
                            } else if is_result(binary.right) {
                                self.eval_const_u64(binary.left, 0)
                            } else {
                                None
                            };
                            if let Some(concrete_value) = bound_value {
                                if concrete_value > 0 {
                                    saw_positive = true;
                                } else {
                                    saw_zero = true;
                                }
                            }
                        }
                        BinaryOperator::Greater => {
                            if is_result(binary.left)
                                && self.eval_const_u64(binary.right, 0).is_some()
                            {
                                saw_positive = true;
                            }
                        }
                        BinaryOperator::GreaterOrEqual => {
                            if is_result(binary.left)
                                && self
                                    .eval_const_u64(binary.right, 0)
                                    .is_some_and(|bound_value| bound_value > 0)
                            {
                                saw_positive = true;
                            }
                        }
                        BinaryOperator::Less => {
                            if is_result(binary.right)
                                && self.eval_const_u64(binary.left, 0).is_some()
                            {
                                saw_positive = true;
                            }
                        }
                        BinaryOperator::LessOrEqual => {
                            if is_result(binary.right)
                                && self
                                    .eval_const_u64(binary.left, 0)
                                    .is_some_and(|bound_value| bound_value > 0)
                            {
                                saw_positive = true;
                            }
                        }
                        BinaryOperator::And
                        | BinaryOperator::Or
                        | BinaryOperator::NotEqual
                        | BinaryOperator::Add
                        | BinaryOperator::Subtract
                        | BinaryOperator::Multiply
                        | BinaryOperator::Divide
                        | BinaryOperator::Modulo
                        | BinaryOperator::BitwiseAnd
                        | BinaryOperator::BitwiseOr
                        | BinaryOperator::BitwiseXor
                        | BinaryOperator::ShiftLeft
                        | BinaryOperator::ShiftRight => {}
                    }
                }
            }
        }
        if saw_zero {
            Some(false)
        } else if saw_positive {
            Some(true)
        } else {
            None
        }
    }
}
