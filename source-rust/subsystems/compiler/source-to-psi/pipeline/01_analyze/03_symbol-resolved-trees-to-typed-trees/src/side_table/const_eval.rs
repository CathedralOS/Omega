// Evaluates compile-time `u64` constant expressions and closed integer-supplier machines, recognizes `u`/`i` generic-width integers, and extracts case-level type equations from contract conjunctions.

use super::*;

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
        let item = self
            .ast
            .roots
            .items
            .iter()
            .copied()
            .find(|&item| self.resolved.item_symbol(self.dense_index, item) == Some(symbol))?;
        let Item::Machine(machine) = self.ast.items.item(item) else {
            return None;
        };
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
        let StatementNode::Transition(transfer) = self.ast.statements.statement(statement) else {
            return None;
        };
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
        if depth >= 32
            || !call.callee.is_valid()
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
        let item = self
            .ast
            .roots
            .items
            .iter()
            .copied()
            .find(|&item| self.resolved.item_symbol(self.dense_index, item) == Some(symbol))?;
        let Item::Machine(machine) = self.ast.items.item(item) else {
            return None;
        };
        if !machine.type_parameters.is_empty() || !machine.contracts.is_empty() {
            return None;
        }
        let &[state_handle] = self.ast.items.state_handles(machine.states) else {
            return None;
        };
        let state = self.ast.items.state(state_handle);
        if !state.parameters.is_empty()
            || !state.contracts.is_empty()
            || !state.return_type.is_valid()
            || !matches!(
                self.ast.type_references.type_reference(state.return_type),
                TypeReferenceNode::Named(name) if name.as_str(self.ast) == "u64"
            )
        {
            return None;
        }
        let statements = self.ast.items.statements(state.statements);
        let (&last_stmt, prefix) = statements.split_last()?;
        let StatementNode::Transition(transfer) = self.ast.statements.statement(last_stmt) else {
            return None;
        };
        if !matches!(
            transfer.exit,
            syntax_trees::statement::TransitionExit::Ordinary
        ) || !matches!(transfer.guard, TransitionGuardNode::Always)
            || !transfer.patterns.is_empty()
            || transfer.continuation.is_valid()
            || !transfer.target.is_valid()
        {
            return None;
        }
        let TransitionTargetNode::Value(result_expr) =
            self.ast.statements.transition_target(transfer.target)
        else {
            return None;
        };
        let mut local_types: Vec<(SymbolId, TypeReferenceHandle)> = Vec::new();
        for &stmt_handle in prefix {
            let StatementNode::LocalData(local) = self.ast.statements.statement(stmt_handle) else {
                return None;
            };
            if local.type_reference.is_valid() {
                let symbol = self.resolved.local_symbol(self.dense_index, stmt_handle)?;
                local_types.push((symbol, local.type_reference));
            }
        }
        self.eval_const_u64_with_locals(*result_expr, &local_types, depth + 1)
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
        if let ExpressionNode::Member(member) = self.ast.expressions.expression(handle)
            && member.member.as_str(self.ast) == "length"
        {
            return self.eval_const_array_length_of_expr(member.receiver, local_types, depth + 1);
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
                let arg_ref = subst
                    .iter()
                    .find(|(parameter, _)| *parameter == symbol)
                    .map(|(_, arg)| *arg)?;
                match self.ast.type_references.type_reference(arg_ref) {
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
            ExpressionNode::Member(member) => {
                let (owner_ref, _) =
                    self.resolve_const_expr_type_ref(member.receiver, local_types, depth + 1)?;
                let (owner_sym, arg_handles) =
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
                let data_item = self.ast.roots.items.iter().copied().find(|&item| {
                    self.resolved.item_symbol(self.dense_index, item) == Some(owner_sym)
                })?;
                let Item::Data(data_def) = self.ast.items.item(data_item) else {
                    return None;
                };
                let field_name = member.member.as_str(self.ast);
                let field_type = self
                    .ast
                    .items
                    .data_members(data_def.members)
                    .iter()
                    .find_map(|m| match m {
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
                    .zip(arg_handles.iter())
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
            ExpressionNode::Cast(cast) => self.eval_const_i128(cast.value, depth + 1),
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
                let machine = self.ast.roots.items.iter().copied().find_map(|item| {
                    if self.resolved.item_symbol(self.dense_index, item) != Some(callee_symbol) {
                        return None;
                    }
                    let Item::Machine(machine) = self.ast.items.item(item) else {
                        return None;
                    };
                    Some(machine)
                })?;
                let &entry_state = self.ast.items.state_handles(machine.states).first()?;
                let stmts = self
                    .ast
                    .items
                    .statements(self.ast.items.state(entry_state).statements);
                let (&last, _) = stmts.split_last()?;
                let StatementNode::Transition(transfer) = self.ast.statements.statement(last)
                else {
                    return None;
                };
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
    ) -> Result<Option<u64>, SourceSpan> {
        if !handle.is_valid() || depth >= 32 {
            return Ok(None);
        }
        Ok(match self.ast.expressions.expression(handle) {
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
                let Some(left) = self.fold_const_u64(binary.left, depth + 1)? else {
                    return Ok(None);
                };
                let Some(right) = self.fold_const_u64(binary.right, depth + 1)? else {
                    return Ok(None);
                };
                let checked = |value: Option<u64>| {
                    if value.is_none()
                        && binary.policy == numerics::arithmetic::ArithmeticDomain::Exact
                    {
                        Err(self.ast.expressions.source_span(handle))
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
            ExpressionNode::Cast(cast) => self.fold_const_u64(cast.value, depth + 1)?,
            ExpressionNode::Block(block) => {
                if self
                    .ast
                    .statements
                    .block_statements(block.statements)
                    .is_empty()
                    && block.tail.is_valid()
                {
                    self.fold_const_u64(block.tail, depth + 1)?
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
        })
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
            ExpressionNode::Cast(cast) => {
                self.expression_references_const_generic_param(cast.value, depth + 1)
            }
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

    pub(super) fn is_open_boolean(&self, ty: TypeId) -> bool {
        self.boolean_family.is_some_and(|family| {
            self.typed.type_pool.row(ty).is_some_and(|row| {
                row.kind == TypeKind::GenericInstance
                    && row.data_first == family.raw()
                    && row.data_third == 1
            })
        })
    }

    pub(super) fn is_boolean_carrier(&self, ty: TypeId) -> bool {
        self.typed.type_pool.kind(ty) == Some(TypeKind::Bool) || self.is_open_boolean(ty)
    }

    pub(super) fn is_generic_width_integer(&self, ty: TypeId) -> Option<u32> {
        let row = self.typed.type_pool.row(ty)?;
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
        expr: ExpressionHandle,
        depth: usize,
    ) {
        if !expr.is_valid() || depth >= 16 {
            return;
        }
        let ExpressionNode::Binary(binary) = self.ast.expressions.expression(expr) else {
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
                    expr,
                    &mut variant_name,
                    &mut equations,
                    0,
                );
                if let Some(var_name) = variant_name {
                    for (param_index, concrete_type) in equations {
                        self.case_type_equations.push(CaseTypeEquationEntry {
                            owner_symbol,
                            variant_name: var_name.clone(),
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
        expr: ExpressionHandle,
        variant_name: &mut Option<String>,
        equations: &mut Vec<(u32, TypeId)>,
        depth: usize,
    ) {
        if !expr.is_valid() || depth >= 16 {
            return;
        }
        match self.ast.expressions.expression(expr) {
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
            ExpressionNode::Membership(membership) => {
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
                        .iter()
                        .find(|entry| {
                            entry.owner_symbol == owner_symbol && entry.param_name == left
                        })
                        .map(|entry| entry.param_index)
                        && let Some(concrete) =
                            builtin_type_from_name(&mut self.typed.type_pool, right)
                    {
                        equations.push((param_index, concrete));
                    } else if let Some(param_index) = self
                        .generic_params
                        .iter()
                        .find(|entry| {
                            entry.owner_symbol == owner_symbol && entry.param_name == right
                        })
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

    pub(super) fn simple_identifier_text(&self, expr: ExpressionHandle) -> Option<&'input str> {
        match self.ast.expressions.expression(expr) {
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
        expected_ty: TypeId,
        actual_ty: TypeId,
        depth: u8,
    ) -> bool {
        if depth > 12 {
            return false;
        }
        if self.is_open_boolean(expected_ty) && self.is_open_boolean(actual_ty) {
            return expected_ty == actual_ty;
        }
        if expected_ty == actual_ty
            || self.is_generic_parameter_type(expected_ty)
            || self
                .typed
                .type_pool
                .types_compatible(expected_ty, actual_ty)
            || self.same_atomic_carrier(expected_ty, actual_ty)
        {
            return true;
        }
        let (Some(exp_row), Some(act_row)) = (
            self.typed.type_pool.row(expected_ty),
            self.typed.type_pool.row(actual_ty),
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
                let exp_params = self
                    .typed
                    .type_pool
                    .arguments_slice(exp_row.data_first, exp_row.data_second);
                let act_params = self
                    .typed
                    .type_pool
                    .arguments_slice(act_row.data_first, act_row.data_second);
                let params_ok = exp_params
                    .iter()
                    .zip(act_params.iter())
                    .all(
                        |(&e_raw, &a_raw)| match (TypeId::new(e_raw), TypeId::new(a_raw)) {
                            (Some(e), Some(a)) => {
                                self.callable_access_matches(e, a)
                                    && self.types_compatible_with_generic_expected(e, a, depth + 1)
                            }
                            _ => false,
                        },
                    );
                let ret_ok = match (
                    TypeId::new(exp_row.data_third),
                    TypeId::new(act_row.data_third),
                ) {
                    (Some(e), Some(a)) => {
                        self.types_compatible_with_generic_expected(e, a, depth + 1)
                    }
                    _ => false,
                };
                params_ok && ret_ok
            }
            (TypeKind::GenericInstance, TypeKind::GenericInstance)
                if exp_row.data_first == act_row.data_first
                    && exp_row.data_third == act_row.data_third =>
            {
                let exp_args = self
                    .typed
                    .type_pool
                    .arguments_slice(exp_row.data_second, exp_row.data_third);
                let act_args = self
                    .typed
                    .type_pool
                    .arguments_slice(act_row.data_second, act_row.data_third);
                exp_args
                    .iter()
                    .zip(act_args.iter())
                    .all(|(&e_raw, &a_raw)| {
                        e_raw == a_raw
                            || match (TypeId::new(e_raw), TypeId::new(a_raw)) {
                                (Some(e), Some(a)) => {
                                    self.types_compatible_with_generic_expected(e, a, depth + 1)
                                }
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
            let type_args = self
                .typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third)
                .to_vec();
            let matches: Vec<(TypeId, TypeId)> = self
                .case_type_equations
                .iter()
                .filter(|entry| {
                    entry.owner_symbol == owner_symbol && entry.variant_name == variant_name
                })
                .filter_map(|entry| {
                    type_args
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
                        && entry.variant_name == variant_name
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
}
