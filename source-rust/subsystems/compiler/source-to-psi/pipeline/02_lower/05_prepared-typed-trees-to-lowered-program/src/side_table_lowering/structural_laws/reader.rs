// Syntax reader for structural-law expressions, operands, and proof facts.

use super::*;

// Ground reduction, carrier functions, and proof scripts accept constructor
// dispatches whether they exit directly via `transition` or bind an immutable
// local `match` expression and return it intact. Keep the shapes exact so
// intervening work is never skipped.
pub(super) struct DispatchArm {
    pub pattern: MatchPattern,
    pub value: Option<ExpressionHandle>,
    pub source_span: source_text::SourceSpan,
}

pub(super) struct DispatchSelection {
    pub leading_count: usize,
    pub subject: Option<ExpressionHandle>,
    pub arms: Box<[DispatchArm]>,
}

pub(super) fn match_expression_selection(
    syntax: &syntax_trees::SyntaxTrees,
    dispatch: syntax_trees::expression::TableMatchExpression,
) -> Option<DispatchSelection> {
    let values = &syntax.expressions;
    let [capture] = values.match_captures(dispatch) else {
        return None;
    };
    let rows = values.match_arms(dispatch.arms);
    let mut arms = Vec::with_capacity(rows.len());
    for arm in rows {
        let [pattern] = values.match_patterns(arm.patterns) else {
            return None;
        };
        if arm.guard.is_valid() {
            return None;
        }
        arms.push(DispatchArm {
            pattern: *pattern,
            value: Some(arm.value),
            source_span: arm.source_span,
        });
    }
    Some(DispatchSelection {
        leading_count: 0,
        subject: Some(values.match_subject(*capture).subject),
        arms: arms.into_boxed_slice(),
    })
}

pub(super) fn terminal_dispatch_selection(
    syntax: &syntax_trees::SyntaxTrees,
    statements: &[syntax_trees::statement::StatementHandle],
) -> Option<DispatchSelection> {
    let table = &syntax.statements;
    if let Some((last, leading)) = statements.split_last()
        && let StatementNode::Dispatch(handle) = table.statement(*last)
    {
        let dispatch = table.dispatch(*handle);
        if dispatch.subjects.is_empty() {
            let [arm] = dispatch.arms.as_ref() else {
                return None;
            };
            if !matches!(arm.guard, TransitionGuardNode::Always) {
                return None;
            }
            let pattern = arm
                .patterns
                .first()
                .map_or(MatchPattern::Wildcard, |entry| entry.pattern);
            return Some(DispatchSelection {
                leading_count: leading.len(),
                subject: None,
                arms: Box::from([DispatchArm {
                    pattern,
                    value: table.transition_target(arm.target).expression(),
                    source_span: arm.source_span,
                }]),
            });
        }
        let [subject] = table.expression_handles(dispatch.subjects) else {
            return None;
        };
        let mut arms = Vec::with_capacity(dispatch.arms.len());
        for arm in dispatch.arms.iter() {
            let [pattern] = arm.patterns.as_ref() else {
                return None;
            };
            if !matches!(arm.guard, TransitionGuardNode::Always) {
                return None;
            }
            arms.push(DispatchArm {
                pattern: pattern.pattern,
                value: table.transition_target(arm.target).expression(),
                source_span: arm.source_span,
            });
        }
        return Some(DispatchSelection {
            leading_count: leading.len(),
            subject: Some(*subject),
            arms: arms.into_boxed_slice(),
        });
    }
    if statements.len() < 2 {
        return None;
    }
    let leading_count = statements.len() - 2;
    let binding = statements[leading_count];
    let completion = statements[leading_count + 1];
    let StatementNode::LocalData(handle) = table.statement(binding) else {
        return None;
    };
    let local = table.local_data(*handle);
    if local.is_mutable
        || local.role != language_core::LocalBindingRole::Value
        || !local.initial_value.is_valid()
    {
        return None;
    }
    let returned = match table.statement(completion) {
        StatementNode::Transition(handle) => {
            let transfer = table.transition(*handle);
            if !matches!(transfer.guard, TransitionGuardNode::Always)
                || !transfer.patterns.is_empty()
            {
                return None;
            }
            table.transition_target(transfer.target).expression()?
        }
        StatementNode::Expression(expression) => *expression,
        _ => return None,
    };
    let values = &syntax.expressions;
    let ExpressionNode::Name {
        members,
        application: None,
    } = values.expression(returned)
    else {
        return None;
    };
    let [name] = values.identifier_path_members(*members) else {
        return None;
    };
    if name.as_str(syntax) != local.name.as_str(syntax) {
        return None;
    }
    let ExpressionNode::Match(dispatch) = values.expression(local.initial_value) else {
        return None;
    };
    let mut selection = match_expression_selection(syntax, *dispatch)?;
    selection.leading_count = leading_count;
    Some(selection)
}

pub(super) fn find_variant_arm<'arms>(
    context: &SideTableContext<'_>,
    arms: &'arms [DispatchArm],
    expected_variant: (u32, u32),
) -> Option<&'arms DispatchArm> {
    arms.iter().find(|arm| {
        let head = match &arm.pattern {
            MatchPattern::Value(head) => *head,
            MatchPattern::Destructure(destructure) => destructure.head,
            _ => return false,
        };
        context
            .resolved
            .expression_symbol(context.dense_index, head)
            .and_then(|sym| context.resolved.variant_owner(sym))
            .is_some_and(|(owner, ordinal)| (owner.raw(), ordinal) == expected_variant)
    })
}

fn constructor_selection(
    syntax: &syntax_trees::SyntaxTrees,
    state: &State,
) -> Option<(ExpressionHandle, Box<[DispatchArm]>)> {
    let selection = terminal_dispatch_selection(syntax, syntax.items.statements(state.statements))?;
    if selection.leading_count != 0 {
        return None;
    }
    Some((selection.subject?, selection.arms))
}

pub(super) fn entry<'a>(
    syntax: &'a syntax_trees::SyntaxTrees,
    machine: &Machine,
) -> Option<&'a State> {
    let [handle] = syntax.items.state_handles(machine.states) else {
        return None;
    };
    Some(syntax.items.state(*handle))
}

pub(super) fn proof_facts(
    syntax: &syntax_trees::SyntaxTrees,
    machine: &Machine,
    state: &State,
) -> Option<Vec<(CapabilityContractKind, ExpressionHandle)>> {
    let mut facts = Vec::new();
    for contract in syntax
        .items
        .capability_contracts(machine.contracts)
        .iter()
        .chain(syntax.items.capability_contracts(state.contracts))
    {
        if !matches!(
            contract.kind,
            CapabilityContractKind::Requires | CapabilityContractKind::Ensures
        ) {
            return None;
        }
        for fact in syntax.items.proof_facts(contract.facts) {
            let ProofFact::Expression(expression) = fact else {
                return None;
            };
            facts.push((contract.kind.clone(), *expression));
        }
    }
    Some(facts)
}

impl Reader<'_, '_, '_> {
    pub(super) fn variant(&self, expression: ExpressionHandle) -> Option<(u32, u32)> {
        let symbol = self
            .context
            .resolved
            .expression_symbol(self.context.dense_index, expression)?;
        let (owner, ordinal) = self.context.resolved.variant_owner(symbol)?;
        Some((owner.raw(), ordinal))
    }

    pub(super) fn apply_definition(
        &mut self,
        symbol: u32,
        arguments: Vec<Value>,
        depth: u32,
    ) -> Option<Value> {
        let syntax = self.context.syntax;
        let (_, handle) = self
            .context
            .resolved
            .mathematical_definitions
            .iter()
            .find(|(candidate, _)| candidate.raw() == symbol)?;
        let definition = syntax.root_mathematical_definition(*handle);
        let syntax_trees::item::MathematicalDefinitionBody::Definition(body) = definition.body
        else {
            return None;
        };
        let parameters = syntax.items.mathematical_parameters(definition.parameters);
        if !definition.type_parameters.is_empty() || arguments.len() > parameters.len() {
            return None;
        }
        if arguments.len() < parameters.len() {
            return Some(Value::Partial { symbol, arguments });
        }
        // Reuse the kernel declaration already elaborated by `implications::append`
        // rather than re-interpreting the definition's syntax body downstream.
        let symbol_handle = SymbolHandle::from_parts(symbol, 1);
        if let Some(position) = self.signature.entries.iter().position(|entry| {
            matches!(
                &entry.kind,
                SignatureEntryKind::Function { machine, .. }
                    | SignatureEntryKind::Assumption {
                        declaration: machine
                    } if *machine == symbol_handle
            )
        }) {
            let mut operand_args = Vec::with_capacity(arguments.len());
            let mut all_terms = true;
            for argument in &arguments {
                match argument {
                    Value::Term(term) => operand_args.push(term.clone()),
                    Value::Input(_)
                    | Value::Family(_)
                    | Value::Partial { .. }
                    | Value::Case { .. }
                    | Value::CarrierFunction(_) => {
                        all_terms = false;
                        break;
                    }
                }
            }
            if all_terms && let Ok(declaration) = u32::try_from(position) {
                return Some(Value::Term(Operand::Apply(declaration, operand_args)));
            }
        }
        let locals = parameters
            .iter()
            .zip(arguments)
            .map(|(&parameter, value)| {
                (
                    syntax
                        .items
                        .mathematical_parameter(parameter)
                        .name
                        .as_str(syntax)
                        .to_owned(),
                    value,
                )
            })
            .collect::<Vec<_>>();
        self.proof_value(body, &locals, depth + 1)
    }

    pub(super) fn proof_value(
        &mut self,
        expression: ExpressionHandle,
        bindings: &[(String, Value)],
        depth: u32,
    ) -> Option<Value> {
        if depth >= 64 {
            return None;
        }
        let context = self.context;
        let syntax = context.syntax;
        match syntax.expressions.expression(expression) {
            ExpressionNode::Name { members, .. } => {
                if let Some((owner, ordinal)) = self.variant(expression) {
                    if owner != self.carrier.symbol {
                        return Some(Value::Case { owner, ordinal });
                    }
                    let case = ordinal as usize;
                    self.carrier.cases.get(case)?;
                    if self.carrier.shape.arity(case) != 0 {
                        return None;
                    }
                    return Some(Value::Term(Operand::Constructor(case, Vec::new())));
                }
                let [name] = syntax.expressions.identifier_path_members(*members) else {
                    return None;
                };
                bindings
                    .iter()
                    .rev()
                    .find(|(parameter, _)| parameter == name.as_str(syntax))
                    .map(|(_, value)| value.clone())
            }
            ExpressionNode::Member(member_handle) => {
                let member = syntax.expressions.member(*member_handle);
                if let ExpressionNode::SavedSubject(saved) =
                    syntax.expressions.expression(member.receiver)
                {
                    let subject = syntax.expressions.match_subject(saved.capture).subject;
                    if let Some(Value::Term(Operand::Constructor(case, fields))) =
                        self.proof_value(subject, bindings, depth + 1)
                    {
                        let index = self
                            .carrier
                            .case_fields(case)
                            .iter()
                            .position(|&field| field == member.member.as_str(syntax))?;
                        return Some(Value::Term(fields.get(index)?.clone()));
                    }
                    let field_name = member.member.as_str(syntax);
                    let field_key = saved_subject_field_key(field_name);
                    return bindings
                        .iter()
                        .rev()
                        .find(|(parameter, _)| *parameter == field_key)
                        .or_else(|| {
                            bindings
                                .iter()
                                .rev()
                                .find(|(parameter, _)| parameter == field_name)
                        })
                        .map(|(_, value)| value.clone());
                }
                let record_sym = context
                    .effective_expression_type(None, member.receiver)
                    .and_then(|ty| context.typed.type_pool.row(ty))
                    .filter(|row| {
                        matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                            && declare_record(context, self.carrier, self.signature, row.data_first)
                                .is_some()
                    })
                    .map(|row| row.data_first)
                    .or_else(|| {
                        let field_name = member.member.as_str(syntax);
                        let mut candidates =
                            context
                                .resolved
                                .data_declarations
                                .iter()
                                .filter_map(|&(_, sym)| {
                                    (record_carrier(context, sym.raw())
                                        == Some(self.carrier.symbol)
                                        && record_field_names(context, sym.raw())
                                            .is_some_and(|names| names.contains(&field_name)))
                                    .then_some(sym.raw())
                                });
                        let symbol = candidates.next()?;
                        candidates.next().is_none().then_some(symbol)
                    });
                if let Some(record_sym) = record_sym {
                    let field_names = record_field_names(context, record_sym)?;
                    let field_index = field_names
                        .iter()
                        .position(|&name| name == member.member.as_str(syntax))?;
                    let Value::Term(recv_op) =
                        self.proof_value(member.receiver, bindings, depth + 1)?
                    else {
                        return None;
                    };
                    return Some(Value::Term(Operand::Field(
                        std::sync::Arc::new(recv_op),
                        field_index,
                        field_names.len(),
                    )));
                }
                None
            }
            ExpressionNode::StructLiteral(literal_handle) => {
                let literal = syntax.expressions.struct_literal(*literal_handle);
                let symbol = context
                    .resolved
                    .expression_symbol(context.dense_index, expression)?;
                if let Some((owner, ordinal)) = context.resolved.variant_owner(symbol) {
                    if owner.raw() != self.carrier.symbol {
                        return None;
                    }
                    let case = ordinal as usize;
                    self.carrier.cases.get(case)?;
                    let fields = syntax.expressions.struct_fields(literal.fields);
                    if fields.len() != self.carrier.shape.arity(case) as usize {
                        return None;
                    }
                    let mut terms = Vec::new();
                    for &expected in self.carrier.case_fields(case) {
                        let field = fields
                            .iter()
                            .find(|field| field.name.as_str(syntax) == expected)?;
                        let Value::Term(term) =
                            self.proof_value(field.value, bindings, depth + 1)?
                        else {
                            return None;
                        };
                        terms.push(term);
                    }
                    return Some(Value::Term(Operand::Constructor(case, terms)));
                }
                if record_carrier(context, symbol.raw()) == Some(self.carrier.symbol) {
                    let record_declaration =
                        declare_record(context, self.carrier, self.signature, symbol.raw())?;
                    let field_names = record_field_names(context, symbol.raw())?;
                    let fields = syntax.expressions.struct_fields(literal.fields);
                    if fields.len() != field_names.len() {
                        return None;
                    }
                    let mut terms = Vec::with_capacity(field_names.len());
                    for &expected in &field_names {
                        let field = fields
                            .iter()
                            .find(|field| field.name.as_str(syntax) == expected)?;
                        let Value::Term(term) =
                            self.proof_value(field.value, bindings, depth + 1)?
                        else {
                            return None;
                        };
                        terms.push(term);
                    }
                    return Some(Value::Term(Operand::Record(record_declaration, terms)));
                }
                None
            }
            ExpressionNode::Call(call) => {
                // A partial definition closes over values in the caller's scope.
                // Only the completed application enters the definition's scope.
                let name = call_unqualified_name(syntax, call);
                let bound = bindings
                    .iter()
                    .rev()
                    .find(|(parameter, _)| parameter == name);
                let partial = if let Some((_, Value::Partial { symbol, arguments })) = bound {
                    Some((*symbol, arguments.clone()))
                } else {
                    call_target_machine_symbol(context, expression, call)
                        .filter(|symbol| {
                            context
                                .resolved
                                .mathematical_definitions
                                .iter()
                                .any(|(candidate, _)| candidate.raw() == *symbol)
                        })
                        .map(|symbol| (symbol, Vec::new()))
                };
                if let Some((symbol, mut arguments)) = partial {
                    for &argument in syntax.expressions.expression_handles(call.arguments) {
                        arguments.push(self.proof_value(argument, bindings, depth + 1)?);
                    }
                    return self.apply_definition(symbol, arguments, depth);
                }
                // Direct call to a lifted quotient operation (`Quotient::lift` / `Quotient::define`).
                if let Some(callee_sym) = call_target_machine_symbol(context, expression, call)
                    && let Some(item_h) = context.item_for_symbol(callee_sym)
                    && let Item::Machine(callee_machine) = syntax.items.item(item_h)
                    && quotient_lift_call(context, callee_machine).is_some()
                    && quotient_lift_recursive_carrier(context, callee_machine)
                        == Some(self.carrier.symbol)
                {
                    let mut operand_args = Vec::new();
                    for &argument in syntax.expressions.expression_handles(call.arguments) {
                        let Value::Term(term) = self.proof_value(argument, bindings, depth + 1)?
                        else {
                            return None;
                        };
                        operand_args.push(term);
                    }
                    let dummy_id = MachineId::new(1).expect("1 is nonzero");
                    let lifted_decl = ensure_lifted_quotient_function_for_carrier(
                        context,
                        self.carrier,
                        self.signature,
                        callee_machine,
                        callee_sym,
                        dummy_id,
                        &mut FuelContext::default(),
                    )
                    .ok()
                    .flatten()?;
                    return Some(Value::Term(Operand::Apply(lifted_decl, operand_args)));
                }
                // Direct call to an inherited trait operation override (e.g. `add(a, b)` -> `plus(a, b)`).
                if !call.receiver.is_valid()
                    && call.machine_arguments.is_empty()
                    && let Some((_, Value::CarrierFunction(op_sym))) = bound
                {
                    let op_sym = *op_sym;
                    let item_handle = context.item_for_symbol(op_sym)?;
                    let Item::Machine(op_machine) = syntax.items.item(item_handle) else {
                        return None;
                    };
                    let mut operand_args = Vec::new();
                    for &argument in syntax.expressions.expression_handles(call.arguments) {
                        let Value::Term(term) = self.proof_value(argument, bindings, depth + 1)?
                        else {
                            return None;
                        };
                        operand_args.push(term);
                    }
                    let decl = declare_carrier_function(
                        context,
                        self.carrier,
                        self.signature,
                        op_sym,
                        op_machine,
                        &mut Vec::new(),
                    )?;
                    if !self
                        .declared_functions
                        .iter()
                        .any(|&(sym, _)| sym == op_sym)
                    {
                        self.declared_functions.push((op_sym, decl));
                    }
                    return Some(Value::Term(Operand::Apply(decl, operand_args)));
                }
                // Direct call to a bound callable parameter (e.g. `Step(a)` in a generic proof).
                if !call.receiver.is_valid()
                    && call.machine_arguments.is_empty()
                    && let callee_name = call_unqualified_name(syntax, call)
                    && !callee_name.is_empty()
                    && let Some((_, Value::Term(Operand::Formal(slot)))) = bindings
                        .iter()
                        .rev()
                        .find(|(parameter, _)| parameter == callee_name)
                {
                    let mut operand_args = Vec::new();
                    for &argument in syntax.expressions.expression_handles(call.arguments) {
                        let Value::Term(term) = self.proof_value(argument, bindings, depth + 1)?
                        else {
                            return None;
                        };
                        operand_args.push(term);
                    }
                    return Some(Value::Term(Operand::ApplyVar(*slot, operand_args)));
                }
                let function = crate::side_table_lowering::contracts::resolved_inline_machine(
                    context,
                    None,
                    &[],
                    expression,
                    call,
                )?;
                let state = entry(syntax, function)?;
                let result_type =
                    type_decl_for_ref(context, self.carrier, self.signature, state.return_type)?;
                if !function.service_reaches.is_empty() || !function.invokes.is_empty() {
                    return None;
                }
                let mut arguments = Vec::new();
                for &argument in syntax.expressions.expression_handles(call.arguments) {
                    arguments.push(self.proof_value(argument, bindings, depth + 1)?);
                }
                let parameters = syntax.items.state_parameters(state.parameters);
                if let [Value::Family(slot), Value::Term(index)] = arguments.as_slice() {
                    if parameters.len() != 2
                        || !has_proof_signature(function)
                        || !function.contracts.is_empty()
                        || !state.contracts.is_empty()
                        || data_symbol(
                            context,
                            syntax.items.state_parameter(parameters[1]).type_reference,
                        ) != Some(self.carrier.symbol)
                    {
                        return None;
                    }
                    let span = function.name.source_span();
                    if self.applications.is_empty() {
                        self.applications
                            .push((span, Vec::new(), None, result_type));
                    }
                    if self.applications[0].0 != span || self.applications[0].2.is_some() {
                        return None;
                    }
                    return Some(Value::Term(Operand::ApplyVar(*slot, vec![index.clone()])));
                }
                if arguments.len() != parameters.len() {
                    return None;
                }
                // Collect any static callable arguments (e.g. `twice::<Step>(a)`).
                let static_call_arguments: Vec<Operand> = {
                    let static_args = if !call.machine_arguments.is_empty() {
                        &call.machine_arguments[..]
                    } else if call.callee.is_valid()
                        && let ExpressionNode::Name {
                            application: Some(app),
                            ..
                        } = syntax.expressions.expression(call.callee)
                    {
                        &app.arguments[..]
                    } else {
                        &[]
                    };
                    let mut resolved = Vec::with_capacity(static_args.len());
                    for arg in static_args {
                        let [ident] = &arg.path[..] else {
                            return None;
                        };
                        let name = ident.as_str(syntax);
                        let Some((_, Value::Term(operand))) =
                            bindings.iter().rev().find(|(param, _)| param == name)
                        else {
                            return None;
                        };
                        resolved.push(operand.clone());
                    }
                    resolved
                };
                if !static_call_arguments.is_empty()
                    && let Some(function_symbol) =
                        call_target_machine_symbol(context, expression, call)
                    && let Some(mut operand_args) = arguments
                        .iter()
                        .map(|value| match value {
                            Value::Term(operand) => Some(operand.clone()),
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()
                    && let Some(declaration) = declare_carrier_function(
                        context,
                        self.carrier,
                        self.signature,
                        function_symbol,
                        function,
                        &mut Vec::new(),
                    )
                {
                    let mut all_arguments = static_call_arguments;
                    all_arguments.append(&mut operand_args);
                    if !self
                        .declared_functions
                        .iter()
                        .any(|&(sym, _)| sym == function_symbol)
                    {
                        self.declared_functions.push((function_symbol, declaration));
                    }
                    return Some(Value::Term(Operand::Apply(declaration, all_arguments)));
                }
                let mut locals: Vec<_> = parameters
                    .iter()
                    .zip(&arguments)
                    .map(|(&handle, value)| {
                        (
                            syntax
                                .items
                                .state_parameter(handle)
                                .name
                                .as_str(syntax)
                                .to_owned(),
                            value.clone(),
                        )
                    })
                    .collect();
                if let Some(function_symbol) = call_target_machine_symbol(context, expression, call)
                    && let Some(operand_args) = arguments
                        .iter()
                        .map(|value| match value {
                            Value::Term(operand) => Some(operand.clone()),
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()
                    && let Some(declaration) = declare_carrier_function(
                        context,
                        self.carrier,
                        self.signature,
                        function_symbol,
                        function,
                        &mut Vec::new(),
                    )
                {
                    if !self
                        .declared_functions
                        .iter()
                        .any(|&(sym, _)| sym == function_symbol)
                    {
                        self.declared_functions.push((function_symbol, declaration));
                    }
                    return Some(Value::Term(Operand::Apply(declaration, operand_args)));
                }
                if self.inline_reduce
                    && !function.boundary
                    && let Some((dispatch_subject, dispatch_arms)) =
                        constructor_selection(syntax, state)
                    && let Some(subject) = self.proof_value(dispatch_subject, &locals, depth + 1)
                {
                    let selection = match &subject {
                        Value::Case { owner, ordinal } => Some(((*owner, *ordinal), &[][..])),
                        Value::Term(Operand::Constructor(case, fields)) => Some((
                            (self.carrier.symbol, u32::try_from(*case).ok()?),
                            fields.as_slice(),
                        )),
                        _ => None,
                    };
                    if let Some((selected, fields)) = selection {
                        for arm in dispatch_arms.iter() {
                            match &arm.pattern {
                                MatchPattern::Value(head)
                                    if self.variant(*head)? == selected && fields.is_empty() => {}
                                MatchPattern::Destructure(pattern)
                                    if self.variant(pattern.head)? == selected =>
                                {
                                    let captures = syntax.expressions.match_fields(pattern.fields);
                                    if pattern.guard.is_valid() || captures.len() != fields.len() {
                                        return None;
                                    }
                                    for (capture, field) in captures.iter().zip(fields) {
                                        let MatchFieldAction::Bind(name) = &capture.action else {
                                            return None;
                                        };
                                        locals.push((
                                            name.as_str(syntax).to_owned(),
                                            Value::Term(field.clone()),
                                        ));
                                    }
                                }
                                MatchPattern::Value(_)
                                | MatchPattern::Destructure(_)
                                | MatchPattern::Wildcard => continue,
                            }
                            return self.proof_value(arm.value?, &locals, depth + 1);
                        }
                        return None;
                    }
                }
                if self.inline_reduce
                    && !function.boundary
                    && has_proof_signature(function)
                    && function.contracts.is_empty()
                    && state.contracts.is_empty()
                    && let [statement] = syntax.items.statements(state.statements)
                    && let StatementNode::Transition(transfer_handle) =
                        syntax.statements.statement(*statement)
                    && let transfer = syntax.statements.transition(*transfer_handle)
                    && matches!(transfer.guard, TransitionGuardNode::Always)
                    && transfer.patterns.is_empty()
                    && let Some(body) = syntax
                        .statements
                        .transition_target(transfer.target)
                        .expression()
                    && let Some(value) = self.proof_value(body, &locals, depth + 1)
                {
                    return Some(value);
                }
                if self.inline_reduce
                    && !function.boundary
                    && has_proof_signature(function)
                    && function.contracts.is_empty()
                    && state.contracts.is_empty()
                    && let [statement] = syntax.items.statements(state.statements)
                    && let StatementNode::Dispatch(handle) = syntax.statements.statement(*statement)
                    && let dispatch = syntax.statements.dispatch(*handle)
                    && dispatch.subjects.is_empty()
                    && let [arm] = dispatch.arms.as_ref()
                    && matches!(arm.guard, TransitionGuardNode::Always)
                    && let Some(body) = syntax.statements.transition_target(arm.target).expression()
                {
                    return self.proof_value(body, &locals, depth + 1);
                }
                let span = function.name.source_span();
                if let Some((_, _, Some(slot), _)) = self
                    .applications
                    .iter()
                    .find(|(source, inputs, _, _)| *source == span && inputs == &arguments)
                {
                    return Some(Value::Term(Operand::Formal(*slot)));
                }
                let slot = self.binders.len();
                self.binders.push(function.name.as_str(syntax));
                self.applications
                    .push((span, arguments, Some(slot), result_type));
                Some(Value::Term(Operand::Formal(slot)))
            }
            ExpressionNode::Binary(binary) => {
                let op_symbol = operator_target_machine_symbol(context, expression)?;
                let item = context.item_for_symbol(op_symbol)?;
                let Item::Machine(function) = syntax.items.item(item) else {
                    return None;
                };
                let Value::Term(left) = self.proof_value(binary.left, bindings, depth + 1)? else {
                    return None;
                };
                let Value::Term(right) = self.proof_value(binary.right, bindings, depth + 1)?
                else {
                    return None;
                };
                let declaration = declare_carrier_function(
                    context,
                    self.carrier,
                    self.signature,
                    op_symbol,
                    function,
                    &mut Vec::new(),
                )?;
                if !self
                    .declared_functions
                    .iter()
                    .any(|&(sym, _)| sym == op_symbol)
                {
                    self.declared_functions.push((op_symbol, declaration));
                }
                Some(Value::Term(Operand::Apply(declaration, vec![left, right])))
            }
            ExpressionNode::Cast(cast_handle) => {
                let cast = syntax.expressions.cast(*cast_handle);
                let (quotient_sym, carrier_sym) =
                    quotient_recursive_carrier(context, cast.target_type)?;
                if carrier_sym != self.carrier.symbol {
                    return None;
                }
                let Value::Term(inner) = self.proof_value(cast.value, bindings, depth + 1)? else {
                    return None;
                };
                let dummy_id = MachineId::new(1).expect("1 is nonzero");
                let (quotient_decl, _) = ensure_quotient_declaration(
                    context,
                    self.carrier,
                    self.signature,
                    quotient_sym,
                    dummy_id,
                )
                .ok()?;
                Some(Value::Term(Operand::QuotientProject(
                    quotient_decl,
                    std::sync::Arc::new(inner),
                )))
            }
            _ => None,
        }
    }
}
