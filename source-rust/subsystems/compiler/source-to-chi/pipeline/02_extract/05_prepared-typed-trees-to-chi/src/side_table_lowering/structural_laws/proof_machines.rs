// Proof-law machine lowering, conformance licensing, case-body extraction, and premise laws.

use super::*;

pub(super) fn machine_conformance_keys(
    context: &SideTableContext<'_>,
    machine: &Machine,
    carrier_symbol: u32,
) -> Vec<ConformanceKey> {
    let syntax = context.syntax;
    let mut keys = Vec::new();
    for clause in syntax.items.satisfies_clauses(machine.satisfies) {
        let type_args = syntax
            .type_references
            .type_reference_handles(clause.arguments);
        if type_args.len() != 1 || data_symbol(context, type_args[0]) != Some(carrier_symbol) {
            continue;
        }
        let Some(trait_symbol) = context
            .resolved
            .satisfied_trait(clause.trait_name.source_span())
        else {
            continue;
        };
        keys.push(ConformanceKey {
            trait_symbol,
            carrier_symbol,
        });
    }
    keys
}

pub(super) fn collect_conformance_function_keys<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    active_keys: &[ConformanceKey],
    function_conformance_keys: &mut Vec<(u32, ConformanceKey)>,
) {
    let syntax = context.syntax;
    for &symbol in &context.resolved.satisfying_machines {
        let Some(candidate) = context
            .item_for_symbol(symbol.raw())
            .and_then(|handle| syntax.items.item(handle).as_machine())
        else {
            continue;
        };
        let keys = machine_conformance_keys(context, candidate, carrier.symbol);
        if !keys.iter().any(|key| active_keys.contains(key)) {
            continue;
        }
        if let Some(declaration) = declare_carrier_function(
            context,
            carrier,
            signature,
            symbol.raw(),
            candidate,
            &mut Vec::new(),
        ) {
            for key in keys {
                if active_keys.contains(&key)
                    && !function_conformance_keys
                        .iter()
                        .any(|(decl, existing)| *decl == declaration && *existing == key)
                {
                    function_conformance_keys.push((declaration, key));
                }
            }
        }
    }
}

pub(super) fn register_law_operand_licenses(
    signature: &mut MathematicalSignature,
    law_keys: &[ConformanceKey],
    function_conformance_keys: &[(u32, ConformanceKey)],
    position: u32,
    proposition: TermHandle,
) {
    if law_keys.is_empty() {
        return;
    }
    let Some((operation, op_law)) = operand_law(&signature.arena, proposition) else {
        return;
    };
    let over = match op_law {
        OperandLaw::Distributes { over, .. } => Some(over),
        OperandLaw::Commutes | OperandLaw::Associates { .. } => None,
    };
    let licensed = law_keys.iter().any(|law_key| {
        let op_ok = function_conformance_keys
            .iter()
            .any(|(decl, key)| *decl == operation && key == law_key);
        let over_ok = if let Some(inner) = over {
            function_conformance_keys
                .iter()
                .any(|(decl, key)| *decl == inner && key == law_key)
        } else {
            true
        };
        op_ok && over_ok
    });
    if licensed
        && !signature
            .licenses
            .iter()
            .any(|existing| existing.statement == position)
    {
        signature.licenses.push(OperandLicense {
            operation,
            statement: position,
            law: op_law,
        });
        signature.licenses.sort_by_key(|license| license.statement);
    }
}

pub(super) fn ensure_conformance_licenses<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    declared_functions: &[(u32, u32)],
    in_progress: &mut Vec<u32>,
) -> Vec<(u32, ConformanceKey)> {
    let syntax = context.syntax;
    let mut active_keys: Vec<ConformanceKey> = Vec::new();
    let mut function_conformance_keys: Vec<(u32, ConformanceKey)> = Vec::new();

    for &(function_symbol, declaration) in declared_functions {
        let Some(item_handle) = context.item_for_symbol(function_symbol) else {
            continue;
        };
        let Item::Machine(function_machine) = syntax.items.item(item_handle) else {
            continue;
        };
        for key in machine_conformance_keys(context, function_machine, carrier.symbol) {
            if !active_keys.contains(&key) {
                active_keys.push(key.clone());
            }
            function_conformance_keys.push((declaration, key));
        }
    }
    if active_keys.is_empty() {
        return function_conformance_keys;
    }

    // Collect all operations in the same conformance(s) so `Distributes { over, .. }`
    // can also verify that `over` satisfies the same conformance.
    collect_conformance_function_keys(
        context,
        carrier,
        signature,
        &active_keys,
        &mut function_conformance_keys,
    );

    // Lower every law machine satisfying those conformances in two tiers:
    // pass 0 lowers laws with <= 2 parameters or single-operation laws
    // (commutativity / associativity / identities), and pass 1 lowers
    // multi-operation laws (distributivity) — skipping pass 1 when any caller
    // in `in_progress` is itself a pass-0 law so `add_comm` / `add_assoc` are
    // licensed before `mul_distributes`.
    let caller_is_base_law = in_progress.iter().any(|&caller_sym| {
        context
            .item_for_symbol(caller_sym)
            .and_then(|item_handle| match syntax.items.item(item_handle) {
                Item::Machine(machine) => Some(machine),
                _ => None,
            })
            .is_some_and(|machine| {
                let Some(st) = entry(syntax, machine) else {
                    return false;
                };
                let name = machine.name.as_str(syntax);
                !name.contains("distribut")
                    && syntax.items.state_parameters(st.parameters).len() <= 3
            })
    });
    let max_pass = if caller_is_base_law { 1 } else { 2 };
    for pass in 0..max_pass {
        for &symbol in &context.resolved.satisfying_machines {
            let Some(law_machine) = context
                .item_for_symbol(symbol.raw())
                .and_then(|handle| syntax.items.item(handle).as_machine())
            else {
                continue;
            };
            let keys = machine_conformance_keys(context, law_machine, carrier.symbol);
            if !keys.iter().any(|key| active_keys.contains(key)) {
                continue;
            }
            let is_distributes = law_machine.name.as_str(syntax).contains("distribut");
            if (pass == 0 && is_distributes) || (pass == 1 && !is_distributes) {
                continue;
            }
            let Some(state) = entry(syntax, law_machine) else {
                continue;
            };
            let Some(facts) = proof_facts(syntax, law_machine, state) else {
                continue;
            };
            if !facts
                .iter()
                .any(|(kind, _)| *kind == CapabilityContractKind::Ensures)
            {
                continue;
            }
            let _ = lower_proof_law_machine(
                context,
                carrier,
                signature,
                symbol.raw(),
                law_machine,
                &function_conformance_keys,
                in_progress,
            );
        }
    }
    signature.licenses.sort_by_key(|license| license.statement);
    function_conformance_keys
}

pub(super) fn lower_proof_law_machine<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    law_symbol: u32,
    machine: &'syntax Machine,
    function_conformance_keys: &[(u32, ConformanceKey)],
    in_progress: &mut Vec<u32>,
) -> Option<u32> {
    if let Some(existing) = find_existing_law_statement(signature, law_symbol) {
        let law_keys = machine_conformance_keys(context, machine, carrier.symbol);
        if !law_keys.is_empty() {
            let mut effective_keys = function_conformance_keys.to_vec();
            let missing_keys: Vec<ConformanceKey> = law_keys
                .iter()
                .filter(|key| !effective_keys.iter().any(|(_, existing)| existing == *key))
                .cloned()
                .collect();
            if !missing_keys.is_empty() {
                collect_conformance_function_keys(
                    context,
                    carrier,
                    signature,
                    &missing_keys,
                    &mut effective_keys,
                );
            }
            let handle = SymbolHandle::from_parts(law_symbol, 1);
            let existing_statements: Vec<(u32, TermHandle)> = signature
                .laws
                .iter()
                .filter(|law| law.machine == handle)
                .filter_map(|law| {
                    signature
                        .declarations
                        .get(law.statement as usize)
                        .map(|decl| (law.statement, decl.ty))
                })
                .collect();
            for (position, proposition) in existing_statements {
                register_law_operand_licenses(
                    signature,
                    &law_keys,
                    &effective_keys,
                    position,
                    proposition,
                );
            }
        }
        return Some(existing);
    }
    if in_progress.contains(&law_symbol) || !machine.type_parameters.is_empty() || machine.boundary
    {
        return None;
    }
    let syntax = context.syntax;
    let state = entry(syntax, machine)?;
    let facts = proof_facts(syntax, machine, state)?;
    if !facts
        .iter()
        .any(|(kind, _)| *kind == CapabilityContractKind::Ensures)
    {
        return None;
    }
    let parameters: Vec<_> = syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .map(|&handle| syntax.items.state_parameter(handle))
        .collect();
    if !parameters
        .iter()
        .all(|parameter| data_symbol(context, parameter.type_reference) == Some(carrier.symbol))
    {
        return None;
    }

    in_progress.push(law_symbol);

    let mut binders = Vec::with_capacity(parameters.len());
    let mut bindings = Vec::with_capacity(parameters.len());
    for &parameter in &parameters {
        let slot = binders.len();
        let parameter_name = parameter.name.as_str(syntax);
        binders.push(parameter_name);
        bindings.push((
            parameter_name.to_owned(),
            Value::Term(Operand::Formal(slot)),
        ));
    }

    let mut premises = Vec::new();
    let mut conclusions = Vec::new();
    let mut reader = Reader {
        context,
        carrier,
        signature,
        binders,
        applications: Vec::new(),
        declared_functions: Vec::new(),
        inline_reduce: true,
    };
    for &(ref kind, expression) in &facts {
        let (left_expression, right_expression) = match syntax.expressions.expression(expression) {
            ExpressionNode::Call(call)
                if crate::side_table_lowering::contracts::is_identity(
                    context, expression, call,
                ) =>
            {
                let [left, right] = syntax.expressions.expression_handles(call.arguments) else {
                    in_progress.pop();
                    return None;
                };
                (*left, *right)
            }
            ExpressionNode::Binary(comparison) if comparison.operator == BinaryOperator::Equal => {
                (comparison.left, comparison.right)
            }
            _ => {
                in_progress.pop();
                return None;
            }
        };
        let Some(Value::Term(left)) = reader.proof_value(left_expression, &bindings, 0) else {
            in_progress.pop();
            return None;
        };
        let Some(Value::Term(right)) = reader.proof_value(right_expression, &bindings, 0) else {
            in_progress.pop();
            return None;
        };
        if *kind == CapabilityContractKind::Ensures {
            conclusions.push(((left, right), expression));
        } else {
            premises.push((left, right));
        }
    }
    if !reader.applications.is_empty() {
        in_progress.pop();
        return None;
    }
    let count = reader.binders.len();
    let formal_names: Vec<String> = reader.binders.into_iter().map(str::to_owned).collect();
    let declared_functions = reader.declared_functions;
    let law_keys = machine_conformance_keys(context, machine, carrier.symbol);
    let mut effective_conformance_keys = function_conformance_keys.to_vec();
    let mut needed_keys: Vec<ConformanceKey> = law_keys.clone();
    for &(function_symbol, _) in &declared_functions {
        let Some(item_handle) = context.item_for_symbol(function_symbol) else {
            continue;
        };
        let Item::Machine(function_machine) = syntax.items.item(item_handle) else {
            continue;
        };
        for key in machine_conformance_keys(context, function_machine, carrier.symbol) {
            if !needed_keys.contains(&key) {
                needed_keys.push(key);
            }
        }
    }
    let missing_keys: Vec<ConformanceKey> = needed_keys
        .into_iter()
        .filter(|key| {
            !effective_conformance_keys
                .iter()
                .any(|(_, existing)| existing == key)
        })
        .collect();
    if !missing_keys.is_empty() {
        let machine_name = machine.name.as_str(syntax);
        let is_base_conformance_law = !law_keys.is_empty()
            && !machine_name.contains("distribut")
            && !machine_name.contains("mul_assoc");
        if is_base_conformance_law {
            collect_conformance_function_keys(
                context,
                carrier,
                signature,
                &missing_keys,
                &mut effective_conformance_keys,
            );
        } else {
            let ensured = ensure_conformance_licenses(
                context,
                carrier,
                signature,
                &declared_functions,
                in_progress,
            );
            for (decl, key) in ensured {
                if !effective_conformance_keys
                    .iter()
                    .any(|(existing_decl, existing_key)| {
                        *existing_decl == decl && *existing_key == key
                    })
                {
                    effective_conformance_keys.push((decl, key));
                }
            }
            let remaining_keys: Vec<ConformanceKey> = law_keys
                .iter()
                .filter(|key| {
                    !effective_conformance_keys
                        .iter()
                        .any(|(_, existing)| existing == *key)
                })
                .cloned()
                .collect();
            if !remaining_keys.is_empty() {
                collect_conformance_function_keys(
                    context,
                    carrier,
                    signature,
                    &remaining_keys,
                    &mut effective_conformance_keys,
                );
            }
        }
    }

    let proof = match lower_law_proof(
        FuelLoweringEnv { context, carrier },
        signature,
        FuelMachineTarget {
            symbol: law_symbol,
            machine,
            state,
            parameters: &parameters,
            formals_count: count,
        },
        &effective_conformance_keys,
        in_progress,
        &mut FuelContext::default(),
    ) {
        Some(proof) => proof,
        None => {
            in_progress.pop();
            return None;
        }
    };

    let carrier_type = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    let formals = vec![carrier_type; count];
    let premise_terms: Vec<_> = premises
        .iter()
        .map(|fact| carrier.equation(signature, fact, count))
        .collect();
    let mut first_statement = None;
    for (clause_index, (equation, expr_handle)) in conclusions.iter().enumerate() {
        let goal = carrier.equation(signature, equation, count);
        let proposition = statement(signature, &formals, &premise_terms, goal);
        let position = signature.declarations.len() as u32;
        if first_statement.is_none() {
            first_statement = Some(position);
        }
        let law_index = signature.laws.len() as u32;
        let name: Box<str> = Box::from(machine.name.as_str(syntax));
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Statement { law: law_index },
            name: name.clone(),
        });
        signature
            .declarations
            .push(Declaration::assumption(0, proposition));
        signature.laws.push(Law {
            machine: SymbolHandle::from_parts(law_symbol, 1),
            clause: clause_index as u32,
            statement: position,
            formals: formals.clone(),
            premises: premise_terms.clone(),
            goal,
            declared: None,
            proof: proof.clone(),
            formal_names: formal_names
                .iter()
                .map(|name| Box::from(name.as_str()))
                .collect(),
            machine_name: name,
            text: render_expr_text(syntax, *expr_handle).into_boxed_str(),
            source: Some(machine.name.source_span()),
        });
        register_law_operand_licenses(
            signature,
            &law_keys,
            &effective_conformance_keys,
            position,
            proposition,
        );
    }
    in_progress.pop();
    first_statement
}

pub(super) fn lower_law_proof<'syntax>(
    env: FuelLoweringEnv<'_, 'syntax>,
    signature: &mut MathematicalSignature,
    target: FuelMachineTarget<'_, 'syntax>,
    function_conformance_keys: &[(u32, ConformanceKey)],
    in_progress: &mut Vec<u32>,
    fuel_ctx: &mut FuelContext,
) -> Option<LawProof> {
    let FuelLoweringEnv { context, carrier } = env;
    let FuelMachineTarget {
        symbol: law_symbol,
        machine,
        state,
        parameters,
        formals_count,
    } = target;
    let syntax = context.syntax;
    let statements = syntax.items.statements(state.statements);
    let base_bindings: Vec<(String, Value)> = parameters
        .iter()
        .enumerate()
        .map(|(index, parameter)| {
            (
                parameter.name.as_str(syntax).to_owned(),
                Value::Term(Operand::Formal(index)),
            )
        })
        .collect();

    if let Some(selection) = terminal_dispatch_selection(syntax, statements)
        && let Some(subject_expr) = selection.subject
        && let ExpressionNode::Name { members, .. } = syntax.expressions.expression(subject_expr)
        && let [subject_ident] = syntax.expressions.identifier_path_members(*members)
        && let Some(subject_index) = parameters
            .iter()
            .position(|parameter| parameter.name.as_str(syntax) == subject_ident.as_str(syntax))
    {
        let mut cases = Vec::with_capacity(carrier.shape.cases());
        for case_index in 0..carrier.shape.cases() {
            let expected_variant = (carrier.symbol, u32::try_from(case_index).ok()?);
            let arm = find_variant_arm(context, &selection.arms, expected_variant)?;
            let arity = carrier.shape.arity(case_index) as usize;
            let mut arm_bindings = base_bindings.clone();
            let mut field_names = vec![String::new(); arity];
            if let MatchPattern::Destructure(destructure) = &arm.pattern {
                let case_field_names = carrier.case_fields(case_index);
                for (position, field_pattern) in syntax
                    .expressions
                    .match_fields(destructure.fields)
                    .iter()
                    .enumerate()
                {
                    let field_name = field_pattern.member.as_str(syntax);
                    let field_index = if field_name.is_empty() {
                        (position < case_field_names.len()).then_some(position)?
                    } else {
                        case_field_names
                            .iter()
                            .position(|&expected| expected == field_name)?
                    };
                    let MatchFieldAction::Bind(ident) = &field_pattern.action else {
                        continue;
                    };
                    let bound_name = ident.as_str(syntax).to_owned();
                    field_names[field_index] = bound_name.clone();
                    arm_bindings.push((
                        saved_subject_field_key(case_field_names[field_index]),
                        Value::Term(Operand::CaseField(field_index)),
                    ));
                    arm_bindings.push((bound_name, Value::Term(Operand::CaseField(field_index))));
                }
            }
            let mut citations = Vec::new();
            let mut split = None;
            let case_source = Some(arm.source_span);
            if let Some(target_expr) = arm.value
                && !collect_case_body_from_expr(
                    context,
                    carrier,
                    signature,
                    law_symbol,
                    machine,
                    target_expr,
                    &arm_bindings,
                    formals_count,
                    arity,
                    Some((subject_index, arity)),
                    function_conformance_keys,
                    in_progress,
                    &mut citations,
                    &mut split,
                    fuel_ctx,
                )
            {
                return None;
            }
            cases.push(LawCase {
                citations,
                field_names: field_names
                    .into_iter()
                    .map(String::into_boxed_str)
                    .collect(),
                source: case_source,
                split,
            });
        }
        return Some(LawProof::Cases {
            formal: subject_index as u32,
            data: carrier.data,
            cases,
            mutual: Vec::new(),
        });
    }

    let mut local_bindings = base_bindings;
    let mut citations = Vec::new();
    let mut split = None;
    if !collect_case_body_from_statements(
        context,
        carrier,
        signature,
        law_symbol,
        machine,
        statements,
        &mut local_bindings,
        formals_count,
        0,
        None,
        function_conformance_keys,
        in_progress,
        &mut citations,
        &mut split,
        fuel_ctx,
    ) {
        return None;
    }
    Some(LawProof::Direct(LawCase {
        citations,
        field_names: Vec::new(),
        source: Some(machine.name.source_span()),
        split,
    }))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_case_body_from_statements<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    law_symbol: u32,
    enclosing_machine: &'syntax Machine,
    statements: &[syntax_trees::statement::StatementHandle],
    bindings: &mut Vec<(String, Value)>,
    formals_count: usize,
    extra_fields: usize,
    induction_subject: Option<(usize, usize)>,
    function_conformance_keys: &[(u32, ConformanceKey)],
    in_progress: &mut Vec<u32>,
    citations: &mut Vec<Citation>,
    split_out: &mut Option<LawSplit>,
    fuel_ctx: &mut FuelContext,
) -> bool {
    let syntax = context.syntax;
    let terminal_dispatch = terminal_dispatch_selection(syntax, statements);
    let prefix = match &terminal_dispatch {
        Some(selection) => &statements[..selection.leading_count],
        None => statements,
    };
    for &stmt_handle in prefix {
        if let StatementNode::LocalData(local_handle) = syntax.statements.statement(stmt_handle)
            && let local = syntax.statements.local_data(*local_handle)
            && local.initial_value.is_valid()
        {
            let mut reader = Reader {
                context,
                carrier,
                signature,
                binders: Vec::new(),
                applications: Vec::new(),
                declared_functions: Vec::new(),
                inline_reduce: true,
            };
            if let Some(initial_value) = reader.proof_value(local.initial_value, bindings, 0) {
                bindings.push((local.name.as_str(syntax).to_owned(), initial_value));
            }
            continue;
        }
        if !collect_case_body_from_statement(
            context,
            carrier,
            signature,
            law_symbol,
            enclosing_machine,
            stmt_handle,
            bindings,
            formals_count,
            extra_fields,
            induction_subject,
            function_conformance_keys,
            in_progress,
            citations,
            split_out,
            fuel_ctx,
        ) {
            return false;
        }
    }
    if let Some(selection) = terminal_dispatch {
        return collect_dispatch_selection_body(
            context,
            carrier,
            signature,
            law_symbol,
            enclosing_machine,
            &selection,
            bindings,
            formals_count,
            extra_fields,
            induction_subject,
            function_conformance_keys,
            in_progress,
            citations,
            split_out,
            fuel_ctx,
        );
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn collect_dispatch_selection_body<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    law_symbol: u32,
    enclosing_machine: &'syntax Machine,
    selection: &DispatchSelection,
    bindings: &[(String, Value)],
    formals_count: usize,
    extra_fields: usize,
    induction_subject: Option<(usize, usize)>,
    function_conformance_keys: &[(u32, ConformanceKey)],
    in_progress: &mut Vec<u32>,
    citations: &mut Vec<Citation>,
    split_out: &mut Option<LawSplit>,
    fuel_ctx: &mut FuelContext,
) -> bool {
    let syntax = context.syntax;
    let Some(subject_expr) = selection.subject else {
        if let [arm] = selection.arms.as_ref()
            && let Some(expr) = arm.value
        {
            return collect_case_body_from_expr(
                context,
                carrier,
                signature,
                law_symbol,
                enclosing_machine,
                expr,
                bindings,
                formals_count,
                extra_fields,
                induction_subject,
                function_conformance_keys,
                in_progress,
                citations,
                split_out,
                fuel_ctx,
            );
        }
        return true;
    };
    let mut reader = Reader {
        context,
        carrier,
        signature,
        binders: Vec::new(),
        applications: Vec::new(),
        declared_functions: Vec::new(),
        inline_reduce: true,
    };
    let subject_val = reader.proof_value(subject_expr, bindings, 0);
    drop(reader);
    let subject = match subject_val {
        Some(Value::Term(Operand::Formal(slot))) => Some(SplitSubject::Name(slot as u32)),
        Some(Value::Term(Operand::CaseField(field_index))) => {
            Some(SplitSubject::Name((formals_count + field_index) as u32))
        }
        Some(Value::Term(operand)) => Some(SplitSubject::Value(carrier.term_with_extra(
            signature,
            &operand,
            formals_count,
            extra_fields,
        ))),
        _ => None,
    };
    if let Some(subject) = subject {
        let mut nested_cases = Vec::with_capacity(carrier.shape.cases());
        let mut all_arms_ok = true;
        for case_index in 0..carrier.shape.cases() {
            let Some(expected_ordinal) = u32::try_from(case_index).ok() else {
                all_arms_ok = false;
                break;
            };
            let expected_variant = (carrier.symbol, expected_ordinal);
            let Some(arm) = find_variant_arm(context, &selection.arms, expected_variant) else {
                all_arms_ok = false;
                break;
            };
            let arity = carrier.shape.arity(case_index) as usize;
            let mut arm_bindings = bindings.to_vec();
            let mut field_names = vec![String::new(); arity];
            if let MatchPattern::Destructure(destructure) = &arm.pattern {
                let case_field_names = carrier.case_fields(case_index);
                for (position, field_pattern) in syntax
                    .expressions
                    .match_fields(destructure.fields)
                    .iter()
                    .enumerate()
                {
                    let field_name = field_pattern.member.as_str(syntax);
                    let Some(field_idx) = (if field_name.is_empty() {
                        (position < case_field_names.len()).then_some(position)
                    } else {
                        case_field_names
                            .iter()
                            .position(|&expected| expected == field_name)
                    }) else {
                        all_arms_ok = false;
                        break;
                    };
                    let MatchFieldAction::Bind(ident) = &field_pattern.action else {
                        continue;
                    };
                    let bound_name = ident.as_str(syntax).to_owned();
                    field_names[field_idx] = bound_name.clone();
                    arm_bindings.push((
                        saved_subject_field_key(case_field_names[field_idx]),
                        Value::Term(Operand::CaseField(extra_fields + field_idx)),
                    ));
                    arm_bindings.push((
                        bound_name,
                        Value::Term(Operand::CaseField(extra_fields + field_idx)),
                    ));
                }
            }
            if !all_arms_ok {
                break;
            }
            let mut arm_citations = Vec::new();
            let mut arm_split = None;
            let arm_source = Some(arm.source_span);
            if let Some(target_expr) = arm.value
                && !collect_case_body_from_expr(
                    context,
                    carrier,
                    signature,
                    law_symbol,
                    enclosing_machine,
                    target_expr,
                    &arm_bindings,
                    formals_count,
                    extra_fields + arity,
                    induction_subject,
                    function_conformance_keys,
                    in_progress,
                    &mut arm_citations,
                    &mut arm_split,
                    fuel_ctx,
                )
            {
                return false;
            }
            nested_cases.push(LawCase {
                citations: arm_citations,
                field_names: field_names
                    .into_iter()
                    .map(String::into_boxed_str)
                    .collect(),
                source: arm_source,
                split: arm_split,
            });
        }
        if all_arms_ok {
            *split_out = Some(LawSplit {
                subject,
                data: carrier.data,
                cases: nested_cases,
            });
        }
    }
    true
}

pub(super) fn collect_case_body_from_statement<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    law_symbol: u32,
    enclosing_machine: &'syntax Machine,
    statement_handle: syntax_trees::statement::StatementHandle,
    bindings: &[(String, Value)],
    formals_count: usize,
    extra_fields: usize,
    induction_subject: Option<(usize, usize)>,
    function_conformance_keys: &[(u32, ConformanceKey)],
    in_progress: &mut Vec<u32>,
    citations: &mut Vec<Citation>,
    split_out: &mut Option<LawSplit>,
    fuel_ctx: &mut FuelContext,
) -> bool {
    let syntax = context.syntax;
    match syntax.statements.statement(statement_handle) {
        StatementNode::Call(call_stmt) => collect_case_body_from_expr(
            context,
            carrier,
            signature,
            law_symbol,
            enclosing_machine,
            call_stmt.expression,
            bindings,
            formals_count,
            extra_fields,
            induction_subject,
            function_conformance_keys,
            in_progress,
            citations,
            split_out,
            fuel_ctx,
        ),
        StatementNode::Assignment(assign) => collect_case_body_from_expr(
            context,
            carrier,
            signature,
            law_symbol,
            enclosing_machine,
            assign.value,
            bindings,
            formals_count,
            extra_fields,
            induction_subject,
            function_conformance_keys,
            in_progress,
            citations,
            split_out,
            fuel_ctx,
        ),
        StatementNode::ProofOutputBindingStatement(binding_stmt) => collect_case_body_from_expr(
            context,
            carrier,
            signature,
            law_symbol,
            enclosing_machine,
            binding_stmt.call,
            bindings,
            formals_count,
            extra_fields,
            induction_subject,
            function_conformance_keys,
            in_progress,
            citations,
            split_out,
            fuel_ctx,
        ),
        StatementNode::Expression(expr) => collect_case_body_from_expr(
            context,
            carrier,
            signature,
            law_symbol,
            enclosing_machine,
            *expr,
            bindings,
            formals_count,
            extra_fields,
            induction_subject,
            function_conformance_keys,
            in_progress,
            citations,
            split_out,
            fuel_ctx,
        ),
        StatementNode::Transition(transfer_handle) => {
            let transfer = syntax.statements.transition(*transfer_handle);
            if let Some(expr) = syntax
                .statements
                .transition_target(transfer.target)
                .expression()
            {
                return collect_case_body_from_expr(
                    context,
                    carrier,
                    signature,
                    law_symbol,
                    enclosing_machine,
                    expr,
                    bindings,
                    formals_count,
                    extra_fields,
                    induction_subject,
                    function_conformance_keys,
                    in_progress,
                    citations,
                    split_out,
                    fuel_ctx,
                );
            }
            true
        }
        StatementNode::Dispatch(_) => {
            if let Some(selection) = terminal_dispatch_selection(syntax, &[statement_handle]) {
                return collect_dispatch_selection_body(
                    context,
                    carrier,
                    signature,
                    law_symbol,
                    enclosing_machine,
                    &selection,
                    bindings,
                    formals_count,
                    extra_fields,
                    induction_subject,
                    function_conformance_keys,
                    in_progress,
                    citations,
                    split_out,
                    fuel_ctx,
                );
            }
            true
        }
        StatementNode::Assembly(_)
        | StatementNode::RootBinding(_)
        | StatementNode::AssemblyFact(_)
        | StatementNode::LocalData(_)
        | StatementNode::AuthoredAssembly(_) => true,
    }
}

pub(super) fn collect_case_body_from_expr<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    law_symbol: u32,
    enclosing_machine: &'syntax Machine,
    expression_handle: ExpressionHandle,
    bindings: &[(String, Value)],
    formals_count: usize,
    extra_fields: usize,
    induction_subject: Option<(usize, usize)>,
    function_conformance_keys: &[(u32, ConformanceKey)],
    in_progress: &mut Vec<u32>,
    citations: &mut Vec<Citation>,
    split_out: &mut Option<LawSplit>,
    fuel_ctx: &mut FuelContext,
) -> bool {
    let syntax = context.syntax;
    match syntax.expressions.expression(expression_handle) {
        ExpressionNode::StructLiteral(literal_handle) => {
            let literal = syntax.expressions.struct_literal(*literal_handle);
            for field in syntax.expressions.struct_fields(literal.fields) {
                if !collect_case_body_from_expr(
                    context,
                    carrier,
                    signature,
                    law_symbol,
                    enclosing_machine,
                    field.value,
                    bindings,
                    formals_count,
                    extra_fields,
                    induction_subject,
                    function_conformance_keys,
                    in_progress,
                    citations,
                    split_out,
                    fuel_ctx,
                ) {
                    return false;
                }
            }
            true
        }
        ExpressionNode::Call(call) => {
            let argument_handles = syntax.expressions.expression_handles(call.arguments);
            // Check if this calls a nested helper state machine inside `enclosing_machine`
            // (e.g. `comm_base(b)`, `comm_step(prev, b)`, `after_a(pred, b, c)`).
            let callee_name = if !call.target.as_str(syntax).is_empty() {
                call.target.as_str(syntax)
            } else if call.callee.is_valid()
                && let ExpressionNode::Name { members, .. } =
                    syntax.expressions.expression(call.callee)
                && let [ident] = syntax.expressions.identifier_path_members(*members)
            {
                ident.as_str(syntax)
            } else {
                ""
            };
            if !callee_name.is_empty()
                && let Some(nested) = enclosing_machine
                    .nested_machines
                    .handles()
                    .filter_map(|item_handle| match syntax.items.item(item_handle) {
                        Item::Machine(nested_machine) => Some(nested_machine),
                        _ => None,
                    })
                    .find(|nested| nested.name.as_str(syntax) == callee_name)
                && let Some(nested_state) = entry(syntax, nested)
            {
                let nested_parameters: Vec<_> = syntax
                    .items
                    .state_parameters(nested_state.parameters)
                    .iter()
                    .map(|&param_handle| syntax.items.state_parameter(param_handle))
                    .collect();
                if nested_parameters.len() == argument_handles.len() {
                    let mut nested_bindings = Vec::with_capacity(nested_parameters.len());
                    let mut reader = Reader {
                        context,
                        carrier,
                        signature,
                        binders: Vec::new(),
                        applications: Vec::new(),
                        declared_functions: Vec::new(),
                        inline_reduce: true,
                    };
                    let mut all_ok = true;
                    for (&param, &arg_expr) in nested_parameters.iter().zip(argument_handles.iter())
                    {
                        if let Some(arg_value) = reader.proof_value(arg_expr, bindings, 0) {
                            nested_bindings.push((param.name.as_str(syntax).to_owned(), arg_value));
                        } else {
                            all_ok = false;
                            break;
                        }
                    }
                    drop(reader);
                    if all_ok {
                        return collect_case_body_from_statements(
                            context,
                            carrier,
                            signature,
                            law_symbol,
                            enclosing_machine,
                            syntax.items.statements(nested_state.statements),
                            &mut nested_bindings,
                            formals_count,
                            extra_fields,
                            induction_subject,
                            function_conformance_keys,
                            in_progress,
                            citations,
                            split_out,
                            fuel_ctx,
                        );
                    }
                }
            }

            let target_symbol_opt = call_target_machine_symbol(context, expression_handle, call);
            let mut reader = Reader {
                context,
                carrier,
                signature,
                binders: Vec::new(),
                applications: Vec::new(),
                declared_functions: Vec::new(),
                inline_reduce: true,
            };
            let mut argument_operands = Vec::with_capacity(argument_handles.len());
            for &arg_handle in argument_handles {
                let Some(Value::Term(operand)) = reader.proof_value(arg_handle, bindings, 0) else {
                    return true;
                };
                argument_operands.push(operand);
            }
            drop(reader);

            let is_self_law_call = target_symbol_opt == Some(law_symbol)
                || crate::side_table_lowering::contracts::resolved_inline_machine(
                    context,
                    None,
                    &[],
                    expression_handle,
                    call,
                )
                .is_some_and(|callee| {
                    callee.name.source_span() == enclosing_machine.name.source_span()
                })
                || (!call.receiver.is_valid()
                    && call_unqualified_name(syntax, call)
                        == enclosing_machine.name.as_str(syntax));
            if is_self_law_call && let Some(mode) = fuel_ctx.unfolding {
                let argument_terms: Vec<TermHandle> = argument_operands
                    .iter()
                    .map(|operand| {
                        carrier.term_with_extra(signature, operand, formals_count, extra_fields)
                    })
                    .collect();
                match mode {
                    UnfoldingMode::FuelLaw { machine_symbol } if machine_symbol == law_symbol => {
                        citations.push(Citation {
                            evidence: Evidence::Fuel,
                            arguments: argument_terms,
                            descent: None,
                        });
                        return true;
                    }
                    UnfoldingMode::Equation {
                        machine_symbol,
                        measure,
                        bound,
                        exhausted,
                        step,
                        successor,
                    } if machine_symbol == law_symbol => {
                        if let Some(&next) = argument_terms.get(measure) {
                            if !successor {
                                citations.push(Citation {
                                    evidence: Evidence::Statement(exhausted),
                                    arguments: vec![next],
                                    descent: None,
                                });
                            } else if extra_fields >= 2 {
                                let rest = signature
                                    .arena
                                    .insert(Term::Variable((extra_fields - 1) as u32));
                                citations.push(Citation {
                                    evidence: Evidence::Statement(step),
                                    arguments: vec![next, rest],
                                    descent: None,
                                });
                                let mut bound_arguments = vec![rest];
                                bound_arguments.extend(argument_terms);
                                citations.push(Citation {
                                    evidence: Evidence::Statement(bound),
                                    arguments: bound_arguments,
                                    descent: None,
                                });
                            }
                            return true;
                        }
                    }
                    UnfoldingMode::Within {
                        machine_symbol,
                        measure,
                        exhausted,
                        step,
                        successor,
                    } if machine_symbol == law_symbol => {
                        if let Some(&next) = argument_terms.get(measure) {
                            let ranked = signature.arena.insert(Term::Variable(
                                (formals_count + extra_fields - 1 - measure) as u32,
                            ));
                            let call_span = Some(syntax.expressions.source_span(expression_handle));
                            if !successor {
                                citations.push(Citation {
                                    evidence: Evidence::Statement(exhausted),
                                    arguments: vec![next, ranked],
                                    descent: call_span,
                                });
                            } else if extra_fields >= 2 {
                                let rest = signature
                                    .arena
                                    .insert(Term::Variable((extra_fields - 1) as u32));
                                let above = signature
                                    .arena
                                    .insert(Term::Variable((extra_fields - 2) as u32));
                                citations.push(Citation {
                                    evidence: Evidence::Statement(step),
                                    arguments: vec![next, ranked, rest, above],
                                    descent: call_span,
                                });
                                citations.push(Citation {
                                    evidence: Evidence::Hypothesis { field: 0, at: None },
                                    arguments: argument_terms,
                                    descent: None,
                                });
                            }
                            return true;
                        }
                    }
                    UnfoldingMode::Equation { .. }
                    | UnfoldingMode::Within { .. }
                    | UnfoldingMode::FuelLaw { .. } => {}
                }
            }
            if is_self_law_call
                && let Some((subject_index, outer_arity)) = induction_subject
                && let Some(Operand::CaseField(field_idx)) = argument_operands.get(subject_index)
                && *field_idx < outer_arity
            {
                let other_terms: Vec<TermHandle> = argument_operands
                    .iter()
                    .enumerate()
                    .filter(|&(index, _)| index != subject_index)
                    .map(|(_, operand)| {
                        carrier.term_with_extra(signature, operand, formals_count, extra_fields)
                    })
                    .collect();
                citations.push(Citation {
                    evidence: Evidence::Hypothesis {
                        field: *field_idx as u32,
                        at: None,
                    },
                    arguments: other_terms,
                    descent: None,
                });
                return true;
            }
            if !is_self_law_call
                && let Some(target_symbol) = target_symbol_opt
                && let Some(fueled) = fuel_ctx
                    .fueled
                    .iter()
                    .copied()
                    .find(|entry| entry.machine_symbol == target_symbol)
            {
                let argument_terms: Vec<TermHandle> = argument_operands
                    .iter()
                    .map(|operand| {
                        carrier.term_with_extra(signature, operand, formals_count, extra_fields)
                    })
                    .collect();
                citations.push(Citation {
                    evidence: Evidence::Statement(fueled.equation_stmt),
                    arguments: argument_terms,
                    descent: None,
                });
                return true;
            }

            if let Some(target_symbol) = target_symbol_opt {
                if in_progress.contains(&target_symbol) && target_symbol != law_symbol {
                    return false;
                }
                if let Some(helper_item) = context.item_for_symbol(target_symbol)
                    && let Item::Machine(helper_machine) = syntax.items.item(helper_item)
                    && let Some(helper_stmt) = lower_proof_law_machine(
                        context,
                        carrier,
                        signature,
                        target_symbol,
                        helper_machine,
                        function_conformance_keys,
                        in_progress,
                    )
                {
                    let argument_terms: Vec<TermHandle> = argument_operands
                        .iter()
                        .map(|operand| {
                            carrier.term_with_extra(signature, operand, formals_count, extra_fields)
                        })
                        .collect();
                    let target_handle = SymbolHandle::from_parts(target_symbol, 1);
                    let mut matching_stmts: Vec<(u32, u32)> = signature
                        .laws
                        .iter()
                        .filter(|law| {
                            law.machine == target_handle
                                && law.formals.len() == argument_terms.len()
                                && !is_internal_helper_law(signature, law)
                        })
                        .map(|law| (law.clause, law.statement))
                        .collect();
                    matching_stmts.sort_by_key(|&(clause, _)| clause);
                    matching_stmts.dedup_by_key(|entry| entry.0);
                    if matching_stmts.is_empty() {
                        citations.push(Citation {
                            evidence: Evidence::Statement(helper_stmt),
                            arguments: argument_terms,
                            descent: None,
                        });
                    } else {
                        for (_, stmt) in matching_stmts {
                            citations.push(Citation {
                                evidence: Evidence::Statement(stmt),
                                arguments: argument_terms.clone(),
                                descent: None,
                            });
                        }
                    }
                }
            }
            true
        }
        ExpressionNode::Match(dispatch) => {
            if let Some(selection) = match_expression_selection(syntax, *dispatch) {
                return collect_dispatch_selection_body(
                    context,
                    carrier,
                    signature,
                    law_symbol,
                    enclosing_machine,
                    &selection,
                    bindings,
                    formals_count,
                    extra_fields,
                    induction_subject,
                    function_conformance_keys,
                    in_progress,
                    citations,
                    split_out,
                    fuel_ctx,
                );
            }
            true
        }
        ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Binary(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Cast(_)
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
        | ExpressionNode::String(_)
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => true,
    }
}

pub(super) fn call_unqualified_name<'syntax>(
    syntax: &'syntax syntax_trees::SyntaxTrees,
    call: &'syntax syntax_trees::expression::TableCallExpression,
) -> &'syntax str {
    let target = call.target.as_str(syntax);
    if !target.is_empty() {
        return target;
    }
    if call.callee.is_valid()
        && let ExpressionNode::Name { members, .. } = syntax.expressions.expression(call.callee)
        && let [ident] = syntax.expressions.identifier_path_members(*members)
    {
        return ident.as_str(syntax);
    }
    ""
}

pub(super) fn lower_clause_equation(
    reader: &mut Reader<'_, '_, '_>,
    expression: ExpressionHandle,
    bindings: &[(String, Value)],
) -> Option<(Operand, Operand)> {
    let context = reader.context;
    let syntax = context.syntax;
    match syntax.expressions.expression(expression) {
        ExpressionNode::Call(call)
            if crate::side_table_lowering::contracts::is_identity(context, expression, call) =>
        {
            let [left_h, right_h] = syntax.expressions.expression_handles(call.arguments) else {
                return None;
            };
            let Value::Term(left) = reader.proof_value(*left_h, bindings, 0)? else {
                return None;
            };
            let Value::Term(right) = reader.proof_value(*right_h, bindings, 0)? else {
                return None;
            };
            Some((left, right))
        }
        ExpressionNode::Call(_) => {
            expand_math_relation_call_operands(reader, expression, bindings, 0)
        }
        ExpressionNode::Binary(comparison) if comparison.operator == BinaryOperator::Equal => {
            let Value::Term(left) = reader.proof_value(comparison.left, bindings, 0)? else {
                return None;
            };
            let Value::Term(right) = reader.proof_value(comparison.right, bindings, 0)? else {
                return None;
            };
            Some((left, right))
        }
        ExpressionNode::Binary(comparison) => {
            expand_binary_relation_operands(reader, expression, comparison, bindings, 0)
        }
        _ => None,
    }
}

pub(super) fn collect_premise_calls(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
    out: &mut Vec<(u32, Vec<ExpressionHandle>)>,
) {
    let syntax = context.syntax;
    match syntax.expressions.expression(expression) {
        ExpressionNode::Call(call) => {
            let arguments = syntax.expressions.expression_handles(call.arguments);
            for &arg in arguments {
                collect_premise_calls(context, arg, out);
            }
            if let Some(sym) = call_target_machine_symbol(context, expression, call) {
                out.push((sym, arguments.to_vec()));
            }
        }
        ExpressionNode::Binary(binary) => {
            collect_premise_calls(context, binary.left, out);
            collect_premise_calls(context, binary.right, out);
            if let Some(sym) = operator_target_machine_symbol(context, expression) {
                out.push((sym, vec![binary.left, binary.right]));
            }
        }
        ExpressionNode::Member(member_handle) => {
            collect_premise_calls(
                context,
                syntax.expressions.member(*member_handle).receiver,
                out,
            );
        }
        ExpressionNode::StructLiteral(lit_handle) => {
            let literal = syntax.expressions.struct_literal(*lit_handle);
            for field in syntax.expressions.struct_fields(literal.fields) {
                collect_premise_calls(context, field.value, out);
            }
        }
        ExpressionNode::Match(dispatch) => {
            for &capture in syntax.expressions.match_captures(*dispatch) {
                collect_premise_calls(
                    context,
                    syntax.expressions.match_subject(capture).subject,
                    out,
                );
            }
            for arm in syntax.expressions.match_arms(dispatch.arms) {
                collect_premise_calls(context, arm.value, out);
            }
        }
        ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Cast(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => {}
    }
}

pub(super) fn emit_call_premise_laws<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    owner: u32,
    machine: &'syntax Machine,
    state: &'syntax State,
    facts: &[(CapabilityContractKind, ExpressionHandle)],
) -> Checked<()> {
    let syntax = context.syntax;
    let statements = syntax.items.statements(state.statements);
    let mut calls = Vec::new();
    for &stmt_h in statements {
        match syntax.statements.statement(stmt_h) {
            StatementNode::LocalData(local_handle)
                if syntax
                    .statements
                    .local_data(*local_handle)
                    .initial_value
                    .is_valid() =>
            {
                collect_premise_calls(
                    context,
                    syntax.statements.local_data(*local_handle).initial_value,
                    &mut calls,
                );
            }
            StatementNode::Call(call_stmt) => {
                collect_premise_calls(context, call_stmt.expression, &mut calls);
            }
            StatementNode::Expression(expr) => {
                collect_premise_calls(context, *expr, &mut calls);
            }
            StatementNode::Transition(transfer_handle) => {
                let transfer = syntax.statements.transition(*transfer_handle);
                if let Some(expr) = syntax
                    .statements
                    .transition_target(transfer.target)
                    .expression()
                {
                    collect_premise_calls(context, expr, &mut calls);
                }
            }
            StatementNode::Dispatch(dispatch_h) => {
                let dispatch = syntax.statements.dispatch(*dispatch_h);
                for &subj in syntax.statements.expression_handles(dispatch.subjects) {
                    collect_premise_calls(context, subj, &mut calls);
                }
                for arm in dispatch.arms.iter() {
                    if let Some(expr) = syntax.statements.transition_target(arm.target).expression()
                    {
                        collect_premise_calls(context, expr, &mut calls);
                    }
                }
            }
            StatementNode::Assembly(_)
            | StatementNode::RootBinding(_)
            | StatementNode::AssemblyFact(_)
            | StatementNode::Assignment(_)
            | StatementNode::ProofOutputBindingStatement(_)
            | StatementNode::LocalData(_)
            | StatementNode::AuthoredAssembly(_) => {}
        }
    }
    if calls.is_empty() {
        return Ok(());
    }
    let parameters: Vec<_> = syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .map(|&param_handle| syntax.items.state_parameter(param_handle))
        .collect();
    if !parameters
        .iter()
        .all(|parameter| data_symbol(context, parameter.type_reference) == Some(carrier.symbol))
    {
        return Ok(());
    }
    let count = parameters.len();
    let bindings: Vec<(String, Value)> = parameters
        .iter()
        .enumerate()
        .map(|(slot, parameter)| {
            (
                parameter.name.as_str(syntax).to_owned(),
                Value::Term(Operand::Formal(slot)),
            )
        })
        .collect();
    let carrier_type = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    let mut own_premises = Vec::new();
    {
        let mut reader = Reader {
            context,
            carrier,
            signature,
            binders: parameters
                .iter()
                .map(|parameter| parameter.name.as_str(syntax))
                .collect(),
            applications: Vec::new(),
            declared_functions: Vec::new(),
            inline_reduce: true,
        };
        for &(ref kind, expr) in facts {
            if *kind == CapabilityContractKind::Requires
                && let Some(eq) = lower_clause_equation(&mut reader, expr, &bindings)
            {
                own_premises.push(eq);
            }
        }
    }
    let own_premise_terms: Vec<TermHandle> = own_premises
        .iter()
        .map(|eq| carrier.equation(signature, eq, count))
        .collect();

    // Collect citations from leading statements (e.g. `_ = |nat|::le_one_succ(k);`).
    let mut citations = Vec::new();
    let mut in_progress = vec![owner];
    let mut split_unused = None;
    for &stmt_h in statements {
        if matches!(
            syntax.statements.statement(stmt_h),
            StatementNode::Call(_)
                | StatementNode::Assignment(_)
                | StatementNode::ProofOutputBindingStatement(_)
        ) {
            let _ = collect_case_body_from_statement(
                context,
                carrier,
                signature,
                owner,
                machine,
                stmt_h,
                &bindings,
                count,
                0,
                None,
                &[],
                &mut in_progress,
                &mut citations,
                &mut split_unused,
                &mut FuelContext::default(),
            );
        }
    }

    let mut clause_index = 0u32;
    for (callee_sym, argument_expressions) in calls {
        if callee_sym == owner {
            continue;
        }
        let Some(callee_item) = context.item_for_symbol(callee_sym) else {
            continue;
        };
        let Item::Machine(callee_machine) = syntax.items.item(callee_item) else {
            continue;
        };
        let Some(callee_state) = entry(syntax, callee_machine) else {
            continue;
        };
        let Some(callee_facts) = proof_facts(syntax, callee_machine, callee_state) else {
            continue;
        };
        let callee_requires: Vec<ExpressionHandle> = callee_facts
            .iter()
            .filter_map(|(contract_kind, expr)| {
                (*contract_kind == CapabilityContractKind::Requires).then_some(*expr)
            })
            .collect();
        if callee_requires.is_empty() {
            continue;
        }
        let callee_parameters: Vec<_> = syntax
            .items
            .state_parameters(callee_state.parameters)
            .iter()
            .map(|&param_handle| syntax.items.state_parameter(param_handle))
            .collect();
        if callee_parameters.len() != argument_expressions.len() {
            continue;
        }
        let mut reader = Reader {
            context,
            carrier,
            signature,
            binders: parameters
                .iter()
                .map(|parameter| parameter.name.as_str(syntax))
                .collect(),
            applications: Vec::new(),
            declared_functions: Vec::new(),
            inline_reduce: false,
        };
        let mut callee_bindings = Vec::with_capacity(callee_parameters.len());
        let mut all_ok = true;
        for (callee_param, &arg_h) in callee_parameters.iter().zip(argument_expressions.iter()) {
            let Some(arg_value) = reader.proof_value(arg_h, &bindings, 0) else {
                all_ok = false;
                break;
            };
            callee_bindings.push((callee_param.name.as_str(syntax).to_owned(), arg_value));
        }
        if !all_ok {
            continue;
        }
        let mut goals = Vec::new();
        for req_expression in callee_requires {
            if let Some(eq) = lower_clause_equation(&mut reader, req_expression, &callee_bindings) {
                goals.push(eq);
            }
        }
        drop(reader);
        let formals = vec![carrier_type; count];
        for goal_eq in goals {
            let goal = carrier.equation(signature, &goal_eq, count);
            if own_premise_terms
                .iter()
                .any(|&held| signature.arena.structurally_equal(held, goal))
            {
                continue;
            }
            let statement_type = statement(signature, &formals, &own_premise_terms, goal);
            let Some(stmt_pos) = u32::try_from(signature.declarations.len()).ok() else {
                continue;
            };
            let callee_name = callee_machine.name.as_str(syntax);
            signature.entries.push(SignatureEntry {
                kind: SignatureEntryKind::Statement {
                    law: signature.laws.len() as u32,
                },
                name: format!("{}#premise_{}", machine.name.as_str(syntax), clause_index)
                    .into_boxed_str(),
            });
            signature
                .declarations
                .push(Declaration::assumption(0, statement_type));
            signature.laws.push(Law {
                machine: SymbolHandle::from_parts(owner, 1),
                clause: clause_index,
                statement: stmt_pos,
                formals: formals.clone(),
                premises: own_premise_terms.clone(),
                goal,
                declared: None,
                proof: LawProof::Direct(LawCase {
                    citations: citations.clone(),
                    field_names: Vec::new(),
                    source: Some(machine.name.source_span()),
                    split: None,
                }),
                formal_names: Vec::new(),
                machine_name: Box::from(machine.name.as_str(syntax)),
                text: format!("the premise of `{callee_name}` at its call").into_boxed_str(),
                source: Some(machine.name.source_span()),
            });
            clause_index += 1;
        }
    }
    Ok(())
}
