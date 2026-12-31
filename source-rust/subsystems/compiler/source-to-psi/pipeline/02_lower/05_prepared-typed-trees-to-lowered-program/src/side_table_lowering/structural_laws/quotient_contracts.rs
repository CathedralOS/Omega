// Verify the relation and argument positions before lowering a quotient to its carrier.
use super::*;
use crate::publication::SourceOrigin;
use syntax_trees::item::{ConformanceMember, DataDefinition, QuotientDefinition};
use typed_trees::TypeId;

fn formal(
    context: &SideTableContext<'_>,
    state: &State,
    expression: ExpressionHandle,
) -> Option<usize> {
    let syntax = context.syntax;
    let ExpressionNode::Name { members, .. } = syntax.expressions.expression(expression) else {
        return None;
    };
    let [name] = syntax.expressions.identifier_path_members(*members) else {
        return None;
    };
    syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .position(|&handle| {
            syntax.items.state_parameter(handle).name.as_str(syntax) == name.as_str(syntax)
        })
}

fn relation_arguments<'syntax>(
    context: &SideTableContext<'syntax>,
    expression: ExpressionHandle,
    relation: u32,
) -> Option<&'syntax [ExpressionHandle]> {
    let syntax = context.syntax;
    let call = syntax.expressions.call_if_present(expression)?;
    (call_target_machine_symbol(context, expression, call)? == relation)
        .then(|| syntax.expressions.expression_handles(call.arguments))
}

fn format_type_argument(context: &SideTableContext<'_>, raw: u32) -> String {
    let Some(id) = TypeId::new(raw) else {
        return "_".to_string();
    };
    let Some(row) = context.typed.type_pool.row(id) else {
        return "_".to_string();
    };
    match row.kind {
        TypeKind::Int => {
            let signed = row.data_first != 0;
            let bits = row.data_second;
            format!("{}{}", if signed { "i" } else { "u" }, bits)
        }
        TypeKind::Bool => context
            .typed
            .type_pool
            .scalar_name(id)
            .unwrap_or_else(|| "_".to_string()),
        TypeKind::Str => "str".to_string(),
        TypeKind::Unit => "()".to_string(),
        TypeKind::Data => context
            .item_for_symbol(row.data_first)
            .and_then(|handle| match context.syntax.items.item(handle) {
                Item::Data(def) => Some(def.name.as_str(context.syntax).to_string()),
                _ => None,
            })
            .unwrap_or_else(|| "_".to_string()),
        TypeKind::GenericInstance => {
            let name = context
                .item_for_symbol(row.data_first)
                .and_then(|handle| match context.syntax.items.item(handle) {
                    Item::Data(def) => Some(def.name.as_str(context.syntax)),
                    _ => None,
                })
                .unwrap_or("_");
            let arguments: Vec<String> = context
                .typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third)
                .iter()
                .map(|&arg| format_type_argument(context, arg))
                .collect();
            format!("{name}<{}>", arguments.join(", "))
        }
        TypeKind::GenericParam => "T".to_string(),
        _ => "_".to_string(),
    }
}

fn check_relation_identity_carrier(
    context: &SideTableContext<'_>,
    machine: MachineId,
    definition: &DataDefinition,
    relation: u32,
) -> Checked<()> {
    let syntax = context.syntax;
    let Some(math_def) =
        context
            .resolved
            .mathematical_definitions
            .iter()
            .find_map(|&(symbol, handle)| {
                (symbol.raw() == relation).then(|| syntax.root_mathematical_definition(handle))
            })
    else {
        return Ok(());
    };
    let syntax_trees::item::MathematicalDefinitionBody::Definition(body_expr) = math_def.body
    else {
        return Ok(());
    };
    let Some(inner_call) = syntax.expressions.call_if_present(body_expr) else {
        return Ok(());
    };
    if !super::super::contracts::is_identity(context, body_expr, inner_call) {
        return Ok(());
    }
    let static_argument = inner_call.machine_arguments.first().or_else(|| {
        if inner_call.callee.is_valid()
            && let ExpressionNode::Name {
                application: Some(application),
                ..
            } = syntax.expressions.expression(inner_call.callee)
        {
            application.arguments.first()
        } else {
            None
        }
    });
    let Some(written) = static_argument else {
        return Ok(());
    };
    let written_type = written
        .type_reference
        .is_valid()
        .then(|| context.type_reference_type(written.type_reference))
        .flatten();
    let [left, right] = syntax.expressions.expression_handles(inner_call.arguments) else {
        return Ok(());
    };
    if let Some(expected_type) = written_type {
        for operand in [*left, *right] {
            if let Some(actual_type) = context.effective_expression_type(None, operand)
                && actual_type != expected_type
            {
                return Err(crate::reject(
                    machine,
                    SourceOrigin::Authored(definition.name.source_span()),
                    "Identity operand differs from the written carrier",
                ));
            }
        }
    } else if let Some(application) = &written.application {
        // Written carrier is a generic path like `Key<u64>` whose type arguments sit in `application`.
        let expected_leaf = written
            .path
            .last()
            .map(|ident| ident.as_str(syntax))
            .unwrap_or_default();
        let parameter_names: Vec<&str> = syntax
            .items
            .type_parameters(math_def.type_parameters)
            .iter()
            .map(|param| param.name.as_str(syntax))
            .collect();
        for operand in [*left, *right] {
            let Some(actual_type) = context.effective_expression_type(None, operand) else {
                continue;
            };
            let Some(row) = context.typed.type_pool.row(actual_type) else {
                continue;
            };
            if row.kind == TypeKind::GenericInstance {
                let actual_name = context.item_for_symbol(row.data_first).and_then(|handle| {
                    match syntax.items.item(handle) {
                        Item::Data(def) => Some(def.name.as_str(syntax)),
                        _ => None,
                    }
                });
                let actual_arguments = context
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third);
                let mismatch = actual_name != Some(expected_leaf)
                    || actual_arguments.len() != application.arguments.len()
                    || actual_arguments
                        .iter()
                        .zip(application.arguments.iter())
                        .any(|(&actual, written_arg)| {
                            if written_arg.type_reference.is_valid()
                                && let Some(exp) =
                                    context.type_reference_type(written_arg.type_reference)
                            {
                                return exp.raw() != actual;
                            }
                            if let Some(last) = written_arg.path.last() {
                                let actual_text = TypeId::new(actual)
                                    .and_then(|id| context.typed.type_pool.row(id))
                                    .and_then(|arg_row| {
                                        (arg_row.kind == TypeKind::GenericParam)
                                            .then(|| {
                                                parameter_names
                                                    .get(arg_row.data_first as usize)
                                                    .copied()
                                            })
                                            .flatten()
                                    })
                                    .map(str::to_string)
                                    .unwrap_or_else(|| format_type_argument(context, actual));
                                return last.as_str(syntax) != actual_text;
                            }
                            false
                        });
                if mismatch {
                    return Err(crate::reject(
                        machine,
                        SourceOrigin::Authored(definition.name.source_span()),
                        "Identity operand differs from the written carrier",
                    ));
                }
            }
        }
    }
    Ok(())
}

pub(in crate::side_table_lowering) fn formation(
    context: &SideTableContext<'_>,
    machine: MachineId,
    definition_symbol: u32,
    definition: &DataDefinition,
    quotient: &QuotientDefinition,
    skipped_data_symbols: &[u32],
) -> Checked<()> {
    let syntax = context.syntax;
    if super::implications::parameters::has_sort_or_level_parameter(
        context,
        syntax.items.type_parameters(definition.type_parameters),
    ) {
        return Ok(());
    }
    let invalid = |reason| {
        let mut error = Unserved::Type(reason).at_machine(machine);
        error.source_span = Some(definition.name.source_span());
        error
    };
    let Some(carrier_symbol) = data_symbol(context, quotient.carrier) else {
        return Err(invalid("unresolved quotient carrier"));
    };
    let Some(Item::Data(carrier)) = context
        .item_for_symbol(carrier_symbol)
        .map(|handle| syntax.items.item(handle))
    else {
        return Err(invalid("unresolved quotient carrier"));
    };
    if skipped_data_symbols.contains(&carrier_symbol)
        || super::is_recursive(context, carrier_symbol)
    {
        return Ok(());
    }
    if carrier.properties.multiplicity != language_core::Multiplicity::Unrestricted
        || carrier.access_policy.is_some()
    {
        return Err(invalid(
            "executable quotient carrier must be copyable without cleanup",
        ));
    }
    let missing = || invalid("quotient must select a closed MereEquivalence conformance");
    let selection = quotient.equivalence.as_ref().ok_or_else(missing)?;
    let relation_symbol = context
        .resolved
        .quotient_relation(definition_symbol)
        .ok_or_else(missing)?
        .raw();
    let relation = syntax
        .items
        .identifier_path_members(quotient.relation)
        .last()
        .ok_or_else(missing)?
        .as_str(syntax);
    let symbol = context
        .resolved
        .quotient_equivalence(definition_symbol)
        .ok_or_else(missing)?;
    let handle = context.item_for_symbol(symbol.raw()).ok_or_else(missing)?;
    let Item::Conformance(conformance) = syntax.items.item(handle) else {
        return Err(missing());
    };
    let trait_args = syntax
        .type_references
        .type_reference_handles(conformance.trait_arguments);
    if let [conf_carrier_ref, conf_rel_ref] = trait_args {
        let conf_carrier = data_symbol(context, *conf_carrier_ref).or_else(|| {
            context
                .resolved
                .type_symbol(context.dense_index, *conf_carrier_ref)
                .map(|sym| sym.raw())
        });
        let conf_rel = context
            .resolved
            .type_symbol(context.dense_index, *conf_rel_ref)
            .map(|sym| sym.raw());
        if conf_carrier != Some(carrier_symbol) || conf_rel != Some(relation_symbol) {
            return Err(invalid(
                "quotient conformance selects a different carrier or relation",
            ));
        }
    } else {
        return Err(missing());
    }
    let selection_trait_lifetimes = syntax
        .items
        .identifier_path_members(selection.trait_lifetime_arguments);
    if !super::law_clauses::verify_quotient_trait_lifetimes(
        syntax,
        conformance,
        &definition.lifetime_parameters,
        selection_trait_lifetimes,
    ) {
        return Err(invalid("quotient conformance selects a different lifetime"));
    }
    let selected = conformance
        .alias
        .as_ref()
        .ok_or_else(missing)?
        .as_str(syntax);
    let arguments = syntax
        .type_references
        .type_reference_handles(selection.conformance_arguments);
    let relation_arguments_written = syntax
        .type_references
        .type_reference_handles(quotient.relation_arguments);
    if arguments.len() != relation_arguments_written.len()
        || arguments
            .iter()
            .zip(relation_arguments_written)
            .any(|(&argument, &expected)| {
                match (
                    syntax.type_references.type_reference(argument),
                    syntax.type_references.type_reference(expected),
                ) {
                    (
                        syntax_trees::types::TypeReferenceNode::Named(actual),
                        syntax_trees::types::TypeReferenceNode::Named(required),
                    ) => actual.as_str(syntax) != required.as_str(syntax),
                    _ => context
                        .type_reference_type(argument)
                        .is_none_or(|actual| Some(actual) != context.type_reference_type(expected)),
                }
            })
    {
        return Err(invalid("quotient conformance selects a different carrier"));
    }
    for (law, inputs, output) in [
        ("reflexive", &[][..], [0, 0]),
        ("symmetric", &[[0, 1]][..], [1, 0]),
        ("transitive", &[[0, 1], [1, 2]][..], [0, 2]),
        ("proofs_agree", &[][..], [0, 1]),
    ] {
        let member = syntax
            .items
            .conformance_members(conformance.members)
            .iter()
            .find_map(|member| {
                let ConformanceMember::Machine(body) = member else {
                    return None;
                };
                (body.name.as_str(syntax) == law).then_some(body)
            })
            .ok_or_else(|| invalid("quotient equivalence is missing a law"))?;
        let state = entry(syntax, member).ok_or_else(|| invalid("invalid quotient law state"))?;
        let facts = proof_facts(syntax, member, state)
            .ok_or_else(|| invalid("invalid quotient law contract"))?;
        let matches_pair = |expression, expected: [usize; 2]| {
            let Some([left, right]) = relation_arguments(context, expression, relation_symbol)
            else {
                return false;
            };
            formal(context, state, *left) == Some(expected[0])
                && formal(context, state, *right) == Some(expected[1])
        };
        let Some(((CapabilityContractKind::Ensures, conclusion), premises)) = facts.split_last()
        else {
            return Err(invalid("quotient law requires a conclusion"));
        };
        if premises.len() != inputs.len()
            || !premises
                .iter()
                .zip(inputs)
                .all(|((kind, expression), expected)| {
                    *kind == CapabilityContractKind::Requires
                        && matches_pair(*expression, *expected)
                })
        {
            let parameters = syntax.items.state_parameters(state.parameters);
            let left_name = parameters
                .get(output[0])
                .map(|&handle| syntax.items.state_parameter(handle).name.as_str(syntax))
                .unwrap_or("_");
            let right_name = parameters
                .get(output[1])
                .map(|&handle| syntax.items.state_parameter(handle).name.as_str(syntax))
                .unwrap_or("_");
            if definition.type_parameters.is_empty() {
                return Err(crate::reject(
                    machine,
                    SourceOrigin::Authored(member.name.source_span()),
                    format!(
                        "cannot prove ensures contract for `{selected}::{law}`: {relation}({left_name}, {right_name})"
                    ),
                ));
            }
            let open_arguments: Vec<&str> = syntax
                .items
                .type_parameters(definition.type_parameters)
                .iter()
                .map(|param| param.name.as_str(syntax))
                .collect();
            let mut lines = vec![format!(
                "cannot prove ensures contract for `{selected}::{law}`: {relation}::<{}>({left_name}, {right_name})",
                open_arguments.join(", ")
            )];
            for row in &context.typed.type_pool.rows {
                if row.kind != TypeKind::GenericInstance || row.data_first != definition_symbol {
                    continue;
                }
                let args = context
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third);
                if args.iter().any(|&arg| {
                    TypeId::new(arg)
                        .and_then(|id| context.typed.type_pool.row(id))
                        .is_none_or(|type_row| type_row.kind == TypeKind::GenericParam)
                }) {
                    continue;
                }
                let rendered: Vec<String> = args
                    .iter()
                    .map(|&arg| format_type_argument(context, arg))
                    .collect();
                let line = format!(
                    "cannot prove ensures contract for `{selected}::{law}`: {relation}::<{}>({left_name}, {right_name})",
                    rendered.join(", ")
                );
                if !lines.contains(&line) {
                    lines.push(line);
                }
            }
            return Err(crate::reject(
                machine,
                SourceOrigin::Authored(member.name.source_span()),
                lines.join("\n"),
            ));
        }
        if law == "proofs_agree" {
            let Some(call) = syntax.expressions.call_if_present(*conclusion) else {
                return Err(missing());
            };
            if !super::super::contracts::is_mere_call(context, *conclusion, call) {
                return Err(missing());
            }
            let [inner] = syntax.expressions.expression_handles(call.arguments) else {
                return Err(invalid("quotient proof agreement requires IsMere"));
            };
            if !matches_pair(*inner, output) {
                return Err(invalid("selected conclusion is not the `proofs_agree` law"));
            }
        } else if !matches_pair(*conclusion, output) {
            return Err(invalid("wrong formal in quotient equivalence conclusion"));
        }
    }
    check_relation_identity_carrier(context, machine, definition, relation_symbol)?;
    Ok(())
}

fn transparent_relation_symbols(context: &SideTableContext<'_>, root: u32) -> Vec<u32> {
    let syntax = context.syntax;
    let mut accepted = Vec::new();
    let mut queue = vec![root];
    while let Some(sym) = queue.pop() {
        if accepted.contains(&sym) {
            continue;
        }
        accepted.push(sym);
        let Some((_, math_h)) = context
            .resolved
            .mathematical_definitions
            .iter()
            .find(|(s, _)| s.raw() == sym)
        else {
            continue;
        };
        let def = syntax.root_mathematical_definition(*math_h);
        if let syntax_trees::item::MathematicalDefinitionBody::Definition(body_expr) = def.body
            && let Some(call) = syntax.expressions.call_if_present(body_expr)
            && !super::super::contracts::is_identity(context, body_expr, call)
            && let Some(inner_sym) = call_target_machine_symbol(context, body_expr, call)
        {
            queue.push(inner_sym);
        }
    }
    accepted
}

fn expression_quotient_symbol(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
) -> Option<u32> {
    let ty = context.effective_expression_type(None, expression)?;
    let row = context.typed.type_pool.row(ty)?;
    if !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) {
        return None;
    }
    context
        .resolved
        .quotient_relation(row.data_first)
        .map(|_| row.data_first)
}

pub(in crate::side_table_lowering) fn congruence(
    context: &SideTableContext<'_>,
    machine: MachineId,
    operation: u32,
    theorem_symbol: u32,
    call_arguments: &[ExpressionHandle],
    result_quotient: Option<u32>,
) -> Checked<()> {
    let syntax = context.syntax;
    let invalid = || {
        Unserved::Call("quotient congruence representative call passes the wrong formal")
            .at_machine(machine)
    };
    let Item::Machine(body) = syntax.items.item(
        context
            .item_for_symbol(theorem_symbol)
            .ok_or_else(invalid)?,
    ) else {
        return Err(invalid());
    };
    let theorem = body.name.as_str(syntax);
    if body.boundary || body.bodyless {
        return Err(invalid());
    }
    let op_has_requires = context
        .item_for_symbol(operation)
        .and_then(|handle| syntax.items.item(handle).as_machine())
        .and_then(|op_machine| {
            let op_state = entry(syntax, op_machine)?;
            proof_facts(syntax, op_machine, op_state)
        })
        .is_some_and(|facts| {
            facts
                .iter()
                .any(|(kind, _)| *kind == CapabilityContractKind::Requires)
        });
    let state = entry(syntax, body).ok_or_else(invalid)?;
    let facts = proof_facts(syntax, body, state).ok_or_else(invalid)?;
    let Some(((CapabilityContractKind::Ensures, conclusion), premises)) = facts.split_last() else {
        return Err(invalid());
    };
    let mut related: Vec<Option<(usize, u32)>> =
        vec![None; syntax.items.state_parameters(state.parameters).len()];
    for (kind, expression) in premises {
        if *kind != CapabilityContractKind::Requires {
            return Err(invalid());
        }
        if let ExpressionNode::Call(call) = syntax.expressions.expression(*expression)
            && !super::super::contracts::is_identity(context, *expression, call)
            && let Some(rel_sym) = call_target_machine_symbol(context, *expression, call)
            && let [left, right] = syntax.expressions.expression_handles(call.arguments)
            && let (Some(left), Some(right)) = (
                formal(context, state, *left),
                formal(context, state, *right),
            )
            && left != right
        {
            if related[left].is_some() {
                return Err(invalid());
            }
            related[left] = Some((right, rel_sym));
        } else if !op_has_requires {
            return Err(Unserved::Call(
                "quotient congruence theorem has an extra premise not required by the representative operation",
            )
            .at_machine(machine));
        }
    }
    if related.iter().all(Option::is_none) {
        return Err(crate::reject(
            machine,
            SourceOrigin::Authored(body.name.source_span()),
            format!("cannot prove ensures contract for exit from {theorem}"),
        ));
    }
    let (left, right, conclusion_rel) = match syntax.expressions.expression(*conclusion) {
        ExpressionNode::Binary(comparison) if comparison.operator == BinaryOperator::Equal => {
            (comparison.left, comparison.right, None)
        }
        ExpressionNode::Call(call) => {
            let [left, right] = syntax.expressions.expression_handles(call.arguments) else {
                return Err(invalid());
            };
            let rel_sym = if super::super::contracts::is_identity(context, *conclusion, call) {
                None
            } else {
                call_target_machine_symbol(context, *conclusion, call)
            };
            (*left, *right, rel_sym)
        }
        _ => return Err(invalid()),
    };
    if let Some(ret_q_sym) = result_quotient {
        let Some(expected_ret_rel) = context.resolved.quotient_relation(ret_q_sym) else {
            return Err(invalid());
        };
        let accepted = transparent_relation_symbols(context, expected_ret_rel.raw());
        if !conclusion_rel.is_some_and(|sym| accepted.contains(&sym)) {
            return Err(Unserved::Call(
                "quotient congruence conclusion does not use the return quotient's selected relation",
            )
            .at_machine(machine));
        }
    } else if conclusion_rel.is_some() {
        return Err(invalid());
    }
    let first = relation_arguments(context, left, operation).ok_or_else(invalid)?;
    let second = relation_arguments(context, right, operation).ok_or_else(invalid)?;
    if first.len() != second.len()
        || (!call_arguments.is_empty() && first.len() != call_arguments.len())
    {
        return Err(invalid());
    }
    let mut position = 0;
    for (arg_index, (&left, &right)) in first.iter().zip(second).enumerate() {
        let partner = related.get(position).ok_or_else(invalid)?;
        let expected_q = call_arguments
            .get(arg_index)
            .and_then(|&arg_h| expression_quotient_symbol(context, arg_h));
        match (expected_q, *partner) {
            (Some(q_sym), Some((partner_slot, premise_rel))) => {
                let Some(expected_rel) = context.resolved.quotient_relation(q_sym) else {
                    return Err(invalid());
                };
                let accepted = transparent_relation_symbols(context, expected_rel.raw());
                if !accepted.contains(&premise_rel) {
                    return Err(Unserved::Call(
                        "quotient congruence premise does not use the quotient's selected relation",
                    )
                    .at_machine(machine));
                }
                if formal(context, state, left) != Some(position)
                    || formal(context, state, right) != Some(partner_slot)
                {
                    return Err(invalid());
                }
                position += 2;
            }
            (Some(_), None) => {
                return Err(Unserved::Call(
                    "quotient congruence is missing a relation premise for a quotient argument",
                )
                .at_machine(machine));
            }
            (None, Some((partner_slot, _))) => {
                if !call_arguments.is_empty() {
                    return Err(invalid());
                }
                if formal(context, state, left) != Some(position)
                    || formal(context, state, right) != Some(partner_slot)
                {
                    return Err(invalid());
                }
                position += 2;
            }
            (None, None) => {
                if formal(context, state, left) != Some(position)
                    || formal(context, state, right) != Some(position)
                {
                    return Err(invalid());
                }
                position += 1;
            }
        }
    }
    if position != related.len() {
        return Err(invalid());
    }
    Ok(())
}
