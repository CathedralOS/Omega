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
    syntax: &'syntax syntax_trees::SyntaxTrees,
    expression: ExpressionHandle,
    relation: &str,
) -> Option<&'syntax [ExpressionHandle]> {
    let ExpressionNode::Call(call) = syntax.expressions.expression(expression) else {
        return None;
    };
    (call_leaf_name(syntax, call) == relation)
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
        TypeKind::Bool => "bool".to_string(),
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
            let args: Vec<String> = context
                .typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third)
                .iter()
                .map(|&arg| format_type_argument(context, arg))
                .collect();
            format!("{name}<{}>", args.join(", "))
        }
        TypeKind::GenericParam => "T".to_string(),
        _ => "_".to_string(),
    }
}

fn check_relation_identity_carrier(
    context: &SideTableContext<'_>,
    machine: MachineId,
    definition: &DataDefinition,
    relation: &str,
) -> Checked<()> {
    let syntax = context.syntax;
    let Some(math_def) = syntax
        .roots
        .mathematical_definitions
        .iter()
        .find_map(|&handle| {
            let def = syntax.root_mathematical_definition(handle);
            (def.name.as_str(syntax) == relation).then_some(def)
        })
    else {
        return Ok(());
    };
    let syntax_trees::item::MathematicalDefinitionBody::Definition(body_expr) = math_def.body
    else {
        return Ok(());
    };
    let ExpressionNode::Call(inner_call) = syntax.expressions.expression(body_expr) else {
        return Ok(());
    };
    if call_leaf_name(syntax, inner_call) != "Identity" {
        return Ok(());
    }
    let static_arg = inner_call.machine_arguments.first().or_else(|| {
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
    let Some(written) = static_arg else {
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
        let param_names: Vec<&str> = syntax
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
                let actual_args = context
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third);
                let mismatch = actual_name != Some(expected_leaf)
                    || actual_args.len() != application.arguments.len()
                    || actual_args.iter().zip(application.arguments.iter()).any(
                        |(&actual, written_arg)| {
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
                                                param_names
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
                        },
                    );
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
    let invalid = |reason| {
        let mut error = refuse(machine, Construct::Machine, Unserved::Type(reason));
        error.source_span = Some(definition.name.source_span());
        error
    };
    let Some(symbol) = data_symbol(context, quotient.carrier) else {
        return Err(invalid("unresolved quotient carrier"));
    };
    let Some(Item::Data(carrier)) = context
        .item_for_symbol(symbol)
        .map(|handle| syntax.items.item(handle))
    else {
        return Err(invalid("unresolved quotient carrier"));
    };
    if skipped_data_symbols.contains(&symbol) || super::is_recursive(context, symbol) {
        return Ok(());
    }
    if carrier.properties.multiplicity != language_core::Multiplicity::Unrestricted
        || carrier.cleanup_selection.is_some()
    {
        return Err(invalid(
            "executable quotient carrier must be copyable without cleanup",
        ));
    }
    let missing = || invalid("quotient must select a closed MereEquivalence conformance");
    let selection = quotient.equivalence.as_ref().ok_or_else(missing)?;
    let relation = syntax
        .items
        .identifier_path_members(quotient.relation)
        .last()
        .ok_or_else(missing)?
        .as_str(syntax);
    if syntax
        .items
        .identifier_path_members(selection.relation)
        .last()
        .map(|name| name.as_str(syntax))
        != Some(relation)
    {
        return Err(invalid(
            "quotient selects an equivalence for a different relation",
        ));
    }
    let selected = selection
        .conformance_name
        .as_str(syntax)
        .rsplit("::")
        .next()
        .ok_or_else(missing)?;
    let mut candidates = syntax.root_items().filter_map(|item| {
        let Item::Conformance(conformance) = item else {
            return None;
        };
        conformance
            .alias
            .as_ref()
            .filter(|name| name.as_str(syntax) == selected)
            .map(|_| conformance)
    });
    let conformance = candidates
        .next()
        .ok_or_else(|| invalid("quotient equivalence conformance was not resolved"))?;
    if candidates.next().is_some()
        || selection.trait_name.as_str(syntax).rsplit("::").next() != Some("MereEquivalence")
        || conformance.trait_name.as_str(syntax).rsplit("::").next() != Some("MereEquivalence")
    {
        return Err(missing());
    }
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
            let Some([left, right]) = relation_arguments(syntax, expression, relation) else {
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
            let params = syntax.items.state_parameters(state.parameters);
            let left_name = params
                .get(output[0])
                .map(|&handle| syntax.items.state_parameter(handle).name.as_str(syntax))
                .unwrap_or("_");
            let right_name = params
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
            let open_args: Vec<&str> = syntax
                .items
                .type_parameters(definition.type_parameters)
                .iter()
                .map(|param| param.name.as_str(syntax))
                .collect();
            let mut lines = vec![format!(
                "cannot prove ensures contract for `{selected}::{law}`: {relation}::<{}>({left_name}, {right_name})",
                open_args.join(", ")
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
                        .is_none_or(|r| r.kind == TypeKind::GenericParam)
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
            let Some([inner]) = relation_arguments(syntax, *conclusion, "IsMere") else {
                return Err(invalid("quotient proof agreement requires IsMere"));
            };
            if !matches_pair(*inner, output) {
                return Err(invalid("selected conclusion is not the `proofs_agree` law"));
            }
        } else if !matches_pair(*conclusion, output) {
            return Err(invalid("wrong formal in quotient equivalence conclusion"));
        }
    }
    check_relation_identity_carrier(context, machine, definition, relation)?;
    Ok(())
}

pub(in crate::side_table_lowering) fn congruence(
    context: &SideTableContext<'_>,
    machine: MachineId,
    operation: &str,
    theorem: &str,
) -> Checked<()> {
    let syntax = context.syntax;
    let invalid = || {
        refuse(
            machine,
            Construct::Machine,
            Unserved::Call("quotient congruence representative call passes the wrong formal"),
        )
    };
    let mut candidates = syntax.root_items().filter_map(|item| {
        let Item::Machine(body) = item else {
            return None;
        };
        (body.name.as_str(syntax) == theorem).then_some(body)
    });
    let body = candidates.next().ok_or_else(invalid)?;
    if candidates.next().is_some() || body.boundary || body.bodyless {
        return Err(invalid());
    }
    let state = entry(syntax, body).ok_or_else(invalid)?;
    let facts = proof_facts(syntax, body, state).ok_or_else(invalid)?;
    let Some(((CapabilityContractKind::Ensures, conclusion), premises)) = facts.split_last() else {
        return Err(invalid());
    };
    let mut related = vec![None; syntax.items.state_parameters(state.parameters).len()];
    for (kind, expression) in premises {
        if *kind != CapabilityContractKind::Requires {
            return Err(invalid());
        }
        if let ExpressionNode::Call(call) = syntax.expressions.expression(*expression)
            && let [left, right] = syntax.expressions.expression_handles(call.arguments)
            && let (Some(left), Some(right)) = (
                formal(context, state, *left),
                formal(context, state, *right),
            )
            && left != right
        {
            related[left] = Some(right);
        }
    }
    if related.iter().all(Option::is_none) {
        return Err(crate::reject(
            machine,
            SourceOrigin::Authored(body.name.source_span()),
            format!("cannot prove ensures contract for exit from {theorem}"),
        ));
    }
    let (left, right) = match syntax.expressions.expression(*conclusion) {
        ExpressionNode::Binary(comparison) if comparison.operator == BinaryOperator::Equal => {
            (comparison.left, comparison.right)
        }
        ExpressionNode::Call(call) => {
            let [left, right] = syntax.expressions.expression_handles(call.arguments) else {
                return Err(invalid());
            };
            (*left, *right)
        }
        _ => return Err(invalid()),
    };
    let first = relation_arguments(syntax, left, operation).ok_or_else(invalid)?;
    let second = relation_arguments(syntax, right, operation).ok_or_else(invalid)?;
    let mut position = 0;
    for (&left, &right) in first.iter().zip(second) {
        let partner = related.get(position).ok_or_else(invalid)?;
        if formal(context, state, left) != Some(position)
            || formal(context, state, right) != Some(partner.unwrap_or(position))
        {
            return Err(invalid());
        }
        position += 1 + usize::from(partner.is_some());
    }
    if first.len() != second.len() || position != related.len() {
        return Err(invalid());
    }
    Ok(())
}
