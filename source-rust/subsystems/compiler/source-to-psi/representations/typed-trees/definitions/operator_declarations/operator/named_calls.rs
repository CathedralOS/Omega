use crate::source_state::TypedTrees;
use crate::source_state::declarations::operator::OperatorDefinition;
use symbols::SymbolHandle;

pub fn resolve_named_expression_call<'program>(
    program: &'program TypedTrees,
    call: &crate::source_state::expression::TableCallExpression,
) -> Option<&'program OperatorDefinition> {
    if call.runtime_call.is_some() {
        return None;
    }
    if call.target_symbol.is_valid() {
        return program.operator_definition_by_symbol(call.target_symbol);
    }
    let candidates = named_expression_call_candidates(program, call);
    let [selected] = candidates.as_slice() else {
        return None;
    };
    Some(*selected)
}

pub fn named_expression_call_candidates<'program>(
    program: &'program TypedTrees,
    call: &crate::source_state::expression::TableCallExpression,
) -> Vec<&'program OperatorDefinition> {
    if call.runtime_call.is_some() {
        return Vec::new();
    }
    if call.target_symbol.is_valid() {
        return program
            .operators()
            .iter()
            .chain(program.machine_token_bindings())
            .filter(|operator| operator.symbol == call.target_symbol)
            .collect();
    }
    let static_segments = expression_static_receiver_segments(program, call);
    let has_value_receiver = call.receiver.is_valid() && static_segments.is_none();
    let static_receiver_segments = static_segments.as_deref();
    let argument_handles = program.expression_table.expression_handles(call.arguments);
    let argument_count = argument_handles.len();
    let use_site = call
        .receiver
        .is_valid()
        .then(|| program.expression_table.source_span(call.receiver))
        .filter(|span| span.span.start != span.span.end)
        .or_else(|| {
            argument_handles
                .iter()
                .map(|argument| program.expression_table.source_span(*argument))
                .find(|span| span.span.start != span.span.end)
        })
        .unwrap_or_default();
    program
        .operators()
        .iter()
        .chain(program.machine_token_bindings())
        .filter(|operator| {
            named_operator_is_visible_candidate(
                program,
                operator,
                use_site,
                static_receiver_segments,
                call.target.as_str(),
                argument_count,
                has_value_receiver,
            )
        })
        .collect()
}

fn named_operator_is_visible_candidate(
    program: &TypedTrees,
    operator: &OperatorDefinition,
    use_site: source_text::SourceSpan,
    static_receiver_segments: Option<&[&str]>,
    target_name: &str,
    argument_count: usize,
    has_value_receiver: bool,
) -> bool {
    named_operator_path_matches_call(program, operator, static_receiver_segments, target_name)
        && named_operator_arity_fits_call(program, operator, argument_count, has_value_receiver)
        && program
            .symbols
            .source_reference_can_see_symbol(use_site, operator.symbol)
}

pub fn selected_named_expression_call_has_no_runtime_receiver(
    program: &TypedTrees,
    call: &crate::source_state::expression::TableCallExpression,
) -> bool {
    let Some(operator) = resolve_named_expression_call(program, call) else {
        return false;
    };
    let parameters = program.operator_parameters(operator);
    let arguments = program.expression_table.expression_handles(call.arguments);
    if arguments.len() != call.arguments.count() as usize || arguments.len() != parameters.len() {
        return false;
    }
    if !call.receiver.is_valid() {
        return named_operator_path_matches_call(program, operator, None, call.target.as_str());
    }
    let Some(namespace) = expression_static_receiver_segments(program, call) else {
        return false;
    };
    named_operator_path_matches_call(program, operator, Some(&namespace), call.target.as_str())
}

fn expression_static_receiver_segments<'program>(
    program: &'program TypedTrees,
    call: &crate::source_state::expression::TableCallExpression,
) -> Option<Vec<&'program str>> {
    if !program.expression_table.expression_is_valid(call.receiver) {
        return None;
    }
    let crate::source_state::expression::ExpressionNode::Name(path) =
        program.expression_table.expression(call.receiver)
    else {
        return None;
    };
    let receiver_members = program.expression_table.name_path_members(path.members);
    if receiver_members.is_empty() {
        return None;
    }
    let is_known_static_namespace = path.symbol.is_valid()
        && path.symbol.arena_index() as usize <= program.symbols.symbols().len()
        && matches!(
            program.symbols.get(path.symbol).kind,
            symbols::SymbolKind::Module
                | symbols::SymbolKind::BuiltinType
                | symbols::SymbolKind::Data
                | symbols::SymbolKind::Domain
                | symbols::SymbolKind::Machine
                | symbols::SymbolKind::Trait
        );
    let is_operator_namespace = !path.symbol.is_valid()
        && program
            .operators()
            .iter()
            .chain(program.machine_token_bindings())
            .any(|operator| {
                let operator_path = program.operator_path_members(operator.name);
                operator_path
                    .split_last()
                    .is_some_and(|(member, namespace)| {
                        member.as_str() == call.target.as_str()
                            && namespace.len() == receiver_members.len()
                            && namespace
                                .iter()
                                .zip(receiver_members)
                                .all(|(expected, actual)| expected == actual)
                    })
            });
    (is_known_static_namespace || is_operator_namespace).then(|| {
        receiver_members
            .iter()
            .map(|member| member.as_str())
            .collect()
    })
}

pub fn named_statement_call_candidates<'program>(
    program: &'program TypedTrees,
    call: &crate::source_state::statement::TableCall,
) -> Vec<&'program OperatorDefinition> {
    if call.runtime_call.is_some() {
        return Vec::new();
    }
    if call.target_symbol.is_valid() {
        return program
            .operators()
            .iter()
            .filter(|operator| operator.symbol == call.target_symbol)
            .collect();
    }
    let static_segments = statement_static_receiver_segments(program, call);
    let has_value_receiver = !program
        .statement_table
        .name_path_members(call.receiver)
        .is_empty()
        && static_segments.is_none();
    let argument_handles = program.statement_table.expression_handles(call.arguments);
    let argument_count = argument_handles.len();
    let use_site = argument_handles
        .iter()
        .map(|argument| program.expression_table.source_span(*argument))
        .find(|span| span.span.start != span.span.end)
        .unwrap_or_default();
    program
        .operators()
        .iter()
        .filter(|operator| {
            named_operator_is_visible_candidate(
                program,
                operator,
                use_site,
                static_segments.as_deref(),
                call.target.as_str(),
                argument_count,
                has_value_receiver,
            )
        })
        .collect()
}

fn named_operator_path_matches_call(
    program: &TypedTrees,
    operator: &OperatorDefinition,
    static_receiver_segments: Option<&[&str]>,
    target_name: &str,
) -> bool {
    let path = program.operator_path_members(operator.name);
    let Some((last, prefix)) = path.split_last() else {
        return false;
    };
    if last.as_str() != target_name {
        return false;
    }

    match static_receiver_segments {
        Some(segments) => {
            prefix.len() == segments.len()
                && prefix
                    .iter()
                    .zip(segments.iter())
                    .all(|(member, segment)| member.as_str() == *segment)
        }
        None => true,
    }
}

fn named_operator_arity_fits_call(
    program: &TypedTrees,
    operator: &OperatorDefinition,
    argument_count: usize,
    has_value_receiver: bool,
) -> bool {
    let parameters = program.operator_parameters(operator);
    let positional = parameters.len();
    if has_value_receiver {
        return positional == argument_count + 1;
    }
    positional == argument_count
}

fn statement_static_receiver_segments<'program>(
    program: &'program TypedTrees,
    call: &crate::source_state::statement::TableCall,
) -> Option<Vec<&'program str>> {
    let receiver = program.statement_table.name_path_members(call.receiver);
    let receiver_resolves_to_namespace = call.receiver_symbol.is_valid()
        && matches!(
            program.symbols.get(call.receiver_symbol).kind,
            symbols::SymbolKind::Module
                | symbols::SymbolKind::BuiltinType
                | symbols::SymbolKind::Data
                | symbols::SymbolKind::Domain
                | symbols::SymbolKind::Machine
                | symbols::SymbolKind::Trait
        );
    let is_operator_namespace = !call.receiver_symbol.is_valid()
        && !receiver.is_empty()
        && program.operators().iter().any(|operator| {
            let operator_path = program.operator_path_members(operator.name);
            operator_path
                .split_last()
                .is_some_and(|(member, namespace)| {
                    member.as_str() == call.target.as_str()
                        && namespace.len() == receiver.len()
                        && namespace
                            .iter()
                            .zip(receiver.iter())
                            .all(|(expected, actual)| expected == actual)
                })
        });
    let is_static_namespace = receiver_resolves_to_namespace || is_operator_namespace;
    is_static_namespace.then(|| {
        receiver
            .iter()
            .map(|segment| segment.as_str())
            .collect::<Vec<_>>()
    })
}

/*
    A named call can denote a family of machines that share one path
    and differ in their operands, such as `float::to_bits(f32)` and
    `float::to_bits(f64)`. Symbol resolution leaves such a call without
    a unique target, and checking selects the member from the operand
    and result types. Two readers need the family before that
    selection: overload selection itself, and the declaration walker
    that decides which library declarations the checked program keeps.
    Both ask here, so a member the selector may choose is never one
    the projection already dropped.

    The path is the authored target, qualified by its static receiver
    (a module, type, domain, trait or machine). A value receiver names
    no declaration family. The source span only places the reference
    in its file, which decides which imports and namespaces it sees.
*/
pub fn named_call_family_path<'name>(
    program: &TypedTrees,
    target: &'name str,
    receiver_missing: bool,
    receiver: SymbolHandle,
) -> Option<std::borrow::Cow<'name, str>> {
    if receiver_missing {
        return Some(std::borrow::Cow::Borrowed(target));
    }
    if !receiver.is_valid()
        || !matches!(
            program.symbols.get(receiver).kind,
            symbols::SymbolKind::Module
                | symbols::SymbolKind::Data
                | symbols::SymbolKind::BuiltinType
                | symbols::SymbolKind::Domain
                | symbols::SymbolKind::Trait
                | symbols::SymbolKind::Machine
        )
    {
        return None;
    }
    Some(std::borrow::Cow::Owned(format!(
        "{}::{target}",
        program.symbols.display_path(receiver, "::")
    )))
}

pub fn named_expression_call_family_path<'call>(
    program: &TypedTrees,
    call: &'call crate::source_state::expression::TableCallExpression,
) -> Option<std::borrow::Cow<'call, str>> {
    if call.runtime_call.is_some() {
        return None;
    }
    let receiver = if call.receiver.is_valid() {
        match program.expression_table.expression(call.receiver) {
            crate::source_state::expression::ExpressionNode::Name(path) => {
                path.resolved_symbol().unwrap_or_else(SymbolHandle::invalid)
            }
            _ => SymbolHandle::invalid(),
        }
    } else {
        SymbolHandle::invalid()
    };
    named_call_family_path(
        program,
        call.target.as_str(),
        !call.receiver.is_valid(),
        receiver,
    )
}

pub fn named_statement_call_family_path<'call>(
    program: &TypedTrees,
    call: &'call crate::source_state::statement::TableCall,
) -> Option<std::borrow::Cow<'call, str>> {
    if call.runtime_call.is_some() {
        return None;
    }
    named_call_family_path(
        program,
        call.target.as_str(),
        call.receiver.is_empty(),
        call.receiver_symbol,
    )
}

/// A named transition target names a family by its single unqualified
/// member while symbol resolution has left it without a target.
pub fn named_transition_family_path(
    program: &TypedTrees,
    target: crate::source_state::statement::TransitionTargetHandle,
) -> Option<(&str, source_text::SourceSpan)> {
    let crate::source_state::statement::TransitionTargetNode::Named {
        path, source_span, ..
    } = program.statement_table.transition_target(target)
    else {
        return None;
    };
    if path.symbol.is_valid() {
        return None;
    }
    let [name] = program.statement_table.name_path_members(path.members) else {
        return None;
    };
    Some((name.as_str(), *source_span))
}

/// Every machine the family path names from `reference`, after
/// namespace and import precedence, before operand selection.
pub fn named_call_family_members(
    program: &TypedTrees,
    path: &str,
    reference: source_text::SourceSpan,
) -> Vec<SymbolHandle> {
    program.symbols.top_level_candidates_from_source(
        path,
        &[symbols::SymbolKind::Machine],
        reference,
    )
}
