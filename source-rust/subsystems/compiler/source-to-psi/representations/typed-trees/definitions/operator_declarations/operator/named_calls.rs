use crate::source_state::TypedTrees;
use crate::source_state::declarations::operator::OperatorDefinition;
use crate::source_state::name::Identifier;
use symbols::SymbolHandle;

fn is_static_namespace_kind(kind: symbols::SymbolKind) -> bool {
    matches!(
        kind,
        symbols::SymbolKind::Module
            | symbols::SymbolKind::BuiltinType
            | symbols::SymbolKind::Data
            | symbols::SymbolKind::Domain
            | symbols::SymbolKind::Machine
            | symbols::SymbolKind::Trait
    )
}

fn expression_call_use_site(
    program: &TypedTrees,
    call: &crate::source_state::expression::TableCallExpression,
    argument_handles: &[crate::source_state::expression::ExpressionHandle],
) -> source_text::SourceSpan {
    call.receiver
        .is_valid()
        .then(|| program.expression_table.source_span(call.receiver))
        .filter(|span| span.span.start != span.span.end)
        .or_else(|| {
            argument_handles
                .iter()
                .map(|argument| program.expression_table.source_span(*argument))
                .find(|span| span.span.start != span.span.end)
        })
        .unwrap_or_default()
}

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
    if program.operators().is_empty() && program.machine_token_bindings().is_empty() {
        return None;
    }
    let static_receiver_segments = expression_static_receiver_segments(program, call);
    let has_value_receiver = call.receiver.is_valid() && static_receiver_segments.is_none();
    let argument_handles = program.expression_table.expression_handles(call.arguments);
    let argument_count = argument_handles.len();
    let mut use_site = None;
    let mut selected = None;
    for operator in program
        .operators()
        .iter()
        .chain(program.machine_token_bindings())
    {
        if named_operator_is_visible_candidate(
            program,
            operator,
            &mut use_site,
            || expression_call_use_site(program, call, argument_handles),
            static_receiver_segments,
            call.target.as_str(),
            argument_count,
            has_value_receiver,
        ) {
            if selected.is_some() {
                return None;
            }
            selected = Some(operator);
        }
    }
    selected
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
            .operator_definitions_by_symbol(call.target_symbol)
            .chain(program.machine_token_bindings_by_symbol(call.target_symbol))
            .collect();
    }
    if program.operators().is_empty() && program.machine_token_bindings().is_empty() {
        return Vec::new();
    }
    let static_receiver_segments = expression_static_receiver_segments(program, call);
    let has_value_receiver = call.receiver.is_valid() && static_receiver_segments.is_none();
    let argument_handles = program.expression_table.expression_handles(call.arguments);
    let argument_count = argument_handles.len();
    let mut use_site = None;
    program
        .operators()
        .iter()
        .chain(program.machine_token_bindings())
        .filter(|operator| {
            named_operator_is_visible_candidate(
                program,
                operator,
                &mut use_site,
                || expression_call_use_site(program, call, argument_handles),
                static_receiver_segments,
                call.target.as_str(),
                argument_count,
                has_value_receiver,
            )
        })
        .collect()
}

#[allow(clippy::too_many_arguments)]
fn named_operator_is_visible_candidate(
    program: &TypedTrees,
    operator: &OperatorDefinition,
    use_site: &mut Option<source_text::SourceSpan>,
    compute_use_site: impl FnOnce() -> source_text::SourceSpan,
    static_receiver_segments: Option<&[Identifier]>,
    target_name: &str,
    argument_count: usize,
    has_value_receiver: bool,
) -> bool {
    if !named_operator_arity_fits_call(program, operator, argument_count, has_value_receiver)
        || !named_operator_path_matches_call(
            program,
            operator,
            static_receiver_segments,
            target_name,
        )
    {
        return false;
    }
    let site = *use_site.get_or_insert_with(compute_use_site);
    program
        .symbols
        .source_reference_can_see_symbol(site, operator.symbol)
}

pub fn selected_named_expression_call_has_no_runtime_receiver(
    program: &TypedTrees,
    call: &crate::source_state::expression::TableCallExpression,
) -> bool {
    let arguments = program.expression_table.expression_handles(call.arguments);
    if arguments.len() != call.arguments.count() as usize {
        return false;
    }
    let Some(operator) = resolve_named_expression_call(program, call) else {
        return false;
    };
    let parameters = program.operator_parameters(operator);
    if arguments.len() != parameters.len() {
        return false;
    }
    if !call.receiver.is_valid() {
        return named_operator_path_matches_call(program, operator, None, call.target.as_str());
    }
    let Some(namespace) = expression_static_receiver_segments(program, call) else {
        return false;
    };
    named_operator_path_matches_call(program, operator, Some(namespace), call.target.as_str())
}

fn expression_static_receiver_segments<'program>(
    program: &'program TypedTrees,
    call: &crate::source_state::expression::TableCallExpression,
) -> Option<&'program [Identifier]> {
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
        && is_static_namespace_kind(program.symbols.get(path.symbol).kind);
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
                            && namespace == receiver_members.into()
                    })
            });
    (is_known_static_namespace || is_operator_namespace).then_some(receiver_members)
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
            .operator_definitions_by_symbol(call.target_symbol)
            .collect();
    }
    if program.operators().is_empty() {
        return Vec::new();
    }
    let static_segments = statement_static_receiver_segments(program, call);
    let has_value_receiver = !program
        .statement_table
        .name_path_members(call.receiver)
        .is_empty()
        && static_segments.is_none();
    let argument_handles = program.statement_table.expression_handles(call.arguments);
    let argument_count = argument_handles.len();
    let mut use_site = None;
    program
        .operators()
        .iter()
        .filter(|operator| {
            named_operator_is_visible_candidate(
                program,
                operator,
                &mut use_site,
                || {
                    argument_handles
                        .iter()
                        .map(|argument| program.expression_table.source_span(*argument))
                        .find(|span| span.span.start != span.span.end)
                        .unwrap_or_default()
                },
                static_segments,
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
    static_receiver_segments: Option<&[Identifier]>,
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
        Some(segments) => prefix == segments.into(),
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
) -> Option<&'program [Identifier]> {
    let receiver = program.statement_table.name_path_members(call.receiver);
    let receiver_resolves_to_namespace = call.receiver_symbol.is_valid()
        && is_static_namespace_kind(program.symbols.get(call.receiver_symbol).kind);
    let is_operator_namespace = !call.receiver_symbol.is_valid()
        && !receiver.is_empty()
        && program.operators().iter().any(|operator| {
            let operator_path = program.operator_path_members(operator.name);
            operator_path
                .split_last()
                .is_some_and(|(member, namespace)| {
                    member.as_str() == call.target.as_str() && namespace == receiver.into()
                })
        });
    (receiver_resolves_to_namespace || is_operator_namespace).then_some(receiver)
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
    if !receiver.is_valid() || !is_static_namespace_kind(program.symbols.get(receiver).kind) {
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
