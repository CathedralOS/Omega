/*
    Source-certified static namespaces for every invocation carrier.

    Ordinary expressions, statement calls and terminal targets share declaration
    selection, lexical shadowing and receiver erasure. Qualification retains its
    source authority and selected callable; it contributes no runtime argument.
*/

use crate::resolution::names::{
    lookup,
    qualified_calls::{StaticCallPrefix, static_call_prefix},
};
use crate::source_resolved::data::TypeParameter;
use crate::source_resolved::expression::{ExpressionHandle, ExpressionNode, ExpressionTable};
use crate::source_resolved::name::DiagnosticName;
use symbols::{SymbolHandle, SymbolKind};

/*
    Resolve an authored static path through ordinary source-owned selection.
    A package alias need not have a Module symbol: its loader-certified import
    already selects the exact declaration owner. A machine stands for the
    state `machine_entry_symbol` selects: the child spelled like the call
    when one exists, and `entry` otherwise. An unresolved member still
    claims the call with an invalid target so later passes see a selection,
    not a spelling.
    Every invocation carrier applies this one law: keeping the
    lookup in one place is what stops the two carriers from drifting apart.
*/
fn static_call_target(
    symbols: &crate::source_symbols::SymbolTable,
    receiver_name: &str,
    name: &str,
    reference: source_text::SourceSpan,
    lexical_head: SymbolHandle,
) -> Option<SymbolHandle> {
    // A leaf import selects the whole callable without exposing its
    // module as a bare name. Use that same source-owned selection for
    // every call form, without choosing among an ambiguous family.
    let candidates =
        symbols.top_level_candidates_from_source(name, super::SOURCE_CALL_KINDS, reference);
    // A root-owned qualified declaration need not introduce a separate
    // value or module for its written prefix. The source-visible complete
    // callable path supplies its static selection, including a root header.
    // A conformance-owned body keeps its selected-call owner; its source
    // namespace cannot replace that public route.
    let declared_owner = candidates.first().and_then(|first| {
        let owner = symbols.namespace_parent(*first);
        (owner.is_valid()
            && matches!(
                symbols.get(owner).kind,
                SymbolKind::Module | SymbolKind::Root
            )
            && candidates.iter().all(|candidate| {
                !symbols.get(*candidate).declaration_owner.is_valid()
                    && symbols.namespace_parent(*candidate) == owner
            }))
        .then_some(owner)
    });
    let namespace = symbols.find_top_level_by_name_and_kinds_from_source(
        receiver_name,
        &[SymbolKind::Module],
        reference,
    );
    if !namespace.is_some_and(|symbol| symbols.get(symbol).kind == SymbolKind::Module)
        && declared_owner.is_none()
    {
        // A source-free qualified operation has a declaration too. Only an
        // unbound namespace may reach that default; visible authored owners
        // retain their ordinary selection and never acquire builtin custody.
        if !lexical_head.is_valid()
            && symbols::BuiltinFunction::from_name(name)
                .is_some_and(symbols::BuiltinFunction::is_source_special_form)
        {
            return Some(super::calls::resolve_free_call_target_symbol(
                symbols,
                &DiagnosticName::from_str(name, reference),
            ));
        }
        return None;
    }
    Some(
        candidates
            .first()
            .copied()
            .filter(|first| candidates.iter().all(|candidate| candidate == first))
            .map(|symbol| {
                if symbols.get(symbol).kind == SymbolKind::Machine {
                    let call_target = name
                        .strip_prefix(receiver_name)
                        .and_then(|suffix| suffix.strip_prefix("::"))
                        .unwrap_or(name);
                    super::calls::machine_entry_symbol(symbols, symbol, call_target)
                } else {
                    symbol
                }
            })
            .unwrap_or_else(SymbolHandle::invalid),
    )
}

// Resolve only after the receiver's ordinary lexical visit. An unresolved
// receiver before that visit might still be a parameter or local, so a
// declaration-wide pass cannot safely erase it.
pub(in crate::resolution::names) fn normalize_expression_module_call(
    symbols: &crate::source_symbols::SymbolTable,
    binders: &[TypeParameter],
    expressions: &mut ExpressionTable,
    expression: ExpressionHandle,
) -> Option<SymbolHandle> {
    use crate::source_symbols::JoinedPath;
    let ExpressionNode::Call(call) = expressions.expression(expression) else {
        return None;
    };
    if !call.target_is_static || !call.receiver.is_valid() {
        return None;
    }
    let receiver_handle = call.receiver;
    let ExpressionNode::Name(path) = expressions.expression(call.receiver) else {
        return None;
    };
    if path.static_application.is_valid() {
        return None;
    }
    let path = *path;
    let receiver = expressions.name_path_members(path.members);
    match static_call_prefix(symbols, binders, receiver, path.head_symbol) {
        StaticCallPrefix::Namespace => {}
        StaticCallPrefix::KeepReceiver => return None,
        StaticCallPrefix::Owner(owner) => {
            expressions.set_name_path_member_symbol_at_offset(path.member_symbols, 0, owner);
            if let ExpressionNode::Name(path) = expressions.expression_mut(receiver_handle) {
                path.head_symbol = owner;
                path.symbol = owner;
            }
            expressions.set_unresolved_name(receiver_handle, Default::default());
            return None;
        }
    }
    if receiver.is_empty() {
        return None;
    }
    let receiver_name = receiver.joined_path();
    let mut reference = lookup::diagnostic_path_source_span(receiver);
    if reference.source_id == call.target.source_span().source_id {
        reference.span.end = call.target.source_span().span.end;
    }
    let name = format!("{receiver_name}::{}", call.target.as_str());
    let selected = static_call_target(symbols, &receiver_name, &name, reference, path.head_symbol)?;
    let mut prefix = String::new();
    for offset in 0..receiver.len() {
        if !prefix.is_empty() {
            prefix.push_str("::");
        }
        prefix.push_str(expressions.name_path_members(path.members)[offset].as_str());
        let module = symbols
            .find_top_level_by_name_and_kinds_from_source(&prefix, &[SymbolKind::Module], reference)
            .unwrap_or_default();
        expressions.set_name_path_member_symbol_at_offset(
            path.member_symbols,
            offset as u32,
            module,
        );
    }
    // The proven static qualifier is no longer a value operand. Retain its
    // scoped lookup outcome on the whole call, not as a missing value read
    // on the detached receiver (a leaf import need not expose that module).
    expressions.set_unresolved_name(receiver_handle, Default::default());
    if let ExpressionNode::Call(call) = expressions.expression_mut(expression) {
        call.receiver = ExpressionHandle::invalid();
        call.target = DiagnosticName::from_str(&name, reference);
        call.target_symbol = selected;
    }
    Some(selected)
}

pub(in crate::resolution::names) fn normalize_statement_module_call(
    symbols: &crate::source_symbols::SymbolTable,
    binders: &[TypeParameter],
    members: &arena::Arena<DiagnosticName>,
    call: &mut crate::source_resolved::statement::Call,
) -> Option<SymbolHandle> {
    use crate::source_symbols::JoinedPath;
    if !call.target_is_static || call.receiver.is_empty() {
        return None;
    }
    let receiver = members.span_or_empty(call.receiver);
    match static_call_prefix(symbols, binders, receiver, call.receiver_root_symbol) {
        StaticCallPrefix::Namespace => {}
        StaticCallPrefix::KeepReceiver => return None,
        StaticCallPrefix::Owner(owner) => {
            call.receiver_root_symbol = owner;
            call.receiver_symbol = owner;
            return None;
        }
    }
    let receiver_name = receiver.joined_path();
    let mut reference = lookup::diagnostic_path_source_span(receiver);
    if reference.source_id == call.target.source_span().source_id {
        reference.span.end = call.target.source_span().span.end;
    }
    let name = format!("{receiver_name}::{}", call.target.as_str());
    let selected = static_call_target(
        symbols,
        &receiver_name,
        &name,
        reference,
        call.receiver_root_symbol,
    )?;
    call.receiver = arena::HandleSpan::empty();
    call.receiver_symbol = SymbolHandle::invalid();
    call.receiver_root_symbol = SymbolHandle::invalid();
    call.target = DiagnosticName::from_str(&name, reference);
    call.target_symbol = selected;
    Some(selected)
}

/*
    Static qualification is settled before typed call construction. Keep the
    original authored occurrence and source span; the runtime path has only its
    selected callable coordinate, just as an ordinary normalized call does.
*/
pub(in crate::resolution::names) fn normalize_terminal_namespace(
    symbols: &crate::source_symbols::SymbolTable,
    binders: &[TypeParameter],
    members: &mut arena::Arena<DiagnosticName>,
    named: &mut crate::source_resolved::statement::NamedTransitionTarget,
) -> bool {
    use crate::source_symbols::JoinedPath;
    let path = members.span_or_empty(named.path);
    let Some((target, receiver)) = path
        .split_last()
        .filter(|(_, receiver)| !receiver.is_empty())
    else {
        return false;
    };
    match static_call_prefix(symbols, binders, receiver, named.head_symbol) {
        StaticCallPrefix::Namespace => {}
        StaticCallPrefix::KeepReceiver => return false,
        StaticCallPrefix::Owner(owner) => {
            named.receiver_symbol = owner;
            named.head_symbol = owner;
            return false;
        }
    }
    let receiver_name = receiver.joined_path();
    let reference = lookup::diagnostic_path_source_span(path);
    let name = format!("{receiver_name}::{}", target.as_str());
    let Some(selected) =
        static_call_target(symbols, &receiver_name, &name, reference, named.head_symbol)
    else {
        return false;
    };
    let invocation = super::transitions::terminal_call_target(symbols, selected);
    let mut canonical = arena::HandleSpan::empty();
    members.append_to_span(&mut canonical, DiagnosticName::from_str(&name, reference));
    named.path = canonical;
    named.symbol = invocation;
    named.head_symbol = invocation;
    named.receiver_symbol = SymbolHandle::invalid();
    true
}
