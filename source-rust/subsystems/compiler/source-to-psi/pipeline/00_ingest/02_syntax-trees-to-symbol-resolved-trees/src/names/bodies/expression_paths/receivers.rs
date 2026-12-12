use crate::names::scopes::MachineScope;
use crate::source_symbols::SymbolTable;
use symbols::{SymbolHandle, SymbolKind};

use crate::names::lookup::{
    child_indexed_symbol_by_kinds, child_or_attached_data_child_symbol_by_kinds,
};
use crate::names::paths::{invalid_symbol_pair, resolve_state_scoped_table_path};
use crate::source_resolved::expression::ExpressionNode;

/*
    The member kinds a receiver path may resolve through — fields, states,
    parameters and variants.
*/
const RECEIVER_MEMBER_KINDS: &[SymbolKind] = &[
    SymbolKind::Field,
    SymbolKind::State,
    SymbolKind::Parameter,
    SymbolKind::Variant,
];

/// A data head selects common fields; a case head selects only its payload.
/// Sibling payload namespaces never participate, and duplicate spellings do
/// not become declaration-order selection.
pub(in crate::names) fn pattern_field_symbol(
    symbols: &SymbolTable,
    head: SymbolHandle,
    spelling: &str,
) -> SymbolHandle {
    if !head.is_valid() {
        return SymbolHandle::invalid();
    }
    let mut fields = symbols
        .child_handles(head)
        .into_iter()
        .flatten()
        .filter(|field| {
            symbols.get(*field).kind == SymbolKind::Field && symbols.name(*field) == spelling
        });
    let Some(field) = fields.next() else {
        return SymbolHandle::invalid();
    };
    if fields.next().is_some() {
        SymbolHandle::invalid()
    } else {
        field
    }
}

/*
    Retain the field identities selected by a resolved pattern head. Contracts
    and executable matches carry the same selectors into type checking.
*/
pub(in crate::names) fn assign_pattern_field_symbols(
    symbols: &SymbolTable,
    expression_table: &mut crate::source_resolved::expression::ExpressionTable,
    pattern: crate::source_resolved::expression::TableDestructurePattern,
) {
    if pattern.fields.is_empty() {
        return;
    }
    let head = expression_table
        .name_path_node(pattern.head)
        .map(|path| path.symbol)
        .unwrap_or_default();
    for offset in 0..pattern.fields.count() {
        let field = &expression_table.match_fields(pattern.fields)[offset as usize];
        let field_symbol = pattern_field_symbol(symbols, head, field.member.as_str());
        if field.field_symbol != field_symbol {
            let field_handle = pattern.fields.handle_at(offset);
            expression_table.match_field_mut(field_handle).field_symbol = field_symbol;
        }
    }
}

/// A binding from a match arm belongs to the exact constructor its arm
/// selected, both in a machine and in a mathematical definition.
pub(in crate::names) fn saved_payload_field_symbol(
    symbols: &SymbolTable,
    expressions: &crate::source_resolved::expression::ExpressionTable,
    receiver: crate::source_resolved::expression::ExpressionHandle,
    member: &crate::source_resolved::name::DiagnosticName,
) -> Option<SymbolHandle> {
    let ExpressionNode::SavedSubject(saved) = expressions.expression(receiver) else {
        return None;
    };
    if saved.component == language_core::PatternComponent::Case {
        return Some(SymbolHandle::invalid());
    }
    let head = expressions
        .name_path_node(saved.pattern_head)
        .map(|path| path.symbol)
        .unwrap_or_default();
    Some(pattern_field_symbol(symbols, head, member.as_str()))
}

pub(in crate::names) fn resolve_expression_table_member_symbol(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    state_symbol: SymbolHandle,
    expression_table: &crate::source_resolved::expression::ExpressionTable,
    receiver: crate::source_resolved::expression::ExpressionHandle,
    member: &crate::source_resolved::name::DiagnosticName,
) -> SymbolHandle {
    if let Some(field) = saved_payload_field_symbol(symbols, expression_table, receiver, member) {
        return field;
    }
    let (_, receiver_symbol) = receiver_path_symbols(
        symbols,
        machine,
        state_symbol,
        expression_table,
        receiver,
        None,
    );
    if !receiver_symbol.is_valid() {
        return SymbolHandle::invalid();
    }

    child_or_attached_data_child_symbol_by_kinds(
        symbols,
        receiver_symbol,
        RECEIVER_MEMBER_KINDS,
        member.as_str(),
    )
}

/* Resolve a receiver expression to its lexical head and selected leaf. */
pub(in crate::names) fn resolve_expression_table_receiver_path_symbols(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    state_symbol: SymbolHandle,
    expression_table: &crate::source_resolved::expression::ExpressionTable,
    receiver: crate::source_resolved::expression::ExpressionHandle,
) -> (SymbolHandle, SymbolHandle) {
    receiver_path_symbols(
        symbols,
        machine,
        state_symbol,
        expression_table,
        receiver,
        None,
    )
}

/*
    One walk over a receiver expression. `indexed_last_member` carries the
    receiver's possible indexed tail: the outermost `Indexed` supplies it
    (`items[index]`), and only the final member's lookup consults the indexed
    declaration form. Names, members and borrows resolve the same way
    otherwise, and a nested index inside another index has no declaration form.
    A matched subject resolves through its pattern head, a declaration path
    rather than an indexed element, and its selected member through the
    structural head's own field roster.
*/
fn receiver_path_symbols(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    state_symbol: SymbolHandle,
    expression_table: &crate::source_resolved::expression::ExpressionTable,
    receiver: crate::source_resolved::expression::ExpressionHandle,
    indexed_last_member: Option<i64>,
) -> (SymbolHandle, SymbolHandle) {
    use crate::source_resolved::expression::ExpressionNode;
    match expression_table.expression(receiver) {
        ExpressionNode::SavedSubject(saved) if indexed_last_member.is_none() => {
            receiver_path_symbols(
                symbols,
                machine,
                state_symbol,
                expression_table,
                saved.pattern_head,
                None,
            )
        }
        ExpressionNode::Name(path) if path.reserved_result_of.is_valid() => {
            // The ordinary result name has no value symbol. Its exact
            // contract owner and declared type select this nominal root.
            let result = machine.contract_result_data;
            if path.reserved_result_of == state_symbol
                && indexed_last_member.is_none()
                && result.is_valid()
                && symbols.get(result).kind == SymbolKind::Data
            {
                (state_symbol, result)
            } else {
                invalid_symbol_pair()
            }
        }
        ExpressionNode::Name(path)
            if indexed_last_member.is_none() && !path.static_application.is_valid() =>
        {
            if path.head_symbol.is_valid() {
                (path.head_symbol, path.symbol)
            } else {
                // The name's lexical visit already ruled out prior locals
                // and parameters. A later local cannot reopen that answer.
                resolve_state_scoped_table_path(
                    symbols,
                    machine.symbol,
                    SymbolHandle::invalid(),
                    expression_table,
                    path,
                    None,
                )
            }
        }
        ExpressionNode::Name(path) => resolve_state_scoped_table_path(
            symbols,
            machine.symbol,
            state_symbol,
            expression_table,
            path,
            indexed_last_member,
        ),
        ExpressionNode::Member(member) => {
            let (head_symbol, receiver_symbol) = receiver_path_symbols(
                symbols,
                machine,
                state_symbol,
                expression_table,
                member.receiver,
                None,
            );
            if !receiver_symbol.is_valid() {
                return invalid_symbol_pair();
            }
            let member_symbol = match indexed_last_member {
                Some(index) => child_indexed_symbol_by_kinds(
                    symbols,
                    receiver_symbol,
                    RECEIVER_MEMBER_KINDS,
                    member.member.as_str(),
                    index,
                ),
                None if matches!(
                    expression_table.expression(member.receiver),
                    ExpressionNode::SavedSubject(_)
                ) =>
                {
                    pattern_field_symbol(symbols, receiver_symbol, member.member.as_str())
                }
                None => child_or_attached_data_child_symbol_by_kinds(
                    symbols,
                    receiver_symbol,
                    RECEIVER_MEMBER_KINDS,
                    member.member.as_str(),
                ),
            };

            if member_symbol.is_valid() {
                (head_symbol, member_symbol)
            } else {
                invalid_symbol_pair()
            }
        }
        ExpressionNode::Borrow(inner) => receiver_path_symbols(
            symbols,
            machine,
            state_symbol,
            expression_table,
            inner.target,
            indexed_last_member,
        ),
        ExpressionNode::Indexed(indexed) if indexed_last_member.is_none() => {
            let ExpressionNode::Integer(index) = expression_table.expression(indexed.index) else {
                return invalid_symbol_pair();
            };
            let Some(index) = index.value_i64() else {
                return invalid_symbol_pair();
            };

            receiver_path_symbols(
                symbols,
                machine,
                state_symbol,
                expression_table,
                indexed.collection,
                Some(index),
            )
        }
        _ => invalid_symbol_pair(),
    }
}
