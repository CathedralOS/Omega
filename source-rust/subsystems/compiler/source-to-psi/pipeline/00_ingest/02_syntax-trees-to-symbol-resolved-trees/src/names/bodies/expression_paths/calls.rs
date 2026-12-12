use crate::source_symbols::SymbolTable;
use symbols::{SymbolHandle, SymbolKind};

use super::receivers::resolve_expression_table_receiver_path_symbols;
use crate::names::scopes::MachineScope;
use crate::names::targets::resolve_call_target_symbol;

/// Recognize a static callback result-relation projection `F::ensures(...)`
/// where `F` resolves to a `SymbolKind::MachineParameter` in scope.
pub(in crate::names) fn resolve_callback_result_relation(
    machine: &MachineScope<'_>,
    state_symbol: SymbolHandle,
    call: &crate::source_resolved::expression::TableCallExpression,
    expression_table: &crate::source_resolved::expression::ExpressionTable,
    symbols: &SymbolTable,
) -> Option<SymbolHandle> {
    if !call.target_is_static || !call.receiver.is_valid() || call.target.as_str() != "ensures" {
        return None;
    }
    let crate::source_resolved::expression::ExpressionNode::Name(path) =
        expression_table.expression(call.receiver)
    else {
        return None;
    };
    if path.static_application.is_valid()
        || expression_table.name_path_members(path.members).len() != 1
    {
        return None;
    }
    let (_, receiver_symbol) = resolve_expression_table_receiver_path_symbols(
        symbols,
        machine,
        state_symbol,
        expression_table,
        call.receiver,
    );
    (receiver_symbol.is_valid()
        && symbols.get(receiver_symbol).kind == SymbolKind::MachineParameter)
        .then_some(receiver_symbol)
}

pub(in crate::names) fn resolve_expression_table_call_target_symbol(
    machine: &MachineScope<'_>,
    parameters: &[crate::source_resolved::signature::StateParameter],
    state_symbol: SymbolHandle,
    call: &crate::source_resolved::expression::TableCallExpression,
    expression_table: &crate::source_resolved::expression::ExpressionTable,
    child_type_references: &arena::RetainedArena<crate::source_resolved::types::TypeReference>,
    symbols: &SymbolTable,
) -> SymbolHandle {
    if crate::source_resolved::callable_values::callee_uses_value_binding(
        symbols,
        expression_table,
        call.callee,
    ) {
        return SymbolHandle::invalid();
    }
    if call.receiver.is_valid() {
        match classify_receiver_dispatch(expression_table, call.receiver) {
            ReceiverDispatchKind::NeedsResultType => return SymbolHandle::invalid(),
            ReceiverDispatchKind::Projected => {
                return super::projected_receivers::call_target(
                    machine,
                    parameters,
                    state_symbol,
                    call,
                    expression_table,
                    child_type_references,
                    symbols,
                );
            }
            ReceiverDispatchKind::Ordinary => {}
        }
        let (_, receiver_symbol) = resolve_expression_table_receiver_path_symbols(
            symbols,
            machine,
            state_symbol,
            expression_table,
            call.receiver,
        );
        // A file alias scopes the member lookup as well as its data owner.
        // Keep the receiver in the call so typing can check the selected header.
        if call.target_is_static
            && receiver_symbol.is_valid()
            && symbols.get(receiver_symbol).kind == SymbolKind::Data
            && let crate::source_resolved::expression::ExpressionNode::Name(path) =
                expression_table.expression(call.receiver)
            && let [owner] = expression_table.name_path_members(path.members)
            && owner.as_str().starts_with('|')
        {
            let qualified = format!("{}::{}", owner.as_str(), call.target.as_str());
            let attachments = machine.attached_machines;
            let eligible = attachments.positions_for_owner(receiver_symbol);
            if let Some(selected) = symbols.find_top_level_by_name_and_kinds_from_source_matching(
                &qualified,
                &[SymbolKind::Machine],
                call.target.source_span(),
                |candidate| {
                    eligible
                        .iter()
                        .any(|&index| attachments.list[index].machine == candidate)
                },
            ) {
                return crate::names::targets::machine_entry_symbol(
                    symbols,
                    selected,
                    call.target.as_str(),
                );
            }
        }
        let resolved = resolve_call_target_symbol(
            machine,
            parameters,
            true,
            receiver_symbol,
            &call.target,
            child_type_references,
            symbols,
        );
        if resolved.is_valid() {
            return resolved;
        }

        if (!receiver_symbol.is_valid()
            || matches!(symbols.get(receiver_symbol).kind, SymbolKind::Domain))
            && let crate::source_resolved::expression::ExpressionNode::Name(path) =
                expression_table.expression(call.receiver)
            && !path.static_application.is_valid()
            && let [owner] = expression_table.name_path_members(path.members)
        {
            return crate::names::lookup::call_target_for_attached_data(
                symbols,
                owner.as_str(),
                call.target.as_str(),
                call.target.source_span(),
            );
        }
        return SymbolHandle::invalid();
    }

    resolve_call_target_symbol(
        machine,
        parameters,
        false,
        SymbolHandle::invalid(),
        &call.target,
        child_type_references,
        symbols,
    )
}

enum ReceiverDispatchKind {
    Ordinary,
    Projected,
    NeedsResultType,
}

fn classify_receiver_dispatch(
    expressions: &crate::source_resolved::expression::ExpressionTable,
    mut receiver: crate::source_resolved::expression::ExpressionHandle,
) -> ReceiverDispatchKind {
    use crate::source_resolved::expression::ExpressionNode;
    let mut saw_projection = false;
    loop {
        receiver = match expressions.expression(receiver) {
            ExpressionNode::Call(_) => return ReceiverDispatchKind::NeedsResultType,
            ExpressionNode::Indexed(indexed) => {
                saw_projection = true;
                indexed.collection
            }
            ExpressionNode::Member(member) => {
                if member.case_variant.is_some() {
                    saw_projection = true;
                }
                member.receiver
            }
            ExpressionNode::Borrow(borrow) => borrow.target,
            _ => {
                return if saw_projection {
                    ReceiverDispatchKind::Projected
                } else {
                    ReceiverDispatchKind::Ordinary
                };
            }
        };
    }
}
