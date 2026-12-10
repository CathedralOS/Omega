//! Calls in a computed type operand select the same specialization as calls in a body.

use super::sites::Site;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::references::collect_authored_program_type_occurrences;
use crate::source_state::types::TypeReferenceNode;
use crate::source_state::{SubtreeEdges, TypedTrees};
use symbols::SymbolHandle;

#[inline]
fn expression_order(handle: ExpressionHandle) -> (u32, u32) {
    (handle.arena_index(), handle.generation())
}

#[inline]
fn contains_expression(set: &[ExpressionHandle], handle: ExpressionHandle) -> bool {
    set.binary_search_by_key(&expression_order(handle), |&h| expression_order(h))
        .is_ok()
}

#[inline]
fn insert_expression(set: &mut Vec<ExpressionHandle>, handle: ExpressionHandle) -> bool {
    match set.binary_search_by_key(&expression_order(handle), |&h| expression_order(h)) {
        Ok(_) => false,
        Err(slot) => {
            set.insert(slot, handle);
            true
        }
    }
}

pub(super) fn call_sites(program: &TypedTrees) -> Vec<(SymbolHandle, Site)> {
    // Most programs have no generic calls inside computed type operands.
    // Pre-scan the flat type-reference table so we skip the full-program AST
    // occurrence walk (`collect_authored_program_type_occurrences`) whenever
    // no `ConstExpression` root contains a generic call.
    let mut checked_roots: Vec<ExpressionHandle> = Vec::new();
    let mut candidate_roots: Vec<ExpressionHandle> = Vec::new();
    for (_, node) in program.type_reference_table.type_reference_rows_from(0) {
        let TypeReferenceNode::ConstExpression(root) = node else {
            continue;
        };
        if !insert_expression(&mut checked_roots, *root) {
            continue;
        }
        let mut has_generic_call = false;
        program.subtree_for_each(*root, SubtreeEdges::default(), |_, expr| {
            if !has_generic_call
                && let ExpressionNode::Call(call) = expr
                && !call.machine_arguments.is_empty()
            {
                has_generic_call = true;
            }
        });
        if has_generic_call {
            insert_expression(&mut candidate_roots, *root);
        }
    }
    if candidate_roots.is_empty() {
        return Vec::new();
    }

    let mut sites = Vec::new();
    let mut roots: Vec<ExpressionHandle> = Vec::new();
    let mut seen: Vec<ExpressionHandle> = Vec::new();
    for occurrence in collect_authored_program_type_occurrences(program) {
        let TypeReferenceNode::ConstExpression(root) = program
            .type_reference_table
            .type_reference(occurrence.reference)
        else {
            continue;
        };
        if contains_expression(&candidate_roots, *root) && insert_expression(&mut roots, *root) {
            program.subtree_for_each(*root, SubtreeEdges::default(), |handle, node| {
                if let ExpressionNode::Call(call) = node
                    && !call.machine_arguments.is_empty()
                    && insert_expression(&mut seen, handle)
                {
                    sites.push((occurrence.lexical_owner, Site::Expression(handle)));
                }
            });
        }
    }
    sites
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::expression::{StaticMachineArgument, TableCallExpression};
    use crate::source_state::machine::Machine;
    use crate::source_state::name::Identifier;
    use crate::source_state::signature::StateParameter;
    use crate::source_state::state::State;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn call_sites_skips_plain_const_expressions_and_finds_generic_calls() {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let decls = builder.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("holder")),
                (SymbolKind::Machine, SymbolNameRef::Static("helper")),
            ],
        );
        let holder = decls.handle_at(0);
        let helper = decls.handle_at(1);
        let holder_children = builder.insert_children(
            holder,
            [(SymbolKind::State, SymbolNameRef::Static("entry"))],
        );
        let entry = holder_children.handle_at(0);
        let param_children =
            builder.insert_children(entry, [(SymbolKind::Parameter, SymbolNameRef::Static("x"))]);
        let param_sym = param_children.handle_at(0);

        let mut program = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let plain_expr = program
            .expression_table
            .insert(ExpressionNode::Boolean(true));
        let plain_ty = program
            .type_reference_table
            .insert(TypeReferenceNode::ConstExpression(plain_expr));
        let mut state = State {
            symbol: entry,
            name: Identifier::generated("entry"),
            ..Default::default()
        };
        program.push_state_parameter(
            &mut state,
            StateParameter {
                symbol: param_sym,
                name: Identifier::generated("x"),
                type_reference: plain_ty,
                ..Default::default()
            },
        );
        let mut machine = Machine {
            symbol: holder,
            name: Identifier::generated("holder"),
            ..Default::default()
        };
        program.push_machine_state(&mut machine, state);
        program.push_machine(machine);

        // No generic call inside any `ConstExpression`: fast path returns empty.
        assert!(call_sites(&program).is_empty());

        // Add a `ConstExpression` holding a generic call and verify it is found
        // with the enclosing state's lexical owner.
        let generic_call = program
            .expression_table
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                target_symbol: helper,
                target: Identifier::generated("helper"),
                machine_arguments: Box::from([StaticMachineArgument::default()]),
                ..Default::default()
            })));
        let call_ty = program
            .type_reference_table
            .insert(TypeReferenceNode::ConstExpression(generic_call));
        let state_handle = program.machines()[0].states.handle_at(0);
        program.machine_states.get_mut(state_handle).return_type = call_ty;

        let found = call_sites(&program);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].0, holder);
        assert!(matches!(found[0].1, Site::Expression(h) if h == generic_call));
    }
}
