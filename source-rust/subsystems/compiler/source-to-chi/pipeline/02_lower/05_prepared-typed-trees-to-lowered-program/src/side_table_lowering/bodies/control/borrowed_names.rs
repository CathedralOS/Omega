// Collect borrowed local names from expressions and transition targets before lowering statements.

use super::*;

pub(super) fn collect_borrowed_local_names<'ctx>(
    context: &SideTableContext<'ctx>,
    statements: &[StatementHandle],
) -> Vec<&'ctx str> {
    let mut borrowed = Vec::new();
    for &statement_handle in statements {
        collect_borrowed_names_in_statement(context, statement_handle, &mut borrowed);
    }
    borrowed
}

pub(super) fn collect_borrowed_names_in_statement<'ctx>(
    context: &SideTableContext<'ctx>,
    statement_handle: StatementHandle,
    borrowed_names: &mut Vec<&'ctx str>,
) {
    let syntax = context.syntax;
    if !statement_handle.is_valid() {
        return;
    }
    match syntax.statements.statement(statement_handle) {
        StatementNode::LocalData(local_handle) => {
            collect_borrowed_names_in_expression(
                context,
                syntax.statements.local_data(*local_handle).initial_value,
                borrowed_names,
            );
        }
        StatementNode::Assignment(assignment) => {
            collect_borrowed_names_in_expression(context, assignment.target, borrowed_names);
            collect_borrowed_names_in_expression(context, assignment.value, borrowed_names);
        }
        StatementNode::Call(call) => {
            collect_borrowed_names_in_expression(context, call.expression, borrowed_names);
        }
        StatementNode::ProofOutputBindingStatement(proof_statement) => {
            collect_borrowed_names_in_expression(context, proof_statement.call, borrowed_names);
        }
        StatementNode::Expression(expression_handle) => {
            collect_borrowed_names_in_expression(context, *expression_handle, borrowed_names);
        }
        StatementNode::Transition(transition_handle) => {
            let transition = syntax.statements.transition(*transition_handle);
            if let TransitionGuardNode::When(expression) = transition.guard {
                collect_borrowed_names_in_expression(context, expression, borrowed_names);
            }
            collect_borrowed_names_in_transition_target(context, transition.target, borrowed_names);
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = syntax.statements.dispatch(*dispatch_handle);
            for &subject in syntax.statements.expression_handles(dispatch.subjects) {
                collect_borrowed_names_in_expression(context, subject, borrowed_names);
            }
            for arm in dispatch.arms.iter() {
                if let TransitionGuardNode::When(expression) = arm.guard {
                    collect_borrowed_names_in_expression(context, expression, borrowed_names);
                }
                collect_borrowed_names_in_transition_target(context, arm.target, borrowed_names);
            }
        }
        StatementNode::Assembly(_)
        | StatementNode::RootBinding(_)
        | StatementNode::AssemblyFact(_)
        | StatementNode::AuthoredAssembly(_) => {}
    }
}

pub(super) fn collect_borrowed_names_in_transition_target<'ctx>(
    context: &SideTableContext<'ctx>,
    target_handle: Handle<TransitionTargetNode>,
    borrowed_names: &mut Vec<&'ctx str>,
) {
    let syntax = context.syntax;
    if !target_handle.is_valid() {
        return;
    }
    let target = syntax.statements.transition_target(target_handle);
    if let Some(expression) = target.expression() {
        collect_borrowed_names_in_expression(context, expression, borrowed_names);
    }
}

pub(super) fn collect_borrowed_names_in_expression<'ctx>(
    context: &SideTableContext<'ctx>,
    expression_handle: ExpressionHandle,
    borrowed_names: &mut Vec<&'ctx str>,
) {
    let syntax = context.syntax;
    if !expression_handle.is_valid() {
        return;
    }
    let node = syntax.expressions.expression(expression_handle);
    let location = match node {
        ExpressionNode::Borrow(borrow) => Some(borrow.target),
        ExpressionNode::Call(call) => {
            super::super::storage_location_operand(context, expression_handle, call)
                .map(|(_, place)| place)
        }
        _ => None,
    };
    if let Some(mut root) = location {
        while root.is_valid() {
            match syntax.expressions.expression(root) {
                ExpressionNode::Name { members, .. } => {
                    let idents = syntax.expressions.identifier_path_members(*members);
                    if idents.len() == 1 {
                        let name = idents[0].as_str(syntax);
                        if !borrowed_names.contains(&name) {
                            borrowed_names.push(name);
                        }
                    }
                    break;
                }
                ExpressionNode::Indexed(index) => root = index.collection,
                ExpressionNode::Member(member_handle) => {
                    root = syntax.expressions.member(*member_handle).receiver
                }
                _ => break,
            }
        }
    }
    match node {
        ExpressionNode::Borrow(borrow) => {
            collect_borrowed_names_in_expression(context, borrow.target, borrowed_names);
        }
        ExpressionNode::Binary(binary_expression) => {
            collect_borrowed_names_in_expression(context, binary_expression.left, borrowed_names);
            collect_borrowed_names_in_expression(context, binary_expression.right, borrowed_names);
        }
        ExpressionNode::Unary(unary) => {
            collect_borrowed_names_in_expression(context, unary.operand, borrowed_names);
        }
        ExpressionNode::Cast(cast_handle) => {
            collect_borrowed_names_in_expression(
                context,
                syntax.expressions.cast(*cast_handle).value,
                borrowed_names,
            );
        }
        ExpressionNode::Call(call) => {
            collect_borrowed_names_in_expression(context, call.receiver, borrowed_names);
            collect_borrowed_names_in_expression(context, call.callee, borrowed_names);
            for &argument in syntax.expressions.expression_handles(call.arguments) {
                collect_borrowed_names_in_expression(context, argument, borrowed_names);
            }
        }
        ExpressionNode::Member(member_handle) => {
            collect_borrowed_names_in_expression(
                context,
                syntax.expressions.member(*member_handle).receiver,
                borrowed_names,
            );
        }
        ExpressionNode::Indexed(indexed) => {
            collect_borrowed_names_in_expression(context, indexed.collection, borrowed_names);
            collect_borrowed_names_in_expression(context, indexed.index, borrowed_names);
        }
        ExpressionNode::ArrayLiteral(elements) => {
            for &element in syntax.expressions.expression_handles(*elements) {
                collect_borrowed_names_in_expression(context, element, borrowed_names);
            }
        }
        ExpressionNode::StructLiteral(lit_handle) => {
            let literal = syntax.expressions.struct_literal(*lit_handle);
            for field in syntax.expressions.struct_fields(literal.fields) {
                collect_borrowed_names_in_expression(context, field.value, borrowed_names);
            }
        }
        ExpressionNode::Block(block) => {
            for &statement in syntax.statements.block_statements(block.statements) {
                collect_borrowed_names_in_statement(context, statement, borrowed_names);
            }
            collect_borrowed_names_in_expression(context, block.tail, borrowed_names);
        }
        ExpressionNode::Match(match_expr) => {
            for &capture_handle in syntax.expressions.match_captures(*match_expr) {
                let capture = syntax.expressions.match_subject(capture_handle);
                collect_borrowed_names_in_expression(context, capture.subject, borrowed_names);
            }
            for arm in syntax.expressions.match_arms(match_expr.arms) {
                collect_borrowed_names_in_expression(context, arm.value, borrowed_names);
            }
        }
        ExpressionNode::Membership(membership_handle) => {
            collect_borrowed_names_in_expression(
                context,
                syntax.expressions.membership(*membership_handle).value,
                borrowed_names,
            );
        }
        ExpressionNode::Range(range) => {
            collect_borrowed_names_in_expression(context, range.start, borrowed_names);
            collect_borrowed_names_in_expression(context, range.end, borrowed_names);
        }
        ExpressionNode::SavedSubject(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::String(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => {}
    }
}
