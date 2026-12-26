//! Visit executable expressions of one frozen machine, retaining authored handles.
//! Pass a guard evaluator to prune statically unreachable transition arms.

// Support module providing pre-order expression traversal over frozen machines, statements, and expressions.

use crate::SyntaxTrees;
use crate::expression::{ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern};
use crate::item::{Machine, MachineBody};
use crate::statement::{StatementHandle, StatementNode, TransitionGuardNode};

pub fn visit_machine_expressions(
    syntax: &SyntaxTrees,
    machine: &Machine,
    default_body: Option<MachineBody>,
    guard_value: &impl Fn(ExpressionHandle) -> Option<bool>,
    visit: &mut impl FnMut(ExpressionHandle),
) {
    if let Some(body) = default_body {
        for &statement in syntax.items.statements(body.statements) {
            visit_statement_expressions(syntax, statement, guard_value, visit);
        }
    }
    for &state_handle in syntax.items.state_handles(machine.states) {
        let state = syntax.items.state(state_handle);
        for &statement_handle in syntax.items.statements(state.statements) {
            visit_statement_expressions(syntax, statement_handle, guard_value, visit);
        }
    }
}

fn visit_statement_expressions(
    syntax: &SyntaxTrees,
    statement_handle: StatementHandle,
    guard_value: &impl Fn(ExpressionHandle) -> Option<bool>,
    visit: &mut impl FnMut(ExpressionHandle),
) {
    if !statement_handle.is_valid() {
        return;
    }
    match syntax.statements.statement(statement_handle) {
        StatementNode::Expression(expression) => visit_expression_tree(syntax, *expression, visit),
        StatementNode::Assignment(assignment) => {
            visit_expression_tree(syntax, assignment.target, visit);
            visit_expression_tree(syntax, assignment.value, visit);
        }
        StatementNode::Call(call) => visit_expression_tree(syntax, call.expression, visit),
        StatementNode::LocalData(local_handle) => {
            let local = syntax.statements.local_data(*local_handle);
            visit_expression_tree(syntax, local.initial_value, visit);
        }
        StatementNode::AssemblyFact(fact) => {
            visit_expression_tree(syntax, fact.expression, visit);
        }
        StatementNode::ProofOutputBindingStatement(binding) => {
            visit_expression_tree(syntax, binding.call, visit);
        }
        StatementNode::RootBinding(binding_handle) => {
            let binding = syntax.statements.root_binding(*binding_handle);
            visit_expression_tree(syntax, binding.receiver, visit);
            visit_expression_tree(syntax, binding.implementation_operand, visit);
        }
        StatementNode::Transition(transition_handle) => {
            let transition = syntax.statements.transition(*transition_handle);
            for pattern in syntax.statements.transition_patterns(transition.patterns) {
                visit_expression_tree(syntax, pattern.subject, visit);
                visit_expression_tree(syntax, pattern.pattern.head, visit);
                for field in syntax.expressions.match_fields(pattern.pattern.fields) {
                    if let MatchFieldAction::Equal(value) = field.action {
                        visit_expression_tree(syntax, value, visit);
                    }
                }
                visit_expression_tree(syntax, pattern.pattern.guard, visit);
            }
            if let TransitionGuardNode::When(guard) = transition.guard {
                visit_expression_tree(syntax, guard, visit);
            }
            for target_handle in transition.targets() {
                if let Some(target_expression) = syntax
                    .statements
                    .transition_target(target_handle)
                    .expression()
                {
                    visit_expression_tree(syntax, target_expression, visit);
                }
            }
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = syntax.statements.dispatch(*dispatch_handle);
            // Subjectless dispatches are ordered guard ladders: skip arms whose
            // guard evaluates statically false, and stop after the first arm proven true.
            if dispatch.subjects.is_empty() {
                for arm in dispatch.arms.iter() {
                    let selected = match arm.guard {
                        TransitionGuardNode::Always => Some(true),
                        TransitionGuardNode::When(guard) => {
                            visit_expression_tree(syntax, guard, visit);
                            guard_value(guard)
                        }
                    };
                    if selected != Some(false)
                        && let Some(target) =
                            syntax.statements.transition_target(arm.target).expression()
                    {
                        visit_expression_tree(syntax, target, visit);
                    }
                    if selected == Some(true) {
                        break;
                    }
                }
                return;
            }
            dispatch.visit_operands(syntax, |operand| {
                visit_expression_tree(syntax, operand, visit);
            });
        }
        StatementNode::Assembly(_) | StatementNode::AuthoredAssembly(_) => {}
    }
}

pub fn visit_expression_tree(
    syntax: &SyntaxTrees,
    expression: ExpressionHandle,
    visit: &mut impl FnMut(ExpressionHandle),
) {
    if !expression.is_valid() {
        return;
    }
    visit(expression);
    match syntax.expressions.expression(expression) {
        ExpressionNode::Boolean(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => {}
        ExpressionNode::Unary(unary) => {
            visit_expression_tree(syntax, unary.operand, visit);
        }
        ExpressionNode::Binary(binary) => {
            visit_expression_tree(syntax, binary.left, visit);
            visit_expression_tree(syntax, binary.right, visit);
        }
        ExpressionNode::Cast(cast_handle) => {
            let cast = syntax.expressions.cast(*cast_handle);
            visit_expression_tree(syntax, cast.value, visit);
        }
        ExpressionNode::Borrow(borrow) => {
            visit_expression_tree(syntax, borrow.target, visit);
        }
        ExpressionNode::Indexed(indexed) => {
            visit_expression_tree(syntax, indexed.collection, visit);
            visit_expression_tree(syntax, indexed.index, visit);
        }
        ExpressionNode::Range(range) => {
            visit_expression_tree(syntax, range.start, visit);
            visit_expression_tree(syntax, range.end, visit);
        }
        ExpressionNode::Membership(membership_handle) => {
            let membership = syntax.expressions.membership(*membership_handle);
            visit_expression_tree(syntax, membership.value, visit);
        }
        ExpressionNode::Member(member_handle) => {
            let member = syntax.expressions.member(*member_handle);
            visit_expression_tree(syntax, member.receiver, visit);
        }
        ExpressionNode::Atomic(atomic) => {
            visit_expression_tree(syntax, atomic.value, visit);
            visit_expression_tree(syntax, atomic.result, visit);
        }
        ExpressionNode::RequirementBinding(binding) => {
            visit_expression_tree(syntax, binding.machine, visit);
        }
        ExpressionNode::SavedSubject(saved) => {
            visit_expression_tree(syntax, saved.pattern_head, visit);
        }
        ExpressionNode::ArrayLiteral(elements) => {
            for &element in syntax.expressions.expression_handles(*elements) {
                visit_expression_tree(syntax, element, visit);
            }
        }
        ExpressionNode::StructLiteral(literal_handle) => {
            let literal = syntax.expressions.struct_literal(*literal_handle);
            for field in syntax.expressions.struct_fields(literal.fields) {
                visit_expression_tree(syntax, field.value, visit);
            }
        }
        ExpressionNode::Call(call) => {
            visit_expression_tree(syntax, call.callee, visit);
            visit_expression_tree(syntax, call.receiver, visit);
            for &argument in syntax.expressions.expression_handles(call.arguments) {
                visit_expression_tree(syntax, argument, visit);
            }
        }
        ExpressionNode::Block(block) => {
            // Block statements do not inherit outer dispatch-guard pruning.
            for &statement in syntax.statements.block_statements(block.statements) {
                visit_statement_expressions(syntax, statement, &|_| None, visit);
            }
            visit_expression_tree(syntax, block.tail, visit);
        }
        ExpressionNode::Match(dispatch) => {
            for &capture_handle in syntax.expressions.match_captures(*dispatch) {
                let subject = syntax.expressions.match_subject(capture_handle).subject;
                visit_expression_tree(syntax, subject, visit);
            }
            for arm in syntax.expressions.match_arms(dispatch.arms) {
                for pattern in syntax.expressions.match_patterns(arm.patterns) {
                    match pattern {
                        MatchPattern::Wildcard => {}
                        MatchPattern::Value(value) => {
                            visit_expression_tree(syntax, *value, visit);
                        }
                        MatchPattern::Destructure(destructure) => {
                            visit_expression_tree(syntax, destructure.head, visit);
                            for field in syntax.expressions.match_fields(destructure.fields) {
                                if let MatchFieldAction::Equal(value) = field.action {
                                    visit_expression_tree(syntax, value, visit);
                                }
                            }
                            visit_expression_tree(syntax, destructure.guard, visit);
                        }
                    }
                }
                visit_expression_tree(syntax, arm.guard, visit);
                visit_expression_tree(syntax, arm.value, visit);
            }
        }
    }
}
