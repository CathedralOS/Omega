/*
    Ordered operands for an unconditional place evaluation.

    A loan keeps its pointee as storage, but its selectors are evaluated values.
    An address evaluates its collection before its selector and a range's start
    before its end (`wiki/spec/language/expressions.md`). A captured operand is
    evaluated once into an ordinary inferred local. Reads, stores and hoisted
    subjects capture every evaluated operand: later arms, payload receivers and
    right-hand sides read the place again. An authored reference initializer
    forms its loan once where it is written, so it captures an operand only
    when that operand itself may write storage, keeping its effect a statement
    in authored order, or when a later operand of the same address may write
    what it read. Its other operands stay authored, and checking keeps their
    declared ranges, guards and witnesses and names them in diagnostics. This
    owner is intentionally not used for guarded operands: moving their
    producers would change short-circuit order. Anonymous arithmetic keeps its
    contextual landing boundary rather than acquiring a synthetic local's
    scalar carrier.
*/

use super::value_call_hoisting::expression_contains;
use crate::lowering::expression::expression_table;
use crate::lowering::lowerer::Lowerer;
use crate::lowering::statement::hoist_temps::{hoist_into_temp, hoist_operand_into_temp};
use crate::source_resolved::expression::{ExpressionHandle, ExpressionNode, UnaryOperator};
use crate::source_resolved::statement::Statement;

/* Which evaluated operands of a reference formation receive their own local. */
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SelectorCapture {
    /*
        An authored initializer: operands that may write, or that a later
        operand may write.
    */
    BeforeWrites,
    /* A hoisted subject place read again by later arms: every operand. */
    Every,
}

/* Prepare only a reference formation's unconditional address evaluation. */
pub(super) fn capture_reference_initializer_selectors(
    lowerer: &mut Lowerer,
    initializer: ExpressionHandle,
    capture: SelectorCapture,
    hoisted: &mut Vec<Statement>,
) {
    capture_formation(
        lowerer,
        initializer,
        capture == SelectorCapture::Every,
        hoisted,
    );
}

/* Retain storage identity while evaluating its address operands in order. */
pub(super) fn capture_address_operands(
    lowerer: &mut Lowerer,
    address: ExpressionHandle,
    hoisted: &mut Vec<Statement>,
) -> ExpressionHandle {
    capture_operands(lowerer, address, true, hoisted)
}

/*
    A pending typed subject may become either a value snapshot or a storage
    observation. Prepare the address operands of its projection now, before
    later subjects execute. The typed owner still decides whether to copy the
    completed value or lend the place. A produced root with no projection
    already has that pending value binding and needs no additional local.
*/
pub(super) fn capture_subject_address_operands(
    lowerer: &mut Lowerer,
    subject: ExpressionHandle,
    hoisted: &mut Vec<Statement>,
) -> ExpressionHandle {
    match expression_table(lowerer).expression(subject) {
        ExpressionNode::Member(_) | ExpressionNode::Indexed(_) | ExpressionNode::Borrow(_) => {
            capture_address_operands(lowerer, subject, hoisted)
        }
        ExpressionNode::Cast(cast) if cast.form.is_recast() => {
            capture_address_operands(lowerer, subject, hoisted)
        }
        _ => subject,
    }
}

/*
    `capture` says whether an operand evaluated at this point needs its own
    local: the place is read again later, or a later operand of the same
    address may write storage.
*/
fn capture_formation(
    lowerer: &mut Lowerer,
    formation: ExpressionHandle,
    capture: bool,
    hoisted: &mut Vec<Statement>,
) {
    match expression_table(lowerer).expression(formation) {
        ExpressionNode::Borrow(borrow) => {
            let orig_target = borrow.target;
            let target = capture_operands(lowerer, orig_target, capture, hoisted);
            if target != orig_target {
                let ExpressionNode::Borrow(borrow) =
                    expression_table(lowerer).expression_mut(formation)
                else {
                    unreachable!()
                };
                borrow.target = target;
            }
        }
        ExpressionNode::Cast(cast) if cast.form.is_recast() => {
            let orig_value = cast.value;
            let value = capture_operands(lowerer, orig_value, capture, hoisted);
            if value != orig_value {
                let ExpressionNode::Cast(cast) =
                    expression_table(lowerer).expression_mut(formation)
                else {
                    unreachable!()
                };
                cast.value = value;
            }
        }
        _ => {}
    }
}

fn capture_operands(
    lowerer: &mut Lowerer,
    address: ExpressionHandle,
    capture: bool,
    hoisted: &mut Vec<Statement>,
) -> ExpressionHandle {
    match expression_table(lowerer).expression(address) {
        ExpressionNode::Name(_) | ExpressionNode::SavedSubject(_) => address,
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference => {
            let orig_operand = unary.operand;
            let operand = capture_operands(lowerer, orig_operand, capture, hoisted);
            if operand != orig_operand {
                let ExpressionNode::Unary(unary) =
                    expression_table(lowerer).expression_mut(address)
                else {
                    unreachable!()
                };
                unary.operand = operand;
            }
            address
        }
        ExpressionNode::Member(member) => {
            let orig_receiver = member.receiver;
            let receiver = capture_operands(lowerer, orig_receiver, capture, hoisted);
            if receiver != orig_receiver {
                let ExpressionNode::Member(member) =
                    expression_table(lowerer).expression_mut(address)
                else {
                    unreachable!()
                };
                member.receiver = receiver;
            }
            address
        }
        ExpressionNode::Indexed(indexed) => {
            let orig_collection = indexed.collection;
            let orig_index = indexed.index;
            let collection_capture = capture || operand_may_write(lowerer, orig_index);
            let collection =
                capture_operands(lowerer, orig_collection, collection_capture, hoisted);
            let index = capture_selector(lowerer, orig_index, capture, hoisted);
            if collection != orig_collection || index != orig_index {
                let ExpressionNode::Indexed(indexed) =
                    expression_table(lowerer).expression_mut(address)
                else {
                    unreachable!()
                };
                indexed.collection = collection;
                indexed.index = index;
            }
            address
        }
        ExpressionNode::Borrow(_) => {
            capture_formation(lowerer, address, capture, hoisted);
            address
        }
        ExpressionNode::Cast(cast) if cast.form.is_recast() => {
            let orig_value = cast.value;
            let value = capture_operands(lowerer, orig_value, capture, hoisted);
            if value != orig_value {
                let ExpressionNode::Cast(cast) = expression_table(lowerer).expression_mut(address)
                else {
                    unreachable!()
                };
                cast.value = value;
            }
            address
        }
        _ => {
            if capture || operand_may_write(lowerer, address) {
                hoist_into_temp(lowerer, address, hoisted)
            } else {
                address
            }
        }
    }
}

fn capture_selector(
    lowerer: &mut Lowerer,
    selector: ExpressionHandle,
    capture: bool,
    hoisted: &mut Vec<Statement>,
) -> ExpressionHandle {
    if is_numeric_literal_expression(lowerer, selector) {
        return selector;
    }
    match expression_table(lowerer).expression(selector) {
        ExpressionNode::Range(range) => {
            let orig_start = range.start;
            let orig_end = range.end;
            let start_capture =
                capture || (orig_end.is_valid() && operand_may_write(lowerer, orig_end));
            let start = if orig_start.is_valid() {
                capture_selector(lowerer, orig_start, start_capture, hoisted)
            } else {
                orig_start
            };
            let end = if orig_end.is_valid() {
                capture_selector(lowerer, orig_end, capture, hoisted)
            } else {
                orig_end
            };
            if start != orig_start || end != orig_end {
                let ExpressionNode::Range(range) =
                    expression_table(lowerer).expression_mut(selector)
                else {
                    unreachable!()
                };
                range.start = start;
                range.end = end;
            }
            selector
        }
        _ => {
            if capture || operand_may_write(lowerer, selector) {
                hoist_operand_into_temp(lowerer, selector, hoisted)
            } else {
                selector
            }
        }
    }
}

/*
    A call may write through its arguments or a boundary, and an atomic event
    may store. Every other operand form only reads.
*/
fn operand_may_write(lowerer: &Lowerer, operand: ExpressionHandle) -> bool {
    expression_contains(lowerer, operand, &|node| {
        matches!(node, ExpressionNode::Call(_) | ExpressionNode::Atomic(_))
    })
}

fn is_numeric_literal_expression(lowerer: &Lowerer, mut expression: ExpressionHandle) -> bool {
    let expressions = &lowerer.symbol_resolved_trees.tables.bodies.expressions;
    let mut pending = Vec::new();
    loop {
        match expressions.expression(expression) {
            ExpressionNode::Integer(_) | ExpressionNode::Float(_) => {
                let Some(next) = pending.pop() else {
                    return true;
                };
                expression = next;
            }
            ExpressionNode::Unary(unary) => {
                expression = unary.operand;
            }
            ExpressionNode::Binary(binary) => {
                pending.push(binary.right);
                expression = binary.left;
            }
            _ => return false,
        }
    }
}
