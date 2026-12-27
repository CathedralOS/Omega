// Implements stack-safe `Drop`, `PartialEq`, `Eq`, `PartialOrd`, `Ord`, and
// `Hash` for `IntegerMathTerm` and `ScalarTerm` using 32-frame bounded
// recursion with iterative fallbacks.
//
// Room layout:
// - `expression_ops.rs`: shared constants, `CmpStep`, leaf predicates, and `Drop` impls.
// - `integer_math.rs`: `PartialEq`, `Eq`, `PartialOrd`, `Ord`, and `Hash` for `IntegerMathTerm`.
// - `scalar_eq.rs`: `PartialEq` and `Eq` for `ScalarTerm`.
// - `scalar_ord.rs`: `PartialOrd` and `Ord` for `ScalarTerm`.
// - `scalar_hash.rs`: `Hash` for `ScalarTerm`.

mod integer_math;
mod scalar_eq;
mod scalar_hash;
mod scalar_ord;

use crate::{IntegerMathTerm, ScalarReadProjection, ScalarTerm};
use std::cell::RefCell;
use std::cmp::Ordering;

const INLINE_DEPTH: u8 = 32;

// Thread-local scratch stacks let deep iterative drops reuse one allocation;
// we fall back to a local `Vec` on re-entrancy or TLS teardown and shrink
// oversized buffers back to 256 so one huge tree does not pin memory.
thread_local! {
    static INTEGER_MATH_DROP_STACK: RefCell<Vec<IntegerMathTerm>> = const { RefCell::new(Vec::new()) };
    static SCALAR_TERM_DROP_STACK: RefCell<Vec<ScalarTerm>> = const { RefCell::new(Vec::new()) };
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = INTEGER_MATH_DROP_STACK.try_with(|cell| {
        if let Ok(mut stack) = cell.try_borrow_mut()
            && stack.is_empty()
        {
            *stack = Vec::new();
        }
    });
    let _ = SCALAR_TERM_DROP_STACK.try_with(|cell| {
        if let Ok(mut stack) = cell.try_borrow_mut()
            && stack.is_empty()
        {
            *stack = Vec::new();
        }
    });
}

enum CmpStep<'a, T> {
    Term(&'a T, &'a T),
    Order(Ordering),
}

#[inline]
const fn is_integer_math_leaf(term: &IntegerMathTerm) -> bool {
    matches!(
        term,
        IntegerMathTerm::IntegerLiteral(_)
            | IntegerMathTerm::MathValue { .. }
            | IntegerMathTerm::Embed(_)
    )
}

#[inline]
const fn is_scalar_term_leaf(term: &ScalarTerm) -> bool {
    matches!(
        term,
        ScalarTerm::Application { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::Integer { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
    )
}

#[inline]
fn is_trivial_drop_scalar_term(term: &ScalarTerm) -> bool {
    match term {
        ScalarTerm::DeclarationApplication { arguments, .. } => arguments.is_empty(),
        ScalarTerm::StructuralRead { path, .. } => path.is_empty(),
        crate::scalar_term_leaf_pattern!() => true,
        crate::scalar_term_unary_operand!() | crate::scalar_term_binary_operands!() => false,
    }
}

fn drop_integer_math_bounded(node: &mut IntegerMathTerm, depth: u8) {
    if depth == 0 {
        drop_integer_math_iterative(node);
        return;
    }
    use IntegerMathTerm::*;
    match node {
        IntegerLiteral(_) | MathValue { .. } | Embed(_) => {}
        Add(left, right)
        | Subtract(left, right)
        | Multiply(left, right)
        | Quotient(left, right)
        | Remainder(left, right)
        | ShiftLeft {
            value: left,
            count: right,
        } => {
            if !is_integer_math_leaf(left) {
                drop_integer_math_bounded(left, depth - 1);
                // :DropLeafSentinel — overwrite drained children with a leaf so
                // Rust's implicit field drop does not re-enter `Drop` recursively.
                *left.as_mut() = IntegerMathTerm::literal(crate::IntegerValue::Unsigned(0));
            }
            if !is_integer_math_leaf(right) {
                drop_integer_math_bounded(right, depth - 1);
                *right.as_mut() = IntegerMathTerm::literal(crate::IntegerValue::Unsigned(0));
            }
        }
    }
}

fn drop_scalar_term_bounded(node: &mut ScalarTerm, depth: u8) {
    if depth == 0 {
        drop_scalar_term_iterative(node);
        return;
    }
    match node {
        ScalarTerm::Application { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::Integer { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. } => {}
        ScalarTerm::DeclarationApplication { arguments, .. } => {
            for argument in arguments.iter_mut() {
                if !is_trivial_drop_scalar_term(argument) {
                    drop_scalar_term_bounded(argument, depth - 1);
                }
            }
            arguments.clear();
        }
        ScalarTerm::StructuralRead { path, .. } => {
            for segment in path.iter_mut() {
                if let ScalarReadProjection::Index(index) = segment
                    && !is_trivial_drop_scalar_term(index)
                {
                    drop_scalar_term_bounded(index, depth - 1);
                    if !is_trivial_drop_scalar_term(index) {
                        *index.as_mut() = ScalarTerm::Boolean(false);
                    }
                }
            }
            path.clear();
        }
        crate::scalar_term_unary_operand!(operand) => {
            if !is_trivial_drop_scalar_term(operand) {
                drop_scalar_term_bounded(operand, depth - 1);
                if !is_trivial_drop_scalar_term(operand) {
                    // :DropLeafSentinel
                    *operand.as_mut() = ScalarTerm::Boolean(false);
                }
            }
        }
        crate::scalar_term_binary_operands!(left, right) => {
            if !is_trivial_drop_scalar_term(left) {
                drop_scalar_term_bounded(left, depth - 1);
                if !is_trivial_drop_scalar_term(left) {
                    *left.as_mut() = ScalarTerm::Boolean(false);
                }
            }
            if !is_trivial_drop_scalar_term(right) {
                drop_scalar_term_bounded(right, depth - 1);
                if !is_trivial_drop_scalar_term(right) {
                    *right.as_mut() = ScalarTerm::Boolean(false);
                }
            }
        }
    }
}

#[cold]
fn drop_integer_math_iterative(root: &mut IntegerMathTerm) {
    fn take_children(node: &mut IntegerMathTerm, pending: &mut Vec<IntegerMathTerm>) {
        use IntegerMathTerm::*;
        match node {
            IntegerLiteral(_) | MathValue { .. } | Embed(_) => {}
            Add(left, right)
            | Subtract(left, right)
            | Multiply(left, right)
            | Quotient(left, right)
            | Remainder(left, right)
            | ShiftLeft {
                value: left,
                count: right,
            } => {
                if !is_integer_math_leaf(left) {
                    pending.push(std::mem::replace(
                        left.as_mut(),
                        IntegerMathTerm::literal(crate::IntegerValue::Unsigned(0)),
                    ));
                }
                if !is_integer_math_leaf(right) {
                    pending.push(std::mem::replace(
                        right.as_mut(),
                        IntegerMathTerm::literal(crate::IntegerValue::Unsigned(0)),
                    ));
                }
            }
        }
    }

    let mut drain = |pending: &mut Vec<IntegerMathTerm>| {
        take_children(root, pending);
        while let Some(mut node) = pending.pop() {
            take_children(&mut node, pending);
        }
        if pending.capacity() > 1024 {
            pending.shrink_to(256);
        }
    };
    let used_tls = INTEGER_MATH_DROP_STACK
        .try_with(|cell| {
            if let Ok(mut stack) = cell.try_borrow_mut() {
                drain(&mut stack);
                true
            } else {
                false
            }
        })
        .unwrap_or(false);
    if !used_tls {
        let mut pending = Vec::new();
        drain(&mut pending);
    }
}

impl Drop for IntegerMathTerm {
    #[inline]
    fn drop(&mut self) {
        use IntegerMathTerm::*;
        match self {
            IntegerLiteral(_) | MathValue { .. } | Embed(_) => {}
            Add(left, right)
            | Subtract(left, right)
            | Multiply(left, right)
            | Quotient(left, right)
            | Remainder(left, right)
            | ShiftLeft {
                value: left,
                count: right,
            } => {
                if is_integer_math_leaf(left) && is_integer_math_leaf(right) {
                    return;
                }
                drop_integer_math_bounded(self, INLINE_DEPTH);
            }
        }
    }
}

#[cold]
fn drop_scalar_term_iterative(root: &mut ScalarTerm) {
    fn take_children(node: &mut ScalarTerm, pending: &mut Vec<ScalarTerm>) {
        match node {
            ScalarTerm::Application { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::Integer { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. } => {}
            ScalarTerm::DeclarationApplication { arguments, .. } => {
                for argument in std::mem::take(arguments) {
                    if !is_scalar_term_leaf(&argument) {
                        pending.push(argument);
                    }
                }
            }
            ScalarTerm::StructuralRead { path, .. } => {
                for segment in std::mem::take(path) {
                    if let ScalarReadProjection::Index(mut index) = segment
                        && !is_scalar_term_leaf(&index)
                    {
                        pending.push(std::mem::replace(
                            index.as_mut(),
                            ScalarTerm::Boolean(false),
                        ));
                    }
                }
            }
            crate::scalar_term_unary_operand!(operand) => {
                if !is_scalar_term_leaf(operand) {
                    pending.push(std::mem::replace(
                        operand.as_mut(),
                        ScalarTerm::Boolean(false),
                    ));
                }
            }
            crate::scalar_term_binary_operands!(left, right) => {
                if !is_scalar_term_leaf(left) {
                    pending.push(std::mem::replace(left.as_mut(), ScalarTerm::Boolean(false)));
                }
                if !is_scalar_term_leaf(right) {
                    pending.push(std::mem::replace(
                        right.as_mut(),
                        ScalarTerm::Boolean(false),
                    ));
                }
            }
        }
    }

    let mut drain = |pending: &mut Vec<ScalarTerm>| {
        take_children(root, pending);
        while let Some(mut node) = pending.pop() {
            take_children(&mut node, pending);
        }
        if pending.capacity() > 1024 {
            pending.shrink_to(256);
        }
    };
    let used_tls = SCALAR_TERM_DROP_STACK
        .try_with(|cell| {
            if let Ok(mut stack) = cell.try_borrow_mut() {
                drain(&mut stack);
                true
            } else {
                false
            }
        })
        .unwrap_or(false);
    if !used_tls {
        let mut pending = Vec::new();
        drain(&mut pending);
    }
}

impl Drop for ScalarTerm {
    #[inline]
    fn drop(&mut self) {
        match self {
            ScalarTerm::Application { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::Integer { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. } => {}
            crate::scalar_term_unary_operand!(operand) => {
                if !is_trivial_drop_scalar_term(operand) {
                    drop_scalar_term_bounded(self, INLINE_DEPTH);
                }
            }
            crate::scalar_term_binary_operands!(left, right) => {
                if !is_trivial_drop_scalar_term(left) || !is_trivial_drop_scalar_term(right) {
                    drop_scalar_term_bounded(self, INLINE_DEPTH);
                }
            }
            ScalarTerm::DeclarationApplication { arguments, .. } => {
                if arguments
                    .iter()
                    .any(|arg| !is_trivial_drop_scalar_term(arg))
                {
                    drop_scalar_term_bounded(self, INLINE_DEPTH);
                }
            }
            ScalarTerm::StructuralRead { path, .. } => {
                if path.iter().any(|segment| {
                    matches!(
                        segment,
                        ScalarReadProjection::Index(index) if !is_trivial_drop_scalar_term(index)
                    )
                }) {
                    drop_scalar_term_bounded(self, INLINE_DEPTH);
                }
            }
        }
    }
}
