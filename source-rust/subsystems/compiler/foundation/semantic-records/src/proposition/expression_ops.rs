// Implements stack-safe `Drop`, `PartialEq`, `Eq`, `PartialOrd`, `Ord`, and
// `Hash` for `IntegerMathTerm` and `ScalarTerm` using 32-frame bounded
// recursion with iterative fallbacks.

use crate::{IntegerMathTerm, ScalarReadProjection, ScalarTerm};
use std::cell::RefCell;
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};

const INLINE_DEPTH: u8 = 32;

// Thread-local scratch stacks let deep iterative drops reuse one allocation;
// we fall back to a local `Vec` on re-entrancy or TLS teardown and shrink
// oversized buffers back to 256 so one huge tree does not pin memory.
thread_local! {
    static INTEGER_MATH_DROP_STACK: RefCell<Vec<IntegerMathTerm>> = const { RefCell::new(Vec::new()) };
    static SCALAR_TERM_DROP_STACK: RefCell<Vec<ScalarTerm>> = const { RefCell::new(Vec::new()) };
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

const fn integer_math_rank(term: &IntegerMathTerm) -> u8 {
    match term {
        IntegerMathTerm::IntegerLiteral(_) => 0,
        IntegerMathTerm::MathValue { .. } => 1,
        IntegerMathTerm::Embed(_) => 2,
        IntegerMathTerm::Add(_, _) => 3,
        IntegerMathTerm::Subtract(_, _) => 4,
        IntegerMathTerm::Multiply(_, _) => 5,
        IntegerMathTerm::ShiftLeft { .. } => 6,
        IntegerMathTerm::Quotient(_, _) => 7,
        IntegerMathTerm::Remainder(_, _) => 8,
    }
}

#[cold]
fn eq_integer_math_iterative(left: &IntegerMathTerm, right: &IntegerMathTerm) -> bool {
    use IntegerMathTerm::*;
    let mut pending = Vec::new();
    let mut current = (left, right);
    loop {
        let (left, right) = current;
        if std::ptr::eq(left, right) {
            match pending.pop() {
                Some(pair) => {
                    current = pair;
                    continue;
                }
                None => return true,
            }
        }
        let equal = match (left, right) {
            (IntegerLiteral(a), IntegerLiteral(b)) => a == b,
            (
                MathValue {
                    source_type: st1,
                    value: v1,
                },
                MathValue {
                    source_type: st2,
                    value: v2,
                },
            ) => st1 == st2 && v1 == v2,
            (Embed(a), Embed(b)) => a == b,
            (Add(l1, r1), Add(l2, r2))
            | (Subtract(l1, r1), Subtract(l2, r2))
            | (Multiply(l1, r1), Multiply(l2, r2))
            | (Quotient(l1, r1), Quotient(l2, r2))
            | (Remainder(l1, r1), Remainder(l2, r2))
            | (
                ShiftLeft {
                    value: l1,
                    count: r1,
                },
                ShiftLeft {
                    value: l2,
                    count: r2,
                },
            ) => {
                pending.push((r1.as_ref(), r2.as_ref()));
                current = (l1.as_ref(), l2.as_ref());
                continue;
            }
            _ => false,
        };
        if !equal {
            return false;
        }
        match pending.pop() {
            Some(pair) => current = pair,
            None => return true,
        }
    }
}

fn eq_integer_math_bounded(left: &IntegerMathTerm, right: &IntegerMathTerm, depth: u8) -> bool {
    use IntegerMathTerm::*;
    if std::ptr::eq(left, right) {
        return true;
    }
    if depth == 0 {
        return eq_integer_math_iterative(left, right);
    }
    match (left, right) {
        (IntegerLiteral(a), IntegerLiteral(b)) => a == b,
        (
            MathValue {
                source_type: st1,
                value: v1,
            },
            MathValue {
                source_type: st2,
                value: v2,
            },
        ) => st1 == st2 && v1 == v2,
        (Embed(a), Embed(b)) => a == b,
        (Add(l1, r1), Add(l2, r2))
        | (Subtract(l1, r1), Subtract(l2, r2))
        | (Multiply(l1, r1), Multiply(l2, r2))
        | (Quotient(l1, r1), Quotient(l2, r2))
        | (Remainder(l1, r1), Remainder(l2, r2))
        | (
            ShiftLeft {
                value: l1,
                count: r1,
            },
            ShiftLeft {
                value: l2,
                count: r2,
            },
        ) => {
            eq_integer_math_bounded(l1, l2, depth - 1) && eq_integer_math_bounded(r1, r2, depth - 1)
        }
        _ => false,
    }
}

impl PartialEq for IntegerMathTerm {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        eq_integer_math_bounded(self, other, INLINE_DEPTH)
    }
}

impl Eq for IntegerMathTerm {}

impl PartialOrd for IntegerMathTerm {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[cold]
fn cmp_integer_math_iterative(left: &IntegerMathTerm, right: &IntegerMathTerm) -> Ordering {
    use IntegerMathTerm::*;
    let mut pending = Vec::new();
    let mut current = (left, right);
    loop {
        let (left, right) = current;
        if std::ptr::eq(left, right) {
            match pending.pop() {
                Some(pair) => {
                    current = pair;
                    continue;
                }
                None => return Ordering::Equal,
            }
        }
        let rank = integer_math_rank(left).cmp(&integer_math_rank(right));
        if rank != Ordering::Equal {
            return rank;
        }
        let order = match (left, right) {
            (IntegerLiteral(a), IntegerLiteral(b)) => a.cmp(b),
            (
                MathValue {
                    source_type: st1,
                    value: v1,
                },
                MathValue {
                    source_type: st2,
                    value: v2,
                },
            ) => st1.cmp(st2).then_with(|| v1.cmp(v2)),
            (Embed(a), Embed(b)) => a.cmp(b),
            (Add(l1, r1), Add(l2, r2))
            | (Subtract(l1, r1), Subtract(l2, r2))
            | (Multiply(l1, r1), Multiply(l2, r2))
            | (Quotient(l1, r1), Quotient(l2, r2))
            | (Remainder(l1, r1), Remainder(l2, r2))
            | (
                ShiftLeft {
                    value: l1,
                    count: r1,
                },
                ShiftLeft {
                    value: l2,
                    count: r2,
                },
            ) => {
                pending.push((r1.as_ref(), r2.as_ref()));
                current = (l1.as_ref(), l2.as_ref());
                continue;
            }
            _ => unreachable!("matching ranks have identical variants"),
        };
        if order != Ordering::Equal {
            return order;
        }
        match pending.pop() {
            Some(pair) => current = pair,
            None => return Ordering::Equal,
        }
    }
}

fn cmp_integer_math_bounded(
    left: &IntegerMathTerm,
    right: &IntegerMathTerm,
    depth: u8,
) -> Ordering {
    use IntegerMathTerm::*;
    if std::ptr::eq(left, right) {
        return Ordering::Equal;
    }
    if depth == 0 {
        return cmp_integer_math_iterative(left, right);
    }
    let rank = integer_math_rank(left).cmp(&integer_math_rank(right));
    if rank != Ordering::Equal {
        return rank;
    }
    match (left, right) {
        (IntegerLiteral(a), IntegerLiteral(b)) => a.cmp(b),
        (
            MathValue {
                source_type: st1,
                value: v1,
            },
            MathValue {
                source_type: st2,
                value: v2,
            },
        ) => st1.cmp(st2).then_with(|| v1.cmp(v2)),
        (Embed(a), Embed(b)) => a.cmp(b),
        (Add(l1, r1), Add(l2, r2))
        | (Subtract(l1, r1), Subtract(l2, r2))
        | (Multiply(l1, r1), Multiply(l2, r2))
        | (Quotient(l1, r1), Quotient(l2, r2))
        | (Remainder(l1, r1), Remainder(l2, r2))
        | (
            ShiftLeft {
                value: l1,
                count: r1,
            },
            ShiftLeft {
                value: l2,
                count: r2,
            },
        ) => cmp_integer_math_bounded(l1, l2, depth - 1)
            .then_with(|| cmp_integer_math_bounded(r1, r2, depth - 1)),
        _ => unreachable!("matching ranks have identical variants"),
    }
}

impl Ord for IntegerMathTerm {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        cmp_integer_math_bounded(self, other, INLINE_DEPTH)
    }
}

#[cold]
fn hash_integer_math_iterative<H: Hasher>(root: &IntegerMathTerm, state: &mut H) {
    use IntegerMathTerm::*;
    let mut pending = Vec::new();
    let mut current = root;
    loop {
        std::mem::discriminant(current).hash(state);
        match current {
            IntegerLiteral(value) => value.hash(state),
            MathValue { source_type, value } => {
                source_type.hash(state);
                value.hash(state);
            }
            Embed(scalar) => scalar.hash(state),
            Add(left, right)
            | Subtract(left, right)
            | Multiply(left, right)
            | Quotient(left, right)
            | Remainder(left, right)
            | ShiftLeft {
                value: left,
                count: right,
            } => {
                pending.push(right.as_ref());
                current = left.as_ref();
                continue;
            }
        }
        match pending.pop() {
            Some(next) => current = next,
            None => return,
        }
    }
}

fn hash_integer_math_bounded<H: Hasher>(term: &IntegerMathTerm, state: &mut H, depth: u8) {
    use IntegerMathTerm::*;
    if depth == 0 {
        hash_integer_math_iterative(term, state);
        return;
    }
    std::mem::discriminant(term).hash(state);
    match term {
        IntegerLiteral(value) => value.hash(state),
        MathValue { source_type, value } => {
            source_type.hash(state);
            value.hash(state);
        }
        Embed(scalar) => scalar.hash(state),
        Add(left, right)
        | Subtract(left, right)
        | Multiply(left, right)
        | Quotient(left, right)
        | Remainder(left, right)
        | ShiftLeft {
            value: left,
            count: right,
        } => {
            hash_integer_math_bounded(left, state, depth - 1);
            hash_integer_math_bounded(right, state, depth - 1);
        }
    }
}

impl Hash for IntegerMathTerm {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        hash_integer_math_bounded(self, state, INLINE_DEPTH);
    }
}

const fn scalar_read_projection_rank(segment: &ScalarReadProjection) -> u8 {
    match segment {
        ScalarReadProjection::Referent => 0,
        ScalarReadProjection::Extent => 1,
        ScalarReadProjection::Alignment => 2,
        ScalarReadProjection::Static(_) => 3,
        ScalarReadProjection::Index(_) => 4,
    }
}

fn non_index_projection_cmp(left: &ScalarReadProjection, right: &ScalarReadProjection) -> Ordering {
    let rank = scalar_read_projection_rank(left).cmp(&scalar_read_projection_rank(right));
    if rank != Ordering::Equal {
        return rank;
    }
    match (left, right) {
        (ScalarReadProjection::Static(a), ScalarReadProjection::Static(b)) => a.cmp(b),
        _ => Ordering::Equal,
    }
}

const fn scalar_term_rank(term: &ScalarTerm) -> u8 {
    match term {
        ScalarTerm::DeclarationApplication { .. } => 0,
        ScalarTerm::Application { .. } => 1,
        ScalarTerm::StructuralRead { .. } => 2,
        ScalarTerm::IeeeFloatLiteral(_) => 3,
        ScalarTerm::Value { .. } => 4,
        ScalarTerm::BooleanField { .. } => 5,
        ScalarTerm::IntegerField { .. } => 6,
        ScalarTerm::IeeeFloatField { .. } => 7,
        ScalarTerm::ViewExtent { .. } => 8,
        ScalarTerm::Boolean(_) => 9,
        ScalarTerm::BooleanNot { .. } => 10,
        ScalarTerm::BooleanEqual { .. } => 11,
        ScalarTerm::IntegerEqual { .. } => 12,
        ScalarTerm::IntegerLessThan { .. } => 13,
        ScalarTerm::IntegerLessOrEqual { .. } => 14,
        ScalarTerm::IntegerBitwiseAnd { .. } => 15,
        ScalarTerm::IntegerBitwiseNot { .. } => 16,
        ScalarTerm::IntegerWiden { .. } => 17,
        ScalarTerm::IntegerExactCast { .. } => 18,
        ScalarTerm::IntegerBitwiseOr { .. } => 19,
        ScalarTerm::IntegerBitwiseXor { .. } => 20,
        ScalarTerm::WrappingIntegerShiftLeft { .. } => 21,
        ScalarTerm::WrappingIntegerShiftRight { .. } => 22,
        ScalarTerm::ExactIntegerShiftLeft { .. } => 23,
        ScalarTerm::ExactIntegerShiftRight { .. } => 24,
        ScalarTerm::ExactIntegerAdd { .. } => 25,
        ScalarTerm::ExactIntegerSubtract { .. } => 26,
        ScalarTerm::ExactIntegerMultiply { .. } => 27,
        ScalarTerm::ExactIntegerDivide { .. } => 28,
        ScalarTerm::ExactIntegerRemainder { .. } => 29,
        ScalarTerm::WrappingIntegerDivide { .. } => 30,
        ScalarTerm::WrappingIntegerRemainder { .. } => 31,
        ScalarTerm::SaturatingIntegerDivide { .. } => 32,
        ScalarTerm::SaturatingIntegerRemainder { .. } => 33,
        ScalarTerm::Integer { .. } => 34,
        ScalarTerm::WrappingIntegerAdd { .. } => 35,
        ScalarTerm::SaturatingIntegerAdd { .. } => 36,
        ScalarTerm::WrappingIntegerSubtract { .. } => 37,
        ScalarTerm::SaturatingIntegerSubtract { .. } => 38,
        ScalarTerm::WrappingIntegerMultiply { .. } => 39,
        ScalarTerm::SaturatingIntegerMultiply { .. } => 40,
        ScalarTerm::ByteSequencePredicate { .. } => 41,
        ScalarTerm::WideInteger { .. } => 42,
        ScalarTerm::IeeeFloatBits { .. } => 43,
    }
}

fn eq_scalar_term_bounded(left: &ScalarTerm, right: &ScalarTerm, depth: u8) -> bool {
    use ScalarTerm::*;
    if std::ptr::eq(left, right) {
        return true;
    }
    if depth == 0 {
        return eq_scalar_term_iterative(left, right);
    }
    if std::mem::discriminant(left) != std::mem::discriminant(right) {
        return false;
    }
    match (left, right) {
        (
            Value {
                id: i1,
                scalar_type: t1,
            },
            Value {
                id: i2,
                scalar_type: t2,
            },
        ) => i1 == i2 && t1 == t2,
        (
            Integer {
                scalar_type: t1,
                value: v1,
            },
            Integer {
                scalar_type: t2,
                value: v2,
            },
        ) => t1 == t2 && v1 == v2,
        (Boolean(a), Boolean(b)) => a == b,
        (
            Application {
                application: a1,
                scalar_type: t1,
            },
            Application {
                application: a2,
                scalar_type: t2,
            },
        ) => a1 == a2 && t1 == t2,
        (
            DeclarationApplication {
                declaration: d1,
                arguments: a1,
                scalar_type: t1,
            },
            DeclarationApplication {
                declaration: d2,
                arguments: a2,
                scalar_type: t2,
            },
        ) => {
            d1 == d2
                && t1 == t2
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2)
                    .all(|(x, y)| eq_scalar_term_bounded(x, y, depth - 1))
        }
        (
            StructuralRead {
                root: r1,
                path: p1,
                scalar_type: t1,
            },
            StructuralRead {
                root: r2,
                path: p2,
                scalar_type: t2,
            },
        ) => {
            r1 == r2
                && t1 == t2
                && p1.len() == p2.len()
                && p1.iter().zip(p2).all(|(s1, s2)| match (s1, s2) {
                    (ScalarReadProjection::Index(i1), ScalarReadProjection::Index(i2)) => {
                        eq_scalar_term_bounded(i1, i2, depth - 1)
                    }
                    (a, b) => non_index_projection_cmp(a, b) == Ordering::Equal,
                })
        }
        (IeeeFloatLiteral(a), IeeeFloatLiteral(b)) => a == b,
        (
            BooleanField {
                version: v1,
                root: r1,
                path: p1,
            },
            BooleanField {
                version: v2,
                root: r2,
                path: p2,
            },
        ) => v1 == v2 && r1 == r2 && p1 == p2,
        (
            IntegerField {
                version: v1,
                root: r1,
                path: p1,
                scalar_type: t1,
            },
            IntegerField {
                version: v2,
                root: r2,
                path: p2,
                scalar_type: t2,
            },
        ) => v1 == v2 && r1 == r2 && p1 == p2 && t1 == t2,
        (
            IeeeFloatField {
                version: v1,
                root: r1,
                path: p1,
                format: f1,
            },
            IeeeFloatField {
                version: v2,
                root: r2,
                path: p2,
                format: f2,
            },
        ) => v1 == v2 && r1 == r2 && p1 == p2 && f1 == f2,
        (
            ViewExtent {
                root: r1,
                path: p1,
                scalar_type: t1,
            },
            ViewExtent {
                root: r2,
                path: p2,
                scalar_type: t2,
            },
        ) => r1 == r2 && p1 == p2 && t1 == t2,
        (BooleanNot { operand: o1 }, BooleanNot { operand: o2 }) => {
            eq_scalar_term_bounded(o1, o2, depth - 1)
        }
        (
            BooleanEqual {
                left: l1,
                right: r1,
            },
            BooleanEqual {
                left: l2,
                right: r2,
            },
        ) => eq_scalar_term_bounded(l1, l2, depth - 1) && eq_scalar_term_bounded(r1, r2, depth - 1),
        (
            IeeeFloatBits {
                format: t1,
                operand: o1,
            },
            IeeeFloatBits {
                format: t2,
                operand: o2,
            },
        ) => t1 == t2 && eq_scalar_term_bounded(o1, o2, depth - 1),
        (
            IntegerBitwiseNot {
                scalar_type: t1,
                operand: o1,
            },
            IntegerBitwiseNot {
                scalar_type: t2,
                operand: o2,
            },
        ) => t1 == t2 && eq_scalar_term_bounded(o1, o2, depth - 1),
        (
            IntegerWiden {
                source_type: s1,
                target_type: t1,
                operand: o1,
            },
            IntegerWiden {
                source_type: s2,
                target_type: t2,
                operand: o2,
            },
        )
        | (
            IntegerExactCast {
                source_type: s1,
                target_type: t1,
                operand: o1,
            },
            IntegerExactCast {
                source_type: s2,
                target_type: t2,
                operand: o2,
            },
        ) => s1 == s2 && t1 == t2 && eq_scalar_term_bounded(o1, o2, depth - 1),
        (
            WrappingIntegerShiftLeft {
                value_type: v1,
                count_type: c1,
                value: l1,
                count: r1,
            },
            WrappingIntegerShiftLeft {
                value_type: v2,
                count_type: c2,
                value: l2,
                count: r2,
            },
        )
        | (
            WrappingIntegerShiftRight {
                value_type: v1,
                count_type: c1,
                value: l1,
                count: r1,
            },
            WrappingIntegerShiftRight {
                value_type: v2,
                count_type: c2,
                value: l2,
                count: r2,
            },
        )
        | (
            ExactIntegerShiftLeft {
                value_type: v1,
                count_type: c1,
                value: l1,
                count: r1,
            },
            ExactIntegerShiftLeft {
                value_type: v2,
                count_type: c2,
                value: l2,
                count: r2,
            },
        )
        | (
            ExactIntegerShiftRight {
                value_type: v1,
                count_type: c1,
                value: l1,
                count: r1,
            },
            ExactIntegerShiftRight {
                value_type: v2,
                count_type: c2,
                value: l2,
                count: r2,
            },
        ) => {
            v1 == v2
                && c1 == c2
                && eq_scalar_term_bounded(l1, l2, depth - 1)
                && eq_scalar_term_bounded(r1, r2, depth - 1)
        }
        (
            IntegerEqual {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            IntegerEqual {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            IntegerLessThan {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            IntegerLessThan {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            IntegerLessOrEqual {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            IntegerLessOrEqual {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            IntegerBitwiseAnd {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            IntegerBitwiseAnd {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            IntegerBitwiseOr {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            IntegerBitwiseOr {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            IntegerBitwiseXor {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            IntegerBitwiseXor {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            ExactIntegerAdd {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            ExactIntegerAdd {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            ExactIntegerSubtract {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            ExactIntegerSubtract {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            ExactIntegerMultiply {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            ExactIntegerMultiply {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            ExactIntegerDivide {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            ExactIntegerDivide {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            ExactIntegerRemainder {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            ExactIntegerRemainder {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            WrappingIntegerDivide {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            WrappingIntegerDivide {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            WrappingIntegerRemainder {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            WrappingIntegerRemainder {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            SaturatingIntegerDivide {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            SaturatingIntegerDivide {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            SaturatingIntegerRemainder {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            SaturatingIntegerRemainder {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            WrappingIntegerAdd {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            WrappingIntegerAdd {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            SaturatingIntegerAdd {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            SaturatingIntegerAdd {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            WrappingIntegerSubtract {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            WrappingIntegerSubtract {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            SaturatingIntegerSubtract {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            SaturatingIntegerSubtract {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            WrappingIntegerMultiply {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            WrappingIntegerMultiply {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            SaturatingIntegerMultiply {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            SaturatingIntegerMultiply {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        ) => {
            t1 == t2
                && eq_scalar_term_bounded(l1, l2, depth - 1)
                && eq_scalar_term_bounded(r1, r2, depth - 1)
        }
        (
            ByteSequencePredicate {
                predicate: pr1,
                root: r1,
                path: p1,
            },
            ByteSequencePredicate {
                predicate: pr2,
                root: r2,
                path: p2,
            },
        ) => pr1 == pr2 && r1 == r2 && p1 == p2,
        (
            WideInteger {
                scalar_type: t1,
                value: v1,
            },
            WideInteger {
                scalar_type: t2,
                value: v2,
            },
        ) => t1 == t2 && v1 == v2,
        _ => unreachable!("matching discriminants have identical variants"),
    }
}

impl PartialEq for ScalarTerm {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        if std::ptr::eq(self, other) {
            return true;
        }
        if std::mem::discriminant(self) != std::mem::discriminant(other) {
            return false;
        }
        match (self, other) {
            (
                ScalarTerm::Value {
                    id: id1,
                    scalar_type: t1,
                },
                ScalarTerm::Value {
                    id: id2,
                    scalar_type: t2,
                },
            ) => id1 == id2 && t1 == t2,
            (
                ScalarTerm::Integer {
                    scalar_type: t1,
                    value: v1,
                },
                ScalarTerm::Integer {
                    scalar_type: t2,
                    value: v2,
                },
            ) => t1 == t2 && v1 == v2,
            (ScalarTerm::Boolean(a), ScalarTerm::Boolean(b)) => a == b,
            _ => eq_scalar_term_bounded(self, other, INLINE_DEPTH),
        }
    }
}

#[cold]
fn eq_scalar_term_iterative(left: &ScalarTerm, right: &ScalarTerm) -> bool {
    use ScalarTerm::*;
    let mut pending = Vec::new();
    let mut current = (left, right);
    macro_rules! same_binary {
        ($l1:expr, $r1:expr, $l2:expr, $r2:expr) => {{
            pending.push(($r1.as_ref(), $r2.as_ref()));
            current = ($l1.as_ref(), $l2.as_ref());
            continue;
        }};
    }
    loop {
        let (left, right) = current;
        if scalar_term_rank(left) != scalar_term_rank(right) {
            return false;
        }
        let equal = match (left, right) {
            (
                DeclarationApplication {
                    declaration: d1,
                    arguments: a1,
                    scalar_type: t1,
                },
                DeclarationApplication {
                    declaration: d2,
                    arguments: a2,
                    scalar_type: t2,
                },
            ) => {
                if d1 != d2 || t1 != t2 || a1.len() != a2.len() {
                    false
                } else {
                    pending.extend(a1.iter().zip(a2).rev());
                    true
                }
            }
            (
                Application {
                    application: a1,
                    scalar_type: t1,
                },
                Application {
                    application: a2,
                    scalar_type: t2,
                },
            ) => a1 == a2 && t1 == t2,
            (
                StructuralRead {
                    root: r1,
                    path: p1,
                    scalar_type: t1,
                },
                StructuralRead {
                    root: r2,
                    path: p2,
                    scalar_type: t2,
                },
            ) => {
                if r1 != r2 || t1 != t2 || p1.len() != p2.len() {
                    false
                } else {
                    let mut segments_match = true;
                    for (s1, s2) in p1.iter().zip(p2).rev() {
                        match (s1, s2) {
                            (ScalarReadProjection::Index(i1), ScalarReadProjection::Index(i2)) => {
                                pending.push((i1.as_ref(), i2.as_ref()))
                            }
                            (a, b) if non_index_projection_cmp(a, b) == Ordering::Equal => {}
                            _ => {
                                segments_match = false;
                                break;
                            }
                        }
                    }
                    segments_match
                }
            }
            (IeeeFloatLiteral(a), IeeeFloatLiteral(b)) => a == b,
            (
                Value {
                    id: i1,
                    scalar_type: t1,
                },
                Value {
                    id: i2,
                    scalar_type: t2,
                },
            ) => i1 == i2 && t1 == t2,
            (
                BooleanField {
                    version: v1,
                    root: r1,
                    path: p1,
                },
                BooleanField {
                    version: v2,
                    root: r2,
                    path: p2,
                },
            ) => v1 == v2 && r1 == r2 && p1 == p2,
            (
                IntegerField {
                    version: v1,
                    root: r1,
                    path: p1,
                    scalar_type: t1,
                },
                IntegerField {
                    version: v2,
                    root: r2,
                    path: p2,
                    scalar_type: t2,
                },
            ) => v1 == v2 && r1 == r2 && p1 == p2 && t1 == t2,
            (
                IeeeFloatField {
                    version: v1,
                    root: r1,
                    path: p1,
                    format: f1,
                },
                IeeeFloatField {
                    version: v2,
                    root: r2,
                    path: p2,
                    format: f2,
                },
            ) => v1 == v2 && r1 == r2 && p1 == p2 && f1 == f2,
            (
                ViewExtent {
                    root: r1,
                    path: p1,
                    scalar_type: t1,
                },
                ViewExtent {
                    root: r2,
                    path: p2,
                    scalar_type: t2,
                },
            ) => r1 == r2 && p1 == p2 && t1 == t2,
            (Boolean(a), Boolean(b)) => a == b,
            (BooleanNot { operand: o1 }, BooleanNot { operand: o2 }) => {
                current = (o1.as_ref(), o2.as_ref());
                continue;
            }
            (
                BooleanEqual {
                    left: l1,
                    right: r1,
                },
                BooleanEqual {
                    left: l2,
                    right: r2,
                },
            ) => same_binary!(l1, r1, l2, r2),
            (
                IeeeFloatBits {
                    format: t1,
                    operand: o1,
                },
                IeeeFloatBits {
                    format: t2,
                    operand: o2,
                },
            ) => {
                if t1 != t2 {
                    false
                } else {
                    current = (o1.as_ref(), o2.as_ref());
                    continue;
                }
            }
            (
                IntegerBitwiseNot {
                    scalar_type: t1,
                    operand: o1,
                },
                IntegerBitwiseNot {
                    scalar_type: t2,
                    operand: o2,
                },
            ) => {
                if t1 != t2 {
                    false
                } else {
                    current = (o1.as_ref(), o2.as_ref());
                    continue;
                }
            }
            (
                IntegerWiden {
                    source_type: s1,
                    target_type: t1,
                    operand: o1,
                },
                IntegerWiden {
                    source_type: s2,
                    target_type: t2,
                    operand: o2,
                },
            )
            | (
                IntegerExactCast {
                    source_type: s1,
                    target_type: t1,
                    operand: o1,
                },
                IntegerExactCast {
                    source_type: s2,
                    target_type: t2,
                    operand: o2,
                },
            ) => {
                if s1 != s2 || t1 != t2 {
                    false
                } else {
                    current = (o1.as_ref(), o2.as_ref());
                    continue;
                }
            }
            (
                WrappingIntegerShiftLeft {
                    value_type: v1,
                    count_type: c1,
                    value: l1,
                    count: r1,
                },
                WrappingIntegerShiftLeft {
                    value_type: v2,
                    count_type: c2,
                    value: l2,
                    count: r2,
                },
            )
            | (
                WrappingIntegerShiftRight {
                    value_type: v1,
                    count_type: c1,
                    value: l1,
                    count: r1,
                },
                WrappingIntegerShiftRight {
                    value_type: v2,
                    count_type: c2,
                    value: l2,
                    count: r2,
                },
            )
            | (
                ExactIntegerShiftLeft {
                    value_type: v1,
                    count_type: c1,
                    value: l1,
                    count: r1,
                },
                ExactIntegerShiftLeft {
                    value_type: v2,
                    count_type: c2,
                    value: l2,
                    count: r2,
                },
            )
            | (
                ExactIntegerShiftRight {
                    value_type: v1,
                    count_type: c1,
                    value: l1,
                    count: r1,
                },
                ExactIntegerShiftRight {
                    value_type: v2,
                    count_type: c2,
                    value: l2,
                    count: r2,
                },
            ) => {
                if v1 != v2 || c1 != c2 {
                    false
                } else {
                    same_binary!(l1, r1, l2, r2)
                }
            }
            (
                IntegerEqual {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                IntegerEqual {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                IntegerLessThan {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                IntegerLessThan {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                IntegerLessOrEqual {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                IntegerLessOrEqual {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                IntegerBitwiseAnd {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                IntegerBitwiseAnd {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                IntegerBitwiseOr {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                IntegerBitwiseOr {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                IntegerBitwiseXor {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                IntegerBitwiseXor {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                ExactIntegerAdd {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                ExactIntegerAdd {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                ExactIntegerSubtract {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                ExactIntegerSubtract {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                ExactIntegerMultiply {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                ExactIntegerMultiply {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                ExactIntegerDivide {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                ExactIntegerDivide {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                ExactIntegerRemainder {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                ExactIntegerRemainder {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                WrappingIntegerDivide {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                WrappingIntegerDivide {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                WrappingIntegerRemainder {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                WrappingIntegerRemainder {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                SaturatingIntegerDivide {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                SaturatingIntegerDivide {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                SaturatingIntegerRemainder {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                SaturatingIntegerRemainder {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                WrappingIntegerAdd {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                WrappingIntegerAdd {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                SaturatingIntegerAdd {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                SaturatingIntegerAdd {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                WrappingIntegerSubtract {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                WrappingIntegerSubtract {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                SaturatingIntegerSubtract {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                SaturatingIntegerSubtract {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                WrappingIntegerMultiply {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                WrappingIntegerMultiply {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                SaturatingIntegerMultiply {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                SaturatingIntegerMultiply {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            ) => {
                if t1 != t2 {
                    false
                } else {
                    same_binary!(l1, r1, l2, r2)
                }
            }
            (
                Integer {
                    scalar_type: t1,
                    value: v1,
                },
                Integer {
                    scalar_type: t2,
                    value: v2,
                },
            ) => t1 == t2 && v1 == v2,
            (
                ByteSequencePredicate {
                    predicate: pr1,
                    root: r1,
                    path: p1,
                },
                ByteSequencePredicate {
                    predicate: pr2,
                    root: r2,
                    path: p2,
                },
            ) => pr1 == pr2 && r1 == r2 && p1 == p2,
            (
                WideInteger {
                    scalar_type: t1,
                    value: v1,
                },
                WideInteger {
                    scalar_type: t2,
                    value: v2,
                },
            ) => t1 == t2 && v1 == v2,
            _ => unreachable!("matching ranks have identical variants"),
        };
        if !equal {
            return false;
        }
        match pending.pop() {
            Some(pair) => current = pair,
            None => return true,
        }
    }
}

impl Eq for ScalarTerm {}

impl PartialOrd for ScalarTerm {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn cmp_scalar_term_bounded(left: &ScalarTerm, right: &ScalarTerm, depth: u8) -> Ordering {
    use ScalarTerm::*;
    if std::ptr::eq(left, right) {
        return Ordering::Equal;
    }
    if depth == 0 {
        return cmp_scalar_term_iterative(left, right);
    }
    let rank = scalar_term_rank(left).cmp(&scalar_term_rank(right));
    if rank != Ordering::Equal {
        return rank;
    }
    let next_depth = depth - 1;
    match (left, right) {
        (
            DeclarationApplication {
                declaration: d1,
                arguments: a1,
                scalar_type: t1,
            },
            DeclarationApplication {
                declaration: d2,
                arguments: a2,
                scalar_type: t2,
            },
        ) => {
            let head = d1.cmp(d2);
            if head != Ordering::Equal {
                return head;
            }
            for (left_argument, right_argument) in a1.iter().zip(a2) {
                let order = cmp_scalar_term_bounded(left_argument, right_argument, next_depth);
                if order != Ordering::Equal {
                    return order;
                }
            }
            a1.len().cmp(&a2.len()).then_with(|| t1.cmp(t2))
        }
        (
            Application {
                application: a1,
                scalar_type: t1,
            },
            Application {
                application: a2,
                scalar_type: t2,
            },
        ) => a1.cmp(a2).then_with(|| t1.cmp(t2)),
        (
            StructuralRead {
                root: r1,
                path: p1,
                scalar_type: t1,
            },
            StructuralRead {
                root: r2,
                path: p2,
                scalar_type: t2,
            },
        ) => {
            let head = r1.cmp(r2);
            if head != Ordering::Equal {
                return head;
            }
            for (left_segment, right_segment) in p1.iter().zip(p2) {
                let order = match (left_segment, right_segment) {
                    (ScalarReadProjection::Index(i1), ScalarReadProjection::Index(i2)) => {
                        cmp_scalar_term_bounded(i1.as_ref(), i2.as_ref(), next_depth)
                    }
                    (a, b) => non_index_projection_cmp(a, b),
                };
                if order != Ordering::Equal {
                    return order;
                }
            }
            p1.len().cmp(&p2.len()).then_with(|| t1.cmp(t2))
        }
        (IeeeFloatLiteral(a), IeeeFloatLiteral(b)) => a.cmp(b),
        (
            Value {
                id: i1,
                scalar_type: t1,
            },
            Value {
                id: i2,
                scalar_type: t2,
            },
        ) => i1.cmp(i2).then_with(|| t1.cmp(t2)),
        (
            BooleanField {
                version: v1,
                root: r1,
                path: p1,
            },
            BooleanField {
                version: v2,
                root: r2,
                path: p2,
            },
        ) => v1.cmp(v2).then_with(|| r1.cmp(r2)).then_with(|| p1.cmp(p2)),
        (
            IntegerField {
                version: v1,
                root: r1,
                path: p1,
                scalar_type: t1,
            },
            IntegerField {
                version: v2,
                root: r2,
                path: p2,
                scalar_type: t2,
            },
        ) => v1
            .cmp(v2)
            .then_with(|| r1.cmp(r2))
            .then_with(|| p1.cmp(p2))
            .then_with(|| t1.cmp(t2)),
        (
            IeeeFloatField {
                version: v1,
                root: r1,
                path: p1,
                format: f1,
            },
            IeeeFloatField {
                version: v2,
                root: r2,
                path: p2,
                format: f2,
            },
        ) => v1
            .cmp(v2)
            .then_with(|| r1.cmp(r2))
            .then_with(|| p1.cmp(p2))
            .then_with(|| f1.cmp(f2)),
        (
            ViewExtent {
                root: r1,
                path: p1,
                scalar_type: t1,
            },
            ViewExtent {
                root: r2,
                path: p2,
                scalar_type: t2,
            },
        ) => r1.cmp(r2).then_with(|| p1.cmp(p2)).then_with(|| t1.cmp(t2)),
        (Boolean(a), Boolean(b)) => a.cmp(b),
        (BooleanNot { operand: o1 }, BooleanNot { operand: o2 }) => {
            cmp_scalar_term_bounded(o1.as_ref(), o2.as_ref(), next_depth)
        }
        (
            BooleanEqual {
                left: l1,
                right: r1,
            },
            BooleanEqual {
                left: l2,
                right: r2,
            },
        ) => cmp_scalar_term_bounded(l1.as_ref(), l2.as_ref(), next_depth)
            .then_with(|| cmp_scalar_term_bounded(r1.as_ref(), r2.as_ref(), next_depth)),
        (
            IeeeFloatBits {
                format: t1,
                operand: o1,
            },
            IeeeFloatBits {
                format: t2,
                operand: o2,
            },
        ) => t1
            .cmp(t2)
            .then_with(|| cmp_scalar_term_bounded(o1.as_ref(), o2.as_ref(), next_depth)),
        (
            IntegerBitwiseNot {
                scalar_type: t1,
                operand: o1,
            },
            IntegerBitwiseNot {
                scalar_type: t2,
                operand: o2,
            },
        ) => t1
            .cmp(t2)
            .then_with(|| cmp_scalar_term_bounded(o1.as_ref(), o2.as_ref(), next_depth)),
        (
            IntegerWiden {
                source_type: s1,
                target_type: t1,
                operand: o1,
            },
            IntegerWiden {
                source_type: s2,
                target_type: t2,
                operand: o2,
            },
        )
        | (
            IntegerExactCast {
                source_type: s1,
                target_type: t1,
                operand: o1,
            },
            IntegerExactCast {
                source_type: s2,
                target_type: t2,
                operand: o2,
            },
        ) => s1
            .cmp(s2)
            .then_with(|| t1.cmp(t2))
            .then_with(|| cmp_scalar_term_bounded(o1.as_ref(), o2.as_ref(), next_depth)),
        (
            WrappingIntegerShiftLeft {
                value_type: v1,
                count_type: c1,
                value: l1,
                count: r1,
            },
            WrappingIntegerShiftLeft {
                value_type: v2,
                count_type: c2,
                value: l2,
                count: r2,
            },
        )
        | (
            WrappingIntegerShiftRight {
                value_type: v1,
                count_type: c1,
                value: l1,
                count: r1,
            },
            WrappingIntegerShiftRight {
                value_type: v2,
                count_type: c2,
                value: l2,
                count: r2,
            },
        )
        | (
            ExactIntegerShiftLeft {
                value_type: v1,
                count_type: c1,
                value: l1,
                count: r1,
            },
            ExactIntegerShiftLeft {
                value_type: v2,
                count_type: c2,
                value: l2,
                count: r2,
            },
        )
        | (
            ExactIntegerShiftRight {
                value_type: v1,
                count_type: c1,
                value: l1,
                count: r1,
            },
            ExactIntegerShiftRight {
                value_type: v2,
                count_type: c2,
                value: l2,
                count: r2,
            },
        ) => v1
            .cmp(v2)
            .then_with(|| c1.cmp(c2))
            .then_with(|| cmp_scalar_term_bounded(l1.as_ref(), l2.as_ref(), next_depth))
            .then_with(|| cmp_scalar_term_bounded(r1.as_ref(), r2.as_ref(), next_depth)),
        (
            IntegerEqual {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            IntegerEqual {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            IntegerLessThan {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            IntegerLessThan {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            IntegerLessOrEqual {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            IntegerLessOrEqual {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            IntegerBitwiseAnd {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            IntegerBitwiseAnd {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            IntegerBitwiseOr {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            IntegerBitwiseOr {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            IntegerBitwiseXor {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            IntegerBitwiseXor {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            ExactIntegerAdd {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            ExactIntegerAdd {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            ExactIntegerSubtract {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            ExactIntegerSubtract {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            ExactIntegerMultiply {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            ExactIntegerMultiply {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            ExactIntegerDivide {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            ExactIntegerDivide {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            ExactIntegerRemainder {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            ExactIntegerRemainder {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            WrappingIntegerDivide {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            WrappingIntegerDivide {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            WrappingIntegerRemainder {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            WrappingIntegerRemainder {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            SaturatingIntegerDivide {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            SaturatingIntegerDivide {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            SaturatingIntegerRemainder {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            SaturatingIntegerRemainder {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            WrappingIntegerAdd {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            WrappingIntegerAdd {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            SaturatingIntegerAdd {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            SaturatingIntegerAdd {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            WrappingIntegerSubtract {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            WrappingIntegerSubtract {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            SaturatingIntegerSubtract {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            SaturatingIntegerSubtract {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            WrappingIntegerMultiply {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            WrappingIntegerMultiply {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        )
        | (
            SaturatingIntegerMultiply {
                scalar_type: t1,
                left: l1,
                right: r1,
            },
            SaturatingIntegerMultiply {
                scalar_type: t2,
                left: l2,
                right: r2,
            },
        ) => t1
            .cmp(t2)
            .then_with(|| cmp_scalar_term_bounded(l1.as_ref(), l2.as_ref(), next_depth))
            .then_with(|| cmp_scalar_term_bounded(r1.as_ref(), r2.as_ref(), next_depth)),
        (
            Integer {
                scalar_type: t1,
                value: v1,
            },
            Integer {
                scalar_type: t2,
                value: v2,
            },
        ) => t1.cmp(t2).then_with(|| v1.cmp(v2)),
        (
            ByteSequencePredicate {
                predicate: pr1,
                root: r1,
                path: p1,
            },
            ByteSequencePredicate {
                predicate: pr2,
                root: r2,
                path: p2,
            },
        ) => pr1
            .cmp(pr2)
            .then_with(|| r1.cmp(r2))
            .then_with(|| p1.cmp(p2)),
        (
            WideInteger {
                scalar_type: t1,
                value: v1,
            },
            WideInteger {
                scalar_type: t2,
                value: v2,
            },
        ) => t1.cmp(t2).then_with(|| v1.cmp(v2)),
        _ => unreachable!("matching ranks have identical variants"),
    }
}

impl Ord for ScalarTerm {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        cmp_scalar_term_bounded(self, other, INLINE_DEPTH)
    }
}

#[cold]
fn cmp_scalar_term_iterative(left: &ScalarTerm, right: &ScalarTerm) -> Ordering {
    use ScalarTerm::*;
    let mut pending = Vec::new();
    let mut current = CmpStep::Term(left, right);
    macro_rules! cmp_binary {
        ($l1:expr, $r1:expr, $l2:expr, $r2:expr) => {{
            pending.push(CmpStep::Term($r1.as_ref(), $r2.as_ref()));
            current = CmpStep::Term($l1.as_ref(), $l2.as_ref());
            continue;
        }};
    }
    loop {
        let (left, right) = match current {
            CmpStep::Order(Ordering::Equal) => match pending.pop() {
                Some(next) => {
                    current = next;
                    continue;
                }
                None => return Ordering::Equal,
            },
            CmpStep::Order(order) => return order,
            CmpStep::Term(left, right) => (left, right),
        };
        if std::ptr::eq(left, right) {
            match pending.pop() {
                Some(next) => {
                    current = next;
                    continue;
                }
                None => return Ordering::Equal,
            }
        }
        let rank = scalar_term_rank(left).cmp(&scalar_term_rank(right));
        if rank != Ordering::Equal {
            return rank;
        }
        let order = match (left, right) {
            (
                DeclarationApplication {
                    declaration: d1,
                    arguments: a1,
                    scalar_type: t1,
                },
                DeclarationApplication {
                    declaration: d2,
                    arguments: a2,
                    scalar_type: t2,
                },
            ) => {
                let head = d1.cmp(d2);
                if head != Ordering::Equal {
                    head
                } else {
                    pending.push(CmpStep::Order(t1.cmp(t2)));
                    pending.push(CmpStep::Order(a1.len().cmp(&a2.len())));
                    pending.extend(a1.iter().zip(a2).rev().map(|(x, y)| CmpStep::Term(x, y)));
                    Ordering::Equal
                }
            }
            (
                Application {
                    application: a1,
                    scalar_type: t1,
                },
                Application {
                    application: a2,
                    scalar_type: t2,
                },
            ) => a1.cmp(a2).then_with(|| t1.cmp(t2)),
            (
                StructuralRead {
                    root: r1,
                    path: p1,
                    scalar_type: t1,
                },
                StructuralRead {
                    root: r2,
                    path: p2,
                    scalar_type: t2,
                },
            ) => {
                let head = r1.cmp(r2);
                if head != Ordering::Equal {
                    head
                } else {
                    pending.push(CmpStep::Order(t1.cmp(t2)));
                    pending.push(CmpStep::Order(p1.len().cmp(&p2.len())));
                    for (s1, s2) in p1.iter().zip(p2).rev() {
                        match (s1, s2) {
                            (ScalarReadProjection::Index(i1), ScalarReadProjection::Index(i2)) => {
                                pending.push(CmpStep::Term(i1.as_ref(), i2.as_ref()))
                            }
                            (a, b) => pending.push(CmpStep::Order(non_index_projection_cmp(a, b))),
                        }
                    }
                    Ordering::Equal
                }
            }
            (IeeeFloatLiteral(a), IeeeFloatLiteral(b)) => a.cmp(b),
            (
                Value {
                    id: i1,
                    scalar_type: t1,
                },
                Value {
                    id: i2,
                    scalar_type: t2,
                },
            ) => i1.cmp(i2).then_with(|| t1.cmp(t2)),
            (
                BooleanField {
                    version: v1,
                    root: r1,
                    path: p1,
                },
                BooleanField {
                    version: v2,
                    root: r2,
                    path: p2,
                },
            ) => v1.cmp(v2).then_with(|| r1.cmp(r2)).then_with(|| p1.cmp(p2)),
            (
                IntegerField {
                    version: v1,
                    root: r1,
                    path: p1,
                    scalar_type: t1,
                },
                IntegerField {
                    version: v2,
                    root: r2,
                    path: p2,
                    scalar_type: t2,
                },
            ) => v1
                .cmp(v2)
                .then_with(|| r1.cmp(r2))
                .then_with(|| p1.cmp(p2))
                .then_with(|| t1.cmp(t2)),
            (
                IeeeFloatField {
                    version: v1,
                    root: r1,
                    path: p1,
                    format: f1,
                },
                IeeeFloatField {
                    version: v2,
                    root: r2,
                    path: p2,
                    format: f2,
                },
            ) => v1
                .cmp(v2)
                .then_with(|| r1.cmp(r2))
                .then_with(|| p1.cmp(p2))
                .then_with(|| f1.cmp(f2)),
            (
                ViewExtent {
                    root: r1,
                    path: p1,
                    scalar_type: t1,
                },
                ViewExtent {
                    root: r2,
                    path: p2,
                    scalar_type: t2,
                },
            ) => r1.cmp(r2).then_with(|| p1.cmp(p2)).then_with(|| t1.cmp(t2)),
            (Boolean(a), Boolean(b)) => a.cmp(b),
            (BooleanNot { operand: o1 }, BooleanNot { operand: o2 }) => {
                current = CmpStep::Term(o1.as_ref(), o2.as_ref());
                continue;
            }
            (
                BooleanEqual {
                    left: l1,
                    right: r1,
                },
                BooleanEqual {
                    left: l2,
                    right: r2,
                },
            ) => cmp_binary!(l1, r1, l2, r2),
            (
                IeeeFloatBits {
                    format: t1,
                    operand: o1,
                },
                IeeeFloatBits {
                    format: t2,
                    operand: o2,
                },
            ) => {
                let head = t1.cmp(t2);
                if head != Ordering::Equal {
                    head
                } else {
                    current = CmpStep::Term(o1.as_ref(), o2.as_ref());
                    continue;
                }
            }
            (
                IntegerBitwiseNot {
                    scalar_type: t1,
                    operand: o1,
                },
                IntegerBitwiseNot {
                    scalar_type: t2,
                    operand: o2,
                },
            ) => {
                let head = t1.cmp(t2);
                if head != Ordering::Equal {
                    head
                } else {
                    current = CmpStep::Term(o1.as_ref(), o2.as_ref());
                    continue;
                }
            }
            (
                IntegerWiden {
                    source_type: s1,
                    target_type: t1,
                    operand: o1,
                },
                IntegerWiden {
                    source_type: s2,
                    target_type: t2,
                    operand: o2,
                },
            )
            | (
                IntegerExactCast {
                    source_type: s1,
                    target_type: t1,
                    operand: o1,
                },
                IntegerExactCast {
                    source_type: s2,
                    target_type: t2,
                    operand: o2,
                },
            ) => {
                let head = s1.cmp(s2).then_with(|| t1.cmp(t2));
                if head != Ordering::Equal {
                    head
                } else {
                    current = CmpStep::Term(o1.as_ref(), o2.as_ref());
                    continue;
                }
            }
            (
                WrappingIntegerShiftLeft {
                    value_type: v1,
                    count_type: c1,
                    value: l1,
                    count: r1,
                },
                WrappingIntegerShiftLeft {
                    value_type: v2,
                    count_type: c2,
                    value: l2,
                    count: r2,
                },
            )
            | (
                WrappingIntegerShiftRight {
                    value_type: v1,
                    count_type: c1,
                    value: l1,
                    count: r1,
                },
                WrappingIntegerShiftRight {
                    value_type: v2,
                    count_type: c2,
                    value: l2,
                    count: r2,
                },
            )
            | (
                ExactIntegerShiftLeft {
                    value_type: v1,
                    count_type: c1,
                    value: l1,
                    count: r1,
                },
                ExactIntegerShiftLeft {
                    value_type: v2,
                    count_type: c2,
                    value: l2,
                    count: r2,
                },
            )
            | (
                ExactIntegerShiftRight {
                    value_type: v1,
                    count_type: c1,
                    value: l1,
                    count: r1,
                },
                ExactIntegerShiftRight {
                    value_type: v2,
                    count_type: c2,
                    value: l2,
                    count: r2,
                },
            ) => {
                let head = v1.cmp(v2).then_with(|| c1.cmp(c2));
                if head != Ordering::Equal {
                    head
                } else {
                    cmp_binary!(l1, r1, l2, r2)
                }
            }
            (
                IntegerEqual {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                IntegerEqual {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                IntegerLessThan {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                IntegerLessThan {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                IntegerLessOrEqual {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                IntegerLessOrEqual {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                IntegerBitwiseAnd {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                IntegerBitwiseAnd {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                IntegerBitwiseOr {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                IntegerBitwiseOr {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                IntegerBitwiseXor {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                IntegerBitwiseXor {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                ExactIntegerAdd {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                ExactIntegerAdd {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                ExactIntegerSubtract {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                ExactIntegerSubtract {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                ExactIntegerMultiply {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                ExactIntegerMultiply {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                ExactIntegerDivide {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                ExactIntegerDivide {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                ExactIntegerRemainder {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                ExactIntegerRemainder {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                WrappingIntegerDivide {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                WrappingIntegerDivide {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                WrappingIntegerRemainder {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                WrappingIntegerRemainder {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                SaturatingIntegerDivide {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                SaturatingIntegerDivide {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                SaturatingIntegerRemainder {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                SaturatingIntegerRemainder {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                WrappingIntegerAdd {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                WrappingIntegerAdd {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                SaturatingIntegerAdd {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                SaturatingIntegerAdd {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                WrappingIntegerSubtract {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                WrappingIntegerSubtract {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                SaturatingIntegerSubtract {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                SaturatingIntegerSubtract {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                WrappingIntegerMultiply {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                WrappingIntegerMultiply {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            )
            | (
                SaturatingIntegerMultiply {
                    scalar_type: t1,
                    left: l1,
                    right: r1,
                },
                SaturatingIntegerMultiply {
                    scalar_type: t2,
                    left: l2,
                    right: r2,
                },
            ) => {
                let head = t1.cmp(t2);
                if head != Ordering::Equal {
                    head
                } else {
                    cmp_binary!(l1, r1, l2, r2)
                }
            }
            (
                Integer {
                    scalar_type: t1,
                    value: v1,
                },
                Integer {
                    scalar_type: t2,
                    value: v2,
                },
            ) => t1.cmp(t2).then_with(|| v1.cmp(v2)),
            (
                ByteSequencePredicate {
                    predicate: pr1,
                    root: r1,
                    path: p1,
                },
                ByteSequencePredicate {
                    predicate: pr2,
                    root: r2,
                    path: p2,
                },
            ) => pr1
                .cmp(pr2)
                .then_with(|| r1.cmp(r2))
                .then_with(|| p1.cmp(p2)),
            (
                WideInteger {
                    scalar_type: t1,
                    value: v1,
                },
                WideInteger {
                    scalar_type: t2,
                    value: v2,
                },
            ) => t1.cmp(t2).then_with(|| v1.cmp(v2)),
            _ => unreachable!("matching ranks have identical variants"),
        };
        if order != Ordering::Equal {
            return order;
        }
        match pending.pop() {
            Some(next) => current = next,
            None => return Ordering::Equal,
        }
    }
}

fn hash_scalar_term_bounded<H: Hasher>(term: &ScalarTerm, state: &mut H, depth: u8) {
    use ScalarTerm::*;
    if depth == 0 {
        hash_scalar_term_iterative(term, state);
        return;
    }
    std::mem::discriminant(term).hash(state);
    match term {
        DeclarationApplication {
            declaration,
            arguments,
            scalar_type,
        } => {
            declaration.hash(state);
            arguments.len().hash(state);
            scalar_type.hash(state);
            for argument in arguments {
                hash_scalar_term_bounded(argument, state, depth - 1);
            }
        }
        Application {
            application,
            scalar_type,
        } => {
            application.hash(state);
            scalar_type.hash(state);
        }
        StructuralRead {
            root,
            path,
            scalar_type,
        } => {
            root.hash(state);
            path.len().hash(state);
            scalar_type.hash(state);
            // :HashStreamParity — bounded and iterative `Hash` must feed the exact
            // same token order: all projection ranks/static selectors first, then
            // all `Index` terms in forward order.
            for segment in path {
                scalar_read_projection_rank(segment).hash(state);
                if let ScalarReadProjection::Static(selector) = segment {
                    selector.hash(state);
                }
            }
            for segment in path {
                if let ScalarReadProjection::Index(index) = segment {
                    hash_scalar_term_bounded(index, state, depth - 1);
                }
            }
        }
        IeeeFloatLiteral(value) => value.hash(state),
        Value { id, scalar_type } => {
            id.hash(state);
            scalar_type.hash(state);
        }
        BooleanField {
            version,
            root,
            path,
        } => {
            version.hash(state);
            root.hash(state);
            path.hash(state);
        }
        IntegerField {
            version,
            root,
            path,
            scalar_type,
        } => {
            version.hash(state);
            root.hash(state);
            path.hash(state);
            scalar_type.hash(state);
        }
        IeeeFloatField {
            version,
            root,
            path,
            format,
        } => {
            version.hash(state);
            root.hash(state);
            path.hash(state);
            format.hash(state);
        }
        ViewExtent {
            root,
            path,
            scalar_type,
        } => {
            root.hash(state);
            path.hash(state);
            scalar_type.hash(state);
        }
        Boolean(value) => value.hash(state),
        BooleanNot { operand } => hash_scalar_term_bounded(operand, state, depth - 1),
        BooleanEqual { left, right } => {
            hash_scalar_term_bounded(left, state, depth - 1);
            hash_scalar_term_bounded(right, state, depth - 1);
        }
        IeeeFloatBits { format, operand } => {
            format.hash(state);
            hash_scalar_term_bounded(operand, state, depth - 1);
        }
        IntegerBitwiseNot {
            scalar_type,
            operand,
        } => {
            scalar_type.hash(state);
            hash_scalar_term_bounded(operand, state, depth - 1);
        }
        IntegerWiden {
            source_type,
            target_type,
            operand,
        }
        | IntegerExactCast {
            source_type,
            target_type,
            operand,
        } => {
            source_type.hash(state);
            target_type.hash(state);
            hash_scalar_term_bounded(operand, state, depth - 1);
        }
        WrappingIntegerShiftLeft {
            value_type,
            count_type,
            value,
            count,
        }
        | WrappingIntegerShiftRight {
            value_type,
            count_type,
            value,
            count,
        }
        | ExactIntegerShiftLeft {
            value_type,
            count_type,
            value,
            count,
        }
        | ExactIntegerShiftRight {
            value_type,
            count_type,
            value,
            count,
        } => {
            value_type.hash(state);
            count_type.hash(state);
            hash_scalar_term_bounded(value, state, depth - 1);
            hash_scalar_term_bounded(count, state, depth - 1);
        }
        IntegerEqual {
            scalar_type,
            left,
            right,
        }
        | IntegerLessThan {
            scalar_type,
            left,
            right,
        }
        | IntegerLessOrEqual {
            scalar_type,
            left,
            right,
        }
        | IntegerBitwiseAnd {
            scalar_type,
            left,
            right,
        }
        | IntegerBitwiseOr {
            scalar_type,
            left,
            right,
        }
        | IntegerBitwiseXor {
            scalar_type,
            left,
            right,
        }
        | ExactIntegerAdd {
            scalar_type,
            left,
            right,
        }
        | ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        }
        | ExactIntegerMultiply {
            scalar_type,
            left,
            right,
        }
        | ExactIntegerDivide {
            scalar_type,
            left,
            right,
        }
        | ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        }
        | WrappingIntegerDivide {
            scalar_type,
            left,
            right,
        }
        | WrappingIntegerRemainder {
            scalar_type,
            left,
            right,
        }
        | SaturatingIntegerDivide {
            scalar_type,
            left,
            right,
        }
        | SaturatingIntegerRemainder {
            scalar_type,
            left,
            right,
        }
        | WrappingIntegerAdd {
            scalar_type,
            left,
            right,
        }
        | SaturatingIntegerAdd {
            scalar_type,
            left,
            right,
        }
        | WrappingIntegerSubtract {
            scalar_type,
            left,
            right,
        }
        | SaturatingIntegerSubtract {
            scalar_type,
            left,
            right,
        }
        | WrappingIntegerMultiply {
            scalar_type,
            left,
            right,
        }
        | SaturatingIntegerMultiply {
            scalar_type,
            left,
            right,
        } => {
            scalar_type.hash(state);
            hash_scalar_term_bounded(left, state, depth - 1);
            hash_scalar_term_bounded(right, state, depth - 1);
        }
        Integer { scalar_type, value } => {
            scalar_type.hash(state);
            value.hash(state);
        }
        ByteSequencePredicate {
            predicate,
            root,
            path,
        } => {
            predicate.hash(state);
            root.hash(state);
            path.hash(state);
        }
        WideInteger { scalar_type, value } => {
            scalar_type.hash(state);
            value.hash(state);
        }
    }
}

impl Hash for ScalarTerm {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        hash_scalar_term_bounded(self, state, INLINE_DEPTH);
    }
}

#[cold]
fn hash_scalar_term_iterative<H: Hasher>(root: &ScalarTerm, state: &mut H) {
    use ScalarTerm::*;
    let mut pending = Vec::new();
    let mut current = root;
    loop {
        std::mem::discriminant(current).hash(state);
        match current {
            DeclarationApplication {
                declaration,
                arguments,
                scalar_type,
            } => {
                declaration.hash(state);
                arguments.len().hash(state);
                scalar_type.hash(state);
                pending.extend(arguments.iter().rev());
            }
            Application {
                application,
                scalar_type,
            } => {
                application.hash(state);
                scalar_type.hash(state);
            }
            StructuralRead {
                root,
                path,
                scalar_type,
            } => {
                root.hash(state);
                path.len().hash(state);
                scalar_type.hash(state);
                // :HashStreamParity
                for segment in path {
                    scalar_read_projection_rank(segment).hash(state);
                    if let ScalarReadProjection::Static(selector) = segment {
                        selector.hash(state);
                    }
                }
                for segment in path.iter().rev() {
                    if let ScalarReadProjection::Index(index) = segment {
                        pending.push(index.as_ref());
                    }
                }
            }
            IeeeFloatLiteral(value) => value.hash(state),
            Value { id, scalar_type } => {
                id.hash(state);
                scalar_type.hash(state);
            }
            BooleanField {
                version,
                root,
                path,
            } => {
                version.hash(state);
                root.hash(state);
                path.hash(state);
            }
            IntegerField {
                version,
                root,
                path,
                scalar_type,
            } => {
                version.hash(state);
                root.hash(state);
                path.hash(state);
                scalar_type.hash(state);
            }
            IeeeFloatField {
                version,
                root,
                path,
                format,
            } => {
                version.hash(state);
                root.hash(state);
                path.hash(state);
                format.hash(state);
            }
            ViewExtent {
                root,
                path,
                scalar_type,
            } => {
                root.hash(state);
                path.hash(state);
                scalar_type.hash(state);
            }
            Boolean(value) => value.hash(state),
            BooleanNot { operand } => {
                current = operand.as_ref();
                continue;
            }
            BooleanEqual { left, right } => {
                pending.push(right.as_ref());
                current = left.as_ref();
                continue;
            }
            IeeeFloatBits { format, operand } => {
                format.hash(state);
                current = operand.as_ref();
                continue;
            }
            IntegerBitwiseNot {
                scalar_type,
                operand,
            } => {
                scalar_type.hash(state);
                current = operand.as_ref();
                continue;
            }
            IntegerWiden {
                source_type,
                target_type,
                operand,
            }
            | IntegerExactCast {
                source_type,
                target_type,
                operand,
            } => {
                source_type.hash(state);
                target_type.hash(state);
                current = operand.as_ref();
                continue;
            }
            WrappingIntegerShiftLeft {
                value_type,
                count_type,
                value,
                count,
            }
            | WrappingIntegerShiftRight {
                value_type,
                count_type,
                value,
                count,
            }
            | ExactIntegerShiftLeft {
                value_type,
                count_type,
                value,
                count,
            }
            | ExactIntegerShiftRight {
                value_type,
                count_type,
                value,
                count,
            } => {
                value_type.hash(state);
                count_type.hash(state);
                pending.push(count.as_ref());
                current = value.as_ref();
                continue;
            }
            IntegerEqual {
                scalar_type,
                left,
                right,
            }
            | IntegerLessThan {
                scalar_type,
                left,
                right,
            }
            | IntegerLessOrEqual {
                scalar_type,
                left,
                right,
            }
            | IntegerBitwiseAnd {
                scalar_type,
                left,
                right,
            }
            | IntegerBitwiseOr {
                scalar_type,
                left,
                right,
            }
            | IntegerBitwiseXor {
                scalar_type,
                left,
                right,
            }
            | ExactIntegerAdd {
                scalar_type,
                left,
                right,
            }
            | ExactIntegerSubtract {
                scalar_type,
                left,
                right,
            }
            | ExactIntegerMultiply {
                scalar_type,
                left,
                right,
            }
            | ExactIntegerDivide {
                scalar_type,
                left,
                right,
            }
            | ExactIntegerRemainder {
                scalar_type,
                left,
                right,
            }
            | WrappingIntegerDivide {
                scalar_type,
                left,
                right,
            }
            | WrappingIntegerRemainder {
                scalar_type,
                left,
                right,
            }
            | SaturatingIntegerDivide {
                scalar_type,
                left,
                right,
            }
            | SaturatingIntegerRemainder {
                scalar_type,
                left,
                right,
            }
            | WrappingIntegerAdd {
                scalar_type,
                left,
                right,
            }
            | SaturatingIntegerAdd {
                scalar_type,
                left,
                right,
            }
            | WrappingIntegerSubtract {
                scalar_type,
                left,
                right,
            }
            | SaturatingIntegerSubtract {
                scalar_type,
                left,
                right,
            }
            | WrappingIntegerMultiply {
                scalar_type,
                left,
                right,
            }
            | SaturatingIntegerMultiply {
                scalar_type,
                left,
                right,
            } => {
                scalar_type.hash(state);
                pending.push(right.as_ref());
                current = left.as_ref();
                continue;
            }
            Integer { scalar_type, value } => {
                scalar_type.hash(state);
                value.hash(state);
            }
            ByteSequencePredicate {
                predicate,
                root,
                path,
            } => {
                predicate.hash(state);
                root.hash(state);
                path.hash(state);
            }
            WideInteger { scalar_type, value } => {
                scalar_type.hash(state);
                value.hash(state);
            }
        }
        match pending.pop() {
            Some(next) => current = next,
            None => return,
        }
    }
}
