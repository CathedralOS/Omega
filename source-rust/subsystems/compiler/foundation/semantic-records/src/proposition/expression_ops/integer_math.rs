// Stack-safe `PartialEq`, `Eq`, `PartialOrd`, `Ord`, and `Hash` for `IntegerMathTerm`.

use super::INLINE_DEPTH;
use crate::IntegerMathTerm;
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};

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
            let Some(pair) = pending.pop() else {
                return true;
            };
            current = pair;
            continue;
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
        let Some(pair) = pending.pop() else {
            return true;
        };
        current = pair;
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
