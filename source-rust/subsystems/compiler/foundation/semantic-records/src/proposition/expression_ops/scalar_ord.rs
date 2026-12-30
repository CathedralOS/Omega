// Stack-safe `PartialOrd` and `Ord` for `ScalarTerm`.

use super::{CmpStep, INLINE_DEPTH};
use crate::{ScalarReadProjection, ScalarTerm};
use std::cmp::Ordering;

pub(super) const fn scalar_read_projection_rank(segment: &ScalarReadProjection) -> u8 {
    match segment {
        ScalarReadProjection::Referent => 0,
        ScalarReadProjection::Extent => 1,
        ScalarReadProjection::Alignment => 2,
        ScalarReadProjection::Static(_) => 3,
        ScalarReadProjection::Index(_) => 4,
    }
}

pub(super) fn non_index_projection_cmp(
    left: &ScalarReadProjection,
    right: &ScalarReadProjection,
) -> Ordering {
    let rank = scalar_read_projection_rank(left).cmp(&scalar_read_projection_rank(right));
    if rank != Ordering::Equal {
        return rank;
    }
    match (left, right) {
        (ScalarReadProjection::Static(a), ScalarReadProjection::Static(b)) => a.cmp(b),
        _ => Ordering::Equal,
    }
}

pub(super) const fn scalar_term_rank(term: &ScalarTerm) -> u8 {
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
                version: v1,
                root: r1,
                path: p1,
                scalar_type: t1,
            },
            StructuralRead {
                version: v2,
                root: r2,
                path: p2,
                scalar_type: t2,
            },
        ) => {
            let head = v1.cmp(v2).then_with(|| r1.cmp(r2));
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
                width: w1,
            },
            BooleanField {
                version: v2,
                root: r2,
                path: p2,
                width: w2,
            },
        ) => v1
            .cmp(v2)
            .then_with(|| r1.cmp(r2))
            .then_with(|| p1.cmp(p2))
            .then_with(|| w1.cmp(w2)),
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
                    version: v1,
                    root: r1,
                    path: p1,
                    scalar_type: t1,
                },
                StructuralRead {
                    version: v2,
                    root: r2,
                    path: p2,
                    scalar_type: t2,
                },
            ) => {
                let head = v1.cmp(v2).then_with(|| r1.cmp(r2));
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
                    width: w1,
                },
                BooleanField {
                    version: v2,
                    root: r2,
                    path: p2,
                    width: w2,
                },
            ) => v1
                .cmp(v2)
                .then_with(|| r1.cmp(r2))
                .then_with(|| p1.cmp(p2))
                .then_with(|| w1.cmp(w2)),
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
