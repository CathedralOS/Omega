// Stack-safe `PartialEq` and `Eq` for `ScalarTerm`.

use super::INLINE_DEPTH;
use super::scalar_ord::{non_index_projection_cmp, scalar_term_rank};
use crate::{ScalarReadProjection, ScalarTerm};
use std::cmp::Ordering;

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
            v1 == v2
                && r1 == r2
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
                width: w1,
            },
            BooleanField {
                version: v2,
                root: r2,
                path: p2,
                width: w2,
            },
        ) => v1 == v2 && r1 == r2 && p1 == p2 && w1 == w2,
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
                if v1 != v2 || r1 != r2 || t1 != t2 || p1.len() != p2.len() {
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
                    width: w1,
                },
                BooleanField {
                    version: v2,
                    root: r2,
                    path: p2,
                    width: w2,
                },
            ) => v1 == v2 && r1 == r2 && p1 == p2 && w1 == w2,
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
        let Some(pair) = pending.pop() else {
            return true;
        };
        current = pair;
    }
}

impl Eq for ScalarTerm {}
