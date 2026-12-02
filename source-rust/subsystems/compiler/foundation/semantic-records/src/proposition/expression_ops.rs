//! Compare, order, and hash proof operands without using one Rust stack frame
//! per nested expression.
use crate::{IntegerMathTerm, ScalarReadProjection, ScalarTerm};
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};

enum CmpStep<'a, T> {
    Term(&'a T, &'a T),
    Order(Ordering),
}

impl Drop for IntegerMathTerm {
    fn drop(&mut self) {
        use IntegerMathTerm::*;
        let mut pending = Vec::new();
        let take_children = |node: &mut Self, pending: &mut Vec<Self>| match node {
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
                pending.push(std::mem::replace(
                    left.as_mut(),
                    IntegerMathTerm::literal(crate::IntegerValue::Unsigned(0)),
                ));
                pending.push(std::mem::replace(
                    right.as_mut(),
                    IntegerMathTerm::literal(crate::IntegerValue::Unsigned(0)),
                ));
            }
        };
        take_children(self, &mut pending);
        while let Some(mut node) = pending.pop() {
            take_children(&mut node, &mut pending);
        }
    }
}

impl Drop for ScalarTerm {
    fn drop(&mut self) {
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
                    pending.extend(std::mem::take(arguments));
                }
                ScalarTerm::StructuralRead { path, .. } => {
                    for segment in std::mem::take(path) {
                        if let ScalarReadProjection::Index(mut index) = segment {
                            pending.push(std::mem::replace(
                                index.as_mut(),
                                ScalarTerm::Boolean(false),
                            ));
                        }
                    }
                }
                crate::scalar_term_unary_operand!(operand) => {
                    pending.push(std::mem::replace(
                        operand.as_mut(),
                        ScalarTerm::Boolean(false),
                    ));
                }
                crate::scalar_term_binary_operands!(left, right) => {
                    pending.push(std::mem::replace(left.as_mut(), ScalarTerm::Boolean(false)));
                    pending.push(std::mem::replace(
                        right.as_mut(),
                        ScalarTerm::Boolean(false),
                    ));
                }
            }
        }

        let mut pending = Vec::new();
        take_children(self, &mut pending);
        while let Some(mut node) = pending.pop() {
            take_children(&mut node, &mut pending);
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

impl PartialEq for IntegerMathTerm {
    fn eq(&self, other: &Self) -> bool {
        use IntegerMathTerm::*;
        let mut pending = Vec::new();
        let mut current = (self, other);
        loop {
            let (left, right) = current;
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
}

impl Eq for IntegerMathTerm {}

impl PartialOrd for IntegerMathTerm {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for IntegerMathTerm {
    fn cmp(&self, other: &Self) -> Ordering {
        use IntegerMathTerm::*;
        let mut pending = Vec::new();
        let mut current = (self, other);
        loop {
            let (left, right) = current;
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
}

impl Hash for IntegerMathTerm {
    fn hash<H: Hasher>(&self, state: &mut H) {
        use IntegerMathTerm::*;
        let mut pending = Vec::new();
        let mut current = self;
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
    }
}

impl PartialEq for ScalarTerm {
    fn eq(&self, other: &Self) -> bool {
        use ScalarTerm::*;
        let mut pending = Vec::new();
        let mut current = (self, other);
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
                                (
                                    ScalarReadProjection::Index(i1),
                                    ScalarReadProjection::Index(i2),
                                ) => pending.push((i1.as_ref(), i2.as_ref())),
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
}

impl Eq for ScalarTerm {}

impl PartialOrd for ScalarTerm {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ScalarTerm {
    fn cmp(&self, other: &Self) -> Ordering {
        use ScalarTerm::*;
        let mut pending = Vec::new();
        let mut current = CmpStep::Term(self, other);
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
                                (
                                    ScalarReadProjection::Index(i1),
                                    ScalarReadProjection::Index(i2),
                                ) => pending.push(CmpStep::Term(i1.as_ref(), i2.as_ref())),
                                (a, b) => {
                                    pending.push(CmpStep::Order(non_index_projection_cmp(a, b)))
                                }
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
}

impl Hash for ScalarTerm {
    fn hash<H: Hasher>(&self, state: &mut H) {
        use ScalarTerm::*;
        let mut pending = Vec::new();
        let mut current = self;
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
}
