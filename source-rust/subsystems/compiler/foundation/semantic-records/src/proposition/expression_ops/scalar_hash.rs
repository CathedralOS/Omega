// Stack-safe `Hash` for `ScalarTerm`.

use super::INLINE_DEPTH;
use super::scalar_ord::scalar_read_projection_rank;
use crate::{ScalarReadProjection, ScalarTerm};
use std::hash::{Hash, Hasher};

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
            version,
            root,
            path,
            scalar_type,
        } => {
            version.hash(state);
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
            width,
        } => {
            version.hash(state);
            root.hash(state);
            path.hash(state);
            width.hash(state);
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
                version,
                root,
                path,
                scalar_type,
            } => {
                version.hash(state);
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
                width,
            } => {
                version.hash(state);
                root.hash(state);
                path.hash(state);
                width.hash(state);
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
