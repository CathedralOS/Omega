// We implement `Clone` for `IntegerMathTerm` and `ScalarTerm` with a hybrid
// depth-bounded recursion (`INLINE_CLONE_DEPTH = 32`) that spills into a
// `#[cold]` iterative post-order worklist (`clone_tree`). Shallow terms clone
// on the stack with no heap worklist allocation; deep trees switch to the
// explicit worklist before they can overflow the Rust call stack.

// In `clone_tree`, we visit the last operand first so that popping completed
// copies from `cloned_operands` while rebuilding the parent hands back
// operands in their original declaration order.

// Leaf-cloning and operand-order tests live in `tests.rs`.

use crate::{IntegerMathTerm, ScalarReadProjection, ScalarTerm};

const INLINE_CLONE_DEPTH: u8 = 32;

// Visit the last operand first. When rebuilding the parent, popping the
// completed copies then supplies operands in their original declaration order.
#[cold]
fn clone_tree<T>(
    root: &T,
    append_operands: impl for<'a> Fn(&'a T, &mut Vec<&'a T>),
    rebuild: impl Fn(&T, &mut Vec<T>) -> T,
) -> T {
    let mut pending_nodes = Vec::new();
    let mut operand_nodes = Vec::new();
    let mut cloned_operands = Vec::new();
    let mut next_visit = (root, false);
    loop {
        let (node, operands_visited) = next_visit;
        if !operands_visited {
            append_operands(node, &mut operand_nodes);
            if let Some(last_operand) = operand_nodes.pop() {
                pending_nodes.push((node, true));
                pending_nodes.extend(operand_nodes.drain(..).map(|child| (child, false)));
                next_visit = (last_operand, false);
                continue;
            }
        }
        let cloned_node = rebuild(node, &mut cloned_operands);
        let Some(pending_visit) = pending_nodes.pop() else {
            return cloned_node;
        };
        cloned_operands.push(cloned_node);
        next_visit = pending_visit;
    }
}

fn take_operand<T>(copies: &mut Vec<T>) -> Box<T> {
    Box::new(
        copies
            .pop()
            .expect("each operand was visited before its parent"),
    )
}

fn clone_integer_math_bounded(term: &IntegerMathTerm, depth: u8) -> IntegerMathTerm {
    use IntegerMathTerm::*;
    if depth == 0 {
        return clone_tree(
            term,
            IntegerMathTerm::append_operands,
            |node, copies| match node {
                IntegerLiteral(literal_value) => IntegerLiteral(*literal_value),
                MathValue { source_type, value } => MathValue {
                    source_type: *source_type,
                    value: *value,
                },
                Embed(scalar) => Embed(scalar.clone()),
                Add(..) => Add(take_operand(copies), take_operand(copies)),
                Subtract(..) => Subtract(take_operand(copies), take_operand(copies)),
                Multiply(..) => Multiply(take_operand(copies), take_operand(copies)),
                ShiftLeft { .. } => ShiftLeft {
                    value: take_operand(copies),
                    count: take_operand(copies),
                },
                Quotient(..) => Quotient(take_operand(copies), take_operand(copies)),
                Remainder(..) => Remainder(take_operand(copies), take_operand(copies)),
            },
        );
    }
    match term {
        IntegerLiteral(literal_value) => IntegerLiteral(*literal_value),
        MathValue { source_type, value } => MathValue {
            source_type: *source_type,
            value: *value,
        },
        Embed(scalar) => Embed(scalar.clone()),
        Add(left, right) => Add(
            Box::new(clone_integer_math_bounded(left, depth - 1)),
            Box::new(clone_integer_math_bounded(right, depth - 1)),
        ),
        Subtract(left, right) => Subtract(
            Box::new(clone_integer_math_bounded(left, depth - 1)),
            Box::new(clone_integer_math_bounded(right, depth - 1)),
        ),
        Multiply(left, right) => Multiply(
            Box::new(clone_integer_math_bounded(left, depth - 1)),
            Box::new(clone_integer_math_bounded(right, depth - 1)),
        ),
        ShiftLeft { value, count } => ShiftLeft {
            value: Box::new(clone_integer_math_bounded(value, depth - 1)),
            count: Box::new(clone_integer_math_bounded(count, depth - 1)),
        },
        Quotient(left, right) => Quotient(
            Box::new(clone_integer_math_bounded(left, depth - 1)),
            Box::new(clone_integer_math_bounded(right, depth - 1)),
        ),
        Remainder(left, right) => Remainder(
            Box::new(clone_integer_math_bounded(left, depth - 1)),
            Box::new(clone_integer_math_bounded(right, depth - 1)),
        ),
    }
}

impl Clone for IntegerMathTerm {
    #[inline]
    fn clone(&self) -> Self {
        match self {
            IntegerMathTerm::IntegerLiteral(literal_value) => {
                IntegerMathTerm::IntegerLiteral(*literal_value)
            }
            IntegerMathTerm::MathValue { source_type, value } => IntegerMathTerm::MathValue {
                source_type: *source_type,
                value: *value,
            },
            IntegerMathTerm::Embed(_)
            | IntegerMathTerm::Add(_, _)
            | IntegerMathTerm::Subtract(_, _)
            | IntegerMathTerm::Multiply(_, _)
            | IntegerMathTerm::Quotient(_, _)
            | IntegerMathTerm::Remainder(_, _)
            | IntegerMathTerm::ShiftLeft { .. } => {
                clone_integer_math_bounded(self, INLINE_CLONE_DEPTH)
            }
        }
    }
}

fn clone_scalar_term_bounded(term: &ScalarTerm, depth: u8) -> ScalarTerm {
    if depth == 0 {
        return clone_tree(
            term,
            ScalarTerm::append_operands,
            ScalarTerm::copy_with_operands,
        );
    }
    macro_rules! clone_variants {
        ($( $variant:ident { $( $field:ident ),* ; $( $child:ident ),* } ),* $(,)?) => {
            match term {
                $(ScalarTerm::$variant { $( $field, )* $( $child, )* } => ScalarTerm::$variant {
                    $( $field: $field.clone(), )*
                    $( $child: Box::new(clone_scalar_term_bounded($child, depth - 1)), )*
                },)*
                ScalarTerm::DeclarationApplication { declaration, arguments, scalar_type } =>
                    ScalarTerm::DeclarationApplication {
                        declaration: *declaration,
                        arguments: arguments
                            .iter()
                            .map(|arg| clone_scalar_term_bounded(arg, depth - 1))
                            .collect(),
                        scalar_type: *scalar_type,
                    },
                ScalarTerm::Boolean(value) => ScalarTerm::Boolean(*value),
                ScalarTerm::IeeeFloatLiteral(value) => ScalarTerm::IeeeFloatLiteral(*value),
                ScalarTerm::StructuralRead { version, root, path, scalar_type } => ScalarTerm::StructuralRead {
                    version: *version,
                    root: *root,
                    path: path.iter().map(|segment| match segment {
                        ScalarReadProjection::Index(index) => {
                            ScalarReadProjection::Index(Box::new(clone_scalar_term_bounded(index, depth - 1)))
                        }
                        ScalarReadProjection::Extent => ScalarReadProjection::Extent,
                        ScalarReadProjection::Alignment => ScalarReadProjection::Alignment,
                        ScalarReadProjection::Referent => ScalarReadProjection::Referent,
                        ScalarReadProjection::Static(selector) => ScalarReadProjection::Static(*selector),
                    }).collect(),
                    scalar_type: *scalar_type,
                },
            }
        }
    }
    clone_variants! {
        Application { application, scalar_type; },
        Value { id, scalar_type; },
        BooleanField { version, root, path, width; },
        IntegerField { version, root, path, scalar_type; },
        IeeeFloatField { version, root, path, format; },
        ViewExtent { root, path, scalar_type; },
        Integer { scalar_type, value; },
        WideInteger { scalar_type, value; },
        ByteSequencePredicate { predicate, root, path; },
        BooleanNot { ; operand },
        BooleanEqual { ; left, right },
        IntegerEqual { scalar_type; left, right },
        IntegerLessThan { scalar_type; left, right },
        IntegerLessOrEqual { scalar_type; left, right },
        IntegerBitwiseAnd { scalar_type; left, right },
        IntegerBitwiseNot { scalar_type; operand },
        IeeeFloatBits { format; operand },
        IntegerWiden { source_type, target_type; operand },
        IntegerExactCast { source_type, target_type; operand },
        IntegerBitwiseOr { scalar_type; left, right },
        IntegerBitwiseXor { scalar_type; left, right },
        WrappingIntegerShiftLeft { value_type, count_type; value, count },
        WrappingIntegerShiftRight { value_type, count_type; value, count },
        ExactIntegerShiftLeft { value_type, count_type; value, count },
        ExactIntegerShiftRight { value_type, count_type; value, count },
        ExactIntegerAdd { scalar_type; left, right },
        ExactIntegerSubtract { scalar_type; left, right },
        ExactIntegerMultiply { scalar_type; left, right },
        ExactIntegerDivide { scalar_type; left, right },
        ExactIntegerRemainder { scalar_type; left, right },
        WrappingIntegerDivide { scalar_type; left, right },
        WrappingIntegerRemainder { scalar_type; left, right },
        SaturatingIntegerDivide { scalar_type; left, right },
        SaturatingIntegerRemainder { scalar_type; left, right },
        WrappingIntegerAdd { scalar_type; left, right },
        SaturatingIntegerAdd { scalar_type; left, right },
        WrappingIntegerSubtract { scalar_type; left, right },
        SaturatingIntegerSubtract { scalar_type; left, right },
        WrappingIntegerMultiply { scalar_type; left, right },
        SaturatingIntegerMultiply { scalar_type; left, right },
    }
}

impl Clone for ScalarTerm {
    #[inline]
    fn clone(&self) -> Self {
        match self {
            ScalarTerm::Value { id, scalar_type } => ScalarTerm::Value {
                id: *id,
                scalar_type: *scalar_type,
            },
            ScalarTerm::Integer { scalar_type, value } => ScalarTerm::Integer {
                scalar_type: *scalar_type,
                value: *value,
            },
            ScalarTerm::Boolean(value) => ScalarTerm::Boolean(*value),
            ScalarTerm::Application {
                application,
                scalar_type,
            } => ScalarTerm::Application {
                application: *application,
                scalar_type: *scalar_type,
            },
            ScalarTerm::IeeeFloatLiteral(value) => ScalarTerm::IeeeFloatLiteral(*value),
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::WideInteger { .. }
            | crate::scalar_term_predicate_quint_pattern!(..)
            | crate::scalar_term_unary_operand!()
            | crate::scalar_term_binary_operands!() => {
                clone_scalar_term_bounded(self, INLINE_CLONE_DEPTH)
            }
        }
    }
}

impl ScalarTerm {
    fn copy_with_operands(&self, copies: &mut Vec<Self>) -> Self {
        // Each row names the fields copied as-is and then the boxed operands
        // supplied by the walk. An indexed read interleaves operands and selectors.
        macro_rules! variants {
            ($( $variant:ident { $( $field:ident ),* ; $( $child:ident ),* } ),* $(,)?) => {
                match self {
                    $(Self::$variant { $( $field, )* $( $child: _, )* } => Self::$variant {
                        $( $field: $field.clone(), )*
                        $( $child: take_operand(copies), )*
                    },)*
                    Self::DeclarationApplication { declaration, arguments, scalar_type } =>
                        Self::DeclarationApplication {
                            declaration: *declaration,
                            arguments: arguments.iter().map(|_| {
                                copies.pop().expect("each argument was visited before its application")
                            }).collect(),
                            scalar_type: *scalar_type,
                        },
                    Self::Boolean(value) => Self::Boolean(*value),
                    Self::IeeeFloatLiteral(value) => Self::IeeeFloatLiteral(*value),
                    Self::StructuralRead { version, root, path, scalar_type } => Self::StructuralRead {
                        version: *version,
                        root: *root,
                        path: path.iter().map(|segment| match segment {
                            ScalarReadProjection::Index(_) => ScalarReadProjection::Index(take_operand(copies)),
                            ScalarReadProjection::Extent => ScalarReadProjection::Extent,
                            ScalarReadProjection::Alignment => ScalarReadProjection::Alignment,
                            ScalarReadProjection::Referent => ScalarReadProjection::Referent,
                            ScalarReadProjection::Static(selector) => ScalarReadProjection::Static(*selector),
                        }).collect(),
                        scalar_type: *scalar_type,
                    },
                }
            }
        }
        variants! {
            Application { application, scalar_type; },
            Value { id, scalar_type; },
            BooleanField { version, root, path, width; },
            IntegerField { version, root, path, scalar_type; },
            IeeeFloatField { version, root, path, format; },
            ViewExtent { root, path, scalar_type; },
            Integer { scalar_type, value; },
            WideInteger { scalar_type, value; },
            ByteSequencePredicate { predicate, root, path; },
            BooleanNot { ; operand },
            BooleanEqual { ; left, right },
            IntegerEqual { scalar_type; left, right },
            IntegerLessThan { scalar_type; left, right },
            IntegerLessOrEqual { scalar_type; left, right },
            IntegerBitwiseAnd { scalar_type; left, right },
            IntegerBitwiseNot { scalar_type; operand },
            IeeeFloatBits { format; operand },
            IntegerWiden { source_type, target_type; operand },
            IntegerExactCast { source_type, target_type; operand },
            IntegerBitwiseOr { scalar_type; left, right },
            IntegerBitwiseXor { scalar_type; left, right },
            WrappingIntegerShiftLeft { value_type, count_type; value, count },
            WrappingIntegerShiftRight { value_type, count_type; value, count },
            ExactIntegerShiftLeft { value_type, count_type; value, count },
            ExactIntegerShiftRight { value_type, count_type; value, count },
            ExactIntegerAdd { scalar_type; left, right },
            ExactIntegerSubtract { scalar_type; left, right },
            ExactIntegerMultiply { scalar_type; left, right },
            ExactIntegerDivide { scalar_type; left, right },
            ExactIntegerRemainder { scalar_type; left, right },
            WrappingIntegerDivide { scalar_type; left, right },
            WrappingIntegerRemainder { scalar_type; left, right },
            SaturatingIntegerDivide { scalar_type; left, right },
            SaturatingIntegerRemainder { scalar_type; left, right },
            WrappingIntegerAdd { scalar_type; left, right },
            SaturatingIntegerAdd { scalar_type; left, right },
            WrappingIntegerSubtract { scalar_type; left, right },
            SaturatingIntegerSubtract { scalar_type; left, right },
            WrappingIntegerMultiply { scalar_type; left, right },
            SaturatingIntegerMultiply { scalar_type; left, right },
        }
    }
}

#[cfg(test)]
mod tests;
