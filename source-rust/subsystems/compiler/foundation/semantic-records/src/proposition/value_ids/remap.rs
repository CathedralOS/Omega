// In-place `ValueId` remapping for `ScalarTerm` and `Proposition`, using the
// same 32-frame stack-bounded fast path and iterative fallback as `value_ids.rs`.

use super::{IntegerMathTerm, Proposition, ScalarTerm, ValueId};

const INLINE_REMAP_DEPTH: u8 = 32;

enum Pending<'a> {
    Proposition(&'a mut Proposition),
    Scalar(&'a mut ScalarTerm),
    IntegerMath(&'a mut IntegerMathTerm),
}

fn push_scalar_children_mut<'a>(term: &'a mut ScalarTerm, pending: &mut Vec<&'a mut ScalarTerm>) {
    match term {
        crate::scalar_term_unary_operand!(operand) => pending.push(operand.as_mut()),
        crate::scalar_term_binary_operands!(left, right) => {
            pending.push(right.as_mut());
            pending.push(left.as_mut());
        }
        ScalarTerm::DeclarationApplication { arguments, .. } => {
            pending.extend(arguments.iter_mut().rev());
        }
        ScalarTerm::StructuralRead { path, .. } => {
            for segment in path.iter_mut().rev() {
                if let crate::ScalarReadProjection::Index(index) = segment {
                    pending.push(index.as_mut());
                }
            }
        }
        crate::scalar_term_leaf_pattern!() => {}
    }
}

#[cold]
fn remap_scalar_iterative(term: &mut ScalarTerm, map: &mut impl FnMut(ValueId) -> ValueId) {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        if let ScalarTerm::Value { id, .. } = term {
            *id = map(*id);
        } else {
            push_scalar_children_mut(term, &mut pending);
        }
    }
}

fn remap_scalar_bounded(
    term: &mut ScalarTerm,
    depth: u8,
    map: &mut impl FnMut(ValueId) -> ValueId,
) {
    if depth == 0 {
        remap_scalar_iterative(term, map);
        return;
    }
    let next_depth = depth - 1;
    match term {
        ScalarTerm::Value { id, .. } => *id = map(*id),
        crate::scalar_term_unary_operand!(operand) => {
            remap_scalar_bounded(operand, next_depth, map);
        }
        crate::scalar_term_binary_operands!(left, right) => {
            remap_scalar_bounded(left, next_depth, map);
            remap_scalar_bounded(right, next_depth, map);
        }
        ScalarTerm::DeclarationApplication { arguments, .. } => {
            for argument in arguments {
                remap_scalar_bounded(argument, next_depth, map);
            }
        }
        ScalarTerm::StructuralRead { path, .. } => {
            for segment in path {
                if let crate::ScalarReadProjection::Index(index) = segment {
                    remap_scalar_bounded(index, next_depth, map);
                }
            }
        }
        crate::scalar_term_non_value_leaf_pattern!() => {}
    }
}

impl ScalarTerm {
    #[inline]
    pub fn remap_value_ids(&mut self, mut map: impl FnMut(ValueId) -> ValueId) {
        remap_scalar_bounded(self, INLINE_REMAP_DEPTH, &mut map);
    }
}

fn remap_integer_math_bounded(
    term: &mut IntegerMathTerm,
    depth: u8,
    map: &mut impl FnMut(ValueId) -> ValueId,
) {
    if depth == 0 {
        remap_proposition_iterative(Pending::IntegerMath(term), map);
        return;
    }
    let next_depth = depth - 1;
    match term {
        IntegerMathTerm::IntegerLiteral(_) => {}
        IntegerMathTerm::MathValue { value, .. } => *value = map(*value),
        IntegerMathTerm::Embed(scalar) => remap_scalar_bounded(scalar, next_depth, map),
        IntegerMathTerm::Add(left, right)
        | IntegerMathTerm::Subtract(left, right)
        | IntegerMathTerm::Multiply(left, right)
        | IntegerMathTerm::Quotient(left, right)
        | IntegerMathTerm::Remainder(left, right)
        | IntegerMathTerm::ShiftLeft {
            value: left,
            count: right,
        } => {
            remap_integer_math_bounded(left, next_depth, map);
            remap_integer_math_bounded(right, next_depth, map);
        }
    }
}

#[cold]
fn remap_proposition_iterative(start: Pending<'_>, map: &mut impl FnMut(ValueId) -> ValueId) {
    let mut pending = vec![start];
    while let Some(node) = pending.pop() {
        match node {
            Pending::Proposition(proposition) => match proposition {
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::ContentConservation(_) => {}
                // Renaming can make two float rows equal, so a
                // FloatMeaning Identity is interned again.
                Proposition::DeclarationIdentity(clause) if clause.is_float_meaning() => {
                    *clause = clause.map_float_sources_or_invalid(|source| {
                        let mut source = source.clone();
                        remap_scalar_bounded(&mut source, INLINE_REMAP_DEPTH, map);
                        source
                    });
                }
                Proposition::DeclarationIdentity(clause) => {
                    for value in &mut clause.values {
                        for source in value.operand.scalar_inputs_mut() {
                            remap_scalar_bounded(source, INLINE_REMAP_DEPTH, map);
                        }
                    }
                }
                Proposition::IsMere(inner)
                | Proposition::Squash(inner)
                | Proposition::Boxed(inner) => {
                    pending.push(Pending::Proposition(inner.as_mut()));
                }
                Proposition::Universal { body, .. } => {
                    pending.push(Pending::Proposition(body.as_mut()));
                }
                Proposition::FloatIntegerConversion(clause) => {
                    pending.push(Pending::Scalar(&mut clause.result));
                    pending.push(Pending::Scalar(&mut clause.source));
                }
                Proposition::IeeeFloatIntegerExact { source, .. }
                | Proposition::IntegerIeeeFloatExact { source, .. } => {
                    pending.push(Pending::Scalar(source));
                }
                Proposition::ScalarIeeeFloatComparison {
                    kind, left, right, ..
                } => {
                    remap_scalar_bounded(left, INLINE_REMAP_DEPTH, map);
                    remap_scalar_bounded(right, INLINE_REMAP_DEPTH, map);
                    // :SymmetricFloatComparisonOrder
                    // Symmetric float comparisons (`Equal`, `NotEqual`) are
                    // stored in canonical `left <= right` order; remapping a
                    // `ValueId` can invert that order, so we re-sort here.
                    if kind.is_symmetric() && *left > *right {
                        std::mem::swap(left, right);
                    }
                }
                Proposition::Equal(left, right)
                | Proposition::LessThan(left, right)
                | Proposition::LessOrEqual(left, right)
                | Proposition::PortWritten {
                    port: left,
                    byte: right,
                }
                | Proposition::ModelSpecificWritten {
                    index: left,
                    value: right,
                } => {
                    pending.push(Pending::Scalar(right));
                    pending.push(Pending::Scalar(left));
                }
                Proposition::IntegerMathEqual(left, right)
                | Proposition::IntegerMathLessThan(left, right)
                | Proposition::IntegerMathLessOrEqual(left, right) => {
                    pending.push(Pending::IntegerMath(right));
                    pending.push(Pending::IntegerMath(left));
                }
                Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                    pending.extend(parts.iter_mut().rev().map(Pending::Proposition));
                }
                Proposition::Implication {
                    premise,
                    conclusion,
                } => {
                    pending.push(Pending::Proposition(conclusion));
                    pending.push(Pending::Proposition(premise));
                }
            },
            Pending::IntegerMath(term) => match term {
                IntegerMathTerm::Embed(term) => pending.push(Pending::Scalar(term)),
                IntegerMathTerm::IntegerLiteral(_) => {}
                IntegerMathTerm::MathValue { value, .. } => *value = map(*value),
                IntegerMathTerm::Add(left, right)
                | IntegerMathTerm::Subtract(left, right)
                | IntegerMathTerm::Multiply(left, right)
                | IntegerMathTerm::Quotient(left, right)
                | IntegerMathTerm::Remainder(left, right)
                | IntegerMathTerm::ShiftLeft {
                    value: left,
                    count: right,
                } => {
                    pending.push(Pending::IntegerMath(right.as_mut()));
                    pending.push(Pending::IntegerMath(left.as_mut()));
                }
            },
            Pending::Scalar(term) => remap_scalar_bounded(term, INLINE_REMAP_DEPTH, map),
        }
    }
}

fn remap_proposition_bounded(
    proposition: &mut Proposition,
    depth: u8,
    map: &mut impl FnMut(ValueId) -> ValueId,
) {
    if depth == 0 {
        remap_proposition_iterative(Pending::Proposition(proposition), map);
        return;
    }
    let next_depth = depth - 1;
    match proposition {
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::ContentConservation(_) => {}
        Proposition::DeclarationIdentity(clause) if clause.is_float_meaning() => {
            *clause = clause.map_float_sources_or_invalid(|source| {
                let mut source = source.clone();
                remap_scalar_bounded(&mut source, next_depth, map);
                source
            });
        }
        Proposition::DeclarationIdentity(clause) => {
            for value in &mut clause.values {
                for source in value.operand.scalar_inputs_mut() {
                    remap_scalar_bounded(source, next_depth, map);
                }
            }
        }
        Proposition::IsMere(inner)
        | Proposition::Squash(inner)
        | Proposition::Boxed(inner)
        | Proposition::Universal { body: inner, .. } => {
            remap_proposition_bounded(inner, next_depth, map);
        }
        Proposition::FloatIntegerConversion(clause) => {
            remap_scalar_bounded(&mut clause.source, next_depth, map);
            remap_scalar_bounded(&mut clause.result, next_depth, map);
        }
        Proposition::IeeeFloatIntegerExact { source, .. }
        | Proposition::IntegerIeeeFloatExact { source, .. } => {
            remap_scalar_bounded(source, next_depth, map);
        }
        Proposition::ScalarIeeeFloatComparison {
            kind, left, right, ..
        } => {
            remap_scalar_bounded(left, next_depth, map);
            remap_scalar_bounded(right, next_depth, map);
            // :SymmetricFloatComparisonOrder
            if kind.is_symmetric() && *left > *right {
                std::mem::swap(left, right);
            }
        }
        Proposition::Equal(left, right)
        | Proposition::LessThan(left, right)
        | Proposition::LessOrEqual(left, right)
        | Proposition::PortWritten {
            port: left,
            byte: right,
        }
        | Proposition::ModelSpecificWritten {
            index: left,
            value: right,
        } => {
            remap_scalar_bounded(left, next_depth, map);
            remap_scalar_bounded(right, next_depth, map);
        }
        Proposition::IntegerMathEqual(left, right)
        | Proposition::IntegerMathLessThan(left, right)
        | Proposition::IntegerMathLessOrEqual(left, right) => {
            remap_integer_math_bounded(left, next_depth, map);
            remap_integer_math_bounded(right, next_depth, map);
        }
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
            for part in parts {
                remap_proposition_bounded(part, next_depth, map);
            }
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            remap_proposition_bounded(premise, next_depth, map);
            remap_proposition_bounded(conclusion, next_depth, map);
        }
    }
}

impl Proposition {
    #[inline]
    pub fn remap_value_ids(&mut self, mut map: impl FnMut(ValueId) -> ValueId) {
        remap_proposition_bounded(self, INLINE_REMAP_DEPTH, &mut map);
    }
}
