// Keep proposition and integer traversal iterative. Scalar terms share the
// bounded fast path used by direct scalar renaming.

use super::{IntegerMathTerm, Proposition, ScalarTerm, ValueId};

const INLINE_REMAP_DEPTH: u8 = 32;

enum Pending<'a> {
    Proposition(&'a mut Proposition),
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

impl Proposition {
    /// Consume the input so a failed equation rebuild cannot expose a
    /// partially renamed predicate to a proof or a publication.
    pub fn remapped_value_ids(
        mut self,
        mut map: impl FnMut(ValueId) -> ValueId,
    ) -> Result<Self, &'static str> {
        let map = &mut map;
        let mut pending = Vec::new();
        let mut next = Some(Pending::Proposition(&mut self));
        while let Some(node) = next.take().or_else(|| pending.pop()) {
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
                        *clause = clause.map_float_sources::<&'static str>(|source| {
                            let mut source = source.clone();
                            remap_scalar_bounded(&mut source, INLINE_REMAP_DEPTH, map);
                            Ok(source)
                        })?;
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
                        next = Some(Pending::Proposition(inner.as_mut()));
                    }
                    Proposition::Universal { body, .. } => {
                        next = Some(Pending::Proposition(body.as_mut()));
                    }
                    Proposition::FloatIntegerConversion(clause) => {
                        remap_scalar_bounded(&mut clause.source, INLINE_REMAP_DEPTH, map);
                        remap_scalar_bounded(&mut clause.result, INLINE_REMAP_DEPTH, map);
                    }
                    Proposition::IeeeFloatIntegerExact { source, .. }
                    | Proposition::IntegerIeeeFloatExact { source, .. } => {
                        remap_scalar_bounded(source, INLINE_REMAP_DEPTH, map);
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
                        remap_scalar_bounded(left, INLINE_REMAP_DEPTH, map);
                        remap_scalar_bounded(right, INLINE_REMAP_DEPTH, map);
                    }
                    Proposition::IntegerMathEqual(left, right)
                    | Proposition::IntegerMathLessThan(left, right)
                    | Proposition::IntegerMathLessOrEqual(left, right) => {
                        pending.push(Pending::IntegerMath(right));
                        next = Some(Pending::IntegerMath(left));
                    }
                    Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                        pending.extend(parts.iter_mut().rev().map(Pending::Proposition));
                    }
                    Proposition::Implication {
                        premise,
                        conclusion,
                    } => {
                        pending.push(Pending::Proposition(conclusion));
                        next = Some(Pending::Proposition(premise));
                    }
                },
                Pending::IntegerMath(term) => match term {
                    IntegerMathTerm::Embed(term) => {
                        remap_scalar_bounded(term, INLINE_REMAP_DEPTH, map)
                    }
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
                        next = Some(Pending::IntegerMath(left.as_mut()));
                    }
                },
            }
        }
        Ok(self)
    }
}
