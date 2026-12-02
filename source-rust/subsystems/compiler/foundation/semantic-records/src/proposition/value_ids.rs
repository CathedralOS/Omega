use super::{IntegerMathTerm, Proposition, ScalarTerm};
use crate::ValueId;

mod remap;

enum Pending<'a> {
    Proposition(&'a Proposition),
    Propositions(std::slice::Iter<'a, Proposition>),
    Scalar(&'a ScalarTerm),
    IntegerMath(&'a IntegerMathTerm),
}

impl Proposition {
    pub fn visit_value_ids(&self, mut visit: impl FnMut(ValueId)) -> bool {
        walk(
            Pending::Proposition(self),
            |value| {
                visit(value);
                false
            },
            || true,
            |_| false,
            |_| false,
        )
        .1
    }

    pub fn visit_value_ids_bounded(
        &self,
        remaining: &mut usize,
        mut visit: impl FnMut(ValueId),
    ) -> Option<bool> {
        let mut exhausted = false;
        let result = walk(
            Pending::Proposition(self),
            |value| {
                visit(value);
                false
            },
            || {
                if let Some(rest) = remaining.checked_sub(1) {
                    *remaining = rest;
                    true
                } else {
                    exhausted = true;
                    false
                }
            },
            |_| false,
            |_| false,
        );
        (!exhausted).then_some(result.1)
    }

    pub fn any_value_id(&self, predicate: impl FnMut(ValueId) -> bool) -> bool {
        walk(
            Pending::Proposition(self),
            predicate,
            || true,
            |_| false,
            |_| false,
        )
        .0
    }

    /// Visit every scalar computation, including terms embedded in
    /// mathematical comparisons. A term's operands follow it in authored
    /// occurrence order; no nesting depth silently drops a computation.
    pub fn visit_scalar_terms(&self, mut visit: impl FnMut(&ScalarTerm)) {
        walk(
            Pending::Proposition(self),
            |_| false,
            || true,
            |term| {
                visit(term);
                false
            },
            |_| false,
        );
    }

    /// Visit every mathematical integer term in the proposition in authored
    /// occurrence order.
    pub fn visit_integer_math_terms(&self, mut visit: impl FnMut(&IntegerMathTerm)) {
        walk(
            Pending::Proposition(self),
            |_| false,
            || true,
            |_| false,
            |term| {
                visit(term);
                false
            },
        );
    }
}

impl ScalarTerm {
    /// Visit this computation and its operands using the same traversal
    /// that reads scalar terms inside a proposition.
    pub fn visit_terms(&self, mut visit: impl FnMut(&ScalarTerm)) {
        walk(
            Pending::Scalar(self),
            |_| false,
            || true,
            |term| {
                visit(term);
                false
            },
            |_| false,
        );
    }
}

fn walk(
    start: Pending<'_>,
    mut visit: impl FnMut(ValueId) -> bool,
    mut step: impl FnMut() -> bool,
    mut scalar: impl FnMut(&ScalarTerm) -> bool,
    mut math: impl FnMut(&IntegerMathTerm) -> bool,
) -> (bool, bool) {
    let mut complete = true;
    let mut pending = vec![start];
    // One operand buffer serves the whole walk; the stack pops the
    // operands in declaration order.
    let mut scalar_operands = Vec::new();
    let mut math_operands = Vec::new();
    while let Some(node) = pending.pop() {
        if !matches!(node, Pending::Propositions(_)) && !step() {
            return (false, false);
        }
        match node {
            Pending::Propositions(mut parts) => {
                if let Some(part) = parts.next() {
                    pending.push(Pending::Propositions(parts));
                    pending.push(Pending::Proposition(part));
                }
            }
            Pending::Proposition(proposition) => match proposition {
                Proposition::Truth | Proposition::Falsehood => {}
                Proposition::Atom(_)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::ContentConservation(_) => complete = false,
                Proposition::DeclarationIdentity(clause) => {
                    for source in clause.float_sources().rev() {
                        pending.push(Pending::Scalar(source));
                    }
                    for value in clause.values.iter().rev() {
                        match &value.operand {
                            crate::ClauseOperand::Scalar(source) => {
                                pending.push(Pending::Scalar(source))
                            }
                            crate::ClauseOperand::Input(_) | crate::ClauseOperand::Formal(_) => {
                                complete = false
                            }
                            crate::ClauseOperand::Application { .. }
                            | crate::ClauseOperand::MathematicalApplication { .. }
                            | crate::ClauseOperand::FloatMeaning(_) => {}
                        }
                    }
                }
                Proposition::IsMere(inner)
                | Proposition::Squash(inner)
                | Proposition::Boxed(inner) => pending.push(Pending::Proposition(inner)),
                Proposition::Universal { body, .. } => pending.push(Pending::Proposition(body)),
                Proposition::FloatIntegerConversion(clause) => {
                    pending.push(Pending::Scalar(&clause.result));
                    pending.push(Pending::Scalar(&clause.source));
                }
                Proposition::IeeeFloatIntegerExact { source, .. }
                | Proposition::IntegerIeeeFloatExact { source, .. } => {
                    pending.push(Pending::Scalar(source))
                }
                crate::scalar_comparison_operands!(left, right)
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
                crate::integer_math_comparison_operands!(left, right) => {
                    pending.push(Pending::IntegerMath(right));
                    pending.push(Pending::IntegerMath(left));
                }
                Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                    pending.push(Pending::Propositions(parts.iter()));
                }
                Proposition::Implication {
                    premise,
                    conclusion,
                } => {
                    pending.push(Pending::Proposition(conclusion));
                    pending.push(Pending::Proposition(premise));
                }
            },
            Pending::IntegerMath(term) => {
                if math(term) {
                    return (true, complete);
                }
                match term {
                    IntegerMathTerm::Embed(term) => pending.push(Pending::Scalar(term)),
                    IntegerMathTerm::IntegerLiteral(_) => {}
                    IntegerMathTerm::MathValue { value, source_type } => {
                        if scalar(&ScalarTerm::value(
                            *value,
                            crate::ScalarType::Integer(*source_type),
                        )) || visit(*value)
                        {
                            return (true, complete);
                        }
                    }
                    term => {
                        term.append_operands(&mut math_operands);
                        pending.extend(math_operands.drain(..).rev().map(Pending::IntegerMath));
                    }
                }
            }
            Pending::Scalar(term) => {
                if scalar(term) {
                    return (true, complete);
                }
                match term {
                    ScalarTerm::Value { id, .. } => {
                        if visit(*id) {
                            return (true, complete);
                        }
                    }
                    ScalarTerm::StructuralRead { .. } => {
                        complete = false;
                        term.append_operands(&mut scalar_operands);
                        pending.extend(scalar_operands.drain(..).rev().map(Pending::Scalar));
                    }
                    crate::scalar_term_predicate_quint_pattern!(..) => complete = false,
                    ScalarTerm::Boolean(_)
                    | crate::scalar_integer_literal!()
                    | ScalarTerm::IeeeFloatLiteral(_) => {}
                    _ => {
                        term.append_operands(&mut scalar_operands);
                        pending.extend(scalar_operands.drain(..).rev().map(Pending::Scalar));
                    }
                }
            }
        }
    }
    (false, complete)
}

#[cfg(test)]
mod tests;
