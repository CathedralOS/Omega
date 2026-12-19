// Shared advisory extractor that pulls literal unsigned upper bounds from published `requires` clauses for `analysis` and `complexity`.
use semantic_vocabulary::{IntegerValue, Proposition, ScalarTerm, ValueId};

fn unsigned_literal(term: &ScalarTerm) -> Option<u64> {
    match term {
        ScalarTerm::Integer {
            value: IntegerValue::Unsigned(amount),
            ..
        } => u64::try_from(*amount).ok(),
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => None,
    }
}

// We walk nested conjunctions iteratively with an explicit worklist so deeply nested
// clauses cannot blow the stack and callers can meter each slice via `pay_steps`. Only
// unconditional conjuncts count: an implication or one branch of a disjunction never
// establishes a global maximum. For `subject < upper`, `checked_sub(1)` turns `< 0` on
// unsigned into `None` rather than wrapping to `u64::MAX`.
pub(crate) fn literal_scalar_upper_bound_with<Error>(
    clauses: &[Proposition],
    subject_id: ValueId,
    mut pay_steps: impl FnMut(usize) -> Result<(), Error>,
) -> Result<Option<u64>, Error> {
    let mut pending = vec![clauses];
    let mut upper_bound = None;
    while let Some(group) = pending.pop() {
        pay_steps(group.len())?;
        for clause in group {
            let limit = match clause {
                Proposition::Conjunction(parts) => {
                    pending.push(parts);
                    continue;
                }
                Proposition::LessOrEqual(ScalarTerm::Value { id: subject, .. }, upper)
                | Proposition::Equal(ScalarTerm::Value { id: subject, .. }, upper)
                | Proposition::Equal(upper, ScalarTerm::Value { id: subject, .. })
                    if *subject == subject_id =>
                {
                    unsigned_literal(upper)
                }
                Proposition::LessThan(ScalarTerm::Value { id: subject, .. }, upper)
                    if *subject == subject_id =>
                {
                    unsigned_literal(upper).and_then(|value| value.checked_sub(1))
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => None,
            };
            upper_bound = upper_bound.into_iter().chain(limit).min();
        }
    }
    Ok(upper_bound)
}

#[cfg(any(feature = "analysis", test))]
pub(crate) fn literal_scalar_upper_bound(
    clauses: &[Proposition],
    subject_id: ValueId,
) -> Option<u64> {
    match literal_scalar_upper_bound_with::<std::convert::Infallible>(clauses, subject_id, |_| {
        Ok(())
    }) {
        Ok(bound) => bound,
        Err(never) => match never {},
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};

    fn unsigned_sixty_four() -> IntegerType {
        IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type")
    }

    fn value_term(raw: u64) -> ScalarTerm {
        ScalarTerm::Value {
            id: ValueId::new(raw).expect("nonzero value id"),
            scalar_type: ScalarType::Integer(unsigned_sixty_four()),
        }
    }

    fn literal_term(amount: u128) -> ScalarTerm {
        ScalarTerm::Integer {
            scalar_type: unsigned_sixty_four(),
            value: IntegerValue::Unsigned(amount),
        }
    }

    #[test]
    fn extracts_minimum_bound_across_conjunction_equal_less_than_and_less_or_equal() {
        let subject = ValueId::new(1).expect("subject id");
        let other = ValueId::new(2).expect("other id");
        let clauses = vec![
            Proposition::LessOrEqual(value_term(1), literal_term(100)),
            Proposition::Conjunction(vec![
                Proposition::LessThan(value_term(1), literal_term(40)),
                Proposition::Conjunction(vec![
                    Proposition::Equal(literal_term(25), value_term(1)),
                    Proposition::Equal(value_term(1), literal_term(32)),
                    Proposition::LessOrEqual(value_term(2), literal_term(4)),
                ]),
            ]),
        ];
        assert_eq!(literal_scalar_upper_bound(&clauses, subject), Some(25));
        assert_eq!(literal_scalar_upper_bound(&clauses, other), Some(4));
    }

    #[test]
    fn less_than_zero_and_conditional_clauses_yield_no_upper_bound() {
        let subject = ValueId::new(1).expect("subject id");
        let clauses = vec![
            Proposition::LessThan(value_term(1), literal_term(0)),
            Proposition::Disjunction(vec![
                Proposition::LessOrEqual(value_term(1), literal_term(8)),
                Proposition::LessOrEqual(value_term(1), literal_term(16)),
            ]),
            Proposition::Implication {
                premise: Box::new(Proposition::Truth),
                conclusion: Box::new(Proposition::Equal(value_term(1), literal_term(5))),
            },
        ];
        assert_eq!(literal_scalar_upper_bound(&clauses, subject), None);
    }

    #[test]
    fn step_accounting_propagates_budget_exhaustion() {
        let subject = ValueId::new(1).expect("subject id");
        let clauses = vec![
            Proposition::LessOrEqual(value_term(1), literal_term(10)),
            Proposition::Conjunction(vec![
                Proposition::LessThan(value_term(1), literal_term(8)),
                Proposition::Equal(value_term(1), literal_term(6)),
            ]),
        ];
        let mut remaining_steps: usize = 2;
        let result = literal_scalar_upper_bound_with(&clauses, subject, |steps| {
            remaining_steps = remaining_steps.checked_sub(steps).ok_or("exhausted")?;
            Ok(())
        });
        assert_eq!(result, Err("exhausted"));
    }
}
