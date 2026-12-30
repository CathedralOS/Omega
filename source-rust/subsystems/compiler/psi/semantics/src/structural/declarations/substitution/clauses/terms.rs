// Support module for `clauses`: iterative scalar and mathematical term
// substitution, parameter-width alignment, and short-circuiting connectives.

use super::*;

/// One term of a clause under substitution.
pub fn substitute_clause_term<Error: From<&'static str>>(
    term: &ScalarTerm,
    bindings: &mut (impl ClauseBindings<Error = Error> + ?Sized),
) -> Result<ScalarTerm, Error> {
    bound_term(term, bindings, &[])
}

pub(super) fn bound_term<Error: From<&'static str>>(
    term: &ScalarTerm,
    bindings: &mut (impl ClauseBindings<Error = Error> + ?Sized),
    computation_names: &[(ScalarTerm, ScalarTerm)],
) -> Result<ScalarTerm, Error> {
    if !computation_names.is_empty()
        && let Ok(index) = computation_names.binary_search_by(|(source, _)| source.cmp(term))
    {
        return Ok(computation_names[index].1.clone());
    }
    match term {
        ScalarTerm::Value { id, scalar_type } => return bindings.value(*id, *scalar_type),
        ScalarTerm::IntegerField {
            version,
            root,
            path,
            scalar_type,
        } => {
            return bindings.field(*version, *root, path, ScalarType::Integer(*scalar_type));
        }
        ScalarTerm::BooleanField {
            version,
            root,
            path,
        } => {
            return bindings.field(
                *version,
                *root,
                path,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            );
        }
        ScalarTerm::IeeeFloatField {
            version,
            root,
            path,
            format,
        } => return bindings.field(*version, *root, path, ScalarType::IeeeFloat(*format)),
        ScalarTerm::ViewExtent {
            root,
            path,
            scalar_type,
        } => return bindings.extent(*root, path, *scalar_type),
        ScalarTerm::ByteSequencePredicate {
            predicate,
            root,
            path,
        } => return bindings.byte_predicate(*predicate, *root, path),
        ScalarTerm::DeclarationApplication { arguments, .. } if arguments.is_empty() => {
            return Ok(term.clone());
        }
        ScalarTerm::Application {
            application,
            scalar_type,
        } => return bindings.application(*application, *scalar_type),
        semantic_vocabulary::scalar_integer_literal!()
        | ScalarTerm::Boolean(_)
        | ScalarTerm::IeeeFloatLiteral(_) => return Ok(term.clone()),
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::StructuralRead { .. }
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
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::IeeeFloatBits { .. } => {}
    }
    // Use an explicit worklist instead of recursion so deeply nested clause
    // terms cannot overflow the stack, and move each operand out once.
    enum Pending {
        Visit(ScalarTerm),
        Complete(ScalarTerm, usize),
    }
    let mut pending = vec![Pending::Visit(term.clone())];
    let mut completed = Vec::new();
    while let Some(step) = pending.pop() {
        if !computation_names.is_empty()
            && let Pending::Visit(term) = &step
            && let Ok(index) = computation_names.binary_search_by(|(source, _)| source.cmp(term))
        {
            completed.push(computation_names[index].1.clone());
            continue;
        }
        let resolved = match step {
            Pending::Complete(mut term, count) => {
                if completed.len() < count {
                    return Err(Error::from("clause computation lost a resolved operand"));
                }
                for operand in term.operands_mut().into_iter().rev() {
                    *operand = completed
                        .pop()
                        .ok_or(Error::from("clause computation lost a resolved operand"))?;
                }
                align_computed_parameter_widths(&mut term);
                match &term {
                    ScalarTerm::StructuralRead {
                        root,
                        path,
                        scalar_type,
                    } => bindings.structural_read(*root, path, *scalar_type)?,
                    ScalarTerm::DeclarationApplication { .. } => term,
                    _ => bindings.computed(term)?,
                }
            }
            Pending::Visit(term) => match &term {
                ScalarTerm::Value { id, scalar_type } => bindings.value(*id, *scalar_type)?,
                ScalarTerm::IntegerField {
                    version,
                    root,
                    path,
                    scalar_type,
                } => bindings.field(*version, *root, path, ScalarType::Integer(*scalar_type))?,
                ScalarTerm::BooleanField {
                    version,
                    root,
                    path,
                } => bindings.field(
                    *version,
                    *root,
                    path,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                )?,
                ScalarTerm::IeeeFloatField {
                    version,
                    root,
                    path,
                    format,
                } => bindings.field(*version, *root, path, ScalarType::IeeeFloat(*format))?,
                ScalarTerm::ViewExtent {
                    root,
                    path,
                    scalar_type,
                } => bindings.extent(*root, path, *scalar_type)?,
                ScalarTerm::ByteSequencePredicate {
                    predicate,
                    root,
                    path,
                } => bindings.byte_predicate(*predicate, *root, path)?,
                ScalarTerm::DeclarationApplication { arguments, .. } if arguments.is_empty() => {
                    term
                }
                ScalarTerm::Application {
                    application,
                    scalar_type,
                } => bindings.application(*application, *scalar_type)?,
                semantic_vocabulary::scalar_integer_literal!()
                | ScalarTerm::Boolean(_)
                | ScalarTerm::IeeeFloatLiteral(_) => term,
                _ => {
                    let mut term = term;
                    let first = pending.len();
                    let storage = matches!(term, ScalarTerm::StructuralRead { .. });
                    let operands = term.operands_mut();
                    let count = operands.len();
                    if count == 0 && !storage {
                        return Err(Error::from("clause term outside the scalar subset"));
                    }
                    pending.push(Pending::Complete(ScalarTerm::Boolean(false), count));
                    // Move each operand once. Every temporary is replaced
                    // before its parent reaches bindings; an error discards
                    // the unfinished tree.
                    for operand in operands.into_iter().rev() {
                        pending.push(Pending::Visit(std::mem::replace(
                            operand,
                            ScalarTerm::Boolean(false),
                        )));
                    }
                    pending[first] = Pending::Complete(term, count);
                    continue;
                }
            },
        };
        completed.push(resolved);
    }
    if completed.len() != 1 {
        return Err(Error::from("clause substitution did not produce one term"));
    }
    completed
        .pop()
        .ok_or(Error::from("clause substitution did not produce one term"))
}

/// One mathematical-integer term of a clause under substitution. An embedded
/// name is replaced by what `bindings` says it stands for, embedded again:
/// the value keeps its carrier, and a literal actual is the mathematical
/// integer it denotes (`IntegerMathTerm::embed`). The arithmetic around it is
/// over unbounded integers and is kept as written
/// (mathematical_values.md: "These terms denote unbounded mathematical
/// integers and cannot overflow").
pub(super) fn bound_mathematical<Error: From<&'static str>>(
    term: &IntegerMathTerm,
    bindings: &mut (impl ClauseBindings<Error = Error> + ?Sized),
    computation_names: &[(ScalarTerm, ScalarTerm)],
) -> Result<IntegerMathTerm, Error> {
    let embedded = |term: ScalarTerm| {
        IntegerMathTerm::embed(term)
            .ok_or(Error::from("clause embeds a term that is not an integer"))
    };
    match term {
        IntegerMathTerm::IntegerLiteral(_) => return Ok(term.clone()),
        IntegerMathTerm::MathValue { source_type, value } => {
            return embedded(bindings.value(*value, ScalarType::Integer(*source_type))?);
        }
        IntegerMathTerm::Embed(scalar) => {
            return embedded(bound_term(scalar, bindings, computation_names)?);
        }
        IntegerMathTerm::Add(..)
        | IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => {}
    }
    enum Pending {
        Visit(IntegerMathTerm),
        Complete(IntegerMathTerm, usize),
    }
    let mut pending = vec![Pending::Visit(term.clone())];
    let mut completed = Vec::new();
    while let Some(step) = pending.pop() {
        let resolved = match step {
            Pending::Complete(mut term, count) => {
                if completed.len() < count {
                    return Err(Error::from("mathematical clause lost a resolved operand"));
                }
                for operand in term.operands_mut().into_iter().rev() {
                    *operand = completed
                        .pop()
                        .ok_or(Error::from("mathematical clause lost a resolved operand"))?;
                }
                bindings.computed_integer_math(term)?
            }
            Pending::Visit(term) => match term {
                IntegerMathTerm::IntegerLiteral(_) => term,
                IntegerMathTerm::MathValue { source_type, value } => {
                    embedded(bindings.value(value, ScalarType::Integer(source_type))?)?
                }
                IntegerMathTerm::Embed(ref scalar) => {
                    embedded(bound_term(scalar, bindings, computation_names)?)?
                }
                mut term => {
                    // Clone the tree once, then move every owned operand once.
                    // Re-cloning each mathematical subtree grows with depth.
                    let first = pending.len();
                    let operands = term.operands_mut();
                    let count = operands.len();
                    pending.push(Pending::Complete(
                        IntegerMathTerm::literal(semantic_vocabulary::IntegerValue::Unsigned(0)),
                        count,
                    ));
                    for operand in operands.into_iter().rev() {
                        pending.push(Pending::Visit(std::mem::replace(
                            operand,
                            IntegerMathTerm::literal(semantic_vocabulary::IntegerValue::Unsigned(
                                0,
                            )),
                        )));
                    }
                    pending[first] = Pending::Complete(term, count);
                    continue;
                }
            },
        };
        completed.push(resolved);
    }
    if completed.len() != 1 {
        return Err(Error::from("mathematical clause did not produce one term"));
    }
    completed
        .pop()
        .ok_or(Error::from("mathematical clause did not produce one term"))
}

/// When two Boolean predicates agree, either both are true or both are
/// false. After the reader has bound each case test to its observation,
/// that proposition is the equality of the two observed Booleans.
pub(super) fn equal_observations(alternatives: &[Proposition]) -> Option<Proposition> {
    let [
        Proposition::Conjunction(first),
        Proposition::Conjunction(second),
    ] = alternatives
    else {
        return None;
    };
    fn positive_term(proposition: &Proposition) -> Option<&ScalarTerm> {
        let Proposition::Equal(left, right) = proposition else {
            return None;
        };
        match (left, right) {
            (value, ScalarTerm::Boolean(true)) | (ScalarTerm::Boolean(true), value)
                if value.scalar_type()
                    == ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE) =>
            {
                Some(value)
            }
            _ => None,
        }
    }
    for (positive, negative) in [(first, second), (second, first)] {
        let ([left, right], [negative_left, negative_right]) =
            (positive.as_slice(), negative.as_slice())
        else {
            continue;
        };
        let negates = |negative: &Proposition, positive: &Proposition| {
            matches!(negative, Proposition::Implication { premise, conclusion }
                if premise.as_ref() == positive && conclusion.as_ref() == &Proposition::Falsehood)
        };
        if (negates(negative_left, left) && negates(negative_right, right))
            || (negates(negative_left, right) && negates(negative_right, left))
        {
            return Some(Proposition::Equal(
                positive_term(left)?.clone(),
                positive_term(right)?.clone(),
            ));
        }
    }
    None
}

/// A conjunction (`conjunction`) or disjunction under substitution. The
/// deciding constant is `Falsehood` for a conjunction and `Truth` for a
/// disjunction: one part equal to it decides the whole, and then a part
/// that could not be stated does not matter. The other constant is the
/// connective's unit and is dropped.
pub(super) fn connective<Error: From<&'static str>>(
    parts: &[Proposition],
    bindings: &mut (impl ClauseBindings<Error = Error> + ?Sized),
    computation_names: &[(ScalarTerm, ScalarTerm)],
    conjunction: bool,
) -> Result<Proposition, Error> {
    let (deciding, unit) = if conjunction {
        (Proposition::Falsehood, Proposition::Truth)
    } else {
        (Proposition::Truth, Proposition::Falsehood)
    };
    if parts.is_empty() {
        return Ok(unit);
    }
    if bindings.requires_complete_terms() && bindings.connective_supplies_premises() {
        let mut formed: Vec<Option<Proposition>> = vec![None; parts.len()];
        let mut pending: Vec<usize> = (0..parts.len()).collect();
        let mut decided = false;
        let mut total_pushed = 0usize;
        while !pending.is_empty() {
            let mut next_pending = Vec::new();
            let mut progress = false;
            let mut first_error = None;
            for part_index in pending {
                match substitute_clause_with_computation_names(
                    &parts[part_index],
                    bindings,
                    computation_names,
                ) {
                    Ok(part) if part == deciding => {
                        progress = true;
                        decided = true;
                    }
                    Ok(part) if part == unit => {
                        progress = true;
                    }
                    Ok(part) => {
                        progress = true;
                        if conjunction {
                            total_pushed += bindings.push_implication_premise(&part);
                        } else {
                            let negated = negate_short_circuit_disjunct(&part);
                            total_pushed += bindings.push_implication_premise(&negated);
                        }
                        formed[part_index] = Some(part);
                    }
                    Err(unbound) => {
                        first_error = first_error.or(Some(unbound));
                        next_pending.push(part_index);
                    }
                }
            }
            if next_pending.is_empty() {
                break;
            }
            if !progress {
                bindings.pop_implication_premise(total_pushed);
                return Err(first_error.expect("non-empty pending implies error"));
            }
            pending = next_pending;
        }
        bindings.pop_implication_premise(total_pushed);
        if decided {
            return Ok(deciding);
        }
        let mut kept: Vec<Proposition> = formed.into_iter().flatten().collect();
        return Ok(match kept.len() {
            0 => unit,
            1 => kept.remove(0),
            _ if conjunction => Proposition::Conjunction(kept),
            _ if let Some(equal) = equal_observations(&kept) => equal,
            _ => Proposition::Disjunction(kept),
        });
    }
    let mut kept = Vec::with_capacity(parts.len());
    let mut unstated = None;
    let mut decided = false;
    for part in parts {
        match substitute_clause_with_computation_names(part, bindings, computation_names) {
            Ok(part) if part == deciding => {
                if !bindings.requires_complete_terms() {
                    return Ok(deciding);
                }
                decided = true;
            }
            Ok(part) if part == unit => {}
            Ok(part) => kept.push(part),
            Err(unbound) => unstated = unstated.or(Some(unbound)),
        }
    }
    if let Some(unbound) = unstated {
        return Err(unbound);
    }
    if decided {
        return Ok(deciding);
    }
    Ok(match kept.len() {
        0 => unit,
        1 => kept.remove(0),
        _ if conjunction => Proposition::Conjunction(kept),
        _ if let Some(equal) = equal_observations(&kept) => equal,
        _ => Proposition::Disjunction(kept),
    })
}

fn negate_short_circuit_disjunct(proposition: &Proposition) -> Proposition {
    match proposition {
        Proposition::LessThan(left, right) => Proposition::LessOrEqual(right.clone(), left.clone()),
        Proposition::LessOrEqual(left, right) => Proposition::LessThan(right.clone(), left.clone()),
        Proposition::IntegerMathLessThan(left, right) => {
            Proposition::IntegerMathLessOrEqual(right.clone(), left.clone())
        }
        Proposition::IntegerMathLessOrEqual(left, right) => {
            Proposition::IntegerMathLessThan(right.clone(), left.clone())
        }
        Proposition::Equal(left, ScalarTerm::Boolean(value)) => {
            Proposition::Equal(left.clone(), ScalarTerm::Boolean(!value))
        }
        Proposition::Equal(ScalarTerm::Boolean(value), right) => {
            Proposition::Equal(ScalarTerm::Boolean(!value), right.clone())
        }
        other => Proposition::Implication {
            premise: Box::new(other.clone()),
            conclusion: Box::new(Proposition::Falsehood),
        },
    }
}

fn align_parameter_width(declared: &mut semantic_vocabulary::IntegerType, resolved: ScalarType) {
    if matches!(
        declared.width(),
        Some(semantic_vocabulary::IntegerWidth::Parameter(_))
    ) && let ScalarType::Integer(actual) = resolved
        && actual.sign() == declared.sign()
        && actual.width().is_some()
    {
        *declared = actual;
    }
}

fn align_computed_parameter_widths(term: &mut ScalarTerm) {
    match term {
        ScalarTerm::IntegerBitwiseNot {
            scalar_type,
            operand,
        } => align_parameter_width(scalar_type, operand.scalar_type()),
        ScalarTerm::IntegerBitwiseAnd {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::IntegerBitwiseOr {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::IntegerBitwiseXor {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::ExactIntegerMultiply {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::ExactIntegerDivide {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerAdd {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerAdd {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerSubtract {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerSubtract {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerMultiply {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerMultiply {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerDivide {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerRemainder {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerDivide {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerRemainder {
            scalar_type,
            left,
            right,
        } => {
            if left.scalar_type() == right.scalar_type() {
                align_parameter_width(scalar_type, left.scalar_type());
            }
        }
        ScalarTerm::WrappingIntegerShiftLeft {
            value_type,
            count_type,
            value,
            count,
        }
        | ScalarTerm::WrappingIntegerShiftRight {
            value_type,
            count_type,
            value,
            count,
        }
        | ScalarTerm::ExactIntegerShiftLeft {
            value_type,
            count_type,
            value,
            count,
        }
        | ScalarTerm::ExactIntegerShiftRight {
            value_type,
            count_type,
            value,
            count,
        } => {
            align_parameter_width(value_type, value.scalar_type());
            align_parameter_width(count_type, count.scalar_type());
        }
        ScalarTerm::IntegerWiden {
            source_type,
            operand,
            ..
        }
        | ScalarTerm::IntegerExactCast {
            source_type,
            operand,
            ..
        } => {
            align_parameter_width(source_type, operand.scalar_type());
        }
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
        | ScalarTerm::Integer { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => {}
    }
}
