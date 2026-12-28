// Build-time crash-freedom admission for compiler-evaluation roots.
//
// Before the compiler evaluates a machine at build time, we verify that the
// root has an eligible evaluation declaration, resolves to a single emitted
// `TerminalMachine`, and has no crash route that can fire. We validate the
// crash summary's canonical ordering and size limits, check every guard
// proposition in the machine's entry `PropositionContext`, verify that all
// closed scalar and integer-math operands are well-formed (no division by zero,
// out-of-range exact shifts, negative math shifts, or overflowing closed
// arithmetic), and then evaluate each guard with `closed_predicates::closed_guard`.
// Only routes proved `Some(false)` pass; `Some(true)` and `None` both fail closed.
//
// We run operand-formation checks across the entire proposition tree before
// evaluating truth values so a short-circuiting `Falsehood` conjunct or
// implication premise can never conceal an undefined operand.

// This module judges only the already-published `contract.crash_routes` summary
// of the root machine against closed constant facts. It does not derive crash
// routes from block bodies, nor does it check service reach or termination
// (those live in `evaluation_scope`).

// Unit tests covering malformed summaries, undefined operands hidden under
// false conjuncts, float guards, and entry-context validation live in
// `evaluation_crashes/tests.rs`.

use crate::evaluation_scope::evaluation_declaration;
use closed_predicates::{ClosedIntegerEvaluator, check_predicate_evaluation_size};
use semantic_vocabulary::{
    IntegerMathTerm, IntegerValue, Proposition, PropositionContext, ScalarTerm, ScalarType,
};
use terminal_psi::{
    CrashRouteBucket, CrashRouteGuard, ProofCallableAssociation, ProofDeclarationId,
    TargetMachineCallable, TerminalModule,
};

/// Require one emitted body with an eligible evaluation declaration and no possible crash route.
pub fn require_crash_free_evaluation(
    module: &TerminalModule,
    root: ProofDeclarationId,
) -> Result<(), String> {
    let scope = &module.scalars.scalar_applications.proof_scope;
    let facts = evaluation_declaration(scope, root)?;
    let mut bodies = scope
        .callables
        .storage_slice()
        .iter()
        .filter_map(|association| match association {
            ProofCallableAssociation::Callable {
                declaration,
                callable,
            } if *declaration == root => Some(*callable),
            _ => None,
        });
    let Some(TargetMachineCallable::Machine(machine)) = bodies.next() else {
        return Err("compiler crash admission requires an exact emitted machine body".into());
    };
    if bodies.next().is_some() {
        return Err("compiler crash admission has competing emitted body associations".into());
    }
    let machine = module
        .machine(machine)
        .ok_or("compiler crash admission has no emitted root body")?;
    let context = machine.entry_proposition_context().map_err(|reason| {
        format!("compiler crash admission has an invalid entry context: {reason:?}")
    })?;
    exclude_failure_routes(&machine.contract.crash_routes, &context).map_err(|reason| {
        format!(
            "machine `{}` is not build-time admissible: {reason}; constant evaluation requires proof that no crash route can occur before execution",
            facts.name,
        )
    })
}

fn exclude_failure_routes(
    routes: &[CrashRouteBucket],
    context: &PropositionContext,
) -> Result<(), String> {
    if routes.is_empty() {
        return Ok(());
    }
    if routes.windows(2).any(|pair| pair[0].cause >= pair[1].cause)
        || routes.iter().any(|bucket| {
            bucket.alternatives.is_empty()
                || bucket
                    .alternatives
                    .windows(2)
                    .any(|pair| pair[0] >= pair[1])
                || (bucket.alternatives.len() > 1
                    && bucket
                        .alternatives
                        .binary_search(&CrashRouteGuard::Truth)
                        .is_ok())
        })
    {
        return Err("the checked crash summary is malformed".into());
    }
    check_predicate_evaluation_size(routes.iter().flat_map(|bucket| {
        bucket.alternatives.iter().filter_map(|guard| match guard {
            CrashRouteGuard::Truth => None,
            CrashRouteGuard::Predicate(predicate) => Some(predicate.proposition()),
        })
    }))
    .map_err(|reason| format!("the checked crash summary exceeds evaluation limits: {reason:?}"))?;
    let mut integers = None;
    for guard in routes.iter().flat_map(|bucket| &bucket.alternatives) {
        if let CrashRouteGuard::Predicate(predicate) = guard {
            context
                .validate(predicate.proposition())
                .map_err(|reason| format!("the checked crash guard is malformed: {reason:?}"))?;
            require_formed_operands(
                predicate.proposition(),
                integers.get_or_insert_with(ClosedIntegerEvaluator::default),
            )?;
        }
    }
    for bucket in routes {
        for guard in &bucket.alternatives {
            let possible = match guard {
                CrashRouteGuard::Truth => Some(true),
                CrashRouteGuard::Predicate(predicate) => closed_guard(
                    predicate.proposition(),
                    integers.get_or_insert_with(ClosedIntegerEvaluator::default),
                )?,
            };
            match possible {
                Some(false) => (),
                Some(true) => {
                    return Err(format!(
                        "the checked {:?} crash route can occur",
                        bucket.cause
                    ));
                }
                None => {
                    return Err(format!(
                        "the checked {:?} crash route cannot be proved impossible from the available invocation facts",
                        bucket.cause
                    ));
                }
            }
        }
    }
    Ok(())
}

fn require_formed_operands(
    proposition: &Proposition,
    integers: &mut ClosedIntegerEvaluator,
) -> Result<(), String> {
    match proposition {
        semantic_vocabulary::scalar_comparison_operands!(left, right) => {
            require_formed_scalar(left)?;
            require_formed_scalar(right)?;
        }
        semantic_vocabulary::integer_math_comparison_operands!(left, right) => {
            require_formed_integer_math(left, integers)?;
            require_formed_integer_math(right, integers)?;
        }
        Proposition::Conjunction(children) | Proposition::Disjunction(children) => {
            for child in children {
                require_formed_operands(child, integers)?;
            }
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            require_formed_operands(premise, integers)?;
            require_formed_operands(conclusion, integers)?;
        }
        _ => (),
    }
    Ok(())
}

fn require_formed_scalar(term: &ScalarTerm) -> Result<bool, String> {
    let mut closed = true;
    for operand in term.operands() {
        closed &= require_formed_scalar(operand)?;
    }
    match term {
        ScalarTerm::ExactIntegerDivide { right, .. }
        | ScalarTerm::ExactIntegerRemainder { right, .. }
        | ScalarTerm::WrappingIntegerDivide { right, .. }
        | ScalarTerm::WrappingIntegerRemainder { right, .. }
        | ScalarTerm::SaturatingIntegerDivide { right, .. }
        | ScalarTerm::SaturatingIntegerRemainder { right, .. }
            if matches!(
                right.integer_value(),
                Some((_, IntegerValue::Signed(0) | IntegerValue::Unsigned(0)))
            ) =>
        {
            return Err(
                "the checked crash guard contains an undefined zero-divisor operand".into(),
            );
        }
        ScalarTerm::ExactIntegerShiftLeft {
            value_type,
            count_type,
            count,
            ..
        }
        | ScalarTerm::ExactIntegerShiftRight {
            value_type,
            count_type,
            count,
            ..
        } => {
            if let Some((_, count)) = count.integer_value() {
                let minimum = value_type.minimum_big().ok_or(
                    "the checked crash guard exact-shift count requires a concrete integer width",
                )?;
                let count_big = semantic_vocabulary::IntegerType::big_from_compact(count);
                if value_type
                    .exact_shift_right_big(&minimum, *count_type, &count_big)
                    .is_none()
                {
                    return Err(
                        "the checked crash guard contains an undefined exact-shift count".into(),
                    );
                }
            }
        }
        _ => (),
    }
    match term {
        ScalarTerm::Integer { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::IeeeFloatLiteral(_) => Ok(true),
        ScalarTerm::Application { .. }
        | ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Value { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::ByteSequencePredicate { .. } => Ok(false),
        _ if !closed => Ok(false),
        _ => {
            let defined = match term.scalar_type() {
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE) => {
                    term.boolean_value().is_some()
                }
                ScalarType::Integer(_) => term.integer_value().is_some(),
                _ => false,
            };
            if !defined {
                return Err(
                    "the checked crash guard contains an undefined closed scalar operand".into(),
                );
            }
            Ok(true)
        }
    }
}

fn require_formed_integer_math(
    term: &IntegerMathTerm,
    integers: &mut ClosedIntegerEvaluator,
) -> Result<bool, String> {
    if let IntegerMathTerm::Embed(scalar) = term {
        return require_formed_scalar(scalar);
    }
    let mut closed = !matches!(term, IntegerMathTerm::MathValue { .. });
    for operand in term.operands() {
        closed &= require_formed_integer_math(operand, integers)?;
    }
    if let IntegerMathTerm::ShiftLeft { count, .. } = term
        && let Some(count) = integers
            .evaluate_closed(count)
            .map_err(|reason| format!("the checked crash guard could not be formed: {reason}"))?
        && count.is_negative()
    {
        return Err(
            "the checked crash guard contains an undefined negative mathematical shift".into(),
        );
    }
    if let IntegerMathTerm::Quotient(_, divisor) | IntegerMathTerm::Remainder(_, divisor) = term
        && let Some(divisor) = integers
            .evaluate_closed(divisor)
            .map_err(|reason| format!("the checked crash guard could not be formed: {reason}"))?
        && divisor.is_zero()
    {
        return Err(
            "the checked crash guard contains an undefined zero-divisor mathematical operand"
                .into(),
        );
    }
    if closed
        && integers
            .evaluate_closed(term)
            .map_err(|reason| format!("the checked crash guard could not be formed: {reason}"))?
            .is_none()
    {
        return Err(
            "the checked crash guard contains an undefined closed mathematical operand".into(),
        );
    }
    Ok(closed)
}

fn closed_guard(
    proposition: &Proposition,
    integers: &mut ClosedIntegerEvaluator,
) -> Result<Option<bool>, String> {
    // The shared walk decides the guard. This only keeps the admission
    // message for a closed-integer resource limit.
    closed_predicates::closed_guard(proposition, integers)
        .map_err(|reason| format!("the checked crash guard could not be evaluated: {reason}"))
}

#[cfg(test)]
mod tests;
