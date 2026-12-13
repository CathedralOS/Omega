//! Exhaustiveness checking for transition dispatch runs over finite boolean and sum subjects.

mod arms;
mod matrix;
mod storage_stability;
mod subjects;
#[cfg(test)]
mod tests;

use std::cell::OnceCell;

use diagnostics::{Diagnostic, TypingRefusalKind};

pub(crate) use arms::{closed_boolean_guard, data_definition_index};

use arms::{case_count, classify_arm, uncovered_case_names};
use matrix::{
    FiniteAxisKind, MatrixCoverage, finite_axes, first_uncovered_assignment, format_assignment,
};
use storage_stability::{
    CoverageBinding, coverage_bindings_with_pending, guard_may_change_storage, unchanged_subject,
};
use subjects::{GenericDataInstanceIndex, same_coverage_subject};

use crate::source_resolved as resolved;
use resolved::SymbolResolvedTrees;
use resolved::expression::ExpressionHandle;
use resolved::statement::{StatementNode, TransitionGuardNode};

pub(crate) fn validate_case_dispatch_exhaustiveness_in(
    program: &SymbolResolvedTrees,
    cohort: &crate::lowerer::TypingCohort<'_>,
) -> Result<(), Diagnostic> {
    let generic_instances = OnceCell::new();
    let mut run = Vec::new();
    let skip_before = if cohort.completed_machines.is_empty() {
        cohort.machines
    } else {
        0
    };
    for (ordinal, machine) in program.machines.iter().enumerate().skip(skip_before) {
        if ordinal < cohort.machines && !cohort.completes(machine.symbol) {
            continue;
        }
        for state_handle in program.machine_state_handles(machine.states) {
            let state = program.machine_state(*state_handle);
            let statements = program.state_body(state);
            if !statements
                .iter()
                .any(|statement| matches!(statement, StatementNode::Transition(_)))
            {
                continue;
            }
            let mut scope = DispatchScope {
                program,
                machine,
                state,
                bindings: Vec::new(),
                generic_instances: &generic_instances,
            };
            let mut bindings_ready = false;

            run.clear();
            for statement in statements {
                match statement {
                    StatementNode::Transition(transition) => {
                        run.push(&transition.guard);
                        if transition.ends_dispatch {
                            check_dispatch_run(&mut scope, &mut bindings_ready, &run)?;
                            run.clear();
                        }
                    }
                    _ => {
                        if !run.is_empty() {
                            check_dispatch_run(&mut scope, &mut bindings_ready, &run)?;
                            run.clear();
                        }
                    }
                }
            }
            if !run.is_empty() {
                check_dispatch_run(&mut scope, &mut bindings_ready, &run)?;
                run.clear();
            }
        }
    }

    Ok(())
}

fn ensure_coverage_bindings(scope: &mut DispatchScope<'_>, ready: &mut bool) {
    if *ready {
        return;
    }
    *ready = true;
    let (bindings, mut unresolved_inferred_locals) = coverage_bindings_with_pending(scope);
    scope.bindings = bindings;
    // A local typed from its initializer can read another local, as
    // the hoisted subject `items[index]` reads `index`. Its type is
    // only known once that local has a binding, so repeat only while
    // inferred/captured locals remain unresolved; each pass can settle
    // at least one more local.
    let max_extra_passes = unresolved_inferred_locals;
    for _ in 0..max_extra_passes {
        if unresolved_inferred_locals == 0 {
            break;
        }
        let (next, next_unresolved) = coverage_bindings_with_pending(scope);
        if next == scope.bindings {
            break;
        }
        scope.bindings = next;
        unresolved_inferred_locals = next_unresolved;
    }
}

fn format_dispatch_location(scope: &DispatchScope<'_>) -> String {
    if scope.machine.name.as_str().rsplit("::").next() == Some(scope.state.name.as_str()) {
        scope.machine.name.as_str().to_owned()
    } else {
        format!("{}::{}", scope.machine.name, scope.state.name)
    }
}

enum ArmShape {
    Default,
    Finite(Vec<FiniteConstraint>),
    UncountedCase(CaseClaim),
    Compare {
        left: ExpressionHandle,
        right: ExpressionHandle,
        negated: bool,
    },
    Opaque,
}

enum FiniteConstraint {
    Case(CaseClaim),
    Bool {
        subject: ExpressionHandle,
        epoch: usize,
        value: bool,
    },
}

struct CaseClaim {
    data_index: usize,
    subject: ExpressionHandle,
    epoch: usize,
    covered: Option<Vec<usize>>,
}

enum LeafContribution {
    Tags {
        data_index: usize,
        variants: Vec<usize>,
    },
    Predicate {
        data_index: usize,
    },
    NotCase,
}

struct DispatchScope<'a> {
    program: &'a SymbolResolvedTrees,
    machine: &'a resolved::machine::Machine,
    state: &'a resolved::state::State,
    bindings: Vec<CoverageBinding>,
    generic_instances: &'a OnceCell<GenericDataInstanceIndex>,
}

fn check_dispatch_run(
    scope: &mut DispatchScope<'_>,
    bindings_ready: &mut bool,
    run: &[&TransitionGuardNode],
) -> Result<(), Diagnostic> {
    if run.is_empty()
        || run
            .iter()
            .any(|guard| !matches!(guard, TransitionGuardNode::When(_)))
    {
        return Ok(());
    }
    ensure_coverage_bindings(scope, bindings_ready);
    let scope: &DispatchScope<'_> = scope;
    let program = scope.program;
    // Target or continuation metadata cannot prove that a guard matches.
    // Only the arms inside this authored dispatch contribute coverage.
    let mut finite_arms: Vec<Vec<FiniteConstraint>> = Vec::new();
    let mut uncounted_claims: Vec<CaseClaim> = Vec::new();
    let mut compare_arms: Vec<(ExpressionHandle, ExpressionHandle, usize, usize, bool)> =
        Vec::new();
    let mut has_opaque_arm = false;
    let mut epoch = 1;
    let subject_epoch = |subject, epoch| {
        if unchanged_subject(scope, subject) {
            0
        } else {
            epoch
        }
    };

    for guard in run {
        if let TransitionGuardNode::When(expression) = guard
            && guard_may_change_storage(scope, *expression)
        {
            // Keep old constraints: an earlier complete prefix still covers
            // every arrival. Later memory reads receive a new storage epoch;
            // immutable scalar snapshots retain their captured identity.
            epoch += 1;
            has_opaque_arm = true;
            continue;
        }
        match classify_arm(scope, guard) {
            ArmShape::Default => return Ok(()),
            ArmShape::Finite(mut constraints) => {
                for constraint in &mut constraints {
                    match constraint {
                        FiniteConstraint::Case(claim) => {
                            claim.epoch = subject_epoch(claim.subject, epoch)
                        }
                        FiniteConstraint::Bool {
                            subject,
                            epoch: subject_version,
                            ..
                        } => *subject_version = subject_epoch(*subject, epoch),
                    }
                }
                finite_arms.push(constraints);
            }
            ArmShape::UncountedCase(mut claim) => {
                claim.epoch = subject_epoch(claim.subject, epoch);
                uncounted_claims.push(claim);
            }
            ArmShape::Compare {
                left,
                right,
                negated,
            } => compare_arms.push((
                left,
                right,
                subject_epoch(left, epoch),
                subject_epoch(right, epoch),
                negated,
            )),
            ArmShape::Opaque => has_opaque_arm = true,
        }
    }

    let compare_pair_closes =
        compare_arms
            .iter()
            .any(|(left, right, left_epoch, right_epoch, negated)| {
                !*negated
                    && compare_arms.iter().any(
                        |(
                            other_left,
                            other_right,
                            other_left_epoch,
                            other_right_epoch,
                            other_negated,
                        )| {
                            *other_negated
                                && left_epoch == other_left_epoch
                                && right_epoch == other_right_epoch
                                && same_coverage_subject(scope, *left, *other_left)
                                && same_coverage_subject(scope, *right, *other_right)
                        },
                    )
            });
    if compare_pair_closes {
        return Ok(());
    }

    let axes = finite_axes(scope, &finite_arms, &uncounted_claims);
    if !axes.is_empty() {
        match first_uncovered_assignment(scope, &axes, &finite_arms) {
            MatrixCoverage::Complete => return Ok(()),
            MatrixCoverage::TooLarge => {
                let location = format_dispatch_location(scope);
                return Err(Diagnostic::error(format!(
                    "transition pattern matrix in `{location}` is too large for the exhaustiveness proof; add a `_` arm"
                ))
                .with_refusal_kind(TypingRefusalKind::DispatchMatrixTooLarge));
            }
            MatrixCoverage::Uncovered(assignment) => {
                if axes
                    .iter()
                    .all(|axis| matches!(axis.kind, FiniteAxisKind::Bool))
                {
                    let location = format_dispatch_location(scope);
                    return Err(Diagnostic::error(format!(
                        "transition dispatch in `{location}` can fall through: no arm matches when every guard is false, and no `_` arm exists; add a `_ ->` arm (or complete the `true`/`false` pair)"
                    ))
                    .with_refusal_kind(TypingRefusalKind::DispatchUncoveredSubject));
                }
                if axes.len() == 1
                    && let FiniteAxisKind::Case { data_index } = axes[0].kind
                {
                    let data_definition = &program.data_definitions[data_index];
                    let mut covered = vec![true; case_count(program, data_definition)];
                    for variant in &axes[0].possible_cases {
                        covered[*variant] = false;
                    }
                    for constraints in &finite_arms {
                        for constraint in constraints {
                            if let FiniteConstraint::Case(claim) = constraint
                                && claim.data_index == data_index
                                && claim.epoch == axes[0].epoch
                                && same_coverage_subject(scope, axes[0].subject, claim.subject)
                                && let Some(variants) = &claim.covered
                            {
                                for variant in variants {
                                    covered[*variant] = true;
                                }
                            }
                        }
                    }
                    let type_name = data_definition.name.as_str();
                    if !uncounted_claims.is_empty() || has_opaque_arm {
                        return Err(Diagnostic::error(format!(
                            "match over `{type_name}` is not exhaustive: it relies on arms the compiler cannot count (predicate domains, guarded patterns, or value compares); add a `_` arm"
                        ))
                        .with_refusal_kind(TypingRefusalKind::DispatchUncountableArms));
                    }
                    let uncovered = uncovered_case_names(program, data_definition, &covered);
                    return Err(Diagnostic::error(format!(
                        "match over `{type_name}` does not cover {}; add an arm or `_`",
                        uncovered
                            .iter()
                            .map(|case| format!("`{type_name}::{case}`"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ))
                    .with_refusal_kind(TypingRefusalKind::DispatchUncoveredSubject));
                }

                let location = format_dispatch_location(scope);
                if !uncounted_claims.is_empty() || has_opaque_arm {
                    return Err(Diagnostic::error(format!(
                        "transition pattern matrix in `{location}` is not exhaustive: it relies on arms the compiler cannot count (predicate domains, guarded patterns, or value compares); add a `_` arm"
                    ))
                    .with_refusal_kind(TypingRefusalKind::DispatchUncountableArms));
                }
                return Err(Diagnostic::error(format!(
                    "transition pattern matrix in `{location}` does not cover {}; add an arm or `_`",
                    format_assignment(program, &axes, &assignment)
                ))
                .with_refusal_kind(TypingRefusalKind::DispatchUncoveredSubject));
            }
        }
    }

    let location = format_dispatch_location(scope);
    Err(Diagnostic::error(format!(
        "transition dispatch in `{location}` can fall through: no arm matches when every \
     guard is false, and no `_` arm exists; add a `_ ->` arm (or complete the \
     `true`/`false` pair)"
    ))
    .with_refusal_kind(TypingRefusalKind::DispatchUncoveredSubject))
}
