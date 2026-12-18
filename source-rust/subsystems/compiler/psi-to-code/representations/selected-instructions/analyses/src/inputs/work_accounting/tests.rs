// Unit tests for per-axis work accumulation, overflow refusal, budget checking, and `usize`-to-`u64` count conversion.

use super::*;

fn budget(
    rule_evaluations: u64,
    candidates: u64,
    validation_steps: u64,
    commits: u64,
    iterations: u64,
) -> OptimizationWorkBudget {
    OptimizationWorkBudget::new(
        rule_evaluations,
        candidates,
        validation_steps,
        commits,
        iterations,
    )
    .expect("explicit nonzero budget")
}

#[test]
fn charges_accumulate_on_their_own_axis() {
    let mut work = Work::new(OptimizationWorkUsage {
        iterations: 2,
        ..Default::default()
    });
    work.rule_evaluations(1).unwrap();
    work.candidates(3).unwrap();
    work.validation_steps(4).unwrap();
    work.commits(1).unwrap();
    work.iterations(5).unwrap();
    assert_eq!(
        work.finish(budget(1, 3, 4, 1, 7)).unwrap(),
        OptimizationWorkUsage {
            rule_evaluations: 1,
            candidates: 3,
            validation_steps: 4,
            commits: 1,
            iterations: 7,
        }
    );
}

#[test]
fn overflow_refuses_instead_of_wrapping() {
    let mut work = Work::new(OptimizationWorkUsage {
        commits: u64::MAX,
        ..Default::default()
    });
    assert_eq!(work.commits(1), Err(WorkDefect::Overflow));
}

#[test]
fn finish_refuses_exactly_the_axes_over_budget() {
    let mut work = Work::new(OptimizationWorkUsage {
        iterations: 1,
        ..Default::default()
    });
    work.validation_steps(3).unwrap();
    let selected = budget(1, 1, 2, 1, 1);
    assert_eq!(
        work.finish(selected),
        Err(WorkDefect::BudgetExceeded {
            required: OptimizationWorkUsage {
                validation_steps: 3,
                iterations: 1,
                ..Default::default()
            },
            budget: selected,
        })
    );
}

#[test]
fn count_converts_exact_visit_counts() {
    assert_eq!(count(0), Ok(0));
    assert_eq!(count(usize::MAX), Ok(usize::MAX as u64));
}
