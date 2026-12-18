// Bounded optimization work-usage accounting (`Work`, `WorkDefect`, `combine`,
// `admit`, `count`) shared across selected-instruction analyses and rewrites.
//
// `Work` accumulates per-axis step counts (`rule_evaluations`, `candidates`,
// `validation_steps`, `commits`, `iterations`) using checked `u64` addition so
// arithmetic overflow fails closed with `WorkDefect::Overflow` instead of
// wrapping. `Work::finish` and `admit` enforce `usage.within(budget)` and
// return the exact required usage and budget on refusal.

// Scope boundary: this module only tracks and checks step counts against an
// `OptimizationWorkBudget`. Policy for choosing budgets or deciding how to
// recover from budget exhaustion belongs to the calling pass driver.

// Provenance: unit tests for per-axis accumulation, overflow refusal, and exact
// budget-axis failure live in `work_accounting/tests.rs`.

use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WorkDefect {
    Overflow,
    BudgetExceeded {
        required: OptimizationWorkUsage,
        budget: OptimizationWorkBudget,
    },
}

failed_display!(WorkDefect, "bounded work accounting refused");

pub(crate) fn count(value: usize) -> Result<u64, WorkDefect> {
    u64::try_from(value).map_err(|_| WorkDefect::Overflow)
}

#[inline]
pub fn combine(
    left: OptimizationWorkUsage,
    right: OptimizationWorkUsage,
) -> Result<OptimizationWorkUsage, WorkDefect> {
    Ok(OptimizationWorkUsage {
        rule_evaluations: checked(left.rule_evaluations, right.rule_evaluations)?,
        candidates: checked(left.candidates, right.candidates)?,
        validation_steps: checked(left.validation_steps, right.validation_steps)?,
        commits: checked(left.commits, right.commits)?,
        iterations: checked(left.iterations, right.iterations)?,
    })
}

#[inline]
const fn checked(left: u64, right: u64) -> Result<u64, WorkDefect> {
    match left.checked_add(right) {
        Some(value) => Ok(value),
        None => Err(WorkDefect::Overflow),
    }
}

pub fn admit<E>(
    usage: OptimizationWorkUsage,
    budget: OptimizationWorkBudget,
    refused: impl FnOnce(OptimizationWorkUsage, OptimizationWorkBudget) -> E,
) -> Result<(), E> {
    if usage.within(budget) {
        Ok(())
    } else {
        Err(refused(usage, budget))
    }
}

pub(crate) struct Work {
    usage: OptimizationWorkUsage, // Monotonically increasing per-axis step counts; never wraps.
}

impl Work {
    pub const fn new(initial: OptimizationWorkUsage) -> Self {
        Self { usage: initial }
    }

    #[inline]
    pub(crate) fn rule_evaluations(&mut self, amount: u64) -> Result<(), WorkDefect> {
        add(&mut self.usage.rule_evaluations, amount)
    }

    #[inline]
    pub(crate) fn candidates(&mut self, amount: u64) -> Result<(), WorkDefect> {
        add(&mut self.usage.candidates, amount)
    }

    #[inline]
    pub(crate) fn validation_steps(&mut self, amount: u64) -> Result<(), WorkDefect> {
        add(&mut self.usage.validation_steps, amount)
    }

    #[inline]
    pub(crate) fn commits(&mut self, amount: u64) -> Result<(), WorkDefect> {
        add(&mut self.usage.commits, amount)
    }

    #[inline]
    pub(crate) fn iterations(&mut self, amount: u64) -> Result<(), WorkDefect> {
        add(&mut self.usage.iterations, amount)
    }

    pub(crate) fn finish(
        self,
        budget: OptimizationWorkBudget,
    ) -> Result<OptimizationWorkUsage, WorkDefect> {
        admit(self.usage, budget, |required, budget| {
            WorkDefect::BudgetExceeded { required, budget }
        })?;
        Ok(self.usage)
    }
}

fn add(target: &mut u64, amount: u64) -> Result<(), WorkDefect> {
    *target = target.checked_add(amount).ok_or(WorkDefect::Overflow)?;
    Ok(())
}

#[cfg(test)]
mod tests;
