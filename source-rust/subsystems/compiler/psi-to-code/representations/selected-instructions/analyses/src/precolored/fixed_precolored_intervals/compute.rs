// Computes and validates `FixedPrecoloredIntervalPlan` rows per function from
// `ValidatedLiveRanges` and `ValidatedAllocationLegality`.

use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};

use crate::work_accounting::Work;
use crate::{FixedPrecoloredIntervalError, ValidatedAllocationLegality, ValidatedLiveRanges};
use register_homes::{
    FixedPrecoloredInterval, FixedPrecoloredIntervalPlan, FixedPrecoloredIntervalPolicy,
    FunctionAllocationLegality, FunctionFixedPrecoloredIntervals,
};
use selected_instructions::{FunctionLiveRanges, LiveRangePoint, VirtualFixedConstraintSite};

pub fn compute(
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    policy: FixedPrecoloredIntervalPolicy,
    budget: OptimizationWorkBudget,
) -> Result<FixedPrecoloredIntervalPlan, FixedPrecoloredIntervalError> {
    roots(ranges, legality)?;
    let mut work = Work::new(OptimizationWorkUsage {
        iterations: 2,
        ..Default::default()
    });
    let functions = family(
        &ranges.plan().functions,
        &legality.plan().functions,
        &mut work,
    )?;
    let usage = work.finish(budget)?;
    Ok(FixedPrecoloredIntervalPlan {
        selected: ranges.plan().selected.clone(),
        register_environment: legality.receipt().register_environment(),
        allocator_availability: legality.receipt().allocator_availability(),
        optimization_unit: ranges.receipt().optimization_unit(),
        work_schedule: ranges.receipt().work_schedule(),
        policy,
        budget,
        usage,
        functions,
    })
}

fn roots(
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
) -> Result<(), FixedPrecoloredIntervalError> {
    // Fast-path Arc pointer equality before falling back to full structural
    // comparison on `SelectedInstructionPlan`.
    if ranges.plan().functions.len() != legality.plan().functions.len()
        || (!std::sync::Arc::ptr_eq(&legality.plan().selected, &ranges.plan().selected)
            && legality.plan().selected != ranges.plan().selected)
    {
        return Err(FixedPrecoloredIntervalError::RootMismatch);
    }
    Ok(())
}

fn family(
    ranges: &[std::sync::Arc<FunctionLiveRanges>],
    legality: &[std::sync::Arc<FunctionAllocationLegality>],
    work: &mut Work,
) -> Result<Vec<FunctionFixedPrecoloredIntervals>, FixedPrecoloredIntervalError> {
    ranges
        .iter()
        .zip(legality)
        .enumerate()
        .map(|(function, (ranges, legality))| derive_function(function, ranges, legality, work))
        .collect()
}

fn derive_function(
    function: usize,
    ranges: &FunctionLiveRanges,
    legality: &FunctionAllocationLegality,
    work: &mut Work,
) -> Result<FunctionFixedPrecoloredIntervals, FixedPrecoloredIntervalError> {
    work.rule_evaluations(1)?;
    if ranges.machine != legality.machine
        || ranges.virtual_registers.len() != legality.virtual_registers.len()
    {
        return Err(FixedPrecoloredIntervalError::FunctionMismatch { function });
    }
    let mut intervals = Vec::new();
    for (range, legal) in ranges
        .virtual_registers
        .iter()
        .zip(&legality.virtual_registers)
    {
        work.validation_steps(1)?;
        if range.virtual_register != legal.virtual_register || range.class != legal.class {
            return Err(FixedPrecoloredIntervalError::RegisterMismatch {
                function,
                register: range.virtual_register.0,
            });
        }
        for constraint in ranges.fixed_constraints(range) {
            reject_early_clobber_fixed(function, ranges, range, constraint.site)?;
            work.candidates(1)?;
            work.validation_steps(1)?;
            let (block, start) = resolve_point(function, ranges, range, constraint.site)?;
            require_view(
                function,
                range.virtual_register.0,
                block,
                start,
                constraint.view,
                legality,
                legal,
            )?;
            let end = LiveRangePoint(start.0.checked_add(1).ok_or(
                FixedPrecoloredIntervalError::IntervalOverflow {
                    function,
                    register: range.virtual_register.0,
                    point: start.0,
                },
            )?);
            intervals.push(FixedPrecoloredInterval {
                virtual_register: range.virtual_register,
                class: range.class,
                site: constraint.site,
                block,
                start,
                end,
                view: constraint.view,
            });
            work.commits(1)?;
        }
    }
    if intervals.len() > 1 {
        intervals.sort_by_key(interval_key);
    }
    Ok(FunctionFixedPrecoloredIntervals {
        machine: ranges.machine,
        intervals,
    })
}

fn reject_early_clobber_fixed(
    function: usize,
    ranges: &FunctionLiveRanges,
    range: &selected_instructions::VirtualLiveRange,
    site: VirtualFixedConstraintSite,
) -> Result<(), FixedPrecoloredIntervalError> {
    let VirtualFixedConstraintSite::Operand {
        instruction,
        operand,
        access: register_model::RegisterOperandAccess::Def,
        ..
    } = site
    else {
        return Ok(());
    };
    if ranges.early_clobbers.iter().any(|row| {
        row.instruction == instruction
            && row.def_operand == operand
            && row.def_virtual_register == range.virtual_register
    }) {
        return Err(
            FixedPrecoloredIntervalError::UnsupportedEarlyClobberFixedConstraint {
                function,
                register: range.virtual_register.0,
                instruction: instruction.0,
                operand,
            },
        );
    }
    Ok(())
}

fn resolve_point(
    function: usize,
    ranges: &FunctionLiveRanges,
    range: &selected_instructions::VirtualLiveRange,
    site: VirtualFixedConstraintSite,
) -> Result<(selected_instructions::SelectedBlockId, LiveRangePoint), FixedPrecoloredIntervalError>
{
    let fragments = ranges.fragments(range);
    let point = match site {
        VirtualFixedConstraintSite::Entry => fragments.first().map(|row| row.start),
        VirtualFixedConstraintSite::Operand { point, .. } => Some(point),
    }
    .ok_or(FixedPrecoloredIntervalError::ConstraintPointMissing {
        function,
        register: range.virtual_register.0,
        point: 0,
    })?;
    // Scan every fragment rather than returning on the first hit so overlapping
    // fragments covering the same constraint point fail closed.
    let mut found = None;
    for row in fragments {
        if row.start <= point && point < row.end {
            if found.is_some() {
                return Err(FixedPrecoloredIntervalError::ConstraintPointMissing {
                    function,
                    register: range.virtual_register.0,
                    point: point.0,
                });
            }
            found = Some(row.block);
        }
    }
    let Some(block) = found else {
        return Err(FixedPrecoloredIntervalError::ConstraintPointMissing {
            function,
            register: range.virtual_register.0,
            point: point.0,
        });
    };
    Ok((block, point))
}

fn require_view(
    function: usize,
    register: u32,
    block: selected_instructions::SelectedBlockId,
    point: LiveRangePoint,
    view: register_model::RegisterViewId,
    legality: &register_homes::FunctionAllocationLegality,
    register_legality: &register_homes::VirtualRegisterAllocationLegality,
) -> Result<(), FixedPrecoloredIntervalError> {
    // Scan all legality spans to fail closed on duplicate coverage, and require
    // an exact singleton `[view]` candidate list rather than mere membership.
    let mut found = None;
    for row in legality.spans(register_legality) {
        if row.block == block && row.start <= point && point < row.end {
            if found.is_some() {
                return Err(FixedPrecoloredIntervalError::ConstraintPointMissing {
                    function,
                    register,
                    point: point.0,
                });
            }
            found = Some(row);
        }
    }
    let Some(row) = found else {
        return Err(FixedPrecoloredIntervalError::ConstraintPointMissing {
            function,
            register,
            point: point.0,
        });
    };
    if legality.span_candidates(row) != [view] {
        return Err(FixedPrecoloredIntervalError::ConstraintViewMismatch {
            function,
            register,
            view: view.0,
        });
    }
    Ok(())
}

// Canonical sort key per function: entry constraints (`0`) precede operand
// constraints (`1`) for the same virtual register.
fn interval_key(row: &FixedPrecoloredInterval) -> (u32, u8, u32, u32, u16, u8) {
    match row.site {
        VirtualFixedConstraintSite::Entry => (row.virtual_register.0, 0, 0, 0, 0, 0),
        VirtualFixedConstraintSite::Operand {
            point,
            instruction,
            operand,
            access,
            ..
        } => (
            row.virtual_register.0,
            1,
            point.0,
            instruction.0,
            operand,
            access.access_tag(),
        ),
    }
}
