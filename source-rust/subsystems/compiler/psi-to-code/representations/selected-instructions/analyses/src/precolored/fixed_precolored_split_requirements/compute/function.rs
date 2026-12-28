// Slices each function's sorted fixed-precolored intervals by virtual register
// and invokes `partition::register` across the function's registers.

use super::super::early_clobber_uses;

use selected_instructions::VirtualRegisterId;

use crate::FixedPrecoloredSplitRequirementError;
use register_homes::{
    FunctionAllocationLegality, FunctionFixedPrecoloredIntervals,
    FunctionFixedPrecoloredSplitRequirements,
};
use selected_instructions::FunctionLiveRanges;

use super::partition;
use crate::work_accounting::{Work, count};

pub(super) fn derive(
    function: usize,
    ranges: &FunctionLiveRanges,
    legality: &FunctionAllocationLegality,
    fixed: &FunctionFixedPrecoloredIntervals,
    work: &mut Work,
) -> Result<FunctionFixedPrecoloredSplitRequirements, FixedPrecoloredSplitRequirementError> {
    let tied = tied_registers(ranges);
    let early_uses = early_clobber_uses(ranges)?;
    work.rule_evaluations(1)?;
    work.validation_steps(1)?;
    work.validation_steps(count(ranges.tied_pairs.len())?)?;
    work.validation_steps(count(ranges.early_clobbers.len())?)?;
    work.validation_steps(count(early_uses)?)?;
    work.iterations(1)?;
    if ranges.machine != legality.machine
        || ranges.machine != fixed.machine
        || ranges.virtual_registers.len() != legality.virtual_registers.len()
    {
        return Err(FixedPrecoloredSplitRequirementError::FunctionMismatch { function });
    }

    // Both `ranges.virtual_registers` and `fixed.intervals` are sorted by
    // `VirtualRegisterId`, so a single forward cursor slices each register's
    // intervals and catches any out-of-order or trailing entries.
    let mut fixed_offset = 0;
    let mut registers = Vec::with_capacity(ranges.virtual_registers.len());
    for (range, legal) in ranges
        .virtual_registers
        .iter()
        .zip(&legality.virtual_registers)
    {
        let start = fixed_offset;
        while fixed
            .intervals
            .get(fixed_offset)
            .is_some_and(|row| row.virtual_register == range.virtual_register)
        {
            fixed_offset += 1;
        }
        if fixed
            .intervals
            .get(fixed_offset)
            .is_some_and(|row| row.virtual_register < range.virtual_register)
        {
            return Err(FixedPrecoloredSplitRequirementError::RegisterMismatch {
                function,
                register: range.virtual_register.0,
            });
        }
        registers.push(partition::register(
            function,
            ranges,
            range,
            legality,
            legal,
            &fixed.intervals[start..fixed_offset],
            tied.binary_search(&range.virtual_register).is_ok(),
            work,
        )?);
    }
    if fixed_offset != fixed.intervals.len() {
        return Err(FixedPrecoloredSplitRequirementError::FunctionMismatch { function });
    }
    Ok(FunctionFixedPrecoloredSplitRequirements {
        machine: ranges.machine,
        registers,
    })
}

fn tied_registers(ranges: &FunctionLiveRanges) -> Vec<VirtualRegisterId> {
    if ranges.tied_pairs.is_empty() {
        return Vec::new();
    }
    let mut registers = Vec::with_capacity(ranges.tied_pairs.len() * 2);
    for row in &ranges.tied_pairs {
        registers.push(row.use_virtual_register);
        registers.push(row.def_virtual_register);
    }
    registers.sort_unstable();
    registers.dedup();
    registers
}
