// We construct whole-function exit contracts from the current machine layout,
// checking ABI preservation, stack disposition, and exit effects (returns,
// process exits, traps, crashes, calls) while recording their evidence into a
// `WholeFunctionExitContract`. The producer (`produce::check_exits`) joins
// exact input identities and computes the contract once without re-running
// layout stages or re-reading the record it just produced.
//
// Artifact validation calls `validate_exit_record_for_current_layout` after
// layout and optimization have been validated separately. That path checks
// every stored contract field, function roster, callee-saved and link-register
// write, return encoding, process exit, and authored crash independently
// against the current layout.

// We check only current-output exit obligations here. Original-input
// correspondence and layout/optimization replay belong to their own stages.

// Unit tests live in `tests.rs`.

use std::sync::Arc;

use machine_code::FunctionFragmentControlProvenance as Control;
pub(crate) use machine_code::WholeFunctionExitContract;
use machine_code::exit_requirements::{
    EncodedExitRequirements, ExitInstructionDisposition, ExitInstructionEncoding,
    ExitInstructionForm, ExitRowRequirements, ExitSourceRequirements, NonReturnRequirements,
    ProcessExitRequirements, TrapRequirements,
};
use machine_code::fragment_origins::FragmentOrigins;
use machine_code::{ResolvedMachineLayout, ResolvedSelectedFormRow};
use machine_code::{
    WholeFunctionEntryAssumption, WholeFunctionExitEvidence, WholeFunctionExitLayoutCustody,
    WholeFunctionExitPolicy, WholeFunctionFrameDisposition, WholeFunctionHardeningPolicy,
    WholeFunctionReturnEvidence, WholeFunctionReturnMechanism,
};

use register_environment::{FrameAbiPreservationConvention, TargetExitAbi};
use register_model::{
    PreservationConvention, RegisterUnitId, RegisterViewId, ValidatedPhysicalRegisterModel,
};
use selected_instructions::{
    MachineEncodedControlEffect, MachineEncodedEffects, MachineEncodedMemoryEffect,
    MachineEncodedStackEffect, MachineEncodedTrapBehavior, SelectedBlockId, SelectedCallTarget,
    SelectedInstructionId,
};
use semantic_vocabulary::{EdgeId, MachineId};
use target::{Architecture, NativeTarget};

use frame_admission::frame_layout::{
    FunctionTargetFrameLayout, ReturnAddressFrameCustody, ValidatedTargetFrameLayout,
};
use machine_code::TargetFrameProtocolEncodingPlan;

pub(crate) use machine_code::exit_requirements::WholeFunctionExitContractError;

#[derive(Default, Clone, PartialEq, Eq)]
pub(super) struct UnitSet {
    low: u128,                 // Bitmask for `RegisterUnitId(0..128)` without heap allocation.
    high: Vec<RegisterUnitId>, // Strictly sorted overflow units with id >= 128.
}

impl UnitSet {
    pub(super) fn from_slice(units: &[RegisterUnitId]) -> Self {
        let mut set = Self::default();
        for &unit in units {
            set.insert(unit);
        }
        set
    }

    #[inline]
    pub(super) fn insert(&mut self, unit: RegisterUnitId) {
        if (unit.0 as usize) < 128 {
            self.low |= 1u128 << unit.0;
        } else if self.high.last().is_none_or(|&last| unit > last) {
            self.high.push(unit);
        } else if let Err(position) = self.high.binary_search(&unit) {
            self.high.insert(position, unit);
        }
    }

    #[inline]
    pub(super) fn contains(&self, unit: &RegisterUnitId) -> bool {
        if (unit.0 as usize) < 128 {
            (self.low & (1u128 << unit.0)) != 0
        } else {
            !self.high.is_empty() && self.high.binary_search(unit).is_ok()
        }
    }

    pub(super) fn to_sorted_vec(&self) -> Vec<RegisterUnitId> {
        let low_count = self.low.count_ones() as usize;
        if low_count == 0 && self.high.is_empty() {
            return Vec::new();
        }
        let mut output_register_unit_ids = Vec::with_capacity(low_count + self.high.len());
        let mut bits = self.low;
        while bits != 0 {
            let bit = bits.trailing_zeros() as u16;
            bits &= bits - 1;
            output_register_unit_ids.push(RegisterUnitId(bit));
        }
        output_register_unit_ids.extend_from_slice(&self.high);
        output_register_unit_ids
    }

    pub(super) fn eq_sorted_slice(&self, expected: &[RegisterUnitId]) -> bool {
        let low_count = self.low.count_ones() as usize;
        if expected.len() != low_count + self.high.len() {
            return false;
        }
        let mut expected_index = 0usize;
        let mut bits = self.low;
        while bits != 0 {
            let bit = bits.trailing_zeros() as u16;
            bits &= bits - 1;
            if expected[expected_index] != RegisterUnitId(bit) {
                return false;
            }
            expected_index += 1;
        }
        expected[expected_index..] == self.high[..]
    }
}

// Sorts by key and keeps the last entry for duplicate keys (matching map-insert precedence).
pub(super) fn sorted_dedup_index<K: Copy + Ord, V>(
    iter: impl IntoIterator<Item = (K, V)>,
) -> Vec<(K, V)> {
    let mut entries: Vec<(K, V)> = iter.into_iter().collect();
    if entries.len() > 1 {
        if !entries.is_sorted_by_key(|entry| entry.0) {
            entries.sort_by_key(|entry| entry.0);
        }
        let mut write = 0usize;
        let entry_count = entries.len();
        for read in 0..entry_count {
            if read + 1 < entry_count && entries[read].0 == entries[read + 1].0 {
                continue;
            }
            if write != read {
                entries.swap(write, read);
            }
            write += 1;
        }
        entries.truncate(write);
    }
    entries
}

#[inline]
pub(super) fn lookup_sorted<K: Copy + Ord, V>(entries: &[(K, V)], key: K) -> Option<&V> {
    entries
        .binary_search_by_key(&key, |&(entry_key, _)| entry_key)
        .ok()
        .map(|position| &entries[position].1)
}

#[derive(Clone, Copy)]
enum EntryAssumptionKind {
    ActivationStack,
    LinkRegister,
}

/// Exit evidence is checked against the function's own promised saves.
fn function_preservation(
    demands: &machine_code::frame_demands::MachineFrameDemands,
    index: usize,
    machine: MachineId,
    physical: &ValidatedPhysicalRegisterModel,
    native: &UnitSet,
) -> Result<UnitSet, WholeFunctionExitContractError> {
    let demand = demands
        .functions
        .get(index)
        .filter(|row| row.machine == machine)
        .or_else(|| demands.functions.iter().find(|row| row.machine == machine))
        .ok_or(WholeFunctionExitContractError::FunctionRosterMismatch(
            machine,
        ))?;
    if !demand.private_windows_x64 {
        return Ok(native.clone());
    }
    let private = register_environment::private_x64_saved_units(physical)
        .filter(|_| demands.target == NativeTarget::windows_x64())
        .ok_or(WholeFunctionExitContractError::InvalidConvention)?;
    Ok(UnitSet::from_slice(private))
}

struct ValidationInputs<'a> {
    selected: &'a FragmentOrigins,
    machine: &'a machine_code::frame_demands::MachineFrameDemands,
    exits: &'a EncodedExitRequirements,
    physical: &'a ValidatedPhysicalRegisterModel,
    layout: &'a Arc<ResolvedMachineLayout>,
    frame: Option<(
        &'a ValidatedTargetFrameLayout,
        &'a Arc<TargetFrameProtocolEncodingPlan>,
    )>,
    contract: &'a WholeFunctionExitContract,
}

struct ValidationContext {
    stack_pointer: RegisterViewId,
    link_register: Option<RegisterViewId>, // `Some(x30)` on AArch64; `None` on x86-64.
    stack_units: UnitSet,
    link_units: UnitSet,
    callee_saved: UnitSet,
}

/// The ABI exit checks read the frozen source, encoding, frame and resolved offsets.
pub(super) struct FunctionExitLayout<'a> {
    pub source: &'a post_allocation_machine::PostAllocationMachineProgram,
    pub encoding: &'a std::sync::Arc<machine_code::SelectedFormEncoding>,
    pub frame_demands: &'a machine_code::frame_demands::MachineFrameDemands,
    pub physical: &'a register_model::ValidatedPhysicalRegisterModel,
    pub layout: &'a std::sync::Arc<machine_code::ResolvedMachineLayout>,
    pub frame: &'a std::sync::Arc<machine_code::TargetFrameLayoutPlan>,
    pub protocol: &'a std::sync::Arc<machine_code::TargetFrameProtocolEncodingPlan>,
    pub custody: machine_code::WholeFunctionExitLayoutCustody,
}

pub(super) fn function_exits(
    layout: &machine_code::OptimizedMachineLayout,
) -> FunctionExitLayout<'_> {
    let program = &layout.program;
    FunctionExitLayout {
        source: &program.source,
        encoding: &program.encoding,
        frame_demands: &program.frame_demands,
        physical: program.context.physical(),
        layout: &program.layout,
        frame: &program.frame,
        protocol: &program.protocol,
        custody: layout.executed_rules(),
    }
}

pub(crate) fn validate_exit_record_for_current_layout(
    program: FunctionExitLayout<'_>,
    frame: Option<(
        &ValidatedTargetFrameLayout,
        &Arc<TargetFrameProtocolEncodingPlan>,
    )>,
    contract: &WholeFunctionExitContract,
) -> Result<(), WholeFunctionExitContractError> {
    let custody = program.custody;
    let selected = encoding_admission::fragment_origins::prepare_fragment_origins(program.source);
    let exits = encoding_admission::exit_requirements::prepare_exit_requirements(
        program.source,
        program.encoding,
    )?;
    let inputs = ValidationInputs {
        selected: &selected,
        machine: program.frame_demands,
        exits: &exits,
        physical: program.physical,
        layout: program.layout,
        frame,
        contract,
    };
    let context = check_validation_context(&inputs, custody)?;
    check_ordinary_exit_roster(&inputs, &context)
}

mod instructions;
mod produce;
mod validate;

pub(crate) use produce::{StreamedExitCheckContext, check_exits, check_streamed_function_exits};
use validate::{check_ordinary_exit_roster, check_validation_context};

#[cfg(test)]
mod tests;
