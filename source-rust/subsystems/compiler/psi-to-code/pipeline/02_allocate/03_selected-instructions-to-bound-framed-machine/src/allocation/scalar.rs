// We assign scalar register or spill-slot homes using the target's physical
// register model (`assign_scalar_homes` / `assign_scalar_homes_for_class`).
// Values whose live range crosses a call are restricted to callee-saved views;
// all other values may use any allocatable view in the class. We run the home
// solver in a loop, spilling every register reported under pressure (or with an
// empty candidate set) and re-solving on the remaining dense IDs. Afterwards,
// `assign_spill_slots` greedily colors spilled values into reusable word slots
// by walking the sorted interference edges backwards.

// We require a single calling convention in the physical register model and
// leave byte-offset assignment for spill slots to the frame planner.

// Unit tests covering Alpha and RISC-V scalar allocation live in `scalar/tests.rs`.

use std::sync::Arc;

use register_homes::{
    FunctionAllocationLegality, VirtualLegalitySpan, VirtualRegisterAllocationLegality,
};
use register_model::{RegisterClassId, RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instruction_analyses::live_ranges::compute::scalar::{
    ScalarBlock, ScalarRanges, compute_scalar_ranges,
};
use selected_instructions::VirtualInterferences;
use semantic_vocabulary::{MachineId, ValueId};

use super::home_assignment::{RegisterHomeError, compute};

#[cfg(test)]
mod tests;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScalarHome {
    Register(RegisterViewId),
    /// A zero-based word slot, reusable by noninterfering values.
    Spill(usize),
}

/// Return one home per definition, sorted by value identity.
pub fn assign_scalar_homes(
    machine: MachineId,
    blocks: &[ScalarBlock],
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<Vec<(ValueId, ScalarHome)>, String> {
    let model = physical.model();
    let class = model
        .views
        .iter()
        .find(|view| view.allocatable)
        .ok_or("no allocatable scalar registers")?
        .class;
    assign_scalar_homes_for_class(machine, blocks, physical, class.0)
}

/// Return one home per definition in the requested register class, sorted by value identity.
pub fn assign_scalar_homes_for_class(
    machine: MachineId,
    blocks: &[ScalarBlock],
    physical: &ValidatedPhysicalRegisterModel,
    class_index: u16,
) -> Result<Vec<(ValueId, ScalarHome)>, String> {
    let class = RegisterClassId(class_index);
    let model = physical.model();
    let allocatable = model
        .views
        .iter()
        .filter(|view| view.allocatable && view.class == class);
    if allocatable.clone().next().is_none() {
        return Err("no allocatable scalar registers in requested class".into());
    }
    let [convention] = model.conventions.as_slice() else {
        return Err("scalar allocation requires a single calling convention".into());
    };
    let preserved: Arc<[RegisterViewId]> = allocatable
        .clone()
        .filter(|view| {
            view.units
                .iter()
                .all(|unit| convention.callee_saved.contains(unit))
        })
        .map(|view| view.id)
        .collect();
    let available: Arc<[RegisterViewId]> = allocatable.map(|view| view.id).collect();

    let ScalarRanges {
        values,
        crosses_call,
        mut ranges,
    } = compute_scalar_ranges(machine, blocks, class)?;
    let mut spilled = vec![false; values.len()];
    let mut spans = Vec::new();
    let mut candidate_sets = Vec::new();
    let mut legality = FunctionAllocationLegality {
        machine,
        virtual_registers: ranges
            .virtual_registers
            .iter()
            .map(|range| {
                let index = range.virtual_register.0 as usize;
                let candidates = if crosses_call[index] {
                    &preserved
                } else {
                    &available
                };
                spilled[index] = candidates.is_empty();
                let candidates_id = FunctionAllocationLegality::intern_candidate_set(
                    &mut candidate_sets,
                    candidates,
                );
                let start = spans.len();
                for fragment in ranges.fragments(range) {
                    spans.push(VirtualLegalitySpan {
                        block: fragment.block,
                        start: fragment.start,
                        end: fragment.end,
                        candidates_id,
                    });
                }
                VirtualRegisterAllocationLegality {
                    virtual_register: range.virtual_register,
                    class,
                    spans: register_homes::LegalitySpanSlice::from_parts(
                        start,
                        spans.len() - start,
                    ),
                    early_clobber_points: Vec::new(),
                    entry_transitions: Vec::new(),
                }
            })
            .collect(),
        spans: spans.into_boxed_slice(),
        candidate_sets,
    };

    // Spill the whole batch still under pressure after the solver's repair
    // pass. Keep dense IDs and the original interference graph: the solver
    // projects it onto the remaining domains, and slots use the omitted ones.
    let mut pressure = Vec::new();
    let homes = loop {
        ranges
            .virtual_registers
            .retain(|range| !spilled[range.virtual_register.0 as usize]);
        legality
            .virtual_registers
            .retain(|row| !spilled[row.virtual_register.0 as usize]);
        match compute::compute_function(0, &legality, &ranges, None, physical, Some(&mut pressure))
        {
            Ok(homes) => break homes,
            Err(RegisterHomeError::NoCompatibleHome { .. }) if !pressure.is_empty() => {
                for failure in pressure.drain(..) {
                    let RegisterHomeError::NoCompatibleHome { register, .. } = failure else {
                        return Err(format!(
                            "unexpected register pressure for {machine:?}: {failure:?}"
                        ));
                    };
                    spilled[register as usize] = true;
                }
            }
            Err(error) => {
                return Err(format!(
                    "cannot assign scalar register homes for {machine:?}: {error:?}"
                ));
            }
        }
    };
    let mut result: Vec<_> = values
        .into_iter()
        .map(|value| (value, ScalarHome::Spill(0)))
        .collect();
    for assignment in homes.assignments {
        result[assignment.virtual_register.0 as usize].1 = ScalarHome::Register(assignment.view);
    }
    if spilled.contains(&true) {
        assign_spill_slots(&mut result, &spilled, &ranges.interference);
    }
    Ok(result)
}

fn assign_spill_slots(
    homes: &mut [(ValueId, ScalarHome)],
    spilled: &[bool],
    interference: &VirtualInterferences,
) {
    // Edges are sorted by lower register. Walking backwards makes every higher
    // neighbor's slot known, and each conflict is inspected once.
    let mut conflicts: Vec<_> = interference
        .iter()
        .filter(|edge| spilled[edge.lower.0 as usize] && spilled[edge.higher.0 as usize])
        .collect();
    let mut blocked = Vec::new();
    for index in (0..homes.len()).rev().filter(|&index| spilled[index]) {
        while let Some(edge) = conflicts.pop_if(|edge| edge.lower.0 as usize == index) {
            let ScalarHome::Spill(slot) = homes[edge.higher.0 as usize].1 else {
                unreachable!("both endpoints were spilled");
            };
            blocked[slot] = index;
        }
        let slot = blocked
            .iter()
            .position(|&owner| owner != index)
            .unwrap_or(blocked.len());
        if slot == blocked.len() {
            blocked.push(usize::MAX);
        }
        homes[index].1 = ScalarHome::Spill(slot);
    }
}
