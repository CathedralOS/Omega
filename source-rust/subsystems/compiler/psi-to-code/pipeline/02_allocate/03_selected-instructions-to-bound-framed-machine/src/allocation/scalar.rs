//! A target with one allocatable scalar class and explicit call preservation
//! has the same legal candidates throughout each live range. Feed those spans
//! to the ordinary home solver, including register-unit conflicts and recoloring.

use std::sync::Arc;

use register_homes::{
    FunctionAllocationLegality, VirtualLegalitySpan, VirtualRegisterAllocationLegality,
};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instruction_analyses::live_ranges::compute::scalar::{
    ScalarBlock, compute_scalar_ranges,
};
use semantic_vocabulary::{MachineId, ValueId};

use super::home_assignment::{RegisterHomeError, compute};

pub fn assign_scalar_homes(
    machine: MachineId,
    blocks: &[ScalarBlock],
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<Vec<(ValueId, RegisterViewId)>, String> {
    let allocatable = physical
        .model()
        .views
        .iter()
        .filter(|view| view.allocatable);
    let class = allocatable
        .clone()
        .next()
        .ok_or("no allocatable scalar registers")?
        .class;
    if allocatable.clone().any(|view| view.class != class) {
        return Err("scalar allocation requires a single register class".into());
    }
    let candidates: Arc<[RegisterViewId]> = allocatable.map(|view| view.id).collect();
    let (values, ranges) = compute_scalar_ranges(machine, blocks, class)?;
    let legality = FunctionAllocationLegality {
        machine,
        virtual_registers: ranges
            .virtual_registers
            .iter()
            .map(|range| VirtualRegisterAllocationLegality {
                virtual_register: range.virtual_register,
                class,
                spans: range
                    .fragments
                    .iter()
                    .map(|fragment| VirtualLegalitySpan {
                        block: fragment.block,
                        start: fragment.start,
                        end: fragment.end,
                        candidates: Arc::clone(&candidates),
                    })
                    .collect(),
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect(),
    };
    let homes = compute::compute_function(0, &legality, &ranges, None, physical, None).map_err(
        |error| match error {
            RegisterHomeError::NoCompatibleHome { register, .. } => format!(
                "{machine:?} exceeds {} scalar registers while placing {:?}",
                candidates.len(),
                values[register as usize],
            ),
            other => format!("cannot assign scalar register homes for {machine:?}: {other:?}"),
        },
    )?;
    Ok(homes
        .assignments
        .into_iter()
        .map(|home| (values[home.virtual_register.0 as usize], home.view))
        .collect())
}
