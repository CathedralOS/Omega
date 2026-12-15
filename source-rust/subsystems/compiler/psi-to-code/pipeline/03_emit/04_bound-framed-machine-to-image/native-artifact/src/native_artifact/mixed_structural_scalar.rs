/*
We rejoin mixed structural/scalar function ABIs retained on an `ObjectArtifact`
to their canonical `TerminalMachine` declarations. We verify that attachment,
scalar parameter identifiers and types, scalar result
declarations, and structural parameter places, types, multiplicities, access
modes, and qualifications match one-for-one.
*/

use image_emission::ObjectArtifact;
use terminal_psi::{TerminalMachine, TerminalModule};

pub(super) fn validate(
    module: &TerminalModule,
    object: &ObjectArtifact,
) -> Result<(), &'static str> {
    let mut machines_strictly_sorted: Option<bool> = None;
    for function in object.functions() {
        let Some(abi) = function.mixed_structural_scalar_abi.as_ref() else {
            continue;
        };
        let strictly_sorted = *machines_strictly_sorted.get_or_insert_with(|| {
            module
                .machines
                .windows(2)
                .all(|pair| pair[0].id < pair[1].id)
        });
        let machine = if strictly_sorted {
            let slot = function.machine.get().saturating_sub(1) as usize;
            if let Some(candidate) = module
                .machines
                .get(slot)
                .filter(|candidate| candidate.id == function.machine)
            {
                candidate
            } else {
                let Ok(index) = module
                    .machines
                    .binary_search_by_key(&function.machine, |candidate| candidate.id)
                else {
                    return Err(
                        "mixed structural/scalar object ABI does not rejoin one Terminal machine",
                    );
                };
                &module.machines[index]
            }
        } else {
            let mut matching = module
                .machines
                .iter()
                .filter(|machine| machine.id == function.machine);
            let (Some(machine), None) = (matching.next(), matching.next()) else {
                return Err(
                    "mixed structural/scalar object ABI does not rejoin one Terminal machine",
                );
            };
            machine
        };
        if function.attachment != machine.attachment || !matches_terminal_machine(machine, abi) {
            return Err(
                "mixed structural/scalar object ABI disagrees with canonical Terminal declarations",
            );
        }
    }
    Ok(())
}

fn matches_terminal_machine(
    machine: &TerminalMachine,
    abi: &target_vocabulary::MixedStructuralScalarFunctionAbi,
) -> bool {
    machine.parameters.len() == abi.scalar_parameters.len()
        && machine
            .parameters
            .iter()
            .zip(&abi.scalar_parameters)
            .all(|(declared, retained)| {
                declared.id == retained.value && declared.scalar_type == retained.scalar_type
            })
        && machine.result.scalar_ref().is_some_and(|declared| {
            declared.id == abi.result.value && declared.scalar_type == abi.result.scalar_type
        })
        && machine.structural_parameters.len() == abi.structural_parameters.len()
        && machine
            .structural_parameters
            .iter()
            .zip(&abi.structural_parameters)
            .enumerate()
            .all(|(position, (declared, retained))| {
                usize::try_from(declared.position) == Ok(position)
                    && declared.place == retained.place
                    && declared.structural_type == retained.structural_type
                    && declared.multiplicity == retained.multiplicity
                    && declared.access == retained.access
                    && declared.projected_qualifications == retained.projected_qualifications
            })
}

#[cfg(test)]
mod tests;
