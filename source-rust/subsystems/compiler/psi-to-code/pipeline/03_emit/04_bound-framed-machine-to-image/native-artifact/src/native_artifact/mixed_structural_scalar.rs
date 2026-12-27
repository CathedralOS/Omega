// Rejoins mixed structural/scalar function ABIs retained on an `ObjectArtifact` against their canonical `EmissionFunctionFacts` declarations.

use image_emission::ObjectArtifact;
use target_vocabulary::publication::EmissionFunctionFacts;

pub(super) fn validate(object: &ObjectArtifact) -> Result<(), &'static str> {
    let program = &object.emission_facts().program;
    let mut machines_strictly_sorted: Option<bool> = None;
    for function in object.functions() {
        let Some(abi) = function.mixed_structural_scalar_abi.as_ref() else {
            continue;
        };
        let strictly_sorted = *machines_strictly_sorted.get_or_insert_with(|| {
            program
                .functions
                .windows(2)
                .all(|pair| pair[0].machine < pair[1].machine)
        });
        // Fast-path direct 1-based slot indexing when machine IDs are strictly sorted and dense,
        // falling back to binary search or a linear uniqueness scan when they are not.
        let machine = if strictly_sorted {
            let slot = function.machine.get().saturating_sub(1) as usize;
            if let Some(candidate) = program
                .functions
                .get(slot)
                .filter(|candidate| candidate.machine == function.machine)
            {
                candidate
            } else {
                let Ok(index) = program
                    .functions
                    .binary_search_by_key(&function.machine, |candidate| candidate.machine)
                else {
                    return Err(
                        "mixed structural/scalar object ABI does not rejoin one emitted function",
                    );
                };
                &program.functions[index]
            }
        } else {
            let mut matching = program
                .functions
                .iter()
                .filter(|machine| machine.machine == function.machine);
            let (Some(machine), None) = (matching.next(), matching.next()) else {
                return Err(
                    "mixed structural/scalar object ABI does not rejoin one emitted function",
                );
            };
            machine
        };
        if function.attachment != machine.attachment || !matches_function(machine, abi) {
            return Err("mixed structural/scalar object ABI disagrees with admitted declarations");
        }
    }
    Ok(())
}

fn matches_function(
    machine: &EmissionFunctionFacts,
    abi: &target_vocabulary::MixedStructuralScalarFunctionAbi,
) -> bool {
    machine.parameters.len() == abi.scalar_parameters.len()
        && machine
            .parameters
            .iter()
            .zip(&abi.scalar_parameters)
            .all(|(declared, retained)| {
                declared.value == retained.value && declared.scalar_type == retained.scalar_type
            })
        && machine.result.scalar().is_some_and(|declared| {
            declared.value == abi.result.value && declared.scalar_type == abi.result.scalar_type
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
                    && *declared.projected_qualifications == *retained.projected_qualifications
            })
}

#[cfg(test)]
mod tests;
