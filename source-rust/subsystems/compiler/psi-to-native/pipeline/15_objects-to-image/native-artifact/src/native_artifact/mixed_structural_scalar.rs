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
    for function in object
        .functions()
        .iter()
        .filter(|function| function.mixed_structural_scalar_abi.is_some())
    {
        let matching = module
            .machines
            .iter()
            .filter(|machine| machine.id == function.machine)
            .collect::<Vec<_>>();
        let [machine] = matching.as_slice() else {
            return Err("mixed structural/scalar object ABI does not rejoin one Terminal machine");
        };
        if function.attachment != machine.attachment
            || !matches_terminal_machine(
                machine,
                function
                    .mixed_structural_scalar_abi
                    .as_ref()
                    .expect("filtered mixed structural/scalar ABI exists"),
            )
        {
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
