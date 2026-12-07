//! Pin live incoming parameters to the registers required by their calling convention.
use crate::input::BoundExecutionPlan;
use selected_instructions::{SelectedFixedInputConstraint, SelectedSelectionConstraints};
use semantic_vocabulary::MachineId;
use target_vocabulary::MachineRegister;

use register_environment::ValidatedTargetRegisterEnvironment;

pub(crate) fn selection_constraints(
    legalized: &BoundExecutionPlan<'_>,
    environment: &ValidatedTargetRegisterEnvironment,
) -> SelectedSelectionConstraints {
    let mut fixed_inputs = Vec::new();
    for function in &legalized.plan().scalar_functions {
        let assembly_values: Vec<semantic_vocabulary::ValueId> = legalized
            .plan()
            .function_abi(function.machine)
            .map(|abi| {
                abi.assembly_register_versions
                    .iter()
                    .map(|version| version.value)
                    .collect()
            })
            .unwrap_or_default();
        let required =
            crate::instruction_selection::selection::value_transport::required_values_with_publication(
                function,
                &assembly_values,
                legalized.plan().publication.function(function.machine),
            );
        if let Some(hardware_entry) = legalized
            .plan()
            .function_abi(function.machine)
            .and_then(|abi| abi.assembly_hardware_entry)
        {
            if hardware_entry == terminal_psi::AssemblyHardwareEntry::Syscall
                && function.parameters.len() == 3
            {
                for (index, register) in [
                    (0usize, MachineRegister::X86Rcx),
                    (1usize, MachineRegister::X86R11),
                ] {
                    let parameter = &function.parameters[index];
                    if required.contains(&parameter.value) {
                        push_fixed_input(
                            &mut fixed_inputs,
                            environment,
                            function.machine,
                            parameter.value,
                            index,
                            register,
                        );
                    }
                }
            }
            continue;
        }
        for (index, parameter) in function.parameters.iter().enumerate() {
            if !required.contains(&parameter.value) {
                continue;
            }
            for location in &parameter.placement.locations {
                match location {
                    calling_conventions::ValueLocation::Register { register, .. }
                    | calling_conventions::ValueLocation::Indirect {
                        pointer: calling_conventions::IndirectPointerLocation::Register(register),
                        ..
                    } => {
                        push_fixed_input(
                            &mut fixed_inputs,
                            environment,
                            function.machine,
                            parameter.value,
                            index,
                            *register,
                        );
                    }
                    _ => {}
                }
            }
        }
    }
    SelectedSelectionConstraints {
        keys: environment.selected_keys(),
        fixed_inputs,
    }
}

fn push_fixed_input(
    inputs: &mut Vec<SelectedFixedInputConstraint>,
    environment: &ValidatedTargetRegisterEnvironment,
    machine: MachineId,
    source_value: semantic_vocabulary::ValueId,
    parameter_index: usize,
    register: MachineRegister,
) {
    if inputs.iter().any(|input| {
        input.machine == machine
            && input.source_value == source_value
            && input.parameter_index == parameter_index
            && input.register == register
    }) {
        return;
    }
    let Some(fixed_view) = environment.fixed_register_view(register) else {
        return;
    };
    inputs.push(SelectedFixedInputConstraint {
        machine,
        source_value,
        parameter_index,
        register,
        fixed_view,
    });
}
