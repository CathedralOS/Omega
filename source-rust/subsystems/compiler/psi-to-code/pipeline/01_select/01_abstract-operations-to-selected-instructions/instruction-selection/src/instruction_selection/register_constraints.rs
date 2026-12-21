// Pins live incoming function parameters to the fixed machine registers dictated
// by their calling convention or hardware entry contract.

use crate::input::BoundExecutionPlan;
use crate::instruction_selection::selection::value_transport;
use selected_instructions::{SelectedFixedInputConstraint, SelectedSelectionConstraints};
use semantic_vocabulary::MachineId;
use target_vocabulary::MachineRegister;

use register_environment::ValidatedTargetRegisterEnvironment;

pub(crate) fn selection_constraints(
    legalized: &BoundExecutionPlan<'_>,
    environment: &ValidatedTargetRegisterEnvironment,
) -> SelectedSelectionConstraints {
    let plan = legalized.plan();
    let mut fixed_inputs = Vec::new();
    let mut assembly_values = Vec::new();
    for function in &plan.scalar_functions {
        let abi = plan.function_abi(function.machine);
        assembly_values.clear();
        if let Some(abi) = abi {
            assembly_values.extend(
                abi.assembly_register_versions
                    .iter()
                    .map(|version| version.value),
            );
        }
        let required = value_transport::required_values(
            function,
            &assembly_values,
            value_transport::DemandInputs {
                publication: plan.publication.function(function.machine),
                allow_scalar_cleanup: legalized.target_scalar_cleanup,
                byte_slice_aliases: None,
                ranges: None,
            },
        );
        let fn_start = fixed_inputs.len();
        if let Some(hardware_entry) = abi.and_then(|abi| abi.assembly_hardware_entry) {
            // x86-64 `syscall` clobbers `rcx` (saved RIP) and `r11` (saved RFLAGS) in
            // hardware, so a 3-parameter syscall handler receives those two values in
            // fixed registers rather than through the ordinary calling convention.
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
                            fn_start,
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
                            fn_start,
                            environment,
                            function.machine,
                            parameter.value,
                            index,
                            *register,
                        );
                    }
                    calling_conventions::ValueLocation::Stack { .. }
                    | calling_conventions::ValueLocation::Indirect { .. } => {}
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
    fn_start: usize,
    environment: &ValidatedTargetRegisterEnvironment,
    machine: MachineId,
    source_value: semantic_vocabulary::ValueId,
    parameter_index: usize,
    register: MachineRegister,
) {
    // Deduplicate only within the current function's slice (`fn_start..`) so
    // we avoid scanning constraints already emitted for earlier functions.
    if inputs[fn_start..].iter().any(|input| {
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
