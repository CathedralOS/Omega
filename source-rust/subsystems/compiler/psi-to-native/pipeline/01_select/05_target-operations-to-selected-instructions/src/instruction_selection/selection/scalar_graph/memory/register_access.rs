use super::super::{Builder, SelectedInstructionKind};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use legalized_operations::{LegalizedScalarInstruction, LegalizedScalarInstructionKind};
use semantic_vocabulary::IntegerSign;
use terminal_psi::RegisterOperation;

pub(crate) fn emit(
    function: usize,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<bool, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::RegisterAccess { event, .. } = row.kind else {
        return Ok(false);
    };
    let operation = event.operation();
    let keys = &builder.constraints.keys;
    let key = match operation {
        RegisterOperation::GlobalDescriptorTable(_)
        | RegisterOperation::FxState(_)
        | RegisterOperation::PrivilegeExit(_)
        | RegisterOperation::TaskRegisterActivate
        | RegisterOperation::TaskRegisterRead
        | RegisterOperation::SegmentReload(_)
        | RegisterOperation::SegmentRead(_) => {
            return Err(SelectedInstructionError::custody());
        }
        RegisterOperation::SystemRead(terminal_psi::SystemRegister::Control(_)) => {
            keys.control_register_read
        }
        RegisterOperation::SystemWrite(terminal_psi::SystemRegister::Control(_)) => {
            keys.control_register_write
        }
        RegisterOperation::SystemRead(_) => keys.system_register_read,
        RegisterOperation::SystemWrite(_) => keys.system_register_write,
        RegisterOperation::PortRead => keys.port_register_read,
        RegisterOperation::PortWrite => keys.port_register_write,
        RegisterOperation::ModelSpecificRead => keys.model_specific_read,
        RegisterOperation::ModelSpecificWrite => keys.model_specific_write,
        RegisterOperation::ProcessorHalt => keys.processor_halt,
        RegisterOperation::SwapGsBase => keys.swap_gs_base,
        RegisterOperation::InterruptControl(_) => keys.interrupt_control,
        RegisterOperation::MemoryFence(_) => keys.memory_fence,
    }
    .ok_or_else(|| SelectedInstructionError::unsupported_shape(function))?;
    let matches_carrier = |scalar, bits| {
        matches!(scalar, semantic_vocabulary::ClosedScalarType::Integer(integer)
        if !integer.is_address() && integer.bits() == bits && integer.sign() == IntegerSign::Unsigned)
    };
    let mut registers = Vec::new();
    for (value, carrier) in event.inputs().zip(operation.input_carriers()) {
        let (_, register, _, scalar) = builder
            .resolve(*value)
            .ok_or_else(SelectedInstructionError::custody)?;
        if !matches_carrier(scalar, carrier.bits()) {
            return Err(SelectedInstructionError::custody());
        }
        registers.push(register);
    }
    let output = match (operation.result_carrier(), row.result) {
        (None, None) => None,
        (Some(carrier), Some(result)) if matches_carrier(result.scalar_type, carrier.bits()) => {
            let register =
                builder.register(result.value, result.definition_site, result.scalar_type)?;
            registers.push(register);
            Some((result, register))
        }
        _ => return Err(SelectedInstructionError::custody()),
    };
    builder.emit(
        SelectedInstructionKind::RegisterAccess { operation },
        key,
        &registers,
        operation_provenance(
            row,
            event
                .inputs()
                .copied()
                .chain(output.map(|(result, _)| result.value))
                .collect(),
        ),
    )?;
    if let Some((result, register)) = output {
        builder.definitions.push((
            result.value,
            register,
            result.definition_site,
            result.scalar_type,
        ));
    }
    Ok(true)
}
