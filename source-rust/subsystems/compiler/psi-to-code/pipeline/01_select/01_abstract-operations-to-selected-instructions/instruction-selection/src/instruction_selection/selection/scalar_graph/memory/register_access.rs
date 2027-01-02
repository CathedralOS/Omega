// Lowers `RegisterAccess` operations (prefetches, MSR/control/port/system register accesses, fences, and CPU feature probes) into target-constrained machine instructions.

use super::super::{Builder, SelectedInstructionKind};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use legalized_operations::LegalizedScalarInstructionKind;
use semantic_vocabulary::IntegerSign;
use terminal_psi::RegisterOperation;

// Prefetch is split out from `emit` because resolving its backing pointer
// requires `NativeFunction` structural geometry, which ordinary register
// accesses do not need.
pub(crate) fn emit_prefetch(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<bool, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::RegisterAccess { event, .. } = *row.payload() else {
        return Ok(false);
    };
    let operation = event.operation();
    if let terminal_psi::RegisterAccessEvent::PrefetchRead { source: place, .. } = event {
        if row.result.is_some() {
            return Err(SelectedInstructionError::custody());
        }
        let key = builder
            .constraints
            .prefetch_read
            .ok_or_else(|| SelectedInstructionError::unsupported_shape(function))?;
        let register =
            super::super::structural::byte_views::start_pointer(source, builder, row, place)?;
        builder.emit(
            SelectedInstructionKind::RegisterAccess { operation },
            key,
            &[register],
            operation_provenance(row, []),
        )?;
        return Ok(true);
    }
    Ok(false)
}

pub(crate) fn emit(
    function: usize,
    row: &EmissionRow<'_>,
    preserve_cpu_nop: bool,
    builder: &mut Builder<'_>,
) -> Result<bool, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::RegisterAccess { event, .. } = *row.payload() else {
        return Ok(false);
    };
    let operation = event.operation();
    if operation == RegisterOperation::CpuNop {
        if row.result.is_some() {
            return Err(SelectedInstructionError::custody());
        }
        if !preserve_cpu_nop {
            builder
                .pending_provenance
                .extend_operations([row.operation]);
            builder
                .pending_provenance
                .extend_work(row.work.iter().copied());
            return Ok(true);
        }
    }
    let keys = builder.constraints;
    let matches_carrier = |scalar, bits| {
        matches!(scalar, semantic_vocabulary::ClosedScalarType::Integer(integer)
        if !integer.is_address() && integer.bits() == bits && integer.sign() == IntegerSign::Unsigned)
    };
    // A sealed MSR entry write stores the runtime entry address of `target`
    // rather than an arbitrary integer: we materialize the machine's
    // `NativeCodeLayout` descriptor address, load its entry pointer at offset
    // 0, and hand that pointer to `ModelSpecificWrite`.
    if let terminal_psi::RegisterAccessEvent::ModelSpecificEntryWrite { index, target } = event {
        let write_key = keys
            .model_specific_write
            .ok_or_else(|| SelectedInstructionError::unsupported_shape(function))?;
        let address_key = keys
            .byte_literal_image_address
            .ok_or_else(|| SelectedInstructionError::unsupported_shape(function))?;
        let load_key = keys
            .load64
            .ok_or_else(|| SelectedInstructionError::unsupported_shape(function))?;
        if row.result.is_some() {
            return Err(SelectedInstructionError::custody());
        }
        let (_, index_register, _, scalar) = builder
            .resolve(index)
            .ok_or_else(SelectedInstructionError::custody)?;
        if !matches_carrier(scalar, 32) {
            return Err(SelectedInstructionError::custody());
        }
        let next_instruction = selected_instructions::SelectedInstructionId(
            builder
                .instructions
                .len()
                .try_into()
                .map_err(|_| SelectedInstructionError::custody())?,
        );
        let layout_pointer = super::super::push_scratch(
            &mut builder.registers,
            builder.class,
            IntegerSign::Unsigned,
            next_instruction,
            0,
        )
        .ok_or_else(SelectedInstructionError::custody)?;
        let provenance = operation_provenance(row, []);
        builder.emit_image(
            selected_instructions::SelectedImageAddressReference::NativeCodeLayout {
                machine: target,
            },
            address_key,
            &[layout_pointer],
            provenance.clone(),
        )?;
        let load_instruction = selected_instructions::SelectedInstructionId(
            builder
                .instructions
                .len()
                .try_into()
                .map_err(|_| SelectedInstructionError::custody())?,
        );
        let entry_address = super::super::push_scratch(
            &mut builder.registers,
            builder.class,
            IntegerSign::Unsigned,
            load_instruction,
            1,
        )
        .ok_or_else(SelectedInstructionError::custody)?;
        builder.emit(
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            load_key,
            &[layout_pointer, entry_address],
            provenance,
        )?;
        builder.emit(
            SelectedInstructionKind::RegisterAccess {
                operation: RegisterOperation::ModelSpecificWrite,
            },
            write_key,
            &[index_register, entry_address],
            operation_provenance(row, [index]),
        )?;
        return Ok(true);
    }
    let key = match operation {
        RegisterOperation::GlobalDescriptorTable(_)
        | RegisterOperation::FxState(_)
        | RegisterOperation::PrivilegeExit(_)
        | RegisterOperation::TaskRegisterActivate
        | RegisterOperation::TaskRegisterRead
        | RegisterOperation::SegmentReload(_)
        | RegisterOperation::SegmentRead(_)
        | RegisterOperation::ModelSpecificEntryWrite => {
            return Err(SelectedInstructionError::custody());
        }
        RegisterOperation::SystemRead(terminal_psi::SystemRegister::Control(_)) => {
            keys.control_register_read
        }
        RegisterOperation::SystemWrite(terminal_psi::SystemRegister::Control(_)) => {
            keys.control_register_write
        }
        RegisterOperation::SystemRead(_) | RegisterOperation::Aarch64ReadDit => {
            keys.system_register_read
        }
        RegisterOperation::SystemWrite(_) | RegisterOperation::Aarch64RestoreDit => {
            keys.system_register_write
        }
        RegisterOperation::PortRead
        | RegisterOperation::PortRead16
        | RegisterOperation::PortRead32 => keys.port_register_read,
        RegisterOperation::PortWrite
        | RegisterOperation::PortWrite16
        | RegisterOperation::PortWrite32 => keys.port_register_write,
        RegisterOperation::ModelSpecificRead => keys.model_specific_read,
        RegisterOperation::ModelSpecificWrite => keys.model_specific_write,
        RegisterOperation::CpuFeatureProbe(_) => keys.cpu_feature_probe,
        RegisterOperation::TimeStampCounterRead => keys.time_stamp_counter_read,
        RegisterOperation::PrefetchRead { .. } => unreachable!(),
        RegisterOperation::CpuPause => keys.cpu_pause,
        RegisterOperation::CpuNop => keys.cpu_nop,
        RegisterOperation::ProcessorHalt => keys.processor_halt,
        RegisterOperation::SwapGsBase => keys.swap_gs_base,
        RegisterOperation::SoftwareInterrupt(_) => keys.software_interrupt,
        RegisterOperation::InterruptControl(_) => keys.interrupt_control,
        RegisterOperation::MemoryFence(_)
        | RegisterOperation::Aarch64EnableDit
        | RegisterOperation::Aarch64SpeculationBarrier => keys.memory_fence,
    }
    .ok_or_else(|| SelectedInstructionError::unsupported_shape(function))?;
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
        (Some(carrier), Some(result))
            if matches!(operation, RegisterOperation::CpuFeatureProbe(_))
                && matches!(
                    result.scalar_type,
                    semantic_vocabulary::ClosedScalarType::UnsizedBoolean
                        | semantic_vocabulary::ClosedScalarType::BooleanBits(_)
                )
                || matches_carrier(result.scalar_type, carrier.bits()) =>
        {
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
                .collect::<Vec<_>>(),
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instruction_selection::selection::construction::scalar_graph::structural::access_lifecycles::tests::with_builder;
    use operation_evidence::provenance::ValueDefinitionSite;
    use selected_instructions::{SelectedImageAddressReference, SelectedInstructionKind};
    use semantic_vocabulary::{
        ClosedIntegerType, ClosedScalarType, MachineId, OperationId, ServiceId, ValueId,
    };
    use target::NativeTarget;

    #[test]
    fn prefetch_uses_distinct_offsets_for_inline_byte_views() {
        use super::super::super::structural::transport_register;
        use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometry};
        use crate::instruction_selection::selection::byte_view_homes::ByteViewHomes;
        use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};

        use semantic_vocabulary::{BlockId, PlaceId};

        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            let function = crate::test_support::fixtures::FunctionFixture {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                call_plan: evaluate_call_plan(
                    CallingPolicy::native_for_target(target),
                    &CallSignature {
                        parameters: vec![],
                        result: None,
                    },
                )
                .unwrap(),
                parameters: vec![],
                entry_block: BlockId::new(1).unwrap(),
                structural: None,
                blocks: vec![],
            };
            let geometry = NativeGeometry::new(&[], target).unwrap();
            let fixture = crate::test_support::fixture_slab(function.clone());
            let source = NativeFunction::new(&fixture, &geometry);
            with_builder(target, |builder, base_row| {
                let root = PlaceId::new(1).unwrap();
                let backing_pointer = transport_register(builder, root, 0).unwrap();
                for (index, streaming) in (0..).zip([false, false, true]) {
                    let place = PlaceId::new(index + 2).unwrap();
                    let byte_offset = transport_register(builder, place, 0).unwrap();
                    let byte_length = transport_register(builder, place, 8).unwrap();
                    builder.transport.push_view(ByteViewHomes {
                        place,
                        source: root,
                        root: Some(root),
                        backing_pointer,
                        byte_offset,
                        byte_length,
                        root_length: ValueId::new(1).unwrap(),
                    });
                    let kind = LegalizedScalarInstructionKind::RegisterAccess {
                        service: None,
                        event: terminal_psi::RegisterAccessEvent::PrefetchRead {
                            source: place,
                            streaming,
                        },
                    };
                    let mut row = base_row.with_kind(&kind);
                    row.operation = OperationId::new(index + 1).unwrap();

                    let start = builder.instructions.len();
                    assert!(emit_prefetch(0, &source, &row, builder).unwrap());
                    let [address, hint] = &builder.instructions[start..] else {
                        panic!("expected a view address followed by a prefetch on {target:?}");
                    };
                    assert_eq!(address.kind, SelectedInstructionKind::ByteViewAddress);
                    assert_eq!(address.operands[0].virtual_register, backing_pointer);
                    assert_eq!(address.operands[1].virtual_register, byte_offset);
                    assert_eq!(
                        hint.kind,
                        SelectedInstructionKind::RegisterAccess {
                            operation: RegisterOperation::PrefetchRead { streaming },
                        }
                    );
                    assert_eq!(
                        hint.operands[0].virtual_register,
                        address.operands[2].virtual_register
                    );
                }
            });
        }
    }

    #[test]
    fn sealed_msr_entry_write_selects_native_code_layout_load_and_wrmsr_on_x86_64_and_rejects_arm64()
     {
        let index = ValueId::new(1).unwrap();
        let target_machine = MachineId::new(7).unwrap();
        let u32_ty =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let site = ValueDefinitionSite::FunctionParameter(0);
        let msr_kind = LegalizedScalarInstructionKind::RegisterAccess {
            service: Some(ServiceId::new(1).unwrap()),
            event: terminal_psi::RegisterAccessEvent::ModelSpecificEntryWrite {
                index,
                target: target_machine,
            },
        };

        with_builder(NativeTarget::linux_x64(), |builder, base_row| {
            let mut msr_row = base_row.with_kind(&msr_kind);
            msr_row.operation = OperationId::new(2).unwrap();
            msr_row.result = None;

            let index_register = builder.register(index, site, u32_ty).unwrap();
            builder
                .definitions
                .push((index, index_register, site, u32_ty));
            assert!(emit(0, &msr_row, false, builder).unwrap());
            assert_eq!(builder.instructions.len(), 3);
            assert!(
                matches!(builder.instructions[0].kind,SelectedInstructionKind::ImageAddress {reference} if builder.payloads.image(reference)==Some(SelectedImageAddressReference::NativeCodeLayout{machine:target_machine}))
            );
            let layout_pointer = builder.instructions[0].operands[0].virtual_register;
            assert_eq!(
                builder.instructions[1].kind,
                SelectedInstructionKind::Load64 { byte_offset: 0 }
            );
            assert_eq!(
                builder.instructions[1].operands[0].virtual_register,
                layout_pointer
            );
            let entry_address = builder.instructions[1].operands[1].virtual_register;
            assert_eq!(
                builder.instructions[2].kind,
                SelectedInstructionKind::RegisterAccess {
                    operation: RegisterOperation::ModelSpecificWrite,
                }
            );
            assert_eq!(
                builder.instructions[2].operands[0].virtual_register,
                index_register
            );
            assert_eq!(
                builder.instructions[2].operands[1].virtual_register,
                entry_address
            );
        });

        with_builder(NativeTarget::linux_arm64(), |builder, base_row| {
            let mut msr_row = base_row.with_kind(&msr_kind);
            msr_row.operation = OperationId::new(2).unwrap();
            msr_row.result = None;

            let index_register = builder.register(index, site, u32_ty).unwrap();
            builder
                .definitions
                .push((index, index_register, site, u32_ty));
            assert!(
                emit(0, &msr_row, false, builder).is_err(),
                "aarch64 must refuse x86-64 sealed MSR entry write"
            );
        });
    }
}
