// We close foreign-call transport into `PhysicalForeignCallPlans` (`capture`)
// while physical frame planning still owns selected instructions, virtual
// register origins, and target frame layouts. For each `NormalizedForeignCall`
// in every function, we validate:
// - target and entry mechanism, invocation provenance, and roster ordinal,
// - descriptor-input bounds guards (`descriptor_input`),
// - scalar argument transport (`arguments`) and scalar/structural result
//   capture (`results`),
// - durable scalar-home byte offsets (`durable_home_offsets`), structural
//   result stack placement, and caller live stack bytes,
// - floating-point control save/restore envelopes (`floating_control`).
// All ordering constraints are recorded as `InstructionSpanObligation`s.

// We only validate and record physical call plans and span obligations here;
// we do not rewrite instructions or resolve final machine-code addresses
// (publication resolves the carried spans later).

// Unit tests live in `scalar_normalization_tests.rs` and `width_tests.rs`.

use ForeignCallPlanError as ObjectError;
use calling_conventions::ValueLocation;
use machine_code::foreign_call_plans::*;
use semantic_vocabulary::{MachineId, ScalarType};
use target_vocabulary::CallSiteOwner;

mod descriptor_input;

pub fn durable_home_offsets(
    function: &selected_instructions::SelectedFunction,
) -> Vec<(semantic_vocabulary::OperationId, u32)> {
    let mut producers = Vec::new();
    for contract in &function.calls {
        if let Some(placement) = &contract.call.result_placement
            && let target_vocabulary::CallSiteOwner::Operation(operation) = contract.owner
        {
            producers.push((contract.instruction, operation, placement.shape.byte_size));
        }
    }
    for record in &function.normalized_foreign_calls {
        if let Some(home) = record.call.result.scalar_home() {
            producers.push((
                record.instruction,
                home.defining_operation,
                home.shape.byte_size,
            ));
        }
        for argument in record.call.scalar_arguments.iter() {
            if let target_vocabulary::TargetUnitScalarArgumentSource::Home(requirement) =
                argument.source
            {
                let Some(instruction) = producer_instruction(
                    function,
                    requirement.defining_operation,
                    requirement.source_value,
                ) else {
                    continue;
                };
                producers.push((
                    instruction,
                    requirement.defining_operation,
                    requirement.shape.byte_size,
                ));
            }
        }
    }
    if producers.len() > 1 {
        if !producers.windows(2).all(|pair| pair[0].0.0 <= pair[1].0.0) {
            producers.sort_by_key(|(instruction, _, _)| instruction.0);
        }
        producers.dedup_by_key(|(_, operation, _)| *operation);
    }
    // Pack durable scalar homes on 8-byte boundaries in instruction order;
    // return an empty vector if offset arithmetic overflows.
    let mut cursor = 0u32;
    let mut offsets = Vec::with_capacity(producers.len());
    for (_, operation, byte_size) in producers {
        let Some(aligned) = cursor.checked_add(7).map(|cursor| cursor & !7) else {
            return Vec::new();
        };
        cursor = aligned;
        offsets.push((operation, cursor));
        let Some(next) = cursor.checked_add(byte_size) else {
            return Vec::new();
        };
        cursor = next;
    }
    offsets
}

pub fn producer_instruction(
    function: &selected_instructions::SelectedFunction,
    operation: semantic_vocabulary::OperationId,
    source_value: semantic_vocabulary::ValueId,
) -> Option<selected_instructions::SelectedInstructionId> {
    function
        .calls
        .iter()
        .filter_map(|contract| {
            contract
                .owner
                .operation()
                .map(|operation| (operation, contract.instruction))
        })
        .chain(
            function
                .normalized_foreign_calls
                .iter()
                .filter_map(|record| {
                    record
                        .invocation_site
                        .operation()
                        .map(|operation| (operation, record.instruction))
                }),
        )
        .find(|(candidate, _)| *candidate == operation)
        .map(|(_, instruction)| instruction)
        .or_else(|| scalar_observation_producer(function, operation, source_value))
}

pub(crate) fn scalar_observation_producer(
    function: &selected_instructions::SelectedFunction,
    operation: semantic_vocabulary::OperationId,
    source_value: semantic_vocabulary::ValueId,
) -> Option<selected_instructions::SelectedInstructionId> {
    let mut producers = function.instructions().filter(|instruction| {
        instruction
            .provenance
            .operations_slice()
            .contains(&operation)
            && instruction.operands.iter().any(|operand| {
                function
                    .virtual_registers
                    .get(operand.virtual_register.0 as usize)
                    .is_some_and(|register| {
                        register.origin
                            == selected_instructions::VirtualRegisterOrigin::InstructionResult {
                                instruction: instruction.id,
                                source_value,
                            }
                    })
            })
    });
    let producer = producers.next()?;
    if producers.next().is_some() {
        return None;
    }
    Some(producer.id)
}

pub fn foreign_result_operand_count(
    record: &selected_instructions::SelectedNormalizedForeignCall,
) -> Option<usize> {
    match (
        &record.call.result,
        &record.call.binding.boundary_entry_plan.call.result,
    ) {
        (target_vocabulary::TargetBoundaryResult::Unit, None) => Some(0),
        (target_vocabulary::TargetBoundaryResult::Scalar(_), Some(_)) => Some(1),
        (
            target_vocabulary::TargetBoundaryResult::Structural(_)
            | target_vocabulary::TargetBoundaryResult::ScalarReference { .. },
            Some(placement),
        ) => match placement.locations.as_slice() {
            [
                ValueLocation::Indirect {
                    pointer: calling_conventions::IndirectPointerLocation::Register(_),
                    ..
                },
            ] => Some(1),
            locations
                if !locations.is_empty()
                    && locations
                        .iter()
                        .all(|location| matches!(location, ValueLocation::Register { .. })) =>
            {
                Some(locations.len())
            }
            _ => None,
        },
        _ => None,
    }
}

fn scalar_result_normalization_kind(
    scalar_type: ScalarType,
    indirect: bool,
) -> Option<selected_instructions::SelectedInstructionKind> {
    use selected_instructions::SelectedInstructionKind as Kind;
    use semantic_vocabulary::IntegerSign;
    // Indirect float results arrive in memory via pointer rather than in a
    // floating-point register, so normalizing the transport uses `CopyI64`.
    if indirect && matches!(scalar_type, ScalarType::IeeeFloat(_)) {
        return Some(Kind::CopyI64);
    }
    match scalar_type {
        ScalarType::UnsizedBoolean | ScalarType::Callable(_) => None,
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32) => {
            Some(Kind::Float32ToBits)
        }
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64) => {
            Some(Kind::Float64ToBits)
        }
        ScalarType::BooleanBits(width) => match width.bits() {
            8 => Some(Kind::ZeroExtendU8),
            16 => Some(Kind::ZeroExtendU16),
            32 => Some(Kind::ZeroExtendU32),
            64 => Some(Kind::CopyI64),
            _ => None,
        },
        ScalarType::Integer(integer) => match (integer.sign(), integer.bits()) {
            (IntegerSign::Unsigned, Some(8)) => Some(Kind::ZeroExtendU8),
            (IntegerSign::Unsigned, Some(16)) => Some(Kind::ZeroExtendU16),
            (IntegerSign::Unsigned, Some(32)) => Some(Kind::ZeroExtendU32),
            (IntegerSign::Unsigned, Some(64)) | (IntegerSign::Signed, Some(64)) => {
                Some(Kind::CopyI64)
            }
            (IntegerSign::Signed, Some(8)) => Some(Kind::SignExtendI8),
            (IntegerSign::Signed, Some(16)) => Some(Kind::SignExtendI16),
            (IntegerSign::Signed, Some(32)) => Some(Kind::SignExtendI32),
            _ => None,
        },
    }
}

fn scalar_shape(scalar_type: ScalarType) -> Option<calling_conventions::ValueShape> {
    calling_conventions::ValueShape::for_scalar(scalar_type)
}

fn rematerializes_argument(
    instruction: &selected_instructions::SelectedInstruction,
    register: &selected_instructions::VirtualRegister,
    source: target_vocabulary::TargetUnitScalarArgumentSource,
) -> bool {
    use register_model::RegisterOperandAccess;
    use selected_instructions::{SelectedInstructionKind, VirtualRegisterOrigin};
    let target_vocabulary::TargetUnitScalarArgumentSource::IntegerImmediate {
        source_value,
        value,
        ..
    } = source
    else {
        return false;
    };
    let [output] = instruction.operands.as_slice() else {
        return false;
    };
    instruction.kind
        == SelectedInstructionKind::MaterializeI64 {
            value: selected_instructions::SelectedInt64Immediate::from_integer_value(value)
                .expect("selected immediate fits 64 bits"),
        }
        && output.virtual_register == register.id
        && output.access == RegisterOperandAccess::Def
        && output.class == register.class
        && output.fixed_view.is_none()
        && output.tied_to.is_none()
        && !output.early_clobber
        && register.entry_fixed_view.is_none()
        && register.scalar_type == source.scalar_type()
        && register.origin
            == VirtualRegisterOrigin::InstructionResult {
                instruction: instruction.id,
                source_value,
            }
        && instruction.implicit_uses.is_empty()
        && instruction.implicit_defs.is_empty()
        && instruction.clobbers.is_empty()
        && instruction.provenance.operations_slice().is_empty()
        && instruction.provenance.edges_slice().is_empty()
        && !instruction.provenance.has_any_obligations()
        && instruction.provenance.work_slice().is_empty()
        && instruction.provenance.values_slice() == [source_value]
}

pub fn scalar_call_result_producer(
    function: &selected_instructions::SelectedFunction,
    home: &target_vocabulary::TargetUnitScalarHomeRequirement,
) -> bool {
    let mut internal = function.calls.iter().filter(|contract| {
        contract.owner == target_vocabulary::CallSiteOwner::Operation(home.defining_operation)
    });
    let mut foreign = function
        .normalized_foreign_calls
        .iter()
        .filter(|record| record.invocation_site.operation() == Some(home.defining_operation));
    let (producer, result_home) = match (internal.next(), foreign.next()) {
        (Some(contract), None) if internal.next().is_none() => (contract.instruction, None),
        (None, Some(record)) if foreign.next().is_none() => {
            (record.instruction, Some(record.call.result.scalar_home()))
        }
        (None, None) => {
            let Some(producer) =
                scalar_observation_producer(function, home.defining_operation, home.source_value)
            else {
                return false;
            };
            (producer, None)
        }
        _ => return false,
    };
    if let Some(recorded) = result_home
        && recorded != Some(home)
    {
        return false;
    }
    let Some(producer) = function
        .blocks
        .instruction_positions()
        .position(producer)
        .map(|(block, position)| &function.blocks[block].instructions[position])
    else {
        return false;
    };
    producer.operands.iter().any(|operand| {
        function
            .virtual_registers
            .get(operand.virtual_register.0 as usize)
            .is_some_and(|register| {
                register.origin
                    == selected_instructions::VirtualRegisterOrigin::InstructionResult {
                        instruction: producer.id,
                        source_value: home.source_value,
                    }
            })
    })
}

pub fn foreign_invocation_provenance_matches(
    provenance: &selected_instructions::SelectedInstructionProvenance,
    site: semantic_vocabulary::InvocationSite,
) -> bool {
    match site {
        semantic_vocabulary::InvocationSite::InvokeNoNormal(_)
        | semantic_vocabulary::InvocationSite::Cleanup { .. } => false,
        semantic_vocabulary::InvocationSite::Operation(operation) => {
            provenance.operations_slice().last() == Some(&operation)
                && provenance.edges_slice().is_empty()
                && provenance.work_settles_only_claimed_sites()
        }
        semantic_vocabulary::InvocationSite::ExternalCompletion(edge) => {
            provenance.edges_slice() == [edge] && provenance.work_settles_only_claimed_sites()
        }
    }
}

mod arguments;
mod results;
use arguments::foreign_scalar_argument_custody;
use results::foreign_scalar_result_custody;

mod floating_control;

pub(crate) fn capture_function(
    target: target::NativeTarget,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    contracts: &selected_instructions::SelectedProgramContracts,
    function: &selected_instructions::SelectedFunction,
    frame: Option<&machine_code::FunctionTargetFrameLayout>,
    custody: &mut Vec<PhysicalForeignCallPlan>,
) -> Result<(), ForeignCallPlanError> {
    if function.normalized_foreign_calls.is_empty() {
        return Ok(());
    }
    let keys = environment.selected_keys();
    let rows = selected_instructions::calls::normalized_foreign::return_transport::SpillRows {
        word: keys
            .load64_frame
            .and_then(|key| environment.constraint(key)),
        float_load: keys
            .load_float64_frame
            .and_then(|key| environment.constraint(key)),
        float_store: keys
            .store_float64_frame
            .and_then(|key| environment.constraint(key)),
    };
    let architecture = target.architecture;
    let home_offsets = durable_home_offsets(function);
    let roster = crate::instruction_roster::SelectedInstructionRoster::new(function.blocks.iter());
    let publication = contracts.publication().function(function.machine);
    for (ordinal, record) in function.normalized_foreign_calls.iter().enumerate() {
        let owner = CallSiteOwner::from(record.invocation_site);
        let invalid = |reason| ObjectError::InvalidForeignCallProjection {
            caller: function.machine,
            owner,
            reason,
        };
        if record.call.binding.native_target() != Some(target)
            || !record.call.binding.has_valid_entry_mechanism()
        {
            return Err(invalid(
                "binding target or native entry mechanism does not match",
            ));
        }
        let (block, instruction) = roster
            .unique_body_instruction(record.instruction)
            .ok_or_else(|| invalid("selected call instruction is missing or repeated"))?;
        let mut spans = Vec::new();
        descriptor_input::project(&roster, block, record, &mut spans)
            .ok_or_else(|| invalid("descriptor input guard does not match the selected call"))?;
        if !foreign_invocation_provenance_matches(&instruction.provenance, record.invocation_site) {
            return Err(invalid(
                "selected call instruction lost its invocation provenance",
            ));
        }
        if !matches!(
            instruction.kind,
            selected_instructions::SelectedInstructionKind::NormalizedForeignCall {
                boundary, ordinal: actual,
            } if boundary == record.call.boundary && usize::try_from(actual) == Ok(ordinal)
        ) {
            return Err(invalid(
                "selected call boundary or roster ordinal does not match",
            ));
        }
        if record.invocation_site.operation().is_none()
            && (record.transport.controls.is_some()
                || !record.transport.result_capture.is_empty()
                || roster
                    .position_in(block, record.instruction)
                    .and_then(|position| position.checked_add(1))
                    != Some(block.instructions.len()))
        {
            return Err(invalid(
                "external completion must end the block without return transport",
            ));
        }
        let scalar_arguments = foreign_scalar_argument_custody(
            &roster,
            function,
            block,
            record,
            instruction,
            &home_offsets,
            rows,
            function.machine,
            owner,
            |operand, register| operand.fixed_view == environment.fixed_register_view(register),
        )?;
        let scalar_result = foreign_scalar_result_custody(
            &roster,
            function,
            block,
            record,
            &home_offsets,
            function.machine,
            owner,
            &mut spans,
        )?;
        let site = match record.invocation_site {
            semantic_vocabulary::InvocationSite::Operation(operation) => {
                target_vocabulary::publication::PsiProvenance::Operation(operation)
            }
            semantic_vocabulary::InvocationSite::ExternalCompletion(edge) => {
                target_vocabulary::publication::PsiProvenance::Edge(edge)
            }
            semantic_vocabulary::InvocationSite::InvokeNoNormal(_)
            | semantic_vocabulary::InvocationSite::Cleanup { .. } => {
                return Err(ObjectError::ForeignCallOwnerNotInProvenance {
                    caller: function.machine,
                    owner,
                });
            }
        };
        let operation_ordinal = publication
            .and_then(|publication| publication.ordinal(site))
            .ok_or(ObjectError::ForeignCallOwnerNotInProvenance {
                caller: function.machine,
                owner,
            })? as usize;
        let Some(frame) = frame else {
            return Err(invalid("caller frame is missing or repeated"));
        };
        if let Some(home) = record.call.result.structural_home() {
            let slot = selected_instructions::LocalStorageSlotId::Structural {
                operation: record
                    .invocation_site
                    .operation()
                    .ok_or_else(|| invalid("structural result has no source operation"))?,
                place: home.place(),
            };
            let mut homes = frame
                .local_storage_slots
                .iter()
                .filter(|home| home.id == slot);
            let Some(placed) = homes.next() else {
                return Err(invalid(
                    "structural result storage is missing from the frame",
                ));
            };
            let shape = home.layout.shape();
            if homes.next().is_some()
                || placed.size_bytes != shape.byte_size
                || placed.alignment_bytes != shape.alignment
                || placed.frame_offset_bytes < frame.outgoing_abi_area.byte_size
                || !placed
                    .frame_offset_bytes
                    .is_multiple_of(u64::from(shape.alignment))
                || placed
                    .frame_offset_bytes
                    .checked_add(u64::from(shape.byte_size))
                    .is_none_or(|end| end > frame.frame_size_bytes)
            {
                return Err(invalid(
                    "structural result storage has the wrong frame extent or alignment",
                ));
            }
        }
        // On x86-64, a native `call` pushes an 8-byte return address onto
        // the committed stack; system calls do not.
        let committed = frame
            .frame_size_bytes
            .checked_sub(frame.red_zone_resident_bytes)
            .and_then(|extent| {
                extent.checked_add(
                    if record.call.binding.system_call().is_none()
                        && architecture == target::Architecture::X86_64
                    {
                        8
                    } else {
                        0
                    },
                )
            })
            .ok_or(ObjectError::TextSizeOverflow)?;
        let caller_live_bytes =
            u32::try_from(committed).map_err(|_| ObjectError::TextSizeOverflow)?;
        let controls = if record.call.binding.requires_floating_control_preservation()
            && record.invocation_site.operation().is_some()
        {
            Some(
                floating_control::derive(function, block, frame, record, &roster, &mut spans)
                    .map_err(invalid)?,
            )
        } else {
            if !record.call.callbacks.is_empty() {
                return Err(invalid(
                    "callback addresses require an operation-owned native stack call",
                ));
            }
            None
        };
        custody.push(PhysicalForeignCallPlan {
            machine: function.machine,
            block: block.id,
            ordinal,
            record: record.clone(),
            operand_views: instruction
                .operands
                .iter()
                .map(|operand| operand.fixed_view)
                .collect(),
            operand_accesses: instruction
                .operands
                .iter()
                .map(|operand| operand.access)
                .collect(),
            operation_ordinal,
            caller_live_bytes,
            arguments: scalar_arguments,
            result: scalar_result,
            floating_control: controls,
            spans,
        });
    }
    Ok(())
}

pub(crate) fn finalize_foreign_calls(
    psi: terminal_psi::TerminalPsiIdentity,
    target: target::NativeTarget,
    post_allocation_machine: post_allocation_machine::PostAllocationMachinePlanHandle,
    custody: Vec<PhysicalForeignCallPlan>,
) -> Result<PhysicalForeignCallPlans, ForeignCallPlanError> {
    for (index, row) in custody.iter().enumerate() {
        if custody[..index].iter().any(|prior| {
            prior.machine == row.machine
                && prior.record.invocation_site == row.record.invocation_site
        }) {
            return Err(ObjectError::DuplicateForeignCallOwner {
                caller: row.machine,
                owner: row.record.invocation_site.into(),
            });
        }
    }
    Ok(PhysicalForeignCallPlans {
        psi,
        target,
        post_allocation_machine,
        calls: custody,
    })
}

pub fn capture(
    selected: &post_allocation_machine::PostAllocationMachineProgram,
    layout: &machine_code::TargetFrameLayoutPlan,
) -> Result<PhysicalForeignCallPlans, ForeignCallPlanError> {
    let mut custody = Vec::new();
    for function in selected.functions.iter() {
        if function.normalized_foreign_calls.is_empty() {
            continue;
        }
        let mut frames = layout
            .functions
            .iter()
            .filter(|frame| frame.machine == function.machine);
        let frame = match (frames.next(), frames.next()) {
            (Some(frame), None) => Some(frame),
            _ => None,
        };
        capture_function(
            selected.target,
            &selected.environment,
            &selected.contracts,
            function,
            frame,
            &mut custody,
        )?;
    }
    finalize_foreign_calls(
        selected.psi,
        selected.target,
        post_allocation_machine::PostAllocationMachinePlanHandle::of(&selected.machine),
        custody,
    )
}

#[cfg(test)]
mod scalar_normalization_tests;

#[cfg(test)]
mod width_tests;
