// We encode a `BoundFunctionBody` into an `EncodedFunctionBody` in three
// phases: encode any bound fixed-activation call routines, encode the frame
// protocols and import/provider bindings (`frame_protocol::encode_function_frame`),
// and encode every selected instruction row across all functions
// (`encode_program` / `compute`) into a shared `SelectedFormEncodedRowStore`.
// When multiple workers are available and at least two functions are present,
// we encode adjacent functions in parallel batches and merge them back
// in original function order so emitted bytes and handles stay deterministic.
//
// Every build checks per-row encoding contracts (declared byte length, encoded
// effects, external operands, and the frame-address equation) as rows are
// emitted. Full `encoding_admission` replay (re-encoding and re-hashing every
// row) runs only when `requirements.capture_original` marks the body for audit.

mod control_encoding;
mod frame_protocol;
#[path = "row_encoding/row_encoding.rs"]
mod row_encoding;

use crate::encoding::{BoundForm, sealed::BoundFormSealed};
use encoded_body::EncodedFunctionBody;
use encoding_admission::{
    OptimizedSelectedFormEncodingError, counts_of, frame_address, program_context,
    validate_current_selected_form_encoding,
};
use machine_code::{SelectedFormEncodedRowStore, SelectedFormEncoding, TargetFrameLayoutPlan};
use selected_instructions::terminator_instruction;
use std::sync::Arc;

pub use frame_protocol::FunctionBodyEncodingError;

impl<FrameOrigin, ImportOrigin, Installations, Publication> BoundFormSealed
    for bound_framed_machine::BoundFunctionBody<
        FrameOrigin,
        ImportOrigin,
        Installations,
        Publication,
    >
{
    type Encoded = EncodedFunctionBody<machine_code::layout::EncodedBodyPublication<Publication>>;
    type Error = FunctionBodyEncodingError;

    fn encode_bound(self) -> Result<Self::Encoded, Self::Error> {
        encode_bound_function_body(self)
    }
}

impl<FrameOrigin, ImportOrigin, Installations, Publication> BoundForm
    for bound_framed_machine::BoundFunctionBody<
        FrameOrigin,
        ImportOrigin,
        Installations,
        Publication,
    >
{
}

fn encode_bound_function_body<FrameOrigin, ImportOrigin, Installations, Publication>(
    body: bound_framed_machine::BoundFunctionBody<
        FrameOrigin,
        ImportOrigin,
        Installations,
        Publication,
    >,
) -> Result<
    EncodedFunctionBody<machine_code::layout::EncodedBodyPublication<Publication>>,
    FunctionBodyEncodingError,
> {
    let (program, fixed_activation_plans, requirements) = body.into_encoding_parts();
    let fixed_activations: Arc<[encoded_body::entries::IssuedFixedActivationCall]> =
        fixed_activation_plans
            .iter()
            .map(crate::encoding::entries::fixed_activation::encode_call)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|_| {
                FunctionBodyEncodingError::FixedActivation(
                    "could not encode the checked fixed activation routine",
                )
            })?
            .into();
    let original = requirements.capture_original(&program.frame.instructions);
    let audit = original.is_some();
    let input = frame_protocol::encode_function_frame(program, audit)?;
    let current = encode_program(input, audit).map_err(FunctionBodyEncodingError::Encoding)?;
    let contracts = requirements
        .finish(&current, original)
        .map_err(FunctionBodyEncodingError::BodyContracts)?;
    Ok(EncodedFunctionBody::from_encoding(
        encoded_body::issuer::ENCODER,
        current,
        contracts,
        fixed_activations,
    ))
}

/// Encode every row and publish the encoded program.
///
/// `compute` enforces each row's encoding contracts as it encodes: byte length
/// against the declared size, encoded effects against the allocator's
/// alternative, external operands, and the frame-address equation. Replaying
/// the program through encoding admission re-encodes every row and re-hashes
/// the artifact to compare it with itself, so only an audited body (`audit`,
/// set when the body retains its originals) pays for that replay.
fn encode_program(
    input: machine_code::FramedMachineProgram,
    audit: bool,
) -> Result<machine_code::EncodedMachineProgram, OptimizedSelectedFormEncodingError> {
    let artifact = compute(
        &input.instructions,
        &input.frame,
        &input.frame_demands,
        audit,
    )?;
    let program = Arc::new(artifact);
    if audit {
        validate_current_selected_form_encoding(&input.instructions, &input.frame, &program)?;
    }
    let context = Arc::new(program_context(
        &input.instructions,
        Arc::clone(&input.frame_demands),
        machine_code::SelectedFormEncodingHandle::of(&program),
    ));
    let machine_code::FramedMachineProgram {
        bindings,
        frame_demands,
        storage,
        instructions,
        frame,
        protocol,
    } = input;
    Ok(machine_code::EncodedMachineProgram {
        bindings,
        source: Arc::new(instructions),
        frame_demands,
        storage,
        context,
        frame,
        protocol,
        encoding: program,
    })
}

fn compute(
    input: &post_allocation_machine::PostAllocationMachineProgram,
    shared_frame: &Arc<TargetFrameLayoutPlan>,
    demands: &Arc<machine_code::frame_demands::MachineFrameDemands>,
    audit: bool,
) -> Result<SelectedFormEncoding, OptimizedSelectedFormEncodingError> {
    let frame = Some(&**shared_frame);
    let machine = &input.machine;
    let physical = input.physical();
    frame_address::validate_frame_root(machine, frame, (!audit).then_some(demands.as_ref()))?;
    if machine.physical_register_model != physical.identity() {
        return Err(OptimizedSelectedFormEncodingError::PhysicalModelMismatch);
    }
    encode_functions(&input.functions, machine, physical, shared_frame)
}

fn encode_functions(
    functions: &selected_instructions::SelectedFunctions,
    machine: &Arc<post_allocation_machine::PostAllocationMachinePlan>,
    physical: &register_model::ValidatedPhysicalRegisterModel,
    shared_frame: &Arc<TargetFrameLayoutPlan>,
) -> Result<SelectedFormEncoding, OptimizedSelectedFormEncodingError> {
    let target = machine.target;
    let row_count = machine.rows.instruction_count();
    if functions.len() != machine.functions().len() {
        return Err(OptimizedSelectedFormEncodingError::FunctionRosterMismatch);
    }
    let encode_function =
        |function: &selected_instructions::SelectedFunction,
         machine_function: &post_allocation_machine::PostAllocationMachineFunction,
         geometry: Option<&machine_code::FunctionTargetFrameLayout>,
         local_rows: &mut Vec<machine_code::SelectedFormEncodingRow>,
         local_encoded: &mut SelectedFormEncodedRowStore,
         control_forms: &mut row_encoding::ControlFormTable,
         x86_64_scratch: &mut isa_x86_64::X86_64SelectedFormScratch,
         slot_table: &mut frame_address::FunctionSlotTable|
         -> Result<(), OptimizedSelectedFormEncodingError> {
            if function.machine != machine_function.machine
                || function.blocks.len() != machine_function.blocks.len()
            {
                return Err(OptimizedSelectedFormEncodingError::FunctionRosterMismatch);
            }
            slot_table.prepare(machine_function, geometry);
            for (block, machine_block) in function.blocks.iter().zip(&machine_function.blocks) {
                if block.id != machine_block.block
                    || block.instructions.len() + 1 != machine_block.instructions.len()
                {
                    return Err(OptimizedSelectedFormEncodingError::BlockRosterMismatch);
                }
                for (operation, machine_instruction) in block
                    .instructions
                    .iter()
                    .chain(std::iter::once(terminator_instruction(&block.terminator)))
                    .zip(&machine_block.instructions)
                {
                    if operation.id != machine_instruction.instruction {
                        return Err(OptimizedSelectedFormEncodingError::InstructionRosterMismatch);
                    }
                    let address = frame_address::resolve_and_validate(
                        machine_function,
                        geometry,
                        &machine_instruction,
                        slot_table,
                    )?;
                    local_rows.push(row_encoding::encode_row(
                        &row_encoding::RowEncodingInputs {
                            target,
                            selected: operation,
                            machine: &machine_instruction,
                            physical,
                            foreign_calls: &function.normalized_foreign_calls,
                            address,
                        },
                        &mut row_encoding::RowEncodingScratch {
                            encoded: local_encoded,
                            control_forms,
                            x86_64_scratch,
                        },
                    )?);
                }
            }
            Ok(())
        };
    use worker_budget::prelude::*;
    let machines = machine.functions();
    let ranges = optimization_core::function_ranges::instruction_ranges(
        machines
            .iter()
            .map(|function| function.instructions().len()),
        worker_budget::current_workers(),
    );
    let parts = ranges
        .into_par_iter()
        .map(|(range, capacity)| {
            let mut rows = Vec::with_capacity(capacity);
            let mut encoded = SelectedFormEncodedRowStore::with_row_capacity(capacity);
            let mut control_forms = row_encoding::ControlFormTable::new();
            let mut x86_64_scratch = isa_x86_64::X86_64SelectedFormScratch::new();
            let mut slot_table = frame_address::FunctionSlotTable::new();
            for index in range {
                let machine_function = machines
                    .get(index)
                    .ok_or(OptimizedSelectedFormEncodingError::FunctionRosterMismatch)?;
                encode_function(
                    &functions[index],
                    &machine_function,
                    shared_frame.functions.get(index),
                    &mut rows,
                    &mut encoded,
                    &mut control_forms,
                    &mut x86_64_scratch,
                    &mut slot_table,
                )?;
            }
            Ok::<_, OptimizedSelectedFormEncodingError>((rows, encoded))
        })
        .collect::<Result<Vec<_>, _>>()?;
    // Deferred controls and call/address fixups stay in their row positions.
    // Only byte, address and interned footprint handles are local to a range.
    let mut parts = parts.into_iter();
    let (mut rows, mut encoded) = parts.next().unwrap_or_default();
    rows.reserve_exact(row_count - rows.len());
    encoded.reserve_bytes(
        parts
            .as_slice()
            .iter()
            .map(|(_, store)| store.byte_len())
            .sum(),
    );
    encoded.reserve_addresses(
        parts
            .as_slice()
            .iter()
            .map(|(_, store)| store.address_len())
            .sum(),
    );
    for (mut local_rows, store) in parts {
        encoded.append_from(&store, &mut local_rows);
        rows.append(&mut local_rows);
    }
    let counts = counts_of(&rows)?;
    encoded.seal();
    Ok(SelectedFormEncoding {
        machine: post_allocation_machine::PostAllocationMachinePlanHandle::of(machine),
        rows,
        encoded: Arc::new(encoded),
        frame: Some(Arc::clone(shared_frame)),
        counts,
    })
}
