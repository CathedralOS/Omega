// We encode a `BoundFunctionBody` into an `EncodedFunctionBody` in three
// phases: encode any bound fixed-activation call routines, encode the frame
// protocols and import/provider bindings (`frame_protocol::encode_function_frame`),
// and encode every selected instruction row across all functions
// (`encode_program` / `compute`) into a shared `SelectedFormEncodedRowStore`.
// When multiple workers are available and at least two functions are present,
// we encode functions in parallel into per-function stores and merge them back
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
    OptimizedSelectedFormEncodingError, counts_of, exit_requirements, frame_address,
    layout_requirements, program_context, validate_current_selected_form_encoding,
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
    let artifact = compute(&input.instructions, &input.frame)?;
    let program = Arc::new(artifact);
    if audit {
        validate_current_selected_form_encoding(&input.instructions, &input.frame, &program)?;
    }
    let context = Arc::new(program_context(
        &input.instructions,
        Arc::clone(&input.frame_demands),
        machine_code::SelectedFormEncodingHandle::of(&program),
    ));
    Ok(machine_code::EncodedMachineProgram {
        bindings: input.bindings,
        exit_requirements: Arc::new(
            exit_requirements::prepare_exit_requirements(&input.instructions, &program)
                .map_err(OptimizedSelectedFormEncodingError::ExitRequirements)?,
        ),
        fragment_origins: input.fragment_origins,
        layout_requirements: Arc::new(layout_requirements::prepare_layout_requirements(
            &input.instructions,
        )),
        frame_demands: input.frame_demands,
        storage: input.storage,
        context,
        frame: input.frame,
        protocol: input.protocol,
        encoding: program,
    })
}

fn compute(
    input: &post_allocation_machine::PostAllocationMachineProgram,
    shared_frame: &Arc<TargetFrameLayoutPlan>,
) -> Result<SelectedFormEncoding, OptimizedSelectedFormEncodingError> {
    let frame = Some(&**shared_frame);
    let machine = &input.machine;
    let physical = input.physical();
    frame_address::validate_frame_root(machine, frame)?;
    if machine.physical_register_model != physical.identity() {
        return Err(OptimizedSelectedFormEncodingError::PhysicalModelMismatch);
    }
    let target = machine.target;
    let row_count: usize = machine
        .functions
        .iter()
        .flat_map(|machine_function| &machine_function.blocks)
        .map(|machine_block| machine_block.instructions.len())
        .sum();
    if input.functions.len() != machine.functions.len() {
        return Err(OptimizedSelectedFormEncodingError::FunctionRosterMismatch);
    }
    let encode_function =
        |function: &selected_instructions::SelectedFunction,
         machine_function: &post_allocation_machine::PostAllocationMachineFunction,
         geometry: Option<&machine_code::FunctionTargetFrameLayout>,
         local_rows: &mut Vec<machine_code::SelectedFormEncodingRow>,
         local_encoded: &mut SelectedFormEncodedRowStore|
         -> Result<(), OptimizedSelectedFormEncodingError> {
            if function.machine != machine_function.machine
                || function.blocks.len() != machine_function.blocks.len()
            {
                return Err(OptimizedSelectedFormEncodingError::FunctionRosterMismatch);
            }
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
                    let address = frame_address::resolve_with_geometry(
                        machine_function,
                        geometry,
                        machine_instruction,
                    )?;
                    // The resolved address must satisfy the frame-space equation
                    // admission states; this is cheap and runs on every build.
                    frame_address::validate_address_with_geometry(
                        machine_function,
                        geometry,
                        machine_instruction,
                        address,
                    )?;
                    local_rows.push(row_encoding::encode_row(
                        target,
                        operation,
                        machine_instruction,
                        physical,
                        &function.normalized_foreign_calls,
                        address,
                        local_encoded,
                    )?);
                }
            }
            Ok(())
        };
    let (rows, mut encoded) = if worker_budget::current_workers() > 1 && input.functions.len() >= 2
    {
        use worker_budget::prelude::*;
        let mut jobs: Vec<(usize, usize)> = machine
            .functions
            .iter()
            .enumerate()
            .map(|(idx, mf)| {
                let count: usize = mf.blocks.iter().map(|b| b.instructions.len()).sum();
                (idx, count)
            })
            .collect();
        // Sort longest-first so one large function starts immediately instead
        // of stalling the tail of the worker pool after small functions finish.
        jobs.sort_unstable_by(|&(a_idx, a_len), &(b_idx, b_len)| {
            (b_len, a_idx).cmp(&(a_len, b_idx))
        });
        let mut encoded_functions: Vec<(
            usize,
            Result<
                (
                    Vec<machine_code::SelectedFormEncodingRow>,
                    SelectedFormEncodedRowStore,
                ),
                OptimizedSelectedFormEncodingError,
            >,
        )> = jobs
            .into_par_iter()
            .with_max_len(1)
            .map(|(idx, count)| {
                let mut local_rows = Vec::with_capacity(count);
                let mut local_encoded = SelectedFormEncodedRowStore::with_row_capacity(count);
                let res = encode_function(
                    &input.functions[idx],
                    &machine.functions[idx],
                    frame.and_then(|plan| plan.functions.get(idx)),
                    &mut local_rows,
                    &mut local_encoded,
                );
                local_encoded.seal();
                (idx, res.map(|()| (local_rows, local_encoded)))
            })
            .collect();
        encoded_functions.sort_unstable_by_key(|(idx, _)| *idx);
        let mut rows = Vec::with_capacity(row_count);
        let mut encoded = SelectedFormEncodedRowStore::with_row_capacity(row_count);
        for (_, item) in encoded_functions {
            let (mut local_rows, local_encoded) = item?;
            encoded.append_from(&local_encoded, &mut local_rows);
            rows.extend(local_rows);
        }
        (rows, encoded)
    } else {
        let mut rows = Vec::with_capacity(row_count);
        let mut encoded = SelectedFormEncodedRowStore::with_row_capacity(row_count);
        for (idx, (function, machine_function)) in
            input.functions.iter().zip(&machine.functions).enumerate()
        {
            encode_function(
                function,
                machine_function,
                frame.and_then(|plan| plan.functions.get(idx)),
                &mut rows,
                &mut encoded,
            )?;
        }
        (rows, encoded)
    };
    encoded.seal();
    let counts = counts_of(&rows)?;
    Ok(SelectedFormEncoding {
        machine: post_allocation_machine::PostAllocationMachinePlanHandle::of(machine),
        rows,
        encoded: Arc::new(encoded),
        frame: Some(Arc::clone(shared_frame)),
        counts,
    })
}
