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
    let (exit_requirements, layout_requirements) =
        if worker_budget::current_workers() > 1 && input.instructions.functions.len() >= 2 {
            worker_budget::join(
                || exit_requirements::prepare_exit_requirements(&input.instructions, &program),
                || layout_requirements::prepare_layout_requirements(&input.instructions),
            )
        } else {
            (
                exit_requirements::prepare_exit_requirements(&input.instructions, &program),
                layout_requirements::prepare_layout_requirements(&input.instructions),
            )
        };
    let exit_requirements =
        Arc::new(exit_requirements.map_err(OptimizedSelectedFormEncodingError::ExitRequirements)?);
    let layout_requirements = Arc::new(layout_requirements);
    let machine_code::FramedMachineProgram {
        bindings,
        fragment_origins,
        frame_demands,
        storage,
        instructions,
        frame,
        protocol,
    } = input;
    parallel_drop_post_allocation_program(instructions);
    Ok(machine_code::EncodedMachineProgram {
        bindings,
        exit_requirements,
        fragment_origins,
        layout_requirements,
        frame_demands,
        storage,
        context,
        frame,
        protocol,
        encoding: program,
    })
}

fn parallel_drop_post_allocation_program(
    program: post_allocation_machine::PostAllocationMachineProgram,
) {
    if worker_budget::current_workers() <= 1 || program.functions.len() < 2 {
        drop(program);
        return;
    }
    use worker_budget::prelude::*;
    let post_allocation_machine::PostAllocationMachineProgram {
        contracts,
        psi: _,
        work_schedule: _,
        entry: _,
        machine,
        environment,
        preservation,
        publication,
        phase: _,
        mut functions,
        identity: _,
    } = program;
    // Release this handle's shared function pages first so `machine.selected`
    // can unwrap its pages uniquely when no audit snapshot retains them.
    let direct_functions = functions.take_owned_entries();
    drop(functions);
    worker_budget::join(
        || {
            if let Some(plan) = Arc::into_inner(machine) {
                let post_allocation_machine::PostAllocationMachinePlan {
                    selected,
                    homes: _,
                    post_allocation_manifest,
                    target: _,
                    register_environment: _,
                    physical_register_model: _,
                    register_constraints: _,
                    machine_effect_catalog: _,
                    choice_rule: _,
                    functions: machine_functions,
                } = plan;
                worker_budget::join(
                    || {
                        machine_functions
                            .into_par_iter()
                            .with_min_len(128)
                            .for_each(drop)
                    },
                    || {
                        worker_budget::join(
                            || {
                                if let Some(mut selected_plan) = Arc::into_inner(selected) {
                                    let owned = selected_plan.functions.take_owned_entries();
                                    worker_budget::join(
                                        || owned.into_par_iter().with_min_len(128).for_each(drop),
                                        || drop(selected_plan),
                                    );
                                }
                            },
                            || drop(post_allocation_manifest),
                        );
                    },
                );
            }
        },
        || {
            worker_budget::join(
                || {
                    direct_functions
                        .into_par_iter()
                        .with_min_len(128)
                        .for_each(drop)
                },
                || {
                    worker_budget::join(
                        || {
                            drop(preservation);
                            drop(environment);
                        },
                        || {
                            drop(contracts);
                            drop(publication);
                        },
                    );
                },
            );
        },
    );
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
    encode_functions(&input.functions, machine, physical, shared_frame)
}

fn encode_functions(
    functions: &selected_instructions::SelectedFunctions,
    machine: &Arc<post_allocation_machine::PostAllocationMachinePlan>,
    physical: &register_model::ValidatedPhysicalRegisterModel,
    shared_frame: &Arc<TargetFrameLayoutPlan>,
) -> Result<SelectedFormEncoding, OptimizedSelectedFormEncodingError> {
    let target = machine.target;
    let row_count: usize = machine
        .functions
        .iter()
        .flat_map(|machine_function| &machine_function.blocks)
        .map(|machine_block| machine_block.instructions.len())
        .sum();
    if functions.len() != machine.functions.len() {
        return Err(OptimizedSelectedFormEncodingError::FunctionRosterMismatch);
    }
    let encode_function =
        |function: &selected_instructions::SelectedFunction,
         machine_function: &post_allocation_machine::PostAllocationMachineFunction,
         geometry: Option<&machine_code::FunctionTargetFrameLayout>,
         local_rows: &mut Vec<machine_code::SelectedFormEncodingRow>,
         local_encoded: &mut SelectedFormEncodedRowStore,
         control_forms: &mut row_encoding::ControlFormTable|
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
                    local_rows.push(row_encoding::encode_row_with_control_forms(
                        target,
                        operation,
                        machine_instruction,
                        physical,
                        &function.normalized_foreign_calls,
                        address,
                        local_encoded,
                        control_forms,
                    )?);
                }
            }
            Ok(())
        };
    let (rows, mut encoded, counts) = if worker_budget::current_workers() > 1
        && functions.len() >= 2
    {
        use worker_budget::prelude::*;
        // Adjacent small functions share the same byte arena and footprint
        // table. Keep large functions independent and start the largest jobs
        // first. Larger batches reduce serial footprint-table merges while
        // keeping every core busy; counts are fused per batch.
        let target_rows = row_count
            .div_ceil(worker_budget::current_workers() * 4)
            .min(65536);
        let mut jobs = Vec::new();
        let mut first = 0;
        let mut pending = 0;
        for (index, function) in machine.functions.iter().enumerate() {
            let count = function
                .blocks
                .iter()
                .map(|block| block.instructions.len())
                .sum::<usize>();
            if index > first && pending + count > target_rows {
                jobs.push((first..index, pending));
                first = index;
                pending = 0;
            }
            pending += count;
        }
        jobs.push((first..functions.len(), pending));
        jobs.sort_unstable_by_key(|(range, count)| (std::cmp::Reverse(*count), range.start));
        let mut batches: Vec<_> = jobs
            .into_par_iter()
            .with_max_len(1)
            .map(|(mut range, count)| {
                let start = range.start;
                let mut local_rows = Vec::with_capacity(count);
                let mut local_encoded = SelectedFormEncodedRowStore::with_row_capacity(count);
                let mut control_forms = row_encoding::ControlFormTable::new();
                let result = range.try_for_each(|index| {
                    encode_function(
                        &functions[index],
                        &machine.functions[index],
                        shared_frame.functions.get(index),
                        &mut local_rows,
                        &mut local_encoded,
                        &mut control_forms,
                    )
                });
                local_encoded.seal();
                let outcome = result.and_then(|()| {
                    let local_counts = counts_of(&local_rows)?;
                    Ok((local_rows, local_encoded, local_counts))
                });
                (start, outcome)
            })
            .collect();
        batches.sort_unstable_by_key(|(start, _)| *start);
        let mut encoded = SelectedFormEncodedRowStore::with_row_capacity(row_count);
        let mut counts = machine_code::SelectedFormEncodingCounts::default();
        let mut ready = Vec::with_capacity(batches.len());
        let mut total_encoded_bytes = 0usize;
        let mut total_addresses = 0usize;
        for (_, item) in batches {
            let (local_rows, local_encoded, local_counts) = item?;
            total_encoded_bytes += local_encoded.byte_len();
            total_addresses += local_encoded.address_len();
            ready.push((local_rows, local_encoded));
            counts.ordinary_encoded += local_counts.ordinary_encoded;
            counts.ordinary_deferred_control += local_counts.ordinary_deferred_control;
            counts.ordinary_encoded_call_templates += local_counts.ordinary_encoded_call_templates;
            counts.ordinary_deferred_internal_control +=
                local_counts.ordinary_deferred_internal_control;
            counts.ordinary_internal_fixups += local_counts.ordinary_internal_fixups;
            counts.ordinary_normalized_foreign_import_fixups +=
                local_counts.ordinary_normalized_foreign_import_fixups;
            counts.ordinary_image_address_fixups += local_counts.ordinary_image_address_fixups;
        }
        encoded.reserve_bytes(total_encoded_bytes);
        encoded.reserve_addresses(total_addresses);
        let mut remaps = Vec::with_capacity(ready.len());
        let mut encoded_shards = Vec::with_capacity(ready.len());
        for (local_rows, local_encoded) in ready {
            let (byte_base, address_base, handle_map) = encoded.merge_store(&local_encoded);
            remaps.push((local_rows, byte_base, address_base, handle_map));
            encoded_shards.push(local_encoded);
        }
        worker_budget::join(
            || {
                remaps.par_iter_mut().for_each(
                    |(local_rows, byte_base, address_base, handle_map)| {
                        SelectedFormEncodedRowStore::remap_rows(
                            local_rows,
                            *byte_base,
                            *address_base,
                            handle_map,
                        );
                    },
                );
            },
            || encoded_shards.into_par_iter().for_each(drop),
        );
        let mut rows = Vec::with_capacity(row_count);
        for (local_rows, _, _, _) in remaps {
            rows.extend(local_rows);
        }
        (rows, encoded, counts)
    } else {
        let mut rows = Vec::with_capacity(row_count);
        let mut encoded = SelectedFormEncodedRowStore::with_row_capacity(row_count);
        let mut control_forms = row_encoding::ControlFormTable::new();
        for (index, (function, machine_function)) in
            functions.iter().zip(&machine.functions).enumerate()
        {
            encode_function(
                function,
                machine_function,
                shared_frame.functions.get(index),
                &mut rows,
                &mut encoded,
                &mut control_forms,
            )?;
        }
        let counts = counts_of(&rows)?;
        (rows, encoded, counts)
    };
    encoded.seal();
    Ok(SelectedFormEncoding {
        machine: post_allocation_machine::PostAllocationMachinePlanHandle::of(machine),
        rows,
        encoded: Arc::new(encoded),
        frame: Some(Arc::clone(shared_frame)),
        counts,
    })
}
