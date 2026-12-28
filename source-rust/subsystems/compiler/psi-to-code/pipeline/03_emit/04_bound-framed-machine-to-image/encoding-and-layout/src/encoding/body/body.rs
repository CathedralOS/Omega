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

pub(crate) mod batch_encoder;
mod control_encoding;
pub(crate) mod frame_protocol;
#[path = "row_encoding/row_encoding.rs"]
mod row_encoding;

use batch_encoder::encode_functions;

use crate::encoding::{BoundForm, sealed::BoundFormSealed};
use encoded_body::EncodedFunctionBody;
use encoding_admission::{
    OptimizedSelectedFormEncodingError, frame_address, program_context,
    validate_current_selected_form_encoding,
};
use machine_code::{SelectedFormEncoding, TargetFrameLayoutPlan};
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
