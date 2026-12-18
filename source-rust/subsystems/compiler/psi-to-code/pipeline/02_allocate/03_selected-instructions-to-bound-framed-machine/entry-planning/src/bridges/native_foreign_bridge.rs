// Support module for `bridges` that plans the physical adapter frame and
// register/stack transfers for outbound native foreign calls and inline worker jobs.
use calling_conventions::{
    CallSignature, CallingPolicy, EntryControl, MachineRegister, ValueLocation, ValueShape,
    evaluate_call_plan,
};
use post_allocation_machine::adapters::{AdapterInstructions, AdapterOperation};
use semantic_vocabulary::{ClosedScalarType, IntegerSign};
use target::Architecture;

use crate::bridge_values::{
    AlignedHome, Encoding, NativeBridgeEncodingError, ValueStorage, WordLocation, allocate_home,
    allocate_word, is_borrowed, value_storage,
};

use physical_recipes::native_foreign_bridge as recipes;
use recipes::NativeForeignInstructions;
pub use recipes::{NativeForeignBridgeError, NativeForeignBridgeRequest};
pub type NativeForeignBridgePlan = recipes::NativeForeignBridgePlan<crate::PhysicalRecipeOrigin>;
type Error = NativeForeignBridgeError;

impl From<NativeBridgeEncodingError> for Error {
    fn from(error: NativeBridgeEncodingError) -> Self {
        match error {
            NativeBridgeEncodingError::UnsupportedValueTransport => Self::UnsupportedValueTransport,
            NativeBridgeEncodingError::FrameOverflow => Self::FrameOverflow,
            NativeBridgeEncodingError::Encoding => Self::Encoding,
        }
    }
}

struct Argument {
    placement: ValueStorage, // Outgoing ABI register, stack, or indirect storage for this argument.
    extent: u32,             // Byte extent copied from the host argument buffer.
    snapshot: u32,           // Adapter-frame byte offset holding the captured argument snapshot.
}

pub(crate) fn extent(shape: ValueShape) -> u32 {
    if is_borrowed(shape.class) {
        8
    } else {
        shape.byte_size
    }
}

pub type PlannedForeignAdapter = recipes::ForeignAdapterPlan<crate::PhysicalRecipeOrigin>;

pub fn plan_foreign_adapter(
    request: NativeForeignBridgeRequest,
    locator: target::NormalizedForeignLocator,
    application: [u8; 32],
) -> Result<PlannedForeignAdapter, String> {
    if application == [0; 32] || locator.target().native_target() != request.target {
        return Err(
            "foreign ABI adapter has no exact application or matching locator target".into(),
        );
    }
    let bridge = plan_native_foreign_bridge(request)
        .map_err(|reason| format!("foreign runtime adapter physical transport: {reason:?}"))?;
    let imports =
        crate::imports::plan_import_program(bridge.request().target, [locator.clone().into()])?;
    Ok(PlannedForeignAdapter::from_planner(
        crate::PhysicalRecipeOrigin(()),
        recipes::ForeignAdapterParts {
            bridge,
            imports,
            locator,
            application,
        },
    ))
}

pub fn plan_native_foreign_bridge(
    request: NativeForeignBridgeRequest,
) -> Result<NativeForeignBridgePlan, Error> {
    let body = plan_call(&request, None)?;
    Ok(NativeForeignBridgePlan::from_planner(
        crate::PhysicalRecipeOrigin(()),
        NativeForeignInstructions {
            request,
            instructions: body.instructions,
            frame_bytes: body.frame_bytes,
        },
    ))
}

pub(crate) struct CallBody {
    pub instructions: AdapterInstructions, // Physical adapter operations emitted around the foreign `Call`.
    pub frame_bytes: u32, // Total stack frame size in bytes, aligned for the target ABI.
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct InlineJob {
    pub argument: u32, // Byte offset of the single inline argument inside the retained worker frame.
    pub result: u32,   // Byte offset of the inline result slot inside the retained worker frame.
}

/// Both adapters make an ordinary call. A foreign frame holds addresses; a
/// returning worker receives an exclusive retained frame with inline homes.
pub(crate) fn plan_call(
    request: &NativeForeignBridgeRequest,
    retained: Option<InlineJob>,
) -> Result<CallBody, Error> {
    let policy = CallingPolicy::native_for_target(request.target);
    let foreign = &request.foreign.plan().call;
    if request.scalar_parameters.len() != foreign.parameters.len() {
        return Err(Error::ScalarParameterMismatch);
    }
    let mut has_signed_narrow = false;
    for (scalar, parameter) in request.scalar_parameters.iter().zip(&foreign.parameters) {
        if let Some(scalar) = scalar {
            let closed =
                ClosedScalarType::try_from(*scalar).map_err(|_| Error::ScalarParameterMismatch)?;
            if ValueShape::for_closed_scalar(closed) != Some(parameter.shape) {
                return Err(Error::ScalarParameterMismatch);
            }
            if let ClosedScalarType::Integer(integer) = closed
                && integer.sign() == IntegerSign::Signed
                && matches!(integer.bits(), 8 | 16)
            {
                has_signed_narrow = true;
            }
        }
    }
    if foreign.policy != policy
        || foreign.entry_control != EntryControl::CallReturn
        || foreign.stack_alignment != 16
        || !foreign.callback_materializations.is_empty()
    {
        return Err(Error::IncompatiblePlan);
    }
    let entry = evaluate_call_plan(
        policy,
        &CallSignature {
            parameters: vec![ValueShape::integer(8, 8)],
            result: None,
        },
    )
    .map_err(|_| Error::IncompatiblePlan)?;
    let [
        ValueLocation::Register {
            register: frame_register,
            byte_size: 8,
            value_byte_offset: 0,
        },
    ] = entry.parameters[0].locations.as_slice()
    else {
        return Err(Error::IncompatiblePlan);
    };
    let architecture = request.target.architecture;
    let (scratch, address_scratch) = match architecture {
        Architecture::Aarch64 => (MachineRegister::Aarch64X(16), MachineRegister::Aarch64X(17)),
        Architecture::X86_64 => (MachineRegister::X86R10, MachineRegister::X86R11),
        Architecture::Alpha
        | Architecture::Riscv64
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            return Err(Error::IncompatiblePlan);
        }
    };
    let model = match architecture {
        Architecture::Aarch64 => target_aarch64::validated_aarch64_physical_register_model(),
        Architecture::X86_64 => target_x86_64::validated_x86_64_physical_register_model(),
        Architecture::Alpha
        | Architecture::Riscv64
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            return Err(Error::IncompatiblePlan);
        }
    };
    let mut encoding = Encoding {
        architecture,
        model,
        scratch,
        address_scratch,
        aligned_homes: Vec::new(),
    };
    let mut cursor = u32::from(foreign.shadow_bytes);
    let mut arguments = Vec::with_capacity(foreign.parameters.len());
    for parameter in &foreign.parameters {
        let size = extent(parameter.shape);
        let placement = value_storage(parameter, size)?;
        for piece in placement.pieces() {
            if let WordLocation::Stack(offset) = piece.location {
                cursor = cursor.max(
                    offset
                        .checked_add(u32::from(piece.byte_size))
                        .ok_or(Error::FrameOverflow)?,
                );
            }
        }
        if let ValueStorage::Indirect {
            copy_offset: Some(offset),
            ..
        } = &placement
        {
            let alignment = parameter.shape.alignment;
            cursor = cursor.max(
                offset
                    .checked_add(size)
                    .and_then(|end| end.checked_add(u32::from(alignment.saturating_sub(16))))
                    .ok_or(Error::FrameOverflow)?,
            );
            if alignment > 16 {
                if !offset.is_multiple_of(16) {
                    return Err(Error::UnsupportedValueTransport);
                }
                encoding.aligned_homes.push(AlignedHome {
                    offset: *offset,
                    byte_size: size,
                    alignment,
                });
            }
        }
        arguments.push(Argument {
            placement,
            extent: size,
            snapshot: 0,
        });
    }
    let frame_pointer = allocate_word(&mut cursor)?;
    let input_table = if retained.is_none() && !arguments.is_empty() {
        Some((allocate_word(&mut cursor)?, allocate_word(&mut cursor)?))
    } else {
        None
    };
    for (argument, parameter) in arguments.iter_mut().zip(&foreign.parameters) {
        argument.snapshot = allocate_home(
            &mut cursor,
            argument.extent,
            parameter.shape.alignment.max(8),
            &mut encoding.aligned_homes,
        )?;
    }
    let result = foreign
        .result
        .as_ref()
        .map(|value| value_storage(value, extent(value.shape)))
        .transpose()?;
    if retained.is_some() && result.as_ref().is_some_and(ValueStorage::is_indirect) {
        return Err(Error::UnsupportedValueTransport);
    }
    let output_pointer = result
        .as_ref()
        .filter(|_| retained.is_none())
        .map(|_| allocate_word(&mut cursor))
        .transpose()?;
    let result_snapshot = match (&result, &foreign.result) {
        (Some(storage), Some(value)) if !storage.is_indirect() || retained.is_some() => {
            if !storage.is_indirect()
                && storage
                    .pieces()
                    .iter()
                    .any(|piece| matches!(piece.location, WordLocation::Stack(_)))
            {
                return Err(Error::UnsupportedValueTransport);
            }
            Some(allocate_home(
                &mut cursor,
                extent(value.shape),
                value.shape.alignment.max(8),
                &mut encoding.aligned_homes,
            )?)
        }
        _ => None,
    };
    let continuation = (architecture == Architecture::Aarch64)
        .then(|| allocate_word(&mut cursor))
        .transpose()?;
    let frame_bytes = cursor
        .checked_add(15)
        .map(|size| size & !15)
        .and_then(|size| {
            size.checked_add(if architecture == Architecture::X86_64 {
                8
            } else {
                0
            })
        })
        .filter(|size| *size <= i32::MAX as u32)
        .ok_or(Error::FrameOverflow)?;
    let interval = frame_admission::frame_layout::stack_commit_granule_bytes(request.target)
        .ok_or(Error::IncompatiblePlan)?;
    let touches = if u64::from(frame_bytes) > interval {
        u32::try_from(u64::from(frame_bytes).div_ceil(interval))
            .map_err(|_| Error::FrameOverflow)?
    } else {
        0
    };
    let mut bytes = AdapterInstructions::new(architecture);
    bytes.frame(frame_bytes, interval, touches, true);
    if let Some(offset) = continuation {
        encoding.memory(&mut bytes, MachineRegister::Aarch64X(30), offset, 8, false)?;
    }
    encoding.memory(&mut bytes, *frame_register, frame_pointer, 8, false)?;
    if let Some((input_array, _)) = input_table {
        encoding.memory(&mut bytes, address_scratch, frame_pointer, 8, true)?;
        encoding.pointer_memory(
            &mut bytes,
            runtime_abi::NATIVE_FOREIGN_FRAME_ARGUMENTS_BYTE_OFFSET,
            8,
            true,
        )?;
        encoding.memory(&mut bytes, scratch, input_array, 8, false)?;
    }
    if let Some(offset) = output_pointer {
        encoding.memory(&mut bytes, address_scratch, frame_pointer, 8, true)?;
        encoding.pointer_memory(
            &mut bytes,
            runtime_abi::NATIVE_FOREIGN_FRAME_RESULT_BYTE_OFFSET,
            8,
            true,
        )?;
        encoding.memory(&mut bytes, scratch, offset, 8, false)?;
    }
    for (ordinal, argument) in arguments.iter().enumerate() {
        if let Some(homes) = retained {
            if ordinal != 0 {
                return Err(Error::IncompatiblePlan);
            }
            encoding.copy_indirect_at(
                &mut bytes,
                argument.snapshot,
                frame_pointer,
                homes.argument,
                argument.extent,
                true,
            )?;
            continue;
        }
        let (input_array, input_pointer) = input_table.ok_or(Error::IncompatiblePlan)?;
        let offset = u32::try_from(ordinal)
            .ok()
            .and_then(|n| n.checked_mul(8))
            .ok_or(Error::FrameOverflow)?;
        encoding.memory(&mut bytes, address_scratch, input_array, 8, true)?;
        encoding.pointer_memory(&mut bytes, offset, 8, true)?;
        encoding.memory(&mut bytes, scratch, input_pointer, 8, false)?;
        encoding.copy_indirect(
            &mut bytes,
            argument.snapshot,
            input_pointer,
            argument.extent,
            true,
        )?;
    }
    // Populate all outgoing stack slots and indirect copies before loading any
    // outgoing argument registers so scratch registers (such as x86-64 r10/r11)
    // can also carry authored policy arguments without being clobbered.
    for argument in &arguments {
        encoding.distribute_argument_memory(
            &mut bytes,
            &argument.placement,
            argument.snapshot,
            argument.extent,
        )?;
    }
    if let (Some(ValueStorage::Indirect { pointer, .. }), Some(output)) = (&result, output_pointer)
        && let WordLocation::Stack(offset) = pointer.location
    {
        encoding.copy_word(&mut bytes, output, offset, 8)?;
    }
    if let (Some(ValueStorage::Indirect { pointer, .. }), Some(snapshot)) =
        (&result, result_snapshot)
        && matches!(pointer.location, WordLocation::Stack(_))
    {
        encoding.place_address(&mut bytes, pointer.location, snapshot)?;
    }
    for address_scratch_only in [false, true] {
        for argument in &arguments {
            encoding.distribute_argument_registers(
                &mut bytes,
                &argument.placement,
                argument.snapshot,
                address_scratch_only,
            )?;
        }
        if let (Some(ValueStorage::Indirect { pointer, .. }), Some(output)) =
            (&result, output_pointer)
            && let WordLocation::Register(register) = pointer.location
            && (register == encoding.address_scratch) == address_scratch_only
        {
            encoding.memory(&mut bytes, register, output, 8, true)?;
        }
        if let (Some(ValueStorage::Indirect { pointer, .. }), Some(snapshot)) =
            (&result, result_snapshot)
            && let WordLocation::Register(register) = pointer.location
            && (register == encoding.address_scratch) == address_scratch_only
        {
            encoding.address_register(&mut bytes, register, snapshot)?;
        }
    }
    // Narrow signed integers (`i8`/`i16`) were loaded as raw 1- or 2-byte
    // pieces from the snapshot; sign-extend their argument registers before
    // the foreign call.
    if has_signed_narrow {
        for (argument, scalar) in arguments.iter().zip(&request.scalar_parameters) {
            if let Some(Ok(ClosedScalarType::Integer(integer))) =
                scalar.map(ClosedScalarType::try_from)
                && integer.sign() == IntegerSign::Signed
                && matches!(integer.bits(), 8 | 16)
            {
                for piece in argument.placement.pieces() {
                    if let WordLocation::Register(register) = piece.location {
                        extend_signed_scalar(&encoding, &mut bytes, register, integer.bits())?;
                    }
                }
            }
        }
    }
    bytes.push(AdapterOperation::Call);
    if let (Some(storage), Some(snapshot), Some(value)) =
        (&result, result_snapshot, &foreign.result)
    {
        if let ValueStorage::Direct(pieces) = storage {
            encoding.capture_registers(&mut bytes, pieces, snapshot)?;
        }
        let (pointer, member) = match retained {
            Some(homes) => (frame_pointer, homes.result),
            None => (output_pointer.ok_or(Error::IncompatiblePlan)?, 0),
        };
        encoding.copy_indirect_at(
            &mut bytes,
            snapshot,
            pointer,
            member,
            extent(value.shape),
            false,
        )?;
    }
    if let Some(offset) = continuation {
        encoding.memory(&mut bytes, MachineRegister::Aarch64X(30), offset, 8, true)?;
    }
    bytes.frame(frame_bytes, interval, touches, false);
    bytes.push(AdapterOperation::Return);
    Ok(CallBody {
        instructions: bytes,
        frame_bytes,
    })
}

fn extend_signed_scalar(
    encoding: &Encoding,
    instructions: &mut AdapterInstructions,
    register: MachineRegister,
    bits: u16,
) -> Result<(), Error> {
    if !matches!(bits, 8 | 16) {
        return Err(Error::ScalarParameterMismatch);
    }
    encoding.view(register)?;
    instructions.push(AdapterOperation::SignExtend { register, bits });
    Ok(())
}
