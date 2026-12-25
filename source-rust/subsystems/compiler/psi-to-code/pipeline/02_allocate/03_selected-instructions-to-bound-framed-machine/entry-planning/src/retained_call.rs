// Test-support helper for `entry-planning`: packs inline returning-job record
// homes and plans their ABI bridge (not a Fixed activation or host-stack permit).
use crate::native_foreign_bridge::{NativeForeignBridgeError as Error, NativeForeignBridgeRequest};
use calling_conventions::{ValueClass, ValueShape};
use post_allocation_machine::adapters::AdapterInstructions;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReturningJobHomes {
    argument: u32, // Byte offset of the scalar job argument home (>= 8; word 0 holds BACKING_LENGTH).
    result: u32,   // Byte offset of the scalar result home following `argument`.
    bytes: u32,    // Total packed record size in bytes.
    alignment: u16, // Power-of-two base alignment required for the record (at least 8).
}

impl ReturningJobHomes {
    /// The returned loan has the caller's full original length, not just
    /// the prefix used by the worker. The first word retains that length.
    pub const BACKING_LENGTH: u32 = 0;

    pub const fn argument_offset(&self) -> u32 {
        self.argument
    }
    pub const fn result_offset(&self) -> u32 {
        self.result
    }
    pub const fn byte_size(&self) -> u32 {
        self.bytes
    }
    pub const fn alignment(&self) -> u16 {
        self.alignment
    }

    pub fn fits(&self, base: u64, length: u64) -> bool {
        base != 0
            && base.is_multiple_of(u64::from(self.alignment))
            && u64::from(self.bytes) <= length
            && base.checked_add(length).is_some()
    }

    fn pack(argument: Option<ValueShape>, result: Option<ValueShape>) -> Result<Self, Error> {
        let mut end = 8u32;
        let mut alignment = 8u16;
        let mut add = |shape: Option<ValueShape>| {
            let Some(shape) = shape else { return Ok(end) };
            if !matches!(shape.class, ValueClass::Integer | ValueClass::Float)
                || !shape.alignment.is_power_of_two()
                || shape.byte_size == 0
            {
                return Err(Error::UnsupportedValueTransport);
            }
            alignment = alignment.max(shape.alignment);
            let offset = end
                .checked_next_multiple_of(u32::from(shape.alignment))
                .ok_or(Error::FrameOverflow)?;
            end = offset
                .checked_add(shape.byte_size)
                .ok_or(Error::FrameOverflow)?;
            Ok(offset)
        };
        let argument = add(argument)?;
        let result = add(result)?;
        Ok(Self {
            argument,
            result,
            bytes: end,
            alignment,
        })
    }
}

/// The direct call instruction has one relocation. The image producer must
/// link it to the prepared worker's checked entry. No address is read from
/// the job and this recipe alone grants no right to step an owner.
#[derive(Debug, Clone)]
pub struct ReturningJobBridge {
    homes: ReturningJobHomes, // Packed argument/result offsets inside the caller-supplied job record.
    instructions: AdapterInstructions, // Lowered ABI marshal sequence containing one direct-call relocation.
    frame_bytes: u32,                  // Stack frame size required by the marshal sequence itself.
}

impl ReturningJobBridge {
    pub const fn homes(&self) -> ReturningJobHomes {
        self.homes
    }
    pub fn instructions(&self) -> &AdapterInstructions {
        &self.instructions
    }
    pub const fn frame_bytes(&self) -> u32 {
        self.frame_bytes
    }
}

/// The entry takes one record address in the ordinary ABI. Its caller must
/// establish that the record fits these homes and remains exclusive during
/// the call. This adapter does not allocate backing or check its length.
pub fn plan_returning_job_bridge(
    request: &NativeForeignBridgeRequest,
) -> Result<ReturningJobBridge, Error> {
    if request.target.pointer_size != 8 || request.target.pointer_alignment != 8 {
        return Err(Error::IncompatiblePlan);
    }
    let call = &request.foreign.plan().call;
    let argument = match (
        call.parameters.as_slice(),
        request.scalar_parameters.as_slice(),
    ) {
        ([], []) => None,
        ([job], [Some(_)]) => Some(job.shape),
        _ => return Err(Error::UnsupportedValueTransport),
    };
    let homes = ReturningJobHomes::pack(argument, call.result.as_ref().map(|result| result.shape))?;
    let code = crate::native_foreign_bridge::plan_call(
        request,
        Some(crate::native_foreign_bridge::InlineJob {
            argument: homes.argument,
            result: homes.result,
        }),
    )?;
    Ok(ReturningJobBridge {
        homes,
        instructions: code.instructions,
        frame_bytes: code.frame_bytes,
    })
}
