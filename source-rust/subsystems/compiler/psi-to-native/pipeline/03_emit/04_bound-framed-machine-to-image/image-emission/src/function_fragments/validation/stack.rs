use super::super::source::CallStackEdge;
use super::{Error, host};
use crate::{ObjectScalarCallStack, ObjectScalarStack, ObjectUnitCallStack, ObjectUnitStack};
use target::Architecture;

pub(super) fn validate(
    unit: bool,
    geometry: (u64, u16, bool),
    architecture: Architecture,
    temporary_bytes: u32,
    calls: &[CallStackEdge],
    unit_stack: Option<ObjectUnitStack>,
    scalar_stack: Option<ObjectScalarStack>,
    unit_call_stacks: &[ObjectUnitCallStack],
    scalar_call_stacks: &[ObjectScalarCallStack],
) -> Result<(), Error> {
    let (frame_bytes, alignment, contains_call) = geometry;
    if (unit && (!scalar_call_stacks.is_empty() || unit_call_stacks.len() != calls.len()))
        || (!unit && (!unit_call_stacks.is_empty() || scalar_call_stacks.len() != calls.len()))
        || alignment == 0
    {
        return Err(Error::Mismatch("shared call stack roster changed"));
    }
    let return_bytes = match architecture {
        Architecture::X86_64 => 8u64,
        Architecture::Aarch64 | Architecture::Wasm32 | Architecture::Wasm64 => 0,
    };
    let mut peak = frame_bytes
        .checked_add(u64::from(temporary_bytes))
        .ok_or(Error::Overflow)?;
    let mut decomposition_ok = true;
    let edges = unit_call_stacks
        .iter()
        .map(|row| {
            (
                row.owner,
                row.target,
                row.text_offset,
                row.caller_live_bytes,
                Some((row.active_frame_bytes, row.transient_bytes)),
            )
        })
        .chain(scalar_call_stacks.iter().map(|row| {
            (
                row.owner,
                row.target,
                row.text_offset,
                row.caller_live_bytes,
                None,
            )
        }));
    for ((owner, target, text_offset, caller_live_bytes, decomposition), call) in edges.zip(calls) {
        let expected_live = if call.tail_call {
            0
        } else {
            if !contains_call {
                return Err(Error::Mismatch(
                    "shared call prefix differs from its validated frame and call",
                ));
            }
            frame_bytes
                .checked_add(return_bytes)
                .ok_or(Error::Overflow)?
        };
        if owner != call.owner
            || target != call.callee
            || text_offset != host(call.section_offset)?
            || u64::from(caller_live_bytes) != expected_live
            || !caller_live_bytes.is_multiple_of(u32::from(alignment))
        {
            return Err(Error::Mismatch(
                "shared call prefix differs from its validated frame and call",
            ));
        }
        if let Some((active_frame_bytes, transient_bytes)) = decomposition {
            let (expected_frame, expected_transient) = if call.tail_call {
                (0, 0)
            } else {
                (frame_bytes, return_bytes)
            };
            if u64::from(active_frame_bytes) != expected_frame
                || u64::from(transient_bytes) != expected_transient
            {
                decomposition_ok = false;
            }
        }
        peak = peak.max(u64::from(caller_live_bytes));
    }
    if !decomposition_ok {
        return Err(Error::Mismatch("shared call frame decomposition changed"));
    }
    match (unit, unit_stack, scalar_stack) {
        (true, Some(stack), None)
            if u64::from(stack.frame_bytes) == frame_bytes
                && u64::from(stack.local_peak_bytes) == peak
                && stack.stack_alignment == u32::from(alignment) =>
        {
            Ok(())
        }
        (false, None, Some(stack))
            if u64::from(stack.local_peak_bytes) == peak
                && stack.stack_alignment == u32::from(alignment) =>
        {
            Ok(())
        }
        _ => Err(Error::Mismatch("shared function stack envelope changed")),
    }
}

#[cfg(test)]
mod tests;
