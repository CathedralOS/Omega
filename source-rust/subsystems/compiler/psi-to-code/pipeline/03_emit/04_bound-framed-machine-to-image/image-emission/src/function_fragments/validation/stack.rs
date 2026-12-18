// Validate a function's `ObjectUnitStack` or `ObjectScalarStack` envelope and
// per-call-edge live byte counts against its frame geometry, target
// return-address linkage, and temporary stack peak.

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
    // :ReturnAddressLinkageBytes
    let return_bytes = match architecture {
        Architecture::X86_64 => 8u64,
        Architecture::Aarch64
        | Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => 0,
    };
    let alignment_u64 = u64::from(alignment);
    let non_tail_live = frame_bytes.checked_add(return_bytes);
    // Every non-tail call site must keep `frame_bytes + return_bytes` aligned
    // to `alignment`; bitmask when power-of-two, general divisibility otherwise.
    let non_tail_aligned = non_tail_live.is_some_and(|live| {
        if alignment_u64.is_power_of_two() {
            (live & (alignment_u64 - 1)) == 0
        } else {
            live.is_multiple_of(alignment_u64)
        }
    });
    let mut peak = frame_bytes
        .checked_add(u64::from(temporary_bytes))
        .ok_or(Error::Overflow)?;
    let mut decomposition_ok = true;
    let check_edge = |owner, target, text_offset, caller_live_bytes: u32, call: &CallStackEdge| {
        let (expected_live, aligned) = if call.tail_call {
            (0u64, true)
        } else {
            if !contains_call {
                return Err(Error::Mismatch(
                    "shared call prefix differs from its validated frame and call",
                ));
            }
            (non_tail_live.ok_or(Error::Overflow)?, non_tail_aligned)
        };
        if owner != call.owner
            || target != call.callee
            || text_offset != host(call.section_offset)?
            || u64::from(caller_live_bytes) != expected_live
            || !aligned
        {
            return Err(Error::Mismatch(
                "shared call prefix differs from its validated frame and call",
            ));
        }
        Ok(u64::from(caller_live_bytes))
    };
    if unit {
        for (row, call) in unit_call_stacks.iter().zip(calls) {
            let live = check_edge(
                row.owner,
                row.target,
                row.text_offset,
                row.caller_live_bytes,
                call,
            )?;
            let (expected_frame, expected_transient) = if call.tail_call {
                (0, 0)
            } else {
                (frame_bytes, return_bytes)
            };
            if u64::from(row.active_frame_bytes) != expected_frame
                || u64::from(row.transient_bytes) != expected_transient
            {
                decomposition_ok = false;
            }
            peak = peak.max(live);
        }
    } else {
        for (row, call) in scalar_call_stacks.iter().zip(calls) {
            let live = check_edge(
                row.owner,
                row.target,
                row.text_offset,
                row.caller_live_bytes,
                call,
            )?;
            peak = peak.max(live);
        }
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
