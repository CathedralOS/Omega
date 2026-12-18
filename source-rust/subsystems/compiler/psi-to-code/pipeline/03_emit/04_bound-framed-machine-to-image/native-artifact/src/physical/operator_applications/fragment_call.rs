// Support module for `operator_applications`: derives physical call spans for fragment-published resolved internal calls and verifies their decoded branch destinations, including pure tail-jump thunks.

use super::{
    Architecture, CallSiteOwner, NativeTarget, OperationKind, OperatorPhysicalSpan,
    OptimizedOperatorOccurrence, PhysicalRelocationDisposition, derive_span,
};

pub(super) fn derive(
    occurrence: &OptimizedOperatorOccurrence,
    operation: &terminal_psi::Operation,
    target: NativeTarget,
    object: &image_emission::ObjectArtifact,
    image: &[u8],
) -> Result<Option<OperatorPhysicalSpan>, &'static str> {
    let expected_callee = match operation.kind {
        OperationKind::Call { callee, .. }
        | OperationKind::CallUnit { callee, .. }
        | OperationKind::CallStructural { callee, .. }
        | OperationKind::CallStructuralScalar { callee, .. }
        | OperationKind::CallStructuralWithScalarArguments { callee, .. } => callee,
        _ => return Ok(None),
    };
    let function = object
        .function_on_machine(occurrence.machine())
        .ok_or("D29 fragment call names an absent caller")?;
    let mut calls = function
        .unit_call_stacks
        .iter()
        .map(|call| (call.owner, call.target, call.text_offset))
        .chain(
            function
                .scalar_call_stacks
                .iter()
                .map(|call| (call.owner, call.target, call.text_offset)),
        )
        .filter(|(owner, _, _)| *owner == CallSiteOwner::Operation(occurrence.operation()));
    let (_, call_target, call_offset) = calls
        .next()
        .ok_or("D29 fragment call has no exact stack/call record")?;
    if calls.next().is_some() || call_target != expected_callee {
        return Err("D29 fragment call changed its unique owner or callee");
    }
    let callee = object
        .function_on_machine(expected_callee)
        .ok_or("D29 fragment call names an absent callee")?;
    // On x86-64, `call_offset` points at the 4-byte `rel32` displacement just
    // after the `0xe8` opcode; on AArch64, `BL` is a single 4-byte word at `call_offset`.
    let opcode = match target.architecture {
        Architecture::X86_64 => call_offset.checked_sub(1),
        Architecture::Aarch64 => Some(call_offset),
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => None,
    }
    .ok_or("D29 fragment call opcode offset underflow")?;
    let end = call_offset
        .checked_add(4)
        .ok_or("D29 fragment call extent overflow")?;
    let bytes = object
        .text_bytes()
        .get(opcode..end)
        .ok_or("D29 fragment call is outside object text")?;
    validate_object_destination(target.architecture, opcode, bytes, callee, object)?;
    let mut attribution = object
        .semantic_code_attribution_for_ordinal(function.machine, occurrence.operation_ordinal())
        .iter()
        .filter(|row| {
            row.attribution.site
                == machine_code::SemanticCodeSite::Operation(occurrence.operation())
                && row.text_offset <= opcode
                && row
                    .text_offset
                    .checked_add(row.attribution.byte_count)
                    .is_some_and(|limit| end <= limit)
        });
    let row = attribution
        .next()
        .ok_or("D29 fragment call lacks its exact semantic interval")?;
    if attribution.next().is_some()
        || function
            .text_offset
            .checked_add(row.attribution.code_offset)
            != Some(row.text_offset)
        || object.has_text_relocation_in_range(opcode, end)
    {
        return Err("D29 resolved fragment call has ambiguous attribution or a relocation");
    }
    derive_span(
        function,
        row.attribution.code_offset,
        row.attribution.byte_count,
        object,
        image,
        PhysicalRelocationDisposition::ResolvedInternalCall,
        &[],
    )
    .map(Some)
}

pub(crate) fn validate_object_destination(
    architecture: Architecture,
    opcode: usize,
    bytes: &[u8],
    callee: &image_emission::ObjectFunction,
    object: &image_emission::ObjectArtifact,
) -> Result<(), &'static str> {
    let destination = decode_destination(architecture, opcode, bytes)?;
    if destination == callee.text_offset as i128 {
        return Ok(());
    }
    // A resolved call may land on a pure tail-jump trampoline that forwards to
    // the expected callee; follow at most `functions.len()` hops so cycles terminate.
    let text = object.text_bytes();
    let functions = object.functions();
    let functions_sorted = functions.is_sorted_by_key(|candidate| candidate.text_offset);
    let mut current = callee;
    for _ in 0..functions.len() {
        let Some(next_offset) = pure_tail_jump_destination(architecture, text, current) else {
            break;
        };
        let Ok(next_offset_usize) = usize::try_from(next_offset) else {
            break;
        };
        let Some(next) = (if functions_sorted {
            let start =
                functions.partition_point(|candidate| candidate.text_offset < next_offset_usize);
            functions
                .get(start)
                .filter(|candidate| candidate.text_offset == next_offset_usize)
        } else {
            functions
                .iter()
                .find(|candidate| candidate.text_offset == next_offset_usize)
        }) else {
            break;
        };
        if next.machine == current.machine {
            break;
        }
        if destination == next.text_offset as i128 {
            return Ok(());
        }
        current = next;
    }
    Err("resolved internal call displacement names a different callee")
}

fn is_x86_nop_padding(mut padding: &[u8]) -> bool {
    while !padding.is_empty() {
        if let Some(rest) = padding
            .strip_prefix(&[0x90])
            .or_else(|| padding.strip_prefix(&[0x66, 0x90]))
            .or_else(|| padding.strip_prefix(&[0x0f, 0x1f, 0x00]))
            .or_else(|| padding.strip_prefix(&[0x0f, 0x1f, 0x40, 0x00]))
            .or_else(|| padding.strip_prefix(&[0x0f, 0x1f, 0x44, 0x00, 0x00]))
            .or_else(|| padding.strip_prefix(&[0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00]))
            .or_else(|| padding.strip_prefix(&[0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00]))
            .or_else(|| padding.strip_prefix(&[0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]))
            .or_else(|| {
                padding.strip_prefix(&[0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00])
            })
            .or_else(|| padding.strip_prefix(&[0xcc]))
        {
            padding = rest;
        } else {
            return false;
        }
    }
    true
}

fn pure_tail_jump_destination(
    architecture: Architecture,
    text: &[u8],
    function: &image_emission::ObjectFunction,
) -> Option<i128> {
    let start = function.text_offset;
    let end = start.checked_add(function.byte_count)?;
    let bytes = text.get(start..end)?;
    match architecture {
        Architecture::X86_64 => {
            if bytes.len() < 5 || bytes[0] != 0xe9 || !is_x86_nop_padding(&bytes[5..]) {
                return None;
            }
            let disp = i32::from_le_bytes([bytes[1], bytes[2], bytes[3], bytes[4]]);
            Some(start as i128 + 5 + i128::from(disp))
        }
        Architecture::Aarch64 => {
            if !start.is_multiple_of(4) || bytes.len() < 4 || !bytes.len().is_multiple_of(4) {
                return None;
            }
            let word = u32::from_le_bytes(bytes[0..4].try_into().ok()?);
            if word & 0xfc00_0000 != 0x1400_0000 {
                return None;
            }
            if !bytes[4..].as_chunks::<4>().0.iter().all(|chunk| {
                let padding = u32::from_le_bytes(*chunk);
                padding == 0xd503_201f || padding == 0xd420_0000
            }) {
                return None;
            }
            // Sign-extend the 26-bit PC-relative word immediate of AArch64 `B` and scale by 4 bytes.
            let displacement = ((word << 6) as i32 >> 6) as i64 * 4;
            Some(start as i128 + i128::from(displacement))
        }
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => None,
    }
}

fn decode_destination(
    architecture: Architecture,
    opcode: usize,
    bytes: &[u8],
) -> Result<i128, &'static str> {
    match architecture {
        Architecture::X86_64 => {
            let [0xe8, first, second, third, fourth] = bytes else {
                return Err("resolved internal call is not an x86 relative call");
            };
            Ok(opcode as i128
                + 5
                + i128::from(i32::from_le_bytes([*first, *second, *third, *fourth])))
        }
        Architecture::Aarch64 => {
            let word = u32::from_le_bytes(
                bytes
                    .try_into()
                    .map_err(|_| "resolved internal call width changed")?,
            );
            if word & 0xfc00_0000 != 0x9400_0000 || !opcode.is_multiple_of(4) {
                return Err("resolved internal call is not an aligned Arm64 BL");
            }
            // Sign-extend the 26-bit PC-relative word immediate of AArch64 `BL` and scale by 4 bytes.
            let displacement = ((word << 6) as i32 >> 6) as i64 * 4;
            Ok(opcode as i128 + i128::from(displacement))
        }
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => Err("target does not support native relative call destinations"),
    }
}

#[cfg(test)]
pub(crate) fn validate_destination(
    architecture: Architecture,
    opcode: usize,
    bytes: &[u8],
    callee: usize,
) -> Result<(), &'static str> {
    let destination = decode_destination(architecture, opcode, bytes)?;
    if destination != callee as i128 {
        return Err("resolved internal call displacement names a different callee");
    }
    Ok(())
}

#[cfg(test)]
mod tests;
