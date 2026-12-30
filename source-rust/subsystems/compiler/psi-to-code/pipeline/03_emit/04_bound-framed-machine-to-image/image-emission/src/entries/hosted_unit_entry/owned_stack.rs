// Validates hosted `Unit` entry shims that switch onto a fixed BSS-backed owned stack sized
// from `StackDemand` and restore the loader continuation on return.

use super::{EntryShim, UnitEntryForm};
use crate::entries::hosted_entry_storage::HostedEntryPartitions;
use diagnostics::Diagnostic;
use native_object::ObjectPlan;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct HostedUnitStackPlan {
    pub(in crate::entries) demand: crate::StackDemand,
    pub(in crate::entries) partitions: HostedEntryPartitions,
}

fn invalid() -> Diagnostic {
    Diagnostic::error("free Unit entry lost exact stack, call, or loader-continuation custody")
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
}

// Extra stack bytes consumed by the entry call itself: AArch64 uses LR (0B), Windows x64 needs
// 32B shadow space + 8B return address (40B), and System V x86-64 pushes an 8B return address.
fn call_overhead(target: target::NativeTarget) -> u64 {
    if target.architecture == target::Architecture::Aarch64 {
        0
    } else if target == target::NativeTarget::windows_x64() {
        40
    } else {
        8
    }
}

pub(super) fn validate(
    form: &UnitEntryForm,
    artifact: &crate::ObjectArtifact,
    object: &ObjectPlan,
    text: &[u8],
    shim: &EntryShim,
    output: &image::EmittedImageOutput,
) -> Result<(), Diagnostic> {
    let target = artifact.target;
    let plan = shim.stack.as_ref().ok_or_else(invalid)?;
    let (symbol, offset) = shim.symbol_offset();
    if plan.demand.psi() != artifact.psi
        || plan.demand.target() != artifact.target()
        || plan.demand.entry() != artifact.entry()
        || artifact.physical_entry_binding().is_some()
        || artifact.hosted_receiver_binding().is_some()
        || offset != artifact.text_bytes.len()
        || object.layout.entry_symbol != symbol
    {
        return Err(invalid());
    }
    let context = artifact
        .hosted_entry
        .as_ref()
        .ok_or_else(invalid)?
        .context();
    let physical_recipes::hosted_program::HostedStackBacking::Owned(layout) = &context.backing
    else {
        return Err(invalid());
    };
    let byte_count = text.len().checked_sub(offset).ok_or_else(invalid)?;
    if !super::unique_region(object, symbol, offset, byte_count, output) {
        return Err(invalid());
    }
    let bytes = output
        .final_text_bytes
        .get(offset..offset + byte_count)
        .ok_or_else(invalid)?;
    if !(form.header_check)(output, offset, bytes) {
        return Err(Diagnostic::error(form.header_error)
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed));
    }
    let demand = &plan.demand;
    let original_bss = artifact.original_bss_bytes()?;
    let partitions =
        crate::entries::hosted_entry_storage::partitions(target, layout, original_bss)?;
    // The byte verifier checks the target calling convention independently
    // of the stack dimensions selected by the physical planner.
    let expected_stack_bytes = demand
        .ceiling_bytes()
        .and_then(|bytes| bytes.max(16).checked_add(call_overhead(target)))
        .and_then(|bytes| bytes.checked_next_multiple_of(16))
        .ok_or_else(invalid)?;
    if partitions != plan.partitions || partitions.stack_byte_count != expected_stack_bytes {
        return Err(invalid());
    }
    crate::entries::hosted_entry_storage::validate_partitions(
        target,
        demand,
        partitions,
        original_bss,
        output,
    )?;
    let address = output
        .final_image_layout
        .text_address
        .checked_add(offset as u64)
        .ok_or_else(invalid)?;
    let entry = output
        .final_image_layout
        .text_address
        .checked_add(artifact.entry_function().text_offset as u64)
        .ok_or_else(invalid)?;
    let exit_address = target_vocabulary::CompilerImport::process_exit_for_target(target)
        .map(|import| {
            let symbol =
                native_object::object_symbol_handle_by_foreign_locator(object, import.locator());
            if !object.layout.symbols.is_valid(symbol) {
                return Err(invalid());
            }
            let offset = super::exit_thunk_offset(object, symbol, output)?;
            output
                .final_image_layout
                .text_address
                .checked_add(offset)
                .ok_or_else(invalid)
        })
        .transpose()?;
    if target.architecture == target::Architecture::Aarch64 {
        crate::entries::hosted_receiver::validate_aarch64_entry(
            target,
            bytes,
            address,
            entry,
            output.final_image_layout.bss_address,
            partitions,
            &[],
            exit_address,
        )
    } else {
        validate_x86_64(
            target,
            bytes,
            address,
            entry,
            output.final_image_layout.bss_address,
            partitions,
            exit_address,
        )
    }
}

fn validate_x86_64(
    target: target::NativeTarget,
    bytes: &[u8],
    address: u64,
    entry: u64,
    bss: u64,
    partitions: HostedEntryPartitions,
    exit_address: Option<u64>,
) -> Result<(), Diagnostic> {
    let is_windows = target == target::NativeTarget::windows_x64();
    if is_windows != exit_address.is_some() {
        return Err(invalid());
    }
    let tail: &[u8] = if is_windows {
        // Aligned call frame on the original loader stack, then zero ECX.
        &[0x48, 0x83, 0xec, 40, 0x31, 0xc9]
    } else if target == target::NativeTarget::linux_x64() {
        crate::hosted_loader::LINUX_X64_EXIT_ZERO
    } else {
        &[0x31, 0xc0, 0xc3]
    };
    // 7B save rsp + 7B load stack_top + optional 4B `sub rsp, 0x20` (Windows shadow space)
    // + 5B `call entry` + 7B restore rsp = 26 (+ 4 on Windows) bytes before the exit tail.
    let expected_len = 26 + usize::from(is_windows) * 4 + tail.len() + usize::from(is_windows) * 5;
    if bytes.len() != expected_len {
        return Err(invalid());
    }
    let continuation = bss
        .checked_add(partitions.saved_continuation_offset)
        .ok_or_else(invalid)?;
    let stack_top = bss
        .checked_add(partitions.stack_offset)
        .and_then(|value| value.checked_add(partitions.stack_byte_count))
        .ok_or_else(invalid)?;
    let mut cursor = 0;
    read_pointer(
        bytes,
        address,
        &mut cursor,
        &[0x48, 0x89, 0x25],
        continuation,
    )?;
    read_pointer(bytes, address, &mut cursor, &[0x48, 0x8d, 0x25], stack_top)?;
    if is_windows {
        read_exact(bytes, &mut cursor, &[0x48, 0x83, 0xec, 0x20])?;
    }
    read_pointer(bytes, address, &mut cursor, &[0xe8], entry)?;
    read_pointer(
        bytes,
        address,
        &mut cursor,
        &[0x48, 0x8b, 0x25],
        continuation,
    )?;
    read_exact(bytes, &mut cursor, tail)?;
    if let Some(exit) = exit_address {
        read_pointer(bytes, address, &mut cursor, &[0xe8], exit)?;
    }
    debug_assert_eq!(cursor, bytes.len());
    Ok(())
}

#[inline]
fn read_exact(bytes: &[u8], cursor: &mut usize, expected: &[u8]) -> Result<(), Diagnostic> {
    let end = *cursor + expected.len();
    if &bytes[*cursor..end] != expected {
        return Err(invalid());
    }
    *cursor = end;
    Ok(())
}

#[inline]
fn read_pointer(
    bytes: &[u8],
    address: u64,
    cursor: &mut usize,
    opcode: &[u8],
    expected: u64,
) -> Result<(), Diagnostic> {
    read_exact(bytes, cursor, opcode)?;
    let end = *cursor + 4;
    let displacement = i32::from_le_bytes(
        bytes[*cursor..end]
            .try_into()
            .expect("4-byte displacement slice"),
    );
    *cursor = end;
    if address
        .checked_add(*cursor as u64)
        .and_then(|value| value.checked_add_signed(i64::from(displacement)))
        != Some(expected)
    {
        return Err(invalid());
    }
    Ok(())
}

#[cfg(test)]
mod tests;
