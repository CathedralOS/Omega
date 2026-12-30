// Adjacent AArch64 sibling tail-call fallthrough elision (retaining a zero-width fixup for stack/placement checks) for `text_placement`.

use super::*;
use machine_code::{ResolvedMachineProgram, SelectedFormNormalizedForeignCallFixupState};
use optimization_core::Optimization;
use target::NativeTarget;

/// Split-stack switch stubs can redirect a direct machine call after the
/// framed function has been emitted. `TailCallTrampolineBypass` composes
/// safely because elided fallthrough rows keep zero bytes and resolve directly
/// to the physically adjacent callee without trampoline redirection.
pub(crate) fn allows_adjacent_tails(program: &ResolvedMachineProgram) -> bool {
    let target = program.layout.target;
    let selections = program.context.publication.selections();
    (target == NativeTarget::macos_arm64() || target == NativeTarget::linux_arm64())
        && selections.contains(Optimization::PostAllocPeephole)
        && !program.layout.instructions().any(|row| {
            row.normalized_foreign_call_fixup().is_some_and(|fixup| {
                fixup.state
                    == SelectedFormNormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1
            })
        })
}

pub(crate) fn elide_adjacent_tail(
    fragment: &mut FunctionFragment,
    architecture: Architecture,
    next_machine: Option<MachineId>,
) {
    if architecture != Architecture::Aarch64 || next_machine.is_none() {
        return;
    }
    let Some(block) = fragment.blocks.last_mut() else {
        return;
    };
    let Some((tail, prefix)) = block.instructions.split_last_mut() else {
        return;
    };
    let FunctionFragmentControlProvenance::TailCall {
        target: selected_instructions::SelectedCallTarget::Machine(callee),
        owner: target_vocabulary::CallSiteOwner::Operation(operation),
        ..
    } = tail.control
    else {
        return;
    };
    let Some(fixup) = tail.internal_machine_fixup.as_deref() else {
        return;
    };
    // Require a real instruction before the transfer in this block. A
    // prologue or epilogue alone is absent from unframed validator input.
    // This also keeps trampoline symbols and branch targets nonempty.
    // Check O(1) scalar/fixup/byte invariants before scanning `prefix` and `operations`.
    if next_machine != Some(callee)
        || callee == fragment.machine
        || tail.branch.is_some()
        || tail.normalized_foreign_call_fixup.is_some()
        || tail.image_address_fixup.is_some()
        || tail.bytes != 0x1400_0000_u32.to_le_bytes()
        || tail.offset.checked_add(4) != Some(fragment.byte_count)
        || block.offset.checked_add(block.byte_count) != Some(fragment.byte_count)
        || block.byte_count < 4
        || fragment.bytes.len() as u64 != fragment.byte_count
        || fixup.kind
            != FunctionFragmentInternalMachineFixupKind::Aarch64BranchImmediate26FromInstructionToInternalMachineV1
        || fixup.callee != callee
        || fixup.state != FunctionFragmentInternalMachineFixupState::UnresolvedZeroFieldV1
        || fixup.patch_byte_width != 4
        || fixup.opcode_function_offset != tail.offset
        || fixup.patch_function_offset != tail.offset
        || fixup.reference_function_offset != tail.offset
        || fixup.addend != 0
        || !fragment.bytes.ends_with(&tail.bytes)
        || !prefix.iter().any(|row| !row.bytes.is_empty())
        || !tail.provenance.operations_slice().contains(&operation)
    {
        return;
    }
    if let Some(fixup) = tail
        .internal_machine_fixup
        .as_mut()
        .map(std::sync::Arc::make_mut)
    {
        fixup.patch_byte_width = 0;
    }
    tail.bytes.clear();
    block.byte_count -= 4;
    fragment.byte_count -= 4;
    fragment.bytes.truncate(fragment.bytes.len() - 4);
}
