// We place frame-applied function fragments into a single dense text section
// (`place::place_fixed_frame`) and resolve every ordinary internal machine call
// in section coordinates. We validate per-architecture alignment (16-byte
// function alignment with canonical multi-byte NOP padding on x86-64; 4-byte
// instruction alignment with no inter-function padding on AArch64), optionally
// thread pure single-instruction tail-call trampolines
// (`direct_tail_call_trampolines`), patch internal machine call displacements,
// and record section-relative foreign-call and image-address relocation fields.
//
// Independent validation (`validate_optimized_fixed_frame_text_section`) replays
// the retained frame application, verifies every placed span, patched call
// field, NOP padding run, and unchanged byte range (`validate::check_placed_section`),
// confirms every internal call was resolved, and checks the carried optimization
// selections and native code layouts.

// Tail-call trampoline bypassing is disabled whenever any instruction carries an
// `UnresolvedFixedActivationFieldV1` fixup, so split-stack switch stubs remain
// bound to their exact `(caller, callee)` pairs.

// Placement lives in `place.rs`, adjacent AArch64 tail-call fallthrough elision
// lives in `tail_fallthrough.rs`, validation lives in `validate.rs`, and unit
// tests live in `tests.rs`.

use crate::code_layout::requested_native_code_layouts;

use crate::frame_application::{
    FunctionFragmentFrameApplicationError, validate_function_fragment_frame_application,
};
use machine_code::{
    FunctionFragment, FunctionFragmentControlProvenance, FunctionFragmentEmissionPlan,
    FunctionFragmentInternalMachineFixup, FunctionFragmentInternalMachineFixupKind,
    FunctionFragmentInternalMachineFixupState, FunctionFragmentNormalizedForeignCallFixup,
    FunctionFragmentNormalizedForeignCallFixupKind,
    FunctionFragmentNormalizedForeignCallFixupState, InternalMachineCallResolutionState,
    NormalizedForeignCallResolutionKind, NormalizedForeignCallResolutionState, PlacedBlockSpan,
    PlacedFunctionFragment, PlacedInstructionSpan, PlacedInternalMachineCallResolution,
    PlacedNormalizedForeignCallResolution, RelocationFreeTextSectionPlacement,
    TextSectionPlacementPolicy, TextSectionRelocationRequirements,
};
use published_object::placed_body::{PlacedFunctionText, RetainedFrameApplication};
use selected_instructions::{MachineAlternativeKey, SelectedBlockId, SelectedInstructionId};
use semantic_vocabulary::{MachineId, OperationId};
use target::Architecture;

pub(super) const X86_64_FUNCTION_ALIGNMENT: u64 = 16;

pub(super) fn padded_function_byte_count(
    architecture: Architecture,
    byte_count: u64,
) -> Result<u64, RelocationFreeTextSectionPlacementError> {
    match architecture {
        Architecture::X86_64 => {
            let mask = X86_64_FUNCTION_ALIGNMENT - 1;
            byte_count
                .checked_add(mask)
                .map(|rounded| rounded & !mask)
                .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)
        }
        Architecture::Aarch64 => Ok(byte_count),
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch),
    }
}

pub(crate) fn write_x86_64_nop_padding(out: &mut [u8]) {
    const NOPS: [&[u8]; 9] = [
        &[0x90],
        &[0x66, 0x90],
        &[0x0f, 0x1f, 0x00],
        &[0x0f, 0x1f, 0x40, 0x00],
        &[0x0f, 0x1f, 0x44, 0x00, 0x00],
        &[0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00],
        &[0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00],
        &[0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
        &[0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
    ];
    let mut offset = 0usize;
    while offset < out.len() {
        let step = (out.len() - offset).min(9);
        out[offset..offset + step].copy_from_slice(NOPS[step - 1]);
        offset += step;
    }
}

pub(crate) fn append_x86_64_nop_padding(out: &mut Vec<u8>, count: usize) {
    let start = out.len();
    out.resize(start + count, 0);
    write_x86_64_nop_padding(&mut out[start..]);
}

/// Dense O(1) offset table for `MachineId` (falling back to a sorted `Vec`
/// only for huge sparse synthetic IDs >= 65_536), eliminating `BTreeMap` and
/// `BTreeSet` allocations plus O(F^2) linear scans in `place` and `validate`.
struct MachineOffsetTable {
    dense: Vec<u64>, // Direct-indexed by `MachineId` when max ID < `MAX_DENSE_SLOTS`; `UNSET` (`u64::MAX`) marks empty.
    sparse: Vec<(MachineId, u64)>, // Sorted fallback for synthetic IDs >= `MAX_DENSE_SLOTS` (or `offset == UNSET`).
}

impl MachineOffsetTable {
    const MAX_DENSE_SLOTS: usize = 65_536;
    const UNSET: u64 = u64::MAX;

    fn for_machines(machines: impl Iterator<Item = MachineId> + Clone) -> Self {
        let mut count = 0usize;
        let mut max_id = 0usize;
        for machine in machines {
            count += 1;
            let raw = machine.get() as usize;
            if raw > max_id {
                max_id = raw;
            }
        }
        if count > 0 && max_id < Self::MAX_DENSE_SLOTS {
            Self {
                dense: vec![Self::UNSET; max_id + 1],
                sparse: Vec::new(),
            }
        } else {
            Self {
                dense: Vec::new(),
                sparse: Vec::with_capacity(count),
            }
        }
    }

    fn insert(&mut self, machine: MachineId, offset: u64) -> bool {
        let raw = machine.get() as usize;
        if offset != Self::UNSET && raw < self.dense.len() {
            if self.dense[raw] != Self::UNSET {
                return false;
            }
            self.dense[raw] = offset;
            return true;
        }
        if let Some(&(last_machine, _)) = self.sparse.last() {
            if machine > last_machine {
                self.sparse.push((machine, offset));
                return true;
            }
            if machine == last_machine {
                return false;
            }
        } else {
            self.sparse.push((machine, offset));
            return true;
        }
        match self.sparse.binary_search_by_key(&machine, |&(id, _)| id) {
            Ok(_) => false,
            Err(slot) => {
                self.sparse.insert(slot, (machine, offset));
                true
            }
        }
    }

    #[inline]
    fn get(&self, machine: MachineId) -> Option<u64> {
        let raw = machine.get() as usize;
        if let Some(&offset) = self.dense.get(raw)
            && offset != Self::UNSET
        {
            return Some(offset);
        }
        self.sparse
            .binary_search_by_key(&machine, |&(id, _)| id)
            .ok()
            .map(|index| self.sparse[index].1)
    }

    #[inline]
    fn contains(&self, machine: MachineId) -> bool {
        self.get(machine).is_some()
    }
}

pub fn validate_optimized_fixed_frame_text_section<Contracts>(
    staged: &PlacedFunctionText<Contracts>,
    original: &RetainedFrameApplication,
) -> Result<(), RelocationFreeTextSectionPlacementError> {
    if staged.placed_body().as_ref() != original.placed_body().as_ref() {
        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
    }
    validate_function_fragment_frame_application(original)
        .map_err(RelocationFreeTextSectionPlacementError::FrameSource)?;
    let tail_call_trampoline_bypass = original
        .program()
        .context
        .publication
        .selections()
        .contains(optimization_core::Optimization::TailCallTrampolineBypass);
    check_placed_section(
        original.fragments(),
        staged.text_section(),
        tail_call_trampoline_bypass,
    )?;
    check_internal_calls_resolved(staged.text_section(), original.fragments())?;
    if staged.selections()
        != original
            .program()
            .context
            .publication
            .selections()
            .identity()
    {
        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
    }
    if staged.shared_native_code_layouts()
        != requested_native_code_layouts(staged.text_section(), &original.application().functions)
    {
        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
    }
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RelocationFreeTextSectionPlacementError {
    FrameSource(FunctionFragmentFrameApplicationError),
    DuplicateFunction(MachineId),
    MissingSemanticEntry(MachineId),
    OffsetOverflow,
    SourceShapeMismatch,
    MisalignedAarch64Span,
    UnresolvedInternalMachineFixups,
    MissingInternalMachineTarget(MachineId),
    InternalCallOutOfRange,
    ArtifactMismatch,
}

diagnostics::failed_display!(
    RelocationFreeTextSectionPlacementError,
    "optimized relocation-free text-section placement failed"
);

impl std::error::Error for RelocationFreeTextSectionPlacementError {}

fn image_address_operation(
    reference: selected_instructions::SelectedImageAddressReference,
    operations: &[OperationId],
) -> Option<OperationId> {
    // Optimization can merge other operations into the address instruction.
    // The fixup identifies the literal's operation within that provenance.
    match reference {
        selected_instructions::SelectedImageAddressReference::ByteLiteral { operation, .. } => {
            operations.contains(&operation).then_some(operation)
        }
        selected_instructions::SelectedImageAddressReference::InlinedByteLiteral {
            operation,
            ..
        } => operations.last().copied().or(Some(operation)),
        selected_instructions::SelectedImageAddressReference::PrivateFunction { .. }
        | selected_instructions::SelectedImageAddressReference::NativeCodeLayout { .. }
        | selected_instructions::SelectedImageAddressReference::RetainedEntryStorageStart
        | selected_instructions::SelectedImageAddressReference::MachineDescriptor { .. } => {
            operations.last().copied()
        }
    }
}

fn validate_invocation_site(
    site: semantic_vocabulary::InvocationSite,
    operations: &[OperationId],
    edges: &[semantic_vocabulary::EdgeId],
) -> Result<(), RelocationFreeTextSectionPlacementError> {
    let matches = match site {
        semantic_vocabulary::InvocationSite::Operation(operation) => {
            operations.contains(&operation)
        }
        semantic_vocabulary::InvocationSite::ExternalCompletion(edge)
        | semantic_vocabulary::InvocationSite::InvokeNoNormal(edge)
        | semantic_vocabulary::InvocationSite::Cleanup { edge, .. } => edges.contains(&edge),
    };
    if !matches {
        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
    }
    Ok(())
}

fn usize_to_u64(value: usize) -> Result<u64, RelocationFreeTextSectionPlacementError> {
    u64::try_from(value).map_err(|_| RelocationFreeTextSectionPlacementError::OffsetOverflow)
}

/// Every internal machine call in the fragments must be patched in the section.
fn check_internal_calls_resolved(
    section: &RelocationFreeTextSectionPlacement,
    fragments: &FunctionFragmentEmissionPlan,
) -> Result<(), RelocationFreeTextSectionPlacementError> {
    let source = fragments
        .instructions()
        .filter(|instruction| instruction.internal_machine_fixup.is_some())
        .count();
    if source != section.resolved_internal_machine_calls.len() {
        return Err(RelocationFreeTextSectionPlacementError::UnresolvedInternalMachineFixups);
    }
    Ok(())
}

fn validate_alignment(
    architecture: Architecture,
    offset: u64,
    byte_count: u64,
) -> Result<(), RelocationFreeTextSectionPlacementError> {
    if architecture == Architecture::Aarch64
        && (!offset.is_multiple_of(4) || !byte_count.is_multiple_of(4))
    {
        return Err(RelocationFreeTextSectionPlacementError::MisalignedAarch64Span);
    }
    Ok(())
}

/// If `function` consists of a single unconditional direct tail-jump instruction
/// (`b target` on AArch64, `jmp target` on x86-64) with zero prologue, epilogue,
/// or other bytes, returns `Some(target)`.
fn pure_tail_call_trampoline_target(
    architecture: Architecture,
    function: &FunctionFragment,
) -> Option<MachineId> {
    let mut single_instruction = None;
    for block in &function.blocks {
        for instruction in &block.instructions {
            if instruction.bytes.is_empty() {
                if instruction.internal_machine_fixup().is_some()
                    || instruction.normalized_foreign_call_fixup().is_some()
                    || instruction.image_address_fixup().is_some()
                {
                    return None;
                }
                continue;
            }
            if single_instruction.is_some() {
                return None;
            }
            single_instruction = Some(instruction);
        }
    }
    let instruction = single_instruction?;
    if instruction.offset != 0
        || instruction.bytes.len() as u64 != function.byte_count
        || function.bytes != instruction.bytes
        || instruction.normalized_foreign_call_fixup().is_some()
        || instruction.image_address_fixup().is_some()
    {
        return None;
    }
    let FunctionFragmentControlProvenance::TailCall {
        target: selected_instructions::SelectedCallTarget::Machine(target),
        ..
    } = instruction.control
    else {
        return None;
    };
    if target == function.machine {
        return None;
    }
    let fixup = instruction.internal_machine_fixup()?;
    if fixup.callee != target
        || fixup.state != FunctionFragmentInternalMachineFixupState::UnresolvedZeroFieldV1
        || fixup.addend != 0
        || fixup.opcode_function_offset != 0
        || fixup.patch_byte_width != 4
    {
        return None;
    }
    let valid_encoding = match architecture {
        Architecture::Aarch64 => {
            fixup.kind
                == FunctionFragmentInternalMachineFixupKind::Aarch64BranchImmediate26FromInstructionToInternalMachineV1
                && instruction.bytes == 0x1400_0000_u32.to_le_bytes()
                && fixup.patch_function_offset == 0
                && fixup.reference_function_offset == 0
        }
        Architecture::X86_64 => {
            fixup.kind
                == FunctionFragmentInternalMachineFixupKind::X86JumpRelative32FromNextInstructionToInternalMachineV1
                && instruction.bytes == [0xe9, 0, 0, 0, 0]
                && fixup.patch_function_offset == 1
                && fixup.reference_function_offset == 5
        }
        Architecture::Riscv64 | Architecture::Alpha | Architecture::Wasm32 | Architecture::Wasm64 => false,
    };
    valid_encoding.then_some(target)
}

/// Computes a sorted `(trampoline, final_target)` table for pure one-instruction
/// tail-call trampolines in `fragments`, following acyclic multi-hop chains.
///
/// Disabled when any instruction carries a fixed-activation foreign-call fixup
/// so fixed-activation split-stack switch stubs remain bound to their exact
/// `(caller, callee)` pairs.
fn direct_tail_call_trampolines(
    fragments: &FunctionFragmentEmissionPlan,
    offsets: &MachineOffsetTable,
) -> Vec<(MachineId, MachineId)> {
    let mut raw = Vec::new();
    for function in &fragments.functions {
        if let Some(target) =
            pure_tail_call_trampoline_target(fragments.target.architecture, function)
            && offsets.contains(target)
        {
            raw.push((function.machine, target));
        }
    }
    if raw.is_empty() {
        return raw;
    }
    let has_fixed_activation = fragments.instructions().any(|row| {
        row.normalized_foreign_call_fixup
            .as_ref()
            .is_some_and(|fixup| {
                fixup.state
                    == FunctionFragmentNormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1
            })
    });
    if has_fixed_activation {
        return Vec::new();
    }
    if raw.len() > 1 && !raw.is_sorted_by_key(|&(machine, _)| machine) {
        raw.sort_unstable_by_key(|&(machine, _)| machine);
    }
    let mut resolved = Vec::with_capacity(raw.len());
    for &(start, first_target) in &raw {
        let mut current = first_target;
        let mut hops = 0usize;
        let mut cycled = current == start;
        while !cycled {
            let Ok(index) = raw.binary_search_by_key(&current, |&(machine, _)| machine) else {
                break;
            };
            let next = raw[index].1;
            hops += 1;
            if next == start || hops > raw.len() {
                cycled = true;
                break;
            }
            current = next;
        }
        if !cycled && current != start {
            resolved.push((start, current));
        }
    }
    resolved
}

fn resolve_trampoline_target(
    trampolines: &[(MachineId, MachineId)],
    callee: MachineId,
) -> MachineId {
    trampolines
        .binary_search_by_key(&callee, |&(machine, _)| machine)
        .map_or(callee, |index| trampolines[index].1)
}

mod place;
mod tail_fallthrough;
mod validate;

pub(crate) use place::place_fixed_frame;
pub(crate) use tail_fallthrough::{allows_adjacent_tails, elide_adjacent_tail};
use validate::{check_placed_section, placed_call_state};

#[cfg(test)]
mod tests;
