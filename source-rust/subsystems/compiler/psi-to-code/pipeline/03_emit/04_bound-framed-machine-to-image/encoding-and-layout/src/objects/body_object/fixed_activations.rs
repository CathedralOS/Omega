// Appends fixed-activation routines and split-switch stubs onto `.text` and
// patches local PC-relative call and branch displacements in place so moving a
// whole object preserves caller-to-routine and routine-to-worker distances.

use super::{Error, host};
use crate::{ObjectForeignCall, ObjectPublication};
use std::borrow::Cow;
use target_vocabulary::{FixedActivationAction, NormalizedForeignCallMechanism};

fn is_fixed_activation_call(call: &ObjectForeignCall) -> bool {
    matches!(
        call.binding.mechanism,
        NormalizedForeignCallMechanism::FixedActivation(_)
    )
}

// Avoid sorting/allocating an index when a small linear scan over `indices`
// is cheaper than building a lookup table.
const LINEAR_FIXED_CALL_LOOKUP_LIMIT: usize = 8;

trait FixedCallEntry {
    fn machine(&self) -> semantic_vocabulary::MachineId;
    fn text_offset(&self) -> usize;
    fn owner(&self) -> target_vocabulary::CallSiteOwner;
}

impl FixedCallEntry for ObjectForeignCall {
    #[inline]
    fn machine(&self) -> semantic_vocabulary::MachineId {
        self.machine
    }

    #[inline]
    fn text_offset(&self) -> usize {
        self.text_offset
    }

    #[inline]
    fn owner(&self) -> target_vocabulary::CallSiteOwner {
        self.owner
    }
}

enum FixedCallLookup<'a, T> {
    SmallLinear {
        calls: &'a [T],
        indices: &'a [usize], // Subset of indices into `calls` that are fixed-activation calls.
    },
    DirectSorted {
        calls: &'a [T],
        indices: &'a [usize], // Already sorted by `(machine, text_offset)`; zero extra allocation.
    },
    SortedIndex {
        calls: &'a [T],
        entries: Vec<(semantic_vocabulary::MachineId, usize, usize)>, // `(machine, text_offset, call_index)` sorted for binary search.
    },
}

impl<'a, T: FixedCallEntry> FixedCallLookup<'a, T> {
    fn build(calls: &'a [T], indices: &'a [usize], field_count: usize) -> Self {
        if field_count <= 1 || indices.len() <= LINEAR_FIXED_CALL_LOOKUP_LIMIT {
            return Self::SmallLinear { calls, indices };
        }
        if indices.is_sorted_by_key(|&idx| (calls[idx].machine(), calls[idx].text_offset())) {
            return Self::DirectSorted { calls, indices };
        }
        let mut entries: Vec<(semantic_vocabulary::MachineId, usize, usize)> = indices
            .iter()
            .map(|&idx| (calls[idx].machine(), calls[idx].text_offset(), idx))
            .collect();
        entries.sort_unstable_by_key(|&(machine, text_offset, _)| (machine, text_offset));
        Self::SortedIndex { calls, entries }
    }

    fn find_unique(
        &self,
        caller: semantic_vocabulary::MachineId,
        offset: usize,
        expected_owner: target_vocabulary::CallSiteOwner,
    ) -> Result<&'a T, Error> {
        match self {
            Self::SmallLinear { calls, indices } => {
                let mut matching = indices.iter().map(|&index| &calls[index]).filter(|call| {
                    call.machine() == caller
                        && call.owner() == expected_owner
                        && call.text_offset() == offset
                });
                let (Some(call), None) = (matching.next(), matching.next()) else {
                    return Err(Error::Mismatch(
                        "fixed activation field lacks one reached call",
                    ));
                };
                Ok(call)
            }
            Self::DirectSorted { calls, indices } => {
                let start = indices.partition_point(|&idx| {
                    (calls[idx].machine(), calls[idx].text_offset()) < (caller, offset)
                });
                let mut matched: Option<&'a T> = None;
                for &call_idx in &indices[start..] {
                    let candidate = &calls[call_idx];
                    if candidate.machine() != caller || candidate.text_offset() != offset {
                        break;
                    }
                    if candidate.owner() == expected_owner {
                        if matched.is_some() {
                            return Err(Error::Mismatch(
                                "fixed activation field lacks one reached call",
                            ));
                        }
                        matched = Some(candidate);
                    }
                }
                matched.ok_or(Error::Mismatch(
                    "fixed activation field lacks one reached call",
                ))
            }
            Self::SortedIndex { calls, entries } => {
                let start = entries.partition_point(|&(machine, text_offset, _)| {
                    (machine, text_offset) < (caller, offset)
                });
                let mut matched: Option<&'a T> = None;
                for &(machine, text_offset, call_idx) in &entries[start..] {
                    if machine != caller || text_offset != offset {
                        break;
                    }
                    let candidate = &calls[call_idx];
                    if candidate.owner() == expected_owner {
                        if matched.is_some() {
                            return Err(Error::Mismatch(
                                "fixed activation field lacks one reached call",
                            ));
                        }
                        matched = Some(candidate);
                    }
                }
                matched.ok_or(Error::Mismatch(
                    "fixed activation field lacks one reached call",
                ))
            }
        }
    }
}

/// Replay each issued routine against the placed call and its reached worker.
/// Programs without activation calls share the original bytes.
pub fn resolved_text<'a>(
    source: &'a ObjectPublication,
    calls: &[ObjectForeignCall],
) -> Result<Cow<'a, [u8]>, Error> {
    let original = source.object().text_section.bytes();
    let fields = &source.object().unresolved_fixed_activation_calls;
    let routines = source.fixed_activations();
    if fields.is_empty() && routines.is_empty() {
        if calls.iter().any(is_fixed_activation_call) {
            return Err(Error::Mismatch(
                "fixed call field roster differs from its physical calls",
            ));
        }
        return Ok(Cow::Borrowed(original));
    }
    let mut fixed_call_indices = Vec::with_capacity(fields.len());
    for (index, call) in calls.iter().enumerate() {
        if is_fixed_activation_call(call) {
            fixed_call_indices.push(index);
        }
    }
    if fields.len() != fixed_call_indices.len() {
        return Err(Error::Mismatch(
            "fixed call field roster differs from its physical calls",
        ));
    }
    let architecture = source.text().target.architecture;
    let align_slack = usize::from(architecture == target::Architecture::Aarch64) * 3;
    let extra_capacity = routines.iter().try_fold(0usize, |accumulator, routine| {
        let mut total = accumulator
            .checked_add(routine.bytes().len())?
            .checked_add(align_slack)?;
        for stub in routine.split_switch_stubs() {
            total = total
                .checked_add(stub.bytes.len())?
                .checked_add(align_slack)?;
        }
        Some(total)
    });
    let mut resolved = Vec::with_capacity(
        extra_capacity
            .and_then(|extra| original.len().checked_add(extra))
            .unwrap_or(original.len()),
    );
    resolved.extend_from_slice(original);
    let mut offsets = Vec::with_capacity(routines.len());
    for routine in routines {
        let NormalizedForeignCallMechanism::FixedActivation(call) = &routine.binding().mechanism
        else {
            return Err(Error::Mismatch(
                "local activation routine lost its selected boundary",
            ));
        };
        if !fixed_call_indices
            .iter()
            .any(|&index| &calls[index].binding == routine.binding())
            || !source
                .installation_authority()
                .matches_frame(&routine.frame().post_allocation_machine, routine.frame())
            || routine.bytes().is_empty()
            || routine.binding().fixed_activation_stack_bytes()
                != Some(routine.caller_stack_bytes())
        {
            return Err(Error::Mismatch(
                "fixed activation routine differs from its reached calling plan",
            ));
        }
        if architecture == target::Architecture::Aarch64 {
            // Keep AArch64 routine entries 4-byte aligned.
            while !resolved.len().is_multiple_of(4) {
                resolved.push(0);
            }
        }
        let start = resolved.len();
        resolved.extend_from_slice(routine.bytes());
        match (call.action, routine.worker_call()) {
            (
                FixedActivationAction::Step { worker, .. }
                | FixedActivationAction::StepSplit { worker, .. },
                Some((offset, selected)),
            ) if selected == worker => {
                let target = source.text().function(worker).ok_or(Error::Mismatch(
                    "fixed activation worker was not placed in this program",
                ))?;
                // The local field must be inside this routine, even when previous routines exist.
                let end = offset.checked_add(4).ok_or(Error::Overflow)?;
                if (architecture == target::Architecture::X86_64 && offset == 0)
                    || end > routine.bytes().len()
                {
                    return Err(Error::Mismatch(
                        "fixed activation worker call lies outside its routine",
                    ));
                }
                resolve_call(
                    architecture,
                    &mut resolved,
                    start.checked_add(offset).ok_or(Error::Overflow)?,
                    host(target.section_offset)?,
                )?;
            }
            (
                FixedActivationAction::Prepare { .. }
                | FixedActivationAction::Park { .. }
                | FixedActivationAction::Resume { .. }
                | FixedActivationAction::ParkLease { .. }
                | FixedActivationAction::OpenLease { .. }
                | FixedActivationAction::LeaseGet { .. }
                | FixedActivationAction::ResumeLease { .. },
                None,
            ) => {}
            _ => {
                return Err(Error::Mismatch(
                    "fixed activation lost its exact worker entry",
                ));
            }
        }
        offsets.push(start);
    }
    let total_stubs: usize = routines
        .iter()
        .map(|routine| routine.split_switch_stubs().len())
        .sum();
    let mut switch_stubs: Vec<(
        (
            semantic_vocabulary::MachineId,
            semantic_vocabulary::MachineId,
        ),
        usize,
    )> = Vec::with_capacity(total_stubs);
    if total_stubs > 0 {
        let bucket_count = total_stubs.saturating_mul(2).next_power_of_two().max(16);
        let bucket_mask = bucket_count - 1;
        let mut buckets = vec![usize::MAX; bucket_count];
        for routine in routines {
            for stub in routine.split_switch_stubs() {
                let key = (stub.caller, stub.callee);
                let mut slot = ((key.0.get() as usize).wrapping_mul(0x9e37_79b9)
                    ^ (key.1.get() as usize).wrapping_mul(0x85eb_ca6b))
                    & bucket_mask;
                let already_present = loop {
                    let stub_index = buckets[slot];
                    if stub_index == usize::MAX {
                        break false;
                    }
                    if switch_stubs[stub_index].0 == key {
                        break true;
                    }
                    slot = (slot + 1) & bucket_mask;
                };
                if already_present {
                    continue;
                }
                let callee_target = source.text().function(stub.callee).ok_or(Error::Mismatch(
                    "split switch callee was not placed in this program",
                ))?;
                if architecture == target::Architecture::Aarch64 {
                    while !resolved.len().is_multiple_of(4) {
                        resolved.push(0);
                    }
                }
                let stub_start = resolved.len();
                resolved.extend_from_slice(&stub.bytes);
                let callee_offset = host(callee_target.section_offset)?;
                resolve_branch(
                    architecture,
                    &mut resolved,
                    stub_start
                        .checked_add(stub.direct_jump)
                        .ok_or(Error::Overflow)?,
                    callee_offset,
                )?;
                resolve_call(
                    architecture,
                    &mut resolved,
                    stub_start
                        .checked_add(stub.switched_call)
                        .ok_or(Error::Overflow)?,
                    callee_offset,
                )?;
                let stub_index = switch_stubs.len();
                switch_stubs.push((key, stub_start));
                buckets[slot] = stub_index;
            }
        }
    }
    if !switch_stubs.is_empty() {
        if !switch_stubs.is_sorted_by_key(|&(call_key, _)| call_key) {
            switch_stubs.sort_unstable_by_key(|&(call_key, _)| call_key);
        }
        for internal_call in &source.text().resolved_internal_machine_calls {
            let Ok(position) = switch_stubs.binary_search_by_key(
                &(internal_call.caller, internal_call.callee),
                |&(call_key, _)| call_key,
            ) else {
                continue;
            };
            let stub_start = switch_stubs[position].1;
            let offset = host(internal_call.field_section_offset)?;
            retarget_call(architecture, &mut resolved, offset, stub_start)?;
        }
    }
    let fixed_call_lookup = FixedCallLookup::build(calls, &fixed_call_indices, fields.len());
    for field in fields {
        let offset = host(field.field_section_offset)?;
        let expected_owner = target_vocabulary::CallSiteOwner::from(field.invocation_site);
        let call = fixed_call_lookup.find_unique(field.caller, offset, expected_owner)?;
        let mut matching = routines
            .iter()
            .zip(&offsets)
            .filter(|(routine, _)| routine.binding() == &call.binding);
        let (Some((_, &target)), None) = (matching.next(), matching.next()) else {
            return Err(Error::Mismatch(
                "fixed activation field lacks one issued routine",
            ));
        };
        let valid_field_layout = match architecture {
            target::Architecture::X86_64 => {
                field.field_section_offset.checked_add(4)
                    == Some(field.next_instruction_section_offset)
                    && field.opcode_section_offset.checked_add(1)
                        == Some(field.field_section_offset)
            }
            target::Architecture::Aarch64 => {
                field.opcode_section_offset == field.field_section_offset
                    && field.next_instruction_section_offset == field.field_section_offset
            }
            target::Architecture::Riscv64
            | target::Architecture::Alpha
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64 => false,
        };
        if field.field_byte_width != 4
            || field.addend != 0
            || !valid_field_layout
            || offset.checked_add(4).is_none_or(|end| end > original.len())
        {
            return Err(Error::Mismatch(
                "fixed activation field is not a direct local call",
            ));
        }
        resolve_call(architecture, &mut resolved, offset, target)?;
    }
    Ok(Cow::Owned(resolved))
}

fn write_x86_rel32(text: &mut [u8], field: usize, end: usize, target: usize) -> Result<(), Error> {
    let displacement = i64::try_from(target)
        .map_err(|_| Error::Overflow)?
        .checked_sub(i64::try_from(end).map_err(|_| Error::Overflow)?)
        .and_then(|delta| i32::try_from(delta).ok())
        .ok_or(Error::Overflow)?;
    text[field..end].copy_from_slice(&displacement.to_le_bytes());
    Ok(())
}

// AArch64 `B` (`0x1400_0000`) and `BL` (`0x9400_0000`) encode a PC-relative
// signed 26-bit instruction-word offset (`delta / 4`) relative to the branch
// instruction's own address (`field`), unlike x86-64 which measures from `end`.
fn write_aarch64_branch26(
    text: &mut [u8],
    field: usize,
    end: usize,
    target: usize,
    opcode_base: u32,
) -> Result<(), Error> {
    let delta = i64::try_from(target)
        .map_err(|_| Error::Overflow)?
        .checked_sub(i64::try_from(field).map_err(|_| Error::Overflow)?)
        .ok_or(Error::Overflow)?;
    let words = delta / 4;
    if !(-(1 << 25)..(1 << 25)).contains(&words) {
        return Err(Error::Overflow);
    }
    let instruction = opcode_base | ((words as u32) & 0x03ff_ffff);
    text[field..end].copy_from_slice(&instruction.to_le_bytes());
    Ok(())
}

// `resolve_call` and `resolve_branch` require an untouched zero placeholder so
// we never silently overwrite a previously patched site; `retarget_call` below
// intentionally rewrites an already-resolved internal call to a split-switch stub.
/// All offsets are section-relative. Only the selected four-byte operand may change.
fn resolve_call(
    architecture: target::Architecture,
    text: &mut [u8],
    field: usize,
    target: usize,
) -> Result<(), Error> {
    match architecture {
        target::Architecture::X86_64 => {
            let opcode = field.checked_sub(1).ok_or(Error::Overflow)?;
            let end = field.checked_add(4).ok_or(Error::Overflow)?;
            if text.get(opcode..end) != Some(&[0xe8, 0, 0, 0, 0]) {
                return Err(Error::Mismatch(
                    "fixed activation does not have the issued call field",
                ));
            }
            write_x86_rel32(text, field, end, target)
        }
        target::Architecture::Aarch64 => {
            let end = field.checked_add(4).ok_or(Error::Overflow)?;
            if !field.is_multiple_of(4)
                || !target.is_multiple_of(4)
                || text.get(field..end) != Some(&0x9400_0000_u32.to_le_bytes())
            {
                return Err(Error::Mismatch(
                    "fixed activation does not have the issued AArch64 bl field",
                ));
            }
            write_aarch64_branch26(text, field, end, target, 0x9400_0000)
        }
        target::Architecture::Riscv64
        | target::Architecture::Alpha
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => {
            Err(Error::Mismatch("target does not use machine call fields"))
        }
    }
}

fn resolve_branch(
    architecture: target::Architecture,
    text: &mut [u8],
    field: usize,
    target: usize,
) -> Result<(), Error> {
    match architecture {
        target::Architecture::X86_64 => {
            let opcode = field.checked_sub(1).ok_or(Error::Overflow)?;
            let end = field.checked_add(4).ok_or(Error::Overflow)?;
            if text.get(opcode..end) != Some(&[0xe9, 0, 0, 0, 0]) {
                return Err(Error::Mismatch(
                    "split switch stub does not have the issued jmp field",
                ));
            }
            write_x86_rel32(text, field, end, target)
        }
        target::Architecture::Aarch64 => {
            let end = field.checked_add(4).ok_or(Error::Overflow)?;
            if !field.is_multiple_of(4)
                || !target.is_multiple_of(4)
                || text.get(field..end) != Some(&0x1400_0000_u32.to_le_bytes())
            {
                return Err(Error::Mismatch(
                    "split switch stub does not have the issued AArch64 b field",
                ));
            }
            write_aarch64_branch26(text, field, end, target, 0x1400_0000)
        }
        target::Architecture::Riscv64
        | target::Architecture::Alpha
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => {
            Err(Error::Mismatch("target does not use machine branch fields"))
        }
    }
}

fn retarget_call(
    architecture: target::Architecture,
    text: &mut [u8],
    field: usize,
    target: usize,
) -> Result<(), Error> {
    match architecture {
        target::Architecture::X86_64 => {
            let opcode = field.checked_sub(1).ok_or(Error::Overflow)?;
            let end = field.checked_add(4).ok_or(Error::Overflow)?;
            if text.get(opcode) != Some(&0xe8) || end > text.len() {
                return Err(Error::Mismatch(
                    "split switch site is not an x86-64 direct call",
                ));
            }
            write_x86_rel32(text, field, end, target)
        }
        target::Architecture::Aarch64 => {
            let end = field.checked_add(4).ok_or(Error::Overflow)?;
            let raw = text
                .get(field..end)
                .ok_or(Error::Mismatch("split switch site lies outside text"))?;
            let word = u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]);
            if !field.is_multiple_of(4)
                || !target.is_multiple_of(4)
                || (word & 0xfc00_0000) != 0x9400_0000
            {
                return Err(Error::Mismatch(
                    "split switch site is not an AArch64 bl instruction",
                ));
            }
            write_aarch64_branch26(text, field, end, target, 0x9400_0000)
        }
        target::Architecture::Riscv64
        | target::Architecture::Alpha
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => Err(Error::Mismatch(
            "target does not use machine call retargeting",
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_object_can_link_a_caller_forward_and_its_selected_worker_backward() {
        let mut text = [0x90, 0xe8, 0, 0, 0, 0, 0xc3, 0xe8, 0, 0, 0, 0, 0xc3];
        resolve_call(target::Architecture::X86_64, &mut text, 2, 7).unwrap();
        resolve_call(target::Architecture::X86_64, &mut text, 8, 0).unwrap();
        assert_eq!(i32::from_le_bytes(text[2..6].try_into().unwrap()), 1);
        assert_eq!(i32::from_le_bytes(text[8..12].try_into().unwrap()), -12);
        assert_eq!(text[6], 0xc3);
    }

    #[test]
    fn aarch64_bl_links_forward_and_backward() {
        let bl0 = 0x9400_0000_u32.to_le_bytes();
        let ret = 0xd65f_03c0_u32.to_le_bytes();
        let mut text = Vec::new();
        text.extend_from_slice(&bl0); // 0 -> target 8 (+2 words)
        text.extend_from_slice(&ret); // 4
        text.extend_from_slice(&bl0); // 8 -> target 0 (-2 words)
        resolve_call(target::Architecture::Aarch64, &mut text, 0, 8).unwrap();
        resolve_call(target::Architecture::Aarch64, &mut text, 8, 0).unwrap();
        assert_eq!(
            u32::from_le_bytes(text[0..4].try_into().unwrap()),
            0x9400_0002
        );
        assert_eq!(
            u32::from_le_bytes(text[8..12].try_into().unwrap()),
            0x9400_0000 | ((-2i32 as u32) & 0x03ff_ffff)
        );
    }

    #[test]
    fn a_moved_or_prepopulated_field_does_not_change_text() {
        for (mut text, field) in [
            ([0xe8, 1, 0, 0, 0], 1),
            ([0xe8, 0, 0, 0, 0], 2),
            ([0x90, 0, 0, 0, 0], 1),
        ] {
            let original = text;
            assert!(resolve_call(target::Architecture::X86_64, &mut text, field, 0).is_err());
            assert_eq!(text, original);
        }
    }

    #[test]
    fn fixed_call_lookup_covers_linear_direct_sorted_indexed_and_duplicate_rejection() {
        use semantic_vocabulary::{MachineId, OperationId};
        use target_vocabulary::CallSiteOwner;

        #[derive(Debug, PartialEq, Eq)]
        struct StubCall {
            machine: MachineId,
            text_offset: usize,
            owner: CallSiteOwner,
            tag: usize,
        }

        impl FixedCallEntry for StubCall {
            fn machine(&self) -> MachineId {
                self.machine
            }
            fn text_offset(&self) -> usize {
                self.text_offset
            }
            fn owner(&self) -> CallSiteOwner {
                self.owner
            }
        }

        let mk = |machine: u64, text_offset: usize, op: u64, tag: usize| StubCall {
            machine: MachineId::new(machine).unwrap(),
            text_offset,
            owner: CallSiteOwner::Operation(OperationId::new(op).unwrap()),
            tag,
        };

        // 1. Small (<= 8) uses SmallLinear.
        let small = vec![mk(3, 16, 1, 10), mk(1, 8, 2, 20), mk(2, 12, 3, 30)];
        let small_idx: Vec<usize> = (0..small.len()).collect();
        let small_lookup = FixedCallLookup::build(&small, &small_idx, 3);
        assert!(matches!(small_lookup, FixedCallLookup::SmallLinear { .. }));
        assert_eq!(
            small_lookup
                .find_unique(
                    MachineId::new(1).unwrap(),
                    8,
                    CallSiteOwner::Operation(OperationId::new(2).unwrap()),
                )
                .unwrap()
                .tag,
            20
        );
        assert!(
            small_lookup
                .find_unique(
                    MachineId::new(9).unwrap(),
                    0,
                    CallSiteOwner::Operation(OperationId::new(1).unwrap()),
                )
                .is_err()
        );

        // 2. Sorted (> 8) uses zero-alloc DirectSorted, disambiguates owners at same (machine, offset),
        //    and rejects duplicate matching owners.
        let mut sorted: Vec<StubCall> = (1..=10)
            .map(|k| mk(k, (k as usize) * 8, k, k as usize))
            .collect();
        // Same (machine=5, offset=40) with distinct owner=105 must both resolve uniquely.
        sorted.insert(5, mk(5, 40, 105, 500));
        let sorted_idx: Vec<usize> = (0..sorted.len()).collect();
        let sorted_lookup = FixedCallLookup::build(&sorted, &sorted_idx, 11);
        assert!(matches!(
            sorted_lookup,
            FixedCallLookup::DirectSorted { .. }
        ));
        assert_eq!(
            sorted_lookup
                .find_unique(
                    MachineId::new(5).unwrap(),
                    40,
                    CallSiteOwner::Operation(OperationId::new(5).unwrap()),
                )
                .unwrap()
                .tag,
            5
        );
        assert_eq!(
            sorted_lookup
                .find_unique(
                    MachineId::new(5).unwrap(),
                    40,
                    CallSiteOwner::Operation(OperationId::new(105).unwrap()),
                )
                .unwrap()
                .tag,
            500
        );
        assert!(
            sorted_lookup
                .find_unique(
                    MachineId::new(5).unwrap(),
                    44,
                    CallSiteOwner::Operation(OperationId::new(5).unwrap()),
                )
                .is_err()
        );

        // Duplicate same owner on DirectSorted rejects.
        let mut dup_sorted = sorted;
        dup_sorted.insert(5, mk(5, 40, 5, 999));
        let dup_sorted_idx: Vec<usize> = (0..dup_sorted.len()).collect();
        let dup_sorted_lookup = FixedCallLookup::build(&dup_sorted, &dup_sorted_idx, 12);
        assert!(matches!(
            dup_sorted_lookup,
            FixedCallLookup::DirectSorted { .. }
        ));
        assert!(
            dup_sorted_lookup
                .find_unique(
                    MachineId::new(5).unwrap(),
                    40,
                    CallSiteOwner::Operation(OperationId::new(5).unwrap()),
                )
                .is_err()
        );

        // 3. Unsorted (> 8) uses SortedIndex and rejects duplicates.
        let mut unsorted: Vec<StubCall> = (1..=10)
            .rev()
            .map(|k| mk(k, (k as usize) * 8, k, k as usize))
            .collect();
        unsorted.push(mk(4, 32, 4, 444));
        let unsorted_idx: Vec<usize> = (0..unsorted.len()).collect();
        let unsorted_lookup = FixedCallLookup::build(&unsorted, &unsorted_idx, 11);
        assert!(matches!(
            unsorted_lookup,
            FixedCallLookup::SortedIndex { .. }
        ));
        assert_eq!(
            unsorted_lookup
                .find_unique(
                    MachineId::new(7).unwrap(),
                    56,
                    CallSiteOwner::Operation(OperationId::new(7).unwrap()),
                )
                .unwrap()
                .tag,
            7
        );
        assert!(
            unsorted_lookup
                .find_unique(
                    MachineId::new(4).unwrap(),
                    32,
                    CallSiteOwner::Operation(OperationId::new(4).unwrap()),
                )
                .is_err()
        );
    }
}
