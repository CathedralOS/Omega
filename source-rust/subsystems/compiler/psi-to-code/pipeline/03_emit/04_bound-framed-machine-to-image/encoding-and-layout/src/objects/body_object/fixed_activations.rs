//! Resolve local activation calls within one object text section. Moving a whole
//! object preserves both the caller-to-routine and routine-to-worker distances.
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

/// Replay each issued routine against the placed call and its reached worker.
/// Programs without activation calls share the original bytes.
pub fn resolved_text<'a>(
    source: &'a ObjectPublication,
    calls: &[ObjectForeignCall],
) -> Result<Cow<'a, [u8]>, Error> {
    let original = source.object().text_section.bytes();
    let fields = &source.object().unresolved_fixed_activation_calls;
    let routines = source.fixed_activations();
    let fixed_call_count = calls
        .iter()
        .filter(|call| is_fixed_activation_call(call))
        .count();
    if fields.len() != fixed_call_count {
        return Err(Error::Mismatch(
            "fixed call field roster differs from its physical calls",
        ));
    }
    if fields.is_empty() && routines.is_empty() {
        return Ok(Cow::Borrowed(original));
    }
    let fixed_call_indices: Vec<usize> = calls
        .iter()
        .enumerate()
        .filter(|(_, call)| is_fixed_activation_call(call))
        .map(|(index, _)| index)
        .collect();
    let arch = source.text().target.architecture;
    let align_slack = usize::from(arch == target::Architecture::Aarch64) * 3;
    let extra_capacity = routines.iter().try_fold(0usize, |acc, routine| {
        let mut total = acc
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
                .matches_frame(routine.physical_identity(), routine.frame())
            || routine.bytes().is_empty()
            || routine.binding().fixed_activation_stack_bytes()
                != Some(routine.caller_stack_bytes())
        {
            return Err(Error::Mismatch(
                "fixed activation routine differs from its reached calling plan",
            ));
        }
        if arch == target::Architecture::Aarch64 {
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
                if (arch == target::Architecture::X86_64 && offset == 0)
                    || end > routine.bytes().len()
                {
                    return Err(Error::Mismatch(
                        "fixed activation worker call lies outside its routine",
                    ));
                }
                resolve_call(
                    arch,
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
                if arch == target::Architecture::Aarch64 {
                    while !resolved.len().is_multiple_of(4) {
                        resolved.push(0);
                    }
                }
                let stub_start = resolved.len();
                resolved.extend_from_slice(&stub.bytes);
                let callee_offset = host(callee_target.section_offset)?;
                resolve_branch(
                    arch,
                    &mut resolved,
                    stub_start
                        .checked_add(stub.direct_jump)
                        .ok_or(Error::Overflow)?,
                    callee_offset,
                )?;
                resolve_call(
                    arch,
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
        if !switch_stubs.is_sorted_by_key(|&(k, _)| k) {
            switch_stubs.sort_unstable_by_key(|&(k, _)| k);
        }
        for internal_call in &source.text().resolved_internal_machine_calls {
            let Ok(pos) = switch_stubs
                .binary_search_by_key(&(internal_call.caller, internal_call.callee), |&(k, _)| k)
            else {
                continue;
            };
            let stub_start = switch_stubs[pos].1;
            let offset = host(internal_call.field_section_offset)?;
            retarget_call(arch, &mut resolved, offset, stub_start)?;
        }
    }
    let fixed_call_index = if fields.len() > 1 && fixed_call_indices.len() > 8 {
        let mut index: Vec<(semantic_vocabulary::MachineId, usize, usize)> = fixed_call_indices
            .iter()
            .map(|&idx| (calls[idx].machine, calls[idx].text_offset, idx))
            .collect();
        index.sort_unstable_by_key(|&(machine, text_offset, _)| (machine, text_offset));
        Some(index)
    } else {
        None
    };
    for field in fields {
        let offset = host(field.field_section_offset)?;
        let expected_owner = target_vocabulary::CallSiteOwner::from(field.invocation_site);
        let call = if let Some(index) = fixed_call_index.as_deref() {
            let start = index.partition_point(|&(machine, text_offset, _)| {
                (machine, text_offset) < (field.caller, offset)
            });
            let mut matched: Option<&ObjectForeignCall> = None;
            let mut duplicate = false;
            for &(machine, text_offset, call_idx) in &index[start..] {
                if machine != field.caller || text_offset != offset {
                    break;
                }
                let candidate = &calls[call_idx];
                if candidate.owner == expected_owner {
                    if matched.is_some() {
                        duplicate = true;
                        break;
                    }
                    matched = Some(candidate);
                }
            }
            if duplicate {
                return Err(Error::Mismatch(
                    "fixed activation field lacks one reached call",
                ));
            }
            matched.ok_or(Error::Mismatch(
                "fixed activation field lacks one reached call",
            ))?
        } else {
            let mut matching = fixed_call_indices
                .iter()
                .map(|&index| &calls[index])
                .filter(|call| {
                    call.machine == field.caller
                        && call.owner == expected_owner
                        && call.text_offset == offset
                });
            let (Some(call), None) = (matching.next(), matching.next()) else {
                return Err(Error::Mismatch(
                    "fixed activation field lacks one reached call",
                ));
            };
            call
        };
        let mut matching = routines
            .iter()
            .zip(&offsets)
            .filter(|(routine, _)| routine.binding() == &call.binding);
        let (Some((_, &target)), None) = (matching.next(), matching.next()) else {
            return Err(Error::Mismatch(
                "fixed activation field lacks one issued routine",
            ));
        };
        let valid_field_layout = match arch {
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
        resolve_call(arch, &mut resolved, offset, target)?;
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

/// All offsets are section-relative. Only the selected four-byte operand may change.
fn resolve_call(
    arch: target::Architecture,
    text: &mut [u8],
    field: usize,
    target: usize,
) -> Result<(), Error> {
    match arch {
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
    arch: target::Architecture,
    text: &mut [u8],
    field: usize,
    target: usize,
) -> Result<(), Error> {
    match arch {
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
    arch: target::Architecture,
    text: &mut [u8],
    field: usize,
    target: usize,
) -> Result<(), Error> {
    match arch {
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
}
