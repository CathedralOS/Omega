// Unit tests verifying `stack::validate` enforces temporary-stack peaks,
// x86-64/AArch64 non-tail call linkage prefixes, unit vs. scalar role
// separation, and zero caller-live bytes on sibling tail calls.

use super::{
    Architecture, ObjectScalarCallStack, ObjectScalarStack, ObjectUnitCallStack, ObjectUnitStack,
    validate,
};
use machine_code::{
    InternalMachineCallResolutionState, PlacedInternalMachineCallResolution,
    SelectedFormInternalMachineFixupKind,
};
use selected_instructions::{SelectedBlockId, SelectedInstructionId};
use semantic_vocabulary::{MachineId, OperationId};

fn call(architecture: Architecture) -> PlacedInternalMachineCallResolution {
    let x86 = architecture == Architecture::X86_64;
    let opcode = 12;
    let field = opcode + u64::from(x86);
    let next = opcode + if x86 { 5 } else { 4 };
    PlacedInternalMachineCallResolution {
        kind: if x86 {
            SelectedFormInternalMachineFixupKind::X86Relative32FromNextInstructionToInternalMachineV1
        } else {
            SelectedFormInternalMachineFixupKind::Aarch64BranchLinkImmediate26FromInstructionToInternalMachineV1
        },
        state: InternalMachineCallResolutionState::ResolvedInSectionV1,
        caller: MachineId::new(1).unwrap(),
        callee: MachineId::new(2).unwrap(),
        block: SelectedBlockId(0),
        instruction: SelectedInstructionId(3),
        owner: target_vocabulary::CallSiteOwner::Operation(OperationId::new(3).unwrap()),
        call_function_offset: opcode,
        call_section_offset: opcode,
        call_byte_count: next - opcode,
        opcode_function_offset: opcode,
        opcode_section_offset: opcode,
        field_function_offset: field,
        field_section_offset: field,
        next_instruction_function_offset: next,
        next_instruction_section_offset: next,
        callee_section_offset: 64,
        field_byte_width: 4,
        addend: 0,
        displacement: if x86 { 47 } else { 13 },
    }
}

#[test]
fn balanced_private_storage_is_included_in_peak_without_a_call() {
    let stack = ObjectScalarStack {
        local_peak_bytes: 40,
        stack_alignment: 16,
    };
    let check = |stack| {
        validate(
            false,
            (24, 16, false),
            Architecture::X86_64,
            16,
            &[],
            None,
            Some(stack),
            &[],
            &[],
        )
    };
    check(stack).unwrap();
    let mut understated = stack;
    understated.local_peak_bytes = 24;
    assert!(check(understated).is_err());
    let mut overstated = stack;
    overstated.local_peak_bytes += 16;
    assert!(check(overstated).is_err());
}

#[test]
fn scalar_call_edges_retain_exact_frame_prefix_owner_target_and_role() {
    for architecture in [Architecture::X86_64, Architecture::Aarch64] {
        let call = call(architecture);
        let (frame_bytes, peak) = match architecture {
            Architecture::X86_64 => (24, 32),
            Architecture::Aarch64 => (16, 16),
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => unreachable!(),
        };
        let stack = ObjectScalarStack {
            local_peak_bytes: peak,
            stack_alignment: 16,
        };
        let row = ObjectScalarCallStack {
            owner: call.owner,
            target: call.callee,
            text_offset: call.field_section_offset as usize,
            caller_live_bytes: peak,
        };
        let check = |stack, rows: &[ObjectScalarCallStack]| {
            validate(
                false,
                (frame_bytes, 16, true),
                architecture,
                0,
                &[(&call).into()],
                None,
                Some(stack),
                &[],
                rows,
            )
        };
        check(stack, &[row]).unwrap();
        let mut changed = row;
        changed.caller_live_bytes += 16;
        assert!(check(stack, &[changed]).is_err());
        changed = row;
        changed.target = call.caller;
        assert!(check(stack, &[changed]).is_err());
        changed = row;
        changed.owner = target_vocabulary::CallSiteOwner::Operation(OperationId::new(9).unwrap());
        assert!(check(stack, &[changed]).is_err());
        changed = row;
        changed.text_offset += 1;
        assert!(check(stack, &[changed]).is_err());
        let mut changed_stack = stack;
        changed_stack.local_peak_bytes += 16;
        assert!(check(changed_stack, &[row]).is_err());
        assert!(check(stack, &[]).is_err());
        assert!(check(stack, &[row, row]).is_err());
        assert!(
            validate(
                true,
                (frame_bytes, 16, true),
                architecture,
                0,
                &[(&call).into()],
                Some(ObjectUnitStack {
                    frame_bytes: frame_bytes as u32,
                    local_peak_bytes: peak,
                    stack_alignment: 16
                }),
                None,
                &[],
                &[row]
            )
            .is_err()
        );
    }
}

#[test]
fn retained_call_prefix_and_local_peak_cannot_be_changed_or_removed() {
    for architecture in [Architecture::X86_64, Architecture::Aarch64] {
        let call = call(architecture);
        let (frame_bytes, transient_bytes, peak) = match architecture {
            Architecture::X86_64 => (24, 8, 32),
            Architecture::Aarch64 => (16, 0, 16),
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => unreachable!(),
        };
        let stack = ObjectUnitStack {
            frame_bytes,
            local_peak_bytes: peak,
            stack_alignment: 16,
        };
        let row = ObjectUnitCallStack {
            owner: call.owner,
            target: call.callee,
            text_offset: call.field_section_offset as usize,
            active_frame_bytes: frame_bytes,
            transient_bytes,
            caller_live_bytes: peak,
        };
        let check = |stack, rows: &[ObjectUnitCallStack]| {
            validate(
                true,
                (u64::from(frame_bytes), 16, true),
                architecture,
                0,
                &[(&call).into()],
                Some(stack),
                None,
                rows,
                &[],
            )
        };
        check(stack, &[row]).unwrap();
        let mut prefix = row;
        prefix.active_frame_bytes += 16;
        prefix.caller_live_bytes += 16;
        assert!(check(stack, &[prefix]).is_err());
        let mut transient = row;
        transient.transient_bytes += 16;
        transient.caller_live_bytes += 16;
        assert!(check(stack, &[transient]).is_err());
        let mut peak = stack;
        peak.local_peak_bytes += 16;
        assert!(check(peak, &[row]).is_err());
        assert!(check(stack, &[]).is_err());
    }
}

#[test]
fn sibling_tail_call_edges_use_zero_caller_live_bytes_without_contains_call() {
    for architecture in [Architecture::X86_64, Architecture::Aarch64] {
        let mut tail = call(architecture);
        tail.kind = match architecture {
            Architecture::X86_64 => {
                SelectedFormInternalMachineFixupKind::X86JumpRelative32FromNextInstructionToInternalMachineV1
            }
            Architecture::Aarch64 => {
                SelectedFormInternalMachineFixupKind::Aarch64BranchImmediate26FromInstructionToInternalMachineV1
            }
            Architecture::Riscv64 | Architecture::Alpha | Architecture::Wasm32 | Architecture::Wasm64 => unreachable!(),
        };
        for frame_bytes in [0u32, 16u32] {
            let unit_stack = ObjectUnitStack {
                frame_bytes,
                local_peak_bytes: frame_bytes,
                stack_alignment: 16,
            };
            let unit_row = ObjectUnitCallStack {
                owner: tail.owner,
                target: tail.callee,
                text_offset: tail.field_section_offset as usize,
                active_frame_bytes: 0,
                transient_bytes: 0,
                caller_live_bytes: 0,
            };
            validate(
                true,
                (u64::from(frame_bytes), 16, false),
                architecture,
                0,
                &[(&tail).into()],
                Some(unit_stack),
                None,
                &[unit_row],
                &[],
            )
            .unwrap();
            let mut bad_unit = unit_row;
            bad_unit.caller_live_bytes = 16;
            assert!(
                validate(
                    true,
                    (u64::from(frame_bytes), 16, false),
                    architecture,
                    0,
                    &[(&tail).into()],
                    Some(unit_stack),
                    None,
                    &[bad_unit],
                    &[],
                )
                .is_err()
            );

            let scalar_stack = ObjectScalarStack {
                local_peak_bytes: frame_bytes,
                stack_alignment: 16,
            };
            let scalar_row = ObjectScalarCallStack {
                owner: tail.owner,
                target: tail.callee,
                text_offset: tail.field_section_offset as usize,
                caller_live_bytes: 0,
            };
            validate(
                false,
                (u64::from(frame_bytes), 16, false),
                architecture,
                0,
                &[(&tail).into()],
                None,
                Some(scalar_stack),
                &[],
                &[scalar_row],
            )
            .unwrap();
            let mut bad_scalar = scalar_row;
            bad_scalar.caller_live_bytes = 16;
            assert!(
                validate(
                    false,
                    (u64::from(frame_bytes), 16, false),
                    architecture,
                    0,
                    &[(&tail).into()],
                    None,
                    Some(scalar_stack),
                    &[],
                    &[bad_scalar],
                )
                .is_err()
            );
        }
    }
}
