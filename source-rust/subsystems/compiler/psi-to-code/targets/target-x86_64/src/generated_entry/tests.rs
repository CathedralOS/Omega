// Unit tests for `generated_entry` decoding of `bswap`, control-state reads, high-byte rejection, immediate widths, and call custody.

use super::*;

#[test]
fn byte_swap_decodes_without_modrm_or_flags() {
    for (bytes, register) in [
        (&[0x0f, 0xc8][..], Register::X86Rax),
        (&[0x49, 0x0f, 0xc9][..], Register::X86R9),
    ] {
        let (size, effects, control) = instruction(bytes, 0).unwrap();
        assert_eq!(size, bytes.len());
        assert_eq!(control, Control::FallThrough);
        let effects = effects.finish();
        assert_eq!(effects.registers_read().as_slice(), &[register]);
        assert_eq!(effects.registers().as_slice(), &[register]);
        assert!(
            !effects
                .machine_state()
                .contains_all(MachineStateSet::new([State::Flags]))
        );
    }
    assert!(instruction(&[0x66, 0x0f, 0xc8], 0).is_err());
    assert!(instruction(&[0x0f], 0).is_err());
}

#[test]
fn control_register_observation_is_use_without_a_preservation_write() {
    let evidence =
        decode_x86_64_generated_entry(&[0x0f, 0x01, 0x04, 0x24, 0x0f, 0x00, 0xc8, 0xc3], None)
            .unwrap();
    assert!(
        evidence
            .effects
            .machine_state()
            .contains_all(MachineStateSet::new([State::ControlState]))
    );
    assert!(
        !evidence
            .effects
            .clobbered_state()
            .contains_all(MachineStateSet::new([State::ControlState]))
    );
    assert!(
        evidence
            .effects
            .clobbered_state()
            .contains_all(MachineStateSet::new([State::StackPointer]))
    );
    assert!(
        evidence
            .effects
            .clobbered_state()
            .contains_all(MachineStateSet::new([State::InstructionPointer]))
    );
}

#[test]
fn unsupported_high_bytes_do_not_become_stack_registers() {
    for bytes in [
        &[0x88, 0xe0][..],
        &[0x88, 0xc4],
        &[0x0f, 0xb6, 0xc4],
        &[0x80, 0xc4, 0x01],
        &[0x88, 0xa4, 0x24, 0, 0, 0, 0],
    ] {
        assert!(decode_x86_64_generated_entry(bytes, None).is_err());
    }
    let rex = decode_x86_64_generated_entry(&[0x40, 0x88, 0xe0], None).unwrap();
    assert!(
        rex.effects
            .registers_read()
            .as_slice()
            .contains(&Register::X86Rsp)
    );
}

#[test]
fn immediate_width_keeps_following_return_in_its_own_row() {
    let evidence =
        decode_x86_64_generated_entry(&[0x66, 0xf7, 0xc0, 0, 0, 0x90, 0xc3], None).unwrap();
    assert_eq!(
        evidence
            .instructions
            .iter()
            .map(|row| row.byte_count)
            .collect::<Vec<_>>(),
        [5, 1, 1]
    );
    assert!(
        evidence
            .effects
            .clobbered_state()
            .contains_all(MachineStateSet::new([State::InstructionPointer]))
    );
    let rex =
        decode_x86_64_generated_entry(&[0x66, 0x48, 0xc7, 0xc0, 0, 0, 0x90, 0x90], None).unwrap();
    assert_eq!(rex.instructions.len(), 1);
    assert_eq!(rex.instructions[0].byte_count, 8);
    assert!(decode_x86_64_generated_entry(&[0x66, 0x48, 0xc7, 0xc0, 0, 0], None).is_err());
}

#[test]
fn local_prefix_call_and_body_relocation_have_distinct_exact_custody() {
    let bytes = [0xe8, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0, 0xc3];
    let evidence = decode_x86_64_generated_entry(&bytes, Some(6)).unwrap();
    assert_eq!(
        evidence.instructions[0].control,
        Control::LocalCall {
            target_byte_offset: 5
        }
    );
    assert_eq!(
        evidence.instructions[1].control,
        Control::Call {
            field_byte_offset: 6
        }
    );
    for displacement in [1, 127] {
        let mut changed = bytes;
        changed[1] = displacement;
        assert!(decode_x86_64_generated_entry(&changed, Some(6)).is_err());
    }
    assert!(decode_x86_64_generated_entry(&bytes, None).is_err());
    assert!(decode_x86_64_generated_entry(&bytes, Some(7)).is_err());
}

#[test]
fn indexed_sib_with_rex_x_records_r12_read_and_locked_mov_is_rejected() {
    // `mov rax, [rsp + r12 + 0]` (`4a 8b 84 24 00 00 00 00`) must record both `rsp` and `r12` reads.
    let evidence =
        decode_x86_64_generated_entry(&[0x4a, 0x8b, 0x84, 0x24, 0, 0, 0, 0, 0xc3], None).unwrap();
    assert!(
        evidence
            .effects
            .registers_read()
            .as_slice()
            .contains(&Register::X86R12)
    );
    assert!(
        evidence
            .effects
            .registers_read()
            .as_slice()
            .contains(&Register::X86Rsp)
    );
    // `lock mov rax, [rax + 0]` is architecturally `#UD` and must be rejected.
    assert!(
        decode_x86_64_generated_entry(&[0xf0, 0x48, 0x8b, 0x80, 0, 0, 0, 0, 0xc3], None).is_err()
    );
}

#[test]
fn floating_control_mxcsr_decodes_stack_memory_forms_and_rejects_prefixed_or_register_forms() {
    // `stmxcsr dword ptr [rsp + 8]` (`0F AE /3`) and `ldmxcsr dword ptr [rsp + 8]` (`0F AE /2`).
    for bytes in [
        &[0x0f, 0xae, 0x9c, 0x24, 8, 0, 0, 0, 0xc3][..],
        &[0x0f, 0xae, 0x94, 0x24, 8, 0, 0, 0, 0xc3][..],
    ] {
        let evidence = decode_x86_64_generated_entry(bytes, None).unwrap();
        assert_eq!(evidence.instructions[0].byte_count, 8);
        assert!(
            evidence
                .effects
                .registers_read()
                .as_slice()
                .contains(&Register::X86Rsp)
        );
        assert!(
            evidence
                .effects
                .machine_state()
                .contains_all(MachineStateSet::new([State::StackPointer]))
        );
    }
    // Prefixed `66/F3 0F AE`, REX.W `0F AE`, register-operand `0F AE`, and other `/reg` groups must be rejected.
    for rejected in [
        &[0x66, 0x0f, 0xae, 0x9c, 0x24, 8, 0, 0, 0, 0xc3][..],
        &[0xf3, 0x0f, 0xae, 0x9c, 0x24, 8, 0, 0, 0, 0xc3][..],
        &[0x48, 0x0f, 0xae, 0x9c, 0x24, 8, 0, 0, 0, 0xc3][..],
        &[0x0f, 0xae, 0xd8, 0xc3][..],
        &[0x0f, 0xae, 0xa4, 0x24, 8, 0, 0, 0, 0xc3][..],
    ] {
        assert!(decode_x86_64_generated_entry(rejected, None).is_err());
    }
}
