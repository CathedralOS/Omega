// Unit tests for x86-64 frame prologue/epilogue encoding, unwind steps, 4 KiB
// stack probing, compact push/pop folding, and canonical addressing modes.

use super::{
    X86_64_STACK_PROBE_INTERVAL_BYTES, X86_64FrameProtocolError, X86_64FrameSlot, X86_64StackProbe,
    encode_system_v_amd64_frame_protocol,
};
use calling_conventions::MachineRegister;
use calling_conventions::frame_unwind::{
    EncodedFrameProtocol, FrameProtocolEffect, FrameProtocolStep,
};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};

const NO_PROBE: X86_64StackProbe = X86_64StackProbe {
    interval_bytes: X86_64_STACK_PROBE_INTERVAL_BYTES,
    touches: 0,
};

fn physical_register_model() -> &'static ValidatedPhysicalRegisterModel {
    crate::validated_x86_64_physical_register_model()
}

fn view(name: &str) -> RegisterViewId {
    physical_register_model()
        .model()
        .view_named(name)
        .unwrap()
        .id
}

fn frame_slot(name: &str, offset_bytes: u64, size_bytes: u64) -> X86_64FrameSlot {
    X86_64FrameSlot {
        view: view(name),
        offset_bytes,
        size_bytes,
    }
}

const fn stack_probe(touches: u32) -> X86_64StackProbe {
    X86_64StackProbe {
        interval_bytes: X86_64_STACK_PROBE_INTERVAL_BYTES,
        touches,
    }
}

const fn step(end_offset: u32, effect: FrameProtocolEffect) -> FrameProtocolStep {
    FrameProtocolStep { end_offset, effect }
}

const fn register_effect(
    register: MachineRegister,
    frame_offset_bytes: u32,
) -> FrameProtocolEffect {
    FrameProtocolEffect::Register {
        register,
        frame_offset_bytes,
    }
}

const fn push_pop_effect(register: MachineRegister) -> FrameProtocolEffect {
    FrameProtocolEffect::PushPopRegister { register }
}

const fn adjust_effect(bytes: u32) -> FrameProtocolEffect {
    FrameProtocolEffect::AdjustStack { bytes }
}

#[track_caller]
fn check_xmm_callee_save_protocol(
    use_vex: bool,
    expected_prologue: &[u8],
    expected_epilogue: &[u8],
    expected_step_offsets: [u32; 4],
) {
    let model = physical_register_model();
    let slots = [
        frame_slot("rbx", 0, 8),
        frame_slot("xmm6", 16, 16),
        frame_slot("xmm12", 32, 16),
    ];
    let encoded = if use_vex {
        let plan = super::plan_system_v_amd64_frame_protocol(model, 64, NO_PROBE, &slots)
            .unwrap()
            .with_vex_xmm_saves(true);
        super::encode_planned_system_v_amd64_frame_protocol(model, &plan).unwrap()
    } else {
        encode_system_v_amd64_frame_protocol(model, 64, NO_PROBE, &slots).unwrap()
    };
    assert_eq!(encoded.prologue, expected_prologue);
    assert_eq!(encoded.epilogue, expected_epilogue);
    assert_eq!(
        encoded.prologue_steps,
        [
            step(expected_step_offsets[0], adjust_effect(64)),
            step(
                expected_step_offsets[1],
                register_effect(MachineRegister::X86Rbx, 0),
            ),
            step(
                expected_step_offsets[2],
                register_effect(MachineRegister::X86Xmm(6), 16),
            ),
            step(
                expected_step_offsets[3],
                register_effect(MachineRegister::X86Xmm(12), 32),
            ),
        ]
    );
}

#[test]
fn full_vector_frame_transfer_uses_unaligned_128_bit_moves() {
    let model = physical_register_model();
    for (load, opcode) in [(false, 0x11), (true, 0x10)] {
        assert_eq!(
            super::encode_x86_64_frame_memory(model, view("xmm15"), 8, 16, load).unwrap(),
            vec![0x44, 0x0f, opcode, 0x7c, 0x24, 8]
        );
    }
    assert!(super::encode_x86_64_frame_memory(model, view("r15"), 8, 16, false).is_err());
}

#[test]
fn frame_transfer_reports_the_unsupported_width_for_each_register_class() {
    let model = physical_register_model();
    for name in ["rsi", "xmm8"] {
        assert_eq!(
            super::encode_x86_64_frame_memory(model, view(name), 0, 3, true),
            Err(X86_64FrameProtocolError::UnsupportedTransferWidth(3))
        );
    }
}

#[test]
fn physical_frame_transfers_keep_byte_and_float_store_extents() {
    let model = physical_register_model();
    for (name, offset, width, load, expected) in [
        ("rsi", 3, 1, false, &[0x40, 0x88, 0x74, 0x24, 3][..]),
        ("r9", 2, 2, true, &[0x44, 0x0f, 0xb7, 0x4c, 0x24, 2]),
        (
            "xmm8",
            4,
            4,
            false,
            &[0xf3, 0x44, 0x0f, 0x11, 0x44, 0x24, 4],
        ),
        (
            "xmm8",
            256,
            4,
            false,
            &[0xf3, 0x44, 0x0f, 0x11, 0x84, 0x24, 0, 1, 0, 0],
        ),
    ] {
        assert_eq!(
            super::encode_x86_64_frame_memory(model, view(name), offset, width, load).unwrap(),
            expected
        );
    }
}

#[test]
fn pointer_transfers_encode_extended_base_and_exact_tail_width() {
    let model = physical_register_model();
    for (value, base, offset, width, load, expected) in [
        ("r11", "r10", 0, 8, false, &[0x4d, 0x89, 0x1a][..]),
        ("r11", "r13", 0, 8, false, &[0x4d, 0x89, 0x5d, 0]),
        ("r11", "r12", 0, 8, false, &[0x4d, 0x89, 0x1c, 0x24]),
        ("r11", "r10", 24, 8, false, &[0x4d, 0x89, 0x5a, 24]),
        ("r9", "r12", 13, 1, false, &[0x45, 0x88, 0x4c, 0x24, 13]),
        (
            "xmm0",
            "r12",
            4,
            8,
            true,
            &[0xf2, 0x41, 0x0f, 0x10, 0x44, 0x24, 4],
        ),
        (
            "xmm0",
            "r12",
            256,
            8,
            true,
            &[0xf2, 0x41, 0x0f, 0x10, 0x84, 0x24, 0, 1, 0, 0],
        ),
    ] {
        assert_eq!(
            super::encode_x86_64_pointer_memory(
                model,
                view(value),
                view(base),
                offset,
                width,
                load
            )
            .unwrap(),
            expected
        );
    }
}

#[test]
fn canonical_frame_encodes_adjust_save_restore_and_inverse_adjust() {
    let EncodedFrameProtocol {
        prologue, epilogue, ..
    } = encode_system_v_amd64_frame_protocol(
        physical_register_model(),
        24,
        NO_PROBE,
        &[frame_slot("rbx", 0, 8), frame_slot("r12", 8, 8)],
    )
    .unwrap();
    assert_eq!(&prologue[..4], &[0x48, 0x83, 0xec, 24]);
    assert_eq!(&epilogue[epilogue.len() - 4..], &[0x48, 0x83, 0xc4, 24]);
    assert_ne!(prologue, epilogue);
}

#[test]
fn frame_release_never_sign_extends_past_i32() {
    let model = physical_register_model();
    let probe_for = |frame_size: u64| {
        stack_probe(u32::try_from(frame_size.div_ceil(X86_64_STACK_PROBE_INTERVAL_BYTES)).unwrap())
    };
    let EncodedFrameProtocol { epilogue, .. } =
        encode_system_v_amd64_frame_protocol(model, 0x7fff_f000, probe_for(0x7fff_f000), &[])
            .unwrap();
    assert_eq!(epilogue, [0x48, 0x81, 0xc4, 0x00, 0xf0, 0xff, 0x7f]);
    assert_eq!(
        encode_system_v_amd64_frame_protocol(model, 0x8000_0000, probe_for(0x8000_0000), &[]),
        Err(X86_64FrameProtocolError::InvalidFrameSize)
    );
}

#[test]
fn out_of_frame_slot_rejects() {
    assert_eq!(
        encode_system_v_amd64_frame_protocol(
            physical_register_model(),
            8,
            NO_PROBE,
            &[frame_slot("rbx", 8, 8)],
        ),
        Err(X86_64FrameProtocolError::NonCanonicalSlots)
    );
}

#[test]
fn probed_frame_commits_one_granule_per_touch_then_saves() {
    let EncodedFrameProtocol {
        prologue, epilogue, ..
    } = encode_system_v_amd64_frame_protocol(
        physical_register_model(),
        8_192,
        stack_probe(2),
        &[frame_slot("rbx", 0, 8)],
    )
    .unwrap();
    let chunk = [
        0x48, 0x81, 0xec, 0x00, 0x10, 0x00, 0x00, 0x80, 0x3c, 0x24, 0x00,
    ];
    assert_eq!(&prologue[..11], &chunk);
    assert_eq!(&prologue[11..22], &chunk);
    assert_eq!(&prologue[22..26], &[0x48, 0x89, 0x1c, 0x24]);
    assert_eq!(prologue.len(), 26);
    assert_eq!(
        &epilogue[epilogue.len() - 7..],
        &[0x48, 0x81, 0xc4, 0x00, 0x20, 0x00, 0x00]
    );
}

#[test]
fn steps_name_each_instruction_and_what_it_does_to_the_frame() {
    let encoded = encode_system_v_amd64_frame_protocol(
        physical_register_model(),
        8_192,
        stack_probe(2),
        &[frame_slot("rbx", 0, 8), frame_slot("r12", 8, 8)],
    )
    .unwrap();
    let page = adjust_effect(4_096);
    assert_eq!(
        encoded.prologue_steps,
        [
            step(7, page),
            step(11, FrameProtocolEffect::Unchanged),
            step(18, page),
            step(22, FrameProtocolEffect::Unchanged),
            step(26, register_effect(MachineRegister::X86Rbx, 0)),
            step(31, register_effect(MachineRegister::X86R12, 8)),
        ]
    );
    assert_eq!(encoded.prologue.len(), 31);
    assert_eq!(
        encoded.epilogue_steps,
        [
            step(5, register_effect(MachineRegister::X86R12, 8)),
            step(9, register_effect(MachineRegister::X86Rbx, 0)),
            step(16, adjust_effect(8_192)),
        ]
    );
    assert_eq!(encoded.epilogue.len(), 16);
}

#[test]
fn large_probe_walks_full_intervals_then_touches_the_exact_frame_bottom() {
    let model = physical_register_model();
    for frame in [12_289_u64, 16_384, 16_385, 1 << 30, i32::MAX as u64] {
        let encoded = encode_system_v_amd64_frame_protocol(
            model,
            frame,
            stack_probe(frame.div_ceil(4096) as u32),
            &[],
        )
        .unwrap();
        let code = &encoded.prologue;
        assert_eq!(code.len(), 39);
        assert_eq!(&code[..3], &[0x51, 0x31, 0xc9]);
        assert_eq!(&code[3..10], &[0x48, 0x81, 0xe9, 0, 16, 0, 0]);
        assert_eq!(&code[10..18], &[0x80, 0x7c, 0x0c, 8, 0, 0x48, 0x81, 0xf9]);
        let limit = i32::from_le_bytes(code[18..22].try_into().unwrap());
        assert_eq!(limit, -(((frame - 1) / 4096 * 4096) as i32));
        assert_eq!(code[22], 0x75);
        assert_eq!(24 + i32::from(code[23] as i8), 3);
        assert_eq!(&code[24..31], &[0x48, 0x8b, 0x0c, 0x24, 0x48, 0x81, 0xec]);
        assert_eq!(&code[31..35], &((frame - 8) as u32).to_le_bytes());
        assert_eq!(&code[35..], &[0x80, 0x3c, 0x24, 0]);
        assert_eq!(
            encoded
                .prologue_steps
                .iter()
                .map(|entry| entry.end_offset)
                .collect::<Vec<_>>(),
            [1, 3, 10, 15, 22, 24, 28, 35, 39]
        );
        for entry in &encoded.prologue_steps {
            let expected = match entry.end_offset {
                1 => adjust_effect(8),
                35 => adjust_effect((frame - 8) as u32),
                _ => FrameProtocolEffect::Unchanged,
            };
            assert_eq!(entry.effect, expected);
        }
        assert_eq!(
            encoded.epilogue_steps.last().unwrap().effect,
            adjust_effect(frame as u32)
        );
    }
}

#[test]
fn probed_frame_touches_the_partial_tail_chunk() {
    let EncodedFrameProtocol { prologue, .. } =
        encode_system_v_amd64_frame_protocol(physical_register_model(), 4_097, stack_probe(2), &[])
            .unwrap();
    assert_eq!(
        &prologue,
        &[
            0x48, 0x81, 0xec, 0x00, 0x10, 0x00, 0x00, 0x80, 0x3c, 0x24, 0x00, 0x48, 0x83, 0xec,
            0x01, 0x80, 0x3c, 0x24, 0x00,
        ]
    );
}

#[test]
fn frame_inside_one_granule_emits_no_probe() {
    let EncodedFrameProtocol { prologue, .. } =
        encode_system_v_amd64_frame_protocol(physical_register_model(), 4_096, NO_PROBE, &[])
            .unwrap();
    assert_eq!(&prologue, &[0x48, 0x81, 0xec, 0x00, 0x10, 0x00, 0x00]);
}

#[test]
fn probe_roster_must_match_the_committed_frame() {
    let model = physical_register_model();
    for (frame_size, touches) in [(8_192_u64, 0), (8_192, 1), (8_192, 3), (4_096, 1), (24, 1)] {
        assert_eq!(
            encode_system_v_amd64_frame_protocol(model, frame_size, stack_probe(touches), &[]),
            Err(X86_64FrameProtocolError::NonCanonicalProbe),
            "size {frame_size} touches {touches}"
        );
    }
    let foreign_interval = X86_64StackProbe {
        interval_bytes: 8_192,
        touches: 1,
    };
    assert_eq!(
        encode_system_v_amd64_frame_protocol(model, 8_192, foreign_interval, &[]),
        Err(X86_64FrameProtocolError::NonCanonicalProbe)
    );
}

#[test]
fn encodes_vex_xmm_callee_save_slots_and_unwind_effects() {
    check_xmm_callee_save_protocol(
        true,
        &[
            0x48, 0x83, 0xec, 64, // sub rsp, 64
            0x48, 0x89, 0x1c, 0x24, // mov [rsp], rbx
            0xc5, 0xf8, 0x11, 0x74, 0x24, 16, // vmovups [rsp+16], xmm6
            0xc5, 0x78, 0x11, 0x64, 0x24, 32, // vmovups [rsp+32], xmm12
        ],
        &[
            0xc5, 0x78, 0x10, 0x64, 0x24, 32, // vmovups xmm12, [rsp+32]
            0xc5, 0xf8, 0x10, 0x74, 0x24, 16, // vmovups xmm6, [rsp+16]
            0x48, 0x8b, 0x1c, 0x24, // mov rbx, [rsp]
            0x48, 0x83, 0xc4, 64, // add rsp, 64
        ],
        [4, 8, 14, 20],
    );
}

#[test]
fn encodes_xmm_callee_save_slots_and_unwind_effects() {
    check_xmm_callee_save_protocol(
        false,
        &[
            0x48, 0x83, 0xec, 64, // sub rsp, 64
            0x48, 0x89, 0x1c, 0x24, // mov [rsp], rbx
            0x0f, 0x11, 0x74, 0x24, 16, // movups [rsp+16], xmm6
            0x44, 0x0f, 0x11, 0x64, 0x24, 32, // movups [rsp+32], xmm12
        ],
        &[
            0x44, 0x0f, 0x10, 0x64, 0x24, 32, // movups xmm12, [rsp+32]
            0x0f, 0x10, 0x74, 0x24, 16, // movups xmm6, [rsp+16]
            0x48, 0x8b, 0x1c, 0x24, // mov rbx, [rsp]
            0x48, 0x83, 0xc4, 64, // add rsp, 64
        ],
        [4, 8, 13, 19],
    );
}

#[test]
fn frame_address_and_pointer_store_use_shortest_canonical_displacement_and_reject_overlong() {
    let model = physical_register_model();
    let (rax, r12, r13, rbx) = (view("rax"), view("r12"), view("r13"), view("rbx"));

    for (register_view, displacement, expected) in [
        (rax, 0, &[0x48, 0x8d, 0x04, 0x24][..]),
        (r12, 0, &[0x4c, 0x8d, 0x24, 0x24]),
        (rax, 8, &[0x48, 0x8d, 0x44, 0x24, 8]),
        (rax, -128, &[0x48, 0x8d, 0x44, 0x24, 0x80]),
        (rax, 127, &[0x48, 0x8d, 0x44, 0x24, 0x7f]),
        (rax, 128, &[0x48, 0x8d, 0x84, 0x24, 0x80, 0, 0, 0]),
        (rax, -129, &[0x48, 0x8d, 0x84, 0x24, 0x7f, 0xff, 0xff, 0xff]),
    ] {
        let encoded =
            super::encode_frame_address_signed(model, register_view, displacement).unwrap();
        assert_eq!(encoded, expected, "disp {displacement}");
        assert!(super::validate_frame_address(
            model,
            register_view,
            displacement,
            1,
            0,
            &encoded
        ));
    }

    // Overlong disp32/disp8 for disp=0 or disp=8 must be rejected as non-canonical.
    for (displacement, overlong) in [
        (0, &[0x48, 0x8d, 0x84, 0x24, 0, 0, 0, 0][..]),
        (0, &[0x48, 0x8d, 0x44, 0x24, 0]),
        (8, &[0x48, 0x8d, 0x84, 0x24, 8, 0, 0, 0]),
    ] {
        assert!(!super::validate_frame_address(
            model,
            rax,
            displacement,
            1,
            0,
            overlong
        ));
    }

    // Aligned frame addresses round-trip with compact disp8 and disp32 steps.
    for (register_view, offset, align, member) in
        [(r12, 48, 64, 24), (rax, 16, 32, 0), (rbx, 256, 64, 160)]
    {
        let aligned =
            super::encode_x86_64_aligned_frame_address(model, register_view, offset, align, member)
                .unwrap();
        assert!(super::validate_frame_address(
            model,
            register_view,
            offset as i32,
            align,
            member,
            &aligned,
        ));
    }

    // Pointer store suffix matches canonical zero-displacement encodings for ordinary, SIB, and R13 bases.
    for base in [rbx, r12, r13] {
        let mut combined = super::encode_frame_address_signed(model, base, 16).unwrap();
        let prefix_len = combined.len();
        combined.extend_from_slice(
            &super::encode_x86_64_pointer_memory(model, rax, base, 0, 8, false).unwrap(),
        );
        assert_eq!(
            super::decode_pointer_store_suffix(model, rax, base, &combined),
            Some(&combined[..prefix_len])
        );
    }
    // Overlong 7-byte disp32 store suffix must be rejected.
    let overlong = [0x48, 0x8d, 0x5c, 0x24, 16, 0x48, 0x89, 0x83, 0, 0, 0, 0];
    assert!(super::decode_pointer_store_suffix(model, rax, rbx, &overlong).is_none());
}

#[test]
fn compact_push_pop_encodes_six_gpr_frame_in_twenty_bytes() {
    let slots: Vec<_> = ["rbx", "rbp", "r12", "r13", "r14", "r15"]
        .iter()
        .enumerate()
        .map(|(index, name)| frame_slot(name, (index as u64) * 8, 8))
        .collect();
    let encoded =
        encode_system_v_amd64_frame_protocol(physical_register_model(), 48, NO_PROBE, &slots)
            .unwrap();
    // Prologue: push r15; push r14; push r13; push r12; push rbp; push rbx (10 bytes).
    assert_eq!(
        encoded.prologue,
        &[0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53]
    );
    // Epilogue: pop rbx; pop rbp; pop r12; pop r13; pop r14; pop r15 (10 bytes).
    assert_eq!(
        encoded.epilogue,
        &[0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0x41, 0x5f]
    );
    assert_eq!(
        encoded.prologue_steps,
        [
            step(2, push_pop_effect(MachineRegister::X86R15)),
            step(4, push_pop_effect(MachineRegister::X86R14)),
            step(6, push_pop_effect(MachineRegister::X86R13)),
            step(8, push_pop_effect(MachineRegister::X86R12)),
            step(9, push_pop_effect(MachineRegister::X86Rbp)),
            step(10, push_pop_effect(MachineRegister::X86Rbx)),
        ]
    );
    assert_eq!(
        encoded.epilogue_steps,
        [
            step(1, push_pop_effect(MachineRegister::X86Rbx)),
            step(2, push_pop_effect(MachineRegister::X86Rbp)),
            step(4, push_pop_effect(MachineRegister::X86R12)),
            step(6, push_pop_effect(MachineRegister::X86R13)),
            step(8, push_pop_effect(MachineRegister::X86R14)),
            step(10, push_pop_effect(MachineRegister::X86R15)),
        ]
    );
}

#[test]
fn compact_push_pop_combines_with_sub_and_mov_slots_for_mixed_frames() {
    let encoded = encode_system_v_amd64_frame_protocol(
        physical_register_model(),
        64,
        NO_PROBE,
        &[
            frame_slot("xmm6", 16, 16),
            frame_slot("rbx", 48, 8),
            frame_slot("r12", 56, 8),
        ],
    )
    .unwrap();
    assert_eq!(
        encoded.prologue,
        &[
            0x41, 0x54, // push r12
            0x53, // push rbx
            0x48, 0x83, 0xec, 48, // sub rsp, 48
            0x0f, 0x11, 0x74, 0x24, 16, // movups [rsp+16], xmm6
        ]
    );
    assert_eq!(
        encoded.epilogue,
        &[
            0x0f, 0x10, 0x74, 0x24, 16, // movups xmm6, [rsp+16]
            0x48, 0x83, 0xc4, 48,   // add rsp, 48
            0x5b, // pop rbx
            0x41, 0x5c, // pop r12
        ]
    );
    assert_eq!(
        encoded.prologue_steps,
        [
            step(2, push_pop_effect(MachineRegister::X86R12)),
            step(3, push_pop_effect(MachineRegister::X86Rbx)),
            step(7, adjust_effect(48)),
            step(12, register_effect(MachineRegister::X86Xmm(6), 16)),
        ]
    );
    assert_eq!(
        encoded.epilogue_steps,
        [
            step(5, register_effect(MachineRegister::X86Xmm(6), 16)),
            step(9, adjust_effect(48)),
            step(10, push_pop_effect(MachineRegister::X86Rbx)),
            step(12, push_pop_effect(MachineRegister::X86R12)),
        ]
    );
}

#[test]
fn probed_frame_keeps_mov_saves_even_when_gprs_end_at_frame_top() {
    let encoded = encode_system_v_amd64_frame_protocol(
        physical_register_model(),
        8_192,
        stack_probe(2),
        &[frame_slot("r12", 8_184, 8)],
    )
    .unwrap();
    assert!(
        encoded
            .prologue_steps
            .iter()
            .all(|entry| !matches!(entry.effect, FrameProtocolEffect::PushPopRegister { .. }))
    );
    assert_eq!(
        encoded.epilogue_steps.last().unwrap().effect,
        adjust_effect(8_192)
    );
}
