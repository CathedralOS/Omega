use super::{
    X86_64_STACK_PROBE_INTERVAL_BYTES, X86_64FrameProtocolError, X86_64FrameSlot, X86_64StackProbe,
    encode_system_v_amd64_frame_protocol,
};
use calling_conventions::MachineRegister;
use calling_conventions::frame_unwind::{
    EncodedFrameProtocol, FrameProtocolEffect, FrameProtocolStep,
};

const NO_PROBE: X86_64StackProbe = X86_64StackProbe {
    interval_bytes: X86_64_STACK_PROBE_INTERVAL_BYTES,
    touches: 0,
};

#[test]
fn full_vector_frame_transfer_uses_unaligned_128_bit_moves() {
    let model = crate::validated_x86_64_physical_register_model();
    let vector = model.model().view_named("xmm15").unwrap().id;
    for (load, opcode) in [(false, 0x11), (true, 0x10)] {
        assert_eq!(
            super::encode_x86_64_frame_memory(model, vector, 8, 16, load).unwrap(),
            vec![0x44, 0x0f, opcode, 0xbc, 0x24, 8, 0, 0, 0]
        );
    }
    let integer = model.model().view_named("r15").unwrap().id;
    assert!(super::encode_x86_64_frame_memory(model, integer, 8, 16, false).is_err());
}

#[test]
fn frame_transfer_reports_the_unsupported_width_for_each_register_class() {
    let model = crate::validated_x86_64_physical_register_model();
    for name in ["rsi", "xmm8"] {
        let view = model.model().view_named(name).unwrap().id;
        assert_eq!(
            super::encode_x86_64_frame_memory(model, view, 0, 3, true),
            Err(super::X86_64FrameProtocolError::UnsupportedTransferWidth(3))
        );
    }
}

#[test]
fn physical_frame_transfers_keep_byte_and_float_store_extents() {
    let model = crate::validated_x86_64_physical_register_model();
    for (name, offset, width, load, expected) in [
        ("rsi", 3, 1, false, vec![0x40, 0x88, 0xb4, 0x24, 3, 0, 0, 0]),
        (
            "r9",
            2,
            2,
            true,
            vec![0x44, 0x0f, 0xb7, 0x8c, 0x24, 2, 0, 0, 0],
        ),
        (
            "xmm8",
            4,
            4,
            false,
            vec![0xf3, 0x44, 0x0f, 0x11, 0x84, 0x24, 4, 0, 0, 0],
        ),
    ] {
        let view = model.model().view_named(name).unwrap().id;
        assert_eq!(
            super::encode_x86_64_frame_memory(model, view, offset, width, load).unwrap(),
            expected
        );
    }
}

#[test]
fn pointer_transfers_encode_extended_base_and_exact_tail_width() {
    let model = crate::validated_x86_64_physical_register_model();
    for (value, base, offset, width, load, expected) in [
        (
            "r11",
            "r10",
            24,
            8,
            false,
            vec![0x4d, 0x89, 0x9a, 24, 0, 0, 0],
        ),
        (
            "r9",
            "r12",
            13,
            1,
            false,
            vec![0x45, 0x88, 0x8c, 0x24, 13, 0, 0, 0],
        ),
        (
            "xmm0",
            "r12",
            4,
            8,
            true,
            vec![0xf2, 0x41, 0x0f, 0x10, 0x84, 0x24, 4, 0, 0, 0],
        ),
    ] {
        let value = model.model().view_named(value).unwrap().id;
        let base = model.model().view_named(base).unwrap().id;
        assert_eq!(
            super::encode_x86_64_pointer_memory(model, value, base, offset, width, load).unwrap(),
            expected
        );
    }
}

#[test]
fn canonical_frame_encodes_adjust_save_restore_and_inverse_adjust() {
    let model = crate::validated_x86_64_physical_register_model();
    let rbx = model.model().view_named("rbx").unwrap().id;
    let r12 = model.model().view_named("r12").unwrap().id;
    let EncodedFrameProtocol {
        prologue, epilogue, ..
    } = encode_system_v_amd64_frame_protocol(
        model,
        24,
        NO_PROBE,
        &[
            X86_64FrameSlot {
                view: rbx,
                offset_bytes: 0,
                size_bytes: 8,
            },
            X86_64FrameSlot {
                view: r12,
                offset_bytes: 8,
                size_bytes: 8,
            },
        ],
    )
    .unwrap();
    assert_eq!(&prologue[..4], &[0x48, 0x83, 0xec, 24]);
    assert_eq!(&epilogue[epilogue.len() - 4..], &[0x48, 0x83, 0xc4, 24]);
    assert_ne!(prologue, epilogue);
}

#[test]
fn frame_release_never_sign_extends_past_i32() {
    let model = crate::validated_x86_64_physical_register_model();
    let probe = |frame_size: u64| X86_64StackProbe {
        interval_bytes: X86_64_STACK_PROBE_INTERVAL_BYTES,
        touches: u32::try_from(frame_size.div_ceil(X86_64_STACK_PROBE_INTERVAL_BYTES)).unwrap(),
    };
    let EncodedFrameProtocol { epilogue, .. } =
        encode_system_v_amd64_frame_protocol(model, 0x7fff_f000, probe(0x7fff_f000), &[]).unwrap();
    assert_eq!(epilogue, [0x48, 0x81, 0xc4, 0x00, 0xf0, 0xff, 0x7f]);
    assert_eq!(
        encode_system_v_amd64_frame_protocol(model, 0x8000_0000, probe(0x8000_0000), &[]),
        Err(X86_64FrameProtocolError::InvalidFrameSize)
    );
}

#[test]
fn out_of_frame_slot_rejects() {
    let model = crate::validated_x86_64_physical_register_model();
    let rbx = model.model().view_named("rbx").unwrap().id;
    assert_eq!(
        encode_system_v_amd64_frame_protocol(
            model,
            8,
            NO_PROBE,
            &[X86_64FrameSlot {
                view: rbx,
                offset_bytes: 8,
                size_bytes: 8,
            }],
        ),
        Err(X86_64FrameProtocolError::NonCanonicalSlots)
    );
}

#[test]
fn probed_frame_commits_one_granule_per_touch_then_saves() {
    let model = crate::validated_x86_64_physical_register_model();
    let rbx = model.model().view_named("rbx").unwrap().id;
    let probe = X86_64StackProbe {
        interval_bytes: X86_64_STACK_PROBE_INTERVAL_BYTES,
        touches: 2,
    };
    let EncodedFrameProtocol {
        prologue, epilogue, ..
    } = encode_system_v_amd64_frame_protocol(
        model,
        8_192,
        probe,
        &[X86_64FrameSlot {
            view: rbx,
            offset_bytes: 0,
            size_bytes: 8,
        }],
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
    let model = crate::validated_x86_64_physical_register_model();
    let rbx = model.model().view_named("rbx").unwrap().id;
    let r12 = model.model().view_named("r12").unwrap().id;
    let probe = X86_64StackProbe {
        interval_bytes: X86_64_STACK_PROBE_INTERVAL_BYTES,
        touches: 2,
    };
    let slot = |view, offset_bytes| X86_64FrameSlot {
        view,
        offset_bytes,
        size_bytes: 8,
    };
    let encoded =
        encode_system_v_amd64_frame_protocol(model, 8_192, probe, &[slot(rbx, 0), slot(r12, 8)])
            .unwrap();
    let step = |end_offset, effect| FrameProtocolStep { end_offset, effect };
    let save = |register, frame_offset_bytes| FrameProtocolEffect::Register {
        register,
        frame_offset_bytes,
    };
    let page = FrameProtocolEffect::AdjustStack { bytes: 4_096 };
    assert_eq!(
        encoded.prologue_steps,
        [
            step(7, page),
            step(11, FrameProtocolEffect::Unchanged),
            step(18, page),
            step(22, FrameProtocolEffect::Unchanged),
            step(26, save(MachineRegister::X86Rbx, 0)),
            step(31, save(MachineRegister::X86R12, 8)),
        ]
    );
    assert_eq!(encoded.prologue.len(), 31);
    assert_eq!(
        encoded.epilogue_steps,
        [
            step(5, save(MachineRegister::X86R12, 8)),
            step(9, save(MachineRegister::X86Rbx, 0)),
            step(16, FrameProtocolEffect::AdjustStack { bytes: 8_192 }),
        ]
    );
    assert_eq!(encoded.epilogue.len(), 16);
}

#[test]
fn probed_frame_touches_the_partial_tail_chunk() {
    let model = crate::validated_x86_64_physical_register_model();
    let probe = X86_64StackProbe {
        interval_bytes: X86_64_STACK_PROBE_INTERVAL_BYTES,
        touches: 2,
    };
    let EncodedFrameProtocol { prologue, .. } =
        encode_system_v_amd64_frame_protocol(model, 4_097, probe, &[]).unwrap();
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
    let model = crate::validated_x86_64_physical_register_model();
    let EncodedFrameProtocol { prologue, .. } =
        encode_system_v_amd64_frame_protocol(model, 4_096, NO_PROBE, &[]).unwrap();
    assert_eq!(&prologue, &[0x48, 0x81, 0xec, 0x00, 0x10, 0x00, 0x00]);
}

#[test]
fn probe_roster_must_match_the_committed_frame() {
    let model = crate::validated_x86_64_physical_register_model();
    for (frame_size, touches) in [(8_192_u64, 0), (8_192, 1), (8_192, 3), (4_096, 1), (24, 1)] {
        let probe = X86_64StackProbe {
            interval_bytes: X86_64_STACK_PROBE_INTERVAL_BYTES,
            touches,
        };
        assert_eq!(
            encode_system_v_amd64_frame_protocol(model, frame_size, probe, &[]),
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
fn encodes_xmm_callee_save_slots_and_unwind_effects() {
    let model = crate::validated_x86_64_physical_register_model();
    let rbx = model.model().view_named("rbx").unwrap().id;
    let xmm6 = model.model().view_named("xmm6").unwrap().id;
    let xmm12 = model.model().view_named("xmm12").unwrap().id;
    let encoded = encode_system_v_amd64_frame_protocol(
        model,
        64,
        NO_PROBE,
        &[
            X86_64FrameSlot {
                view: rbx,
                offset_bytes: 0,
                size_bytes: 8,
            },
            X86_64FrameSlot {
                view: xmm6,
                offset_bytes: 16,
                size_bytes: 16,
            },
            X86_64FrameSlot {
                view: xmm12,
                offset_bytes: 32,
                size_bytes: 16,
            },
        ],
    )
    .unwrap();
    assert_eq!(
        encoded.prologue,
        &[
            0x48, 0x83, 0xec, 64, // sub rsp, 64
            0x48, 0x89, 0x1c, 0x24, // mov [rsp], rbx
            0x0f, 0x11, 0xb4, 0x24, 16, 0, 0, 0, // movups [rsp+16], xmm6
            0x44, 0x0f, 0x11, 0xa4, 0x24, 32, 0, 0, 0, // movups [rsp+32], xmm12
        ]
    );
    assert_eq!(
        encoded.epilogue,
        &[
            0x44, 0x0f, 0x10, 0xa4, 0x24, 32, 0, 0, 0, // movups xmm12, [rsp+32]
            0x0f, 0x10, 0xb4, 0x24, 16, 0, 0, 0, // movups xmm6, [rsp+16]
            0x48, 0x8b, 0x1c, 0x24, // mov rbx, [rsp]
            0x48, 0x83, 0xc4, 64, // add rsp, 64
        ]
    );
    assert_eq!(
        encoded.prologue_steps,
        [
            FrameProtocolStep {
                end_offset: 4,
                effect: FrameProtocolEffect::AdjustStack { bytes: 64 },
            },
            FrameProtocolStep {
                end_offset: 8,
                effect: FrameProtocolEffect::Register {
                    register: MachineRegister::X86Rbx,
                    frame_offset_bytes: 0,
                },
            },
            FrameProtocolStep {
                end_offset: 16,
                effect: FrameProtocolEffect::Register {
                    register: MachineRegister::X86Xmm(6),
                    frame_offset_bytes: 16,
                },
            },
            FrameProtocolStep {
                end_offset: 25,
                effect: FrameProtocolEffect::Register {
                    register: MachineRegister::X86Xmm(12),
                    frame_offset_bytes: 32,
                },
            },
        ]
    );
}
