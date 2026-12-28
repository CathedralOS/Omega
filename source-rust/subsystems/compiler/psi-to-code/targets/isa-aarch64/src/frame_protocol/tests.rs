// Unit tests for AAPCS64 frame prologue/epilogue encoding, stack probes,
// register pairing, and frame/pointer memory transfers.

use super::{
    Aarch64FrameProtocolError, Aarch64FrameSlot, Aarch64StackProbe, MAX_STACK_PROBE_INTERVAL_BYTES,
    encode_aapcs64_frame_protocol, encode_planned_aapcs64_frame_protocol,
    plan_aapcs64_frame_protocol,
};
use calling_conventions::MachineRegister;
use calling_conventions::frame_unwind::{
    EncodedFrameProtocol, FrameProtocolEffect, FrameProtocolStep,
};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};

const NO_PROBE: Aarch64StackProbe = Aarch64StackProbe {
    interval_bytes: 4_096,
    touches: 0,
};
const DARWIN_PROBE: Aarch64StackProbe = Aarch64StackProbe {
    interval_bytes: 16_384,
    touches: 0,
};

fn physical_register_model() -> &'static ValidatedPhysicalRegisterModel {
    crate::validated_aarch64_physical_register_model()
}

fn view(name: &str) -> RegisterViewId {
    physical_register_model()
        .model()
        .view_named(name)
        .unwrap()
        .id
}

fn frame_slot(name: &str, offset_bytes: u64, size_bytes: u64) -> Aarch64FrameSlot {
    Aarch64FrameSlot {
        view: view(name),
        offset_bytes,
        size_bytes,
    }
}

fn slots_8(entries: &[(&str, u64)]) -> Vec<Aarch64FrameSlot> {
    entries
        .iter()
        .map(|&(name, offset_bytes)| frame_slot(name, offset_bytes, 8))
        .collect()
}

fn words_to_bytes(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}

fn bytes_to_words(bytes: &[u8]) -> Vec<u32> {
    bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|word| u32::from_le_bytes(*word))
        .collect()
}

const fn step(end_offset: u32, effect: FrameProtocolEffect) -> FrameProtocolStep {
    FrameProtocolStep { end_offset, effect }
}

const fn adjust_effect(bytes: u32) -> FrameProtocolEffect {
    FrameProtocolEffect::AdjustStack { bytes }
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

const fn pair_effect(
    first: MachineRegister,
    second: MachineRegister,
    frame_offset_bytes: u32,
) -> FrameProtocolEffect {
    FrameProtocolEffect::RegisterPair {
        first,
        second,
        frame_offset_bytes,
    }
}

#[test]
fn physical_frame_transfers_encode_exact_scalar_widths() {
    let model = physical_register_model();
    let scratch = view("x17");
    for (name, offset, width, load, expected) in [
        ("x0", 3, 1, false, 0x3900_0fe0_u32),
        ("x1", 6, 2, true, 0x7940_0fe1),
        ("x0", 16, 8, false, 0xf900_0be0),
        ("d0", 4, 4, false, 0xbd00_07e0),
        ("d0", 4, 4, true, 0xbd40_07e0),
    ] {
        assert_eq!(
            super::encode_aarch64_frame_memory(model, view(name), offset, width, load, scratch)
                .unwrap(),
            expected.to_le_bytes()
        );
    }
}

#[test]
fn unaligned_scalar_frame_and_pointer_transfers_preserve_exact_byte_addresses() {
    let model = physical_register_model();
    let (value, scratch) = (view("x0"), view("x17"));
    for (load, opcode) in [(false, 0xb900_0220_u32), (true, 0xb940_0220)] {
        assert_eq!(
            super::encode_aarch64_frame_memory(model, value, 2, 4, load, scratch).unwrap(),
            words_to_bytes(&[0x9100_0bf1, opcode])
        );
        assert_eq!(
            super::encode_aarch64_pointer_memory(model, value, scratch, 2, 4, load).unwrap(),
            words_to_bytes(&[0x9100_0a31, opcode])
        );
    }
    assert!(super::encode_aarch64_frame_memory(model, scratch, 2, 4, false, scratch).is_err());
    assert!(super::encode_aarch64_pointer_memory(model, scratch, scratch, 2, 4, true).is_err());
    // The reserved address scratch may also receive a frame load after
    // its address has been consumed; a store must preserve its input.
    assert!(super::encode_aarch64_frame_memory(model, scratch, 2, 4, true, scratch).is_ok());
}

#[test]
fn pointer_transfers_keep_base_and_large_offset_steps_explicit() {
    let model = physical_register_model();
    let (value, base) = (view("x16"), view("x17"));
    assert_eq!(
        super::encode_aarch64_pointer_memory(model, value, base, 24, 8, false).unwrap(),
        0xf900_0e30_u32.to_le_bytes()
    );
    assert_eq!(
        super::encode_aarch64_pointer_memory(model, value, base, 65_536, 8, true).unwrap(),
        words_to_bytes(&[0x9140_4231, 0xf940_0230])
    );
    assert!(super::encode_aarch64_pointer_memory(model, base, base, 0, 8, false).is_err());
}

#[test]
fn full_vector_frame_transfer_retains_both_lanes() {
    let model = physical_register_model();
    let (vector, scratch) = (view("q16"), view("x17"));
    for (load, expected) in [(false, 0x3d80_07f0_u32), (true, 0x3dc0_07f0)] {
        assert_eq!(
            super::encode_aarch64_frame_memory(model, vector, 16, 16, load, scratch).unwrap(),
            expected.to_le_bytes()
        );
    }
    assert!(super::encode_aarch64_frame_memory(model, vector, 8, 16, false, scratch).is_err());
    assert!(super::encode_aarch64_frame_memory(model, vector, 16, 8, false, scratch).is_err());
}

#[test]
fn canonical_frame_encodes_sp_adjustment_and_link_custody() {
    let EncodedFrameProtocol {
        prologue, epilogue, ..
    } = encode_aapcs64_frame_protocol(
        physical_register_model(),
        16,
        NO_PROBE,
        &slots_8(&[("x19", 0), ("x30", 8)]),
    )
    .unwrap();
    assert_eq!(&prologue[..4], &0xd100_43ff_u32.to_le_bytes());
    assert_eq!(
        &epilogue[epilogue.len() - 4..],
        &0x9100_43ff_u32.to_le_bytes()
    );
}

#[test]
fn unaligned_frame_rejects() {
    assert_eq!(
        encode_aapcs64_frame_protocol(
            physical_register_model(),
            8,
            NO_PROBE,
            &[frame_slot("x19", 0, 8)],
        ),
        Err(Aarch64FrameProtocolError::InvalidFrameSize)
    );
}

#[test]
fn frame_past_one_instruction_uses_shifted_then_unshifted_adjust() {
    let EncodedFrameProtocol {
        prologue, epilogue, ..
    } = encode_aapcs64_frame_protocol(physical_register_model(), 4_208, DARWIN_PROBE, &[]).unwrap();
    assert_eq!(prologue, words_to_bytes(&[0xd140_07ff, 0xd101_c3ff]));
    assert_eq!(epilogue, words_to_bytes(&[0x9140_07ff, 0x9101_c3ff]));
}

#[test]
fn probed_frame_commits_one_granule_per_touch_then_saves() {
    let probe = Aarch64StackProbe {
        interval_bytes: 4_096,
        touches: 2,
    };
    let EncodedFrameProtocol {
        prologue, epilogue, ..
    } = encode_aapcs64_frame_protocol(
        physical_register_model(),
        8_192,
        probe,
        &[frame_slot("x19", 0, 8)],
    )
    .unwrap();
    let chunk = words_to_bytes(&[0xd140_07ff, 0xf940_03ff]);
    assert_eq!(&prologue[..8], &chunk);
    assert_eq!(&prologue[8..16], &chunk);
    assert_eq!(&prologue[16..20], &0xf900_03f3_u32.to_le_bytes());
    assert_eq!(prologue.len(), 20);
    assert_eq!(
        &epilogue[epilogue.len() - 4..],
        &0x9140_0bff_u32.to_le_bytes()
    );
}

#[test]
fn probed_frame_touches_the_partial_tail_chunk() {
    let probe = Aarch64StackProbe {
        interval_bytes: 4_096,
        touches: 2,
    };
    let EncodedFrameProtocol { prologue, .. } =
        encode_aapcs64_frame_protocol(physical_register_model(), 4_208, probe, &[]).unwrap();
    assert_eq!(
        prologue,
        words_to_bytes(&[0xd140_07ff, 0xf940_03ff, 0xd101_c3ff, 0xf940_03ff])
    );
}

#[test]
fn large_frame_preserves_integer_float_and_link_register_slots() {
    let model = physical_register_model();
    let slots = slots_8(&[("x19", 65_536), ("d8", 65_544), ("x30", 65_552)]);
    let plan = plan_aapcs64_frame_protocol(
        model,
        65_568,
        Aarch64StackProbe {
            touches: 5,
            ..DARWIN_PROBE
        },
        &slots,
    )
    .unwrap();
    assert_eq!(plan.split_lower_bytes(), 65_536);
    assert_eq!(plan.address_scratch(), None);
    let EncodedFrameProtocol {
        prologue, epilogue, ..
    } = encode_planned_aapcs64_frame_protocol(model, &plan).unwrap();
    assert!(prologue.starts_with(&words_to_bytes(&[
        0xd100_83ff,
        0xf940_03ff,
        0xf900_03f3,
        0xfd00_07e8,
        0xf900_0bfe,
    ])));
    assert_eq!(
        epilogue,
        words_to_bytes(&[
            0x9140_43ff,
            0xf940_0bfe,
            0xfd40_07e8,
            0xf940_03f3,
            0x9100_83ff,
        ])
    );
}

#[test]
fn split_large_frame_keeps_windows_arm64_save_offsets_within_504_bytes() {
    let model = physical_register_model();
    let slots = slots_8(&[("x19", 4_216), ("d8", 4_224), ("x30", 4_232)]);
    let probe = Aarch64StackProbe {
        interval_bytes: 4_096,
        touches: 2,
    };
    let plan = plan_aapcs64_frame_protocol(model, 4_240, probe, &slots).unwrap();
    assert_eq!(plan.split_lower_bytes(), 4_208);
    assert_eq!(plan.address_scratch(), None);
    let encoded = encode_planned_aapcs64_frame_protocol(model, &plan).unwrap();
    assert_eq!(
        encoded.prologue_steps,
        [
            step(4, adjust_effect(32)),
            step(8, FrameProtocolEffect::Unchanged),
            step(12, register_effect(MachineRegister::Aarch64X(19), 8)),
            step(16, register_effect(MachineRegister::Aarch64V(8), 16)),
            step(20, register_effect(MachineRegister::Aarch64X(30), 24)),
            step(24, adjust_effect(4_096)),
            step(28, FrameProtocolEffect::Unchanged),
            step(32, adjust_effect(112)),
            step(36, FrameProtocolEffect::Unchanged),
        ]
    );
    assert_eq!(
        encoded.epilogue_steps,
        [
            step(4, adjust_effect(4_096)),
            step(8, adjust_effect(112)),
            step(12, register_effect(MachineRegister::Aarch64X(30), 24)),
            step(16, register_effect(MachineRegister::Aarch64V(8), 16)),
            step(20, register_effect(MachineRegister::Aarch64X(19), 8)),
            step(24, adjust_effect(32)),
        ]
    );
}

#[test]
fn steps_split_address_words_from_the_slot_transfer() {
    let encoded = encode_aapcs64_frame_protocol(
        physical_register_model(),
        65_568,
        Aarch64StackProbe {
            touches: 5,
            ..DARWIN_PROBE
        },
        &slots_8(&[("x19", 8), ("x30", 65_552)]),
    )
    .unwrap();
    let granule = adjust_effect(16_384);
    let unchanged = FrameProtocolEffect::Unchanged;
    assert_eq!(
        encoded.prologue_steps,
        [
            step(4, granule),
            step(8, unchanged),
            step(12, granule),
            step(16, unchanged),
            step(20, granule),
            step(24, unchanged),
            step(28, granule),
            step(32, unchanged),
            step(36, adjust_effect(32)),
            step(40, unchanged),
            step(44, register_effect(MachineRegister::Aarch64X(19), 8)),
            step(48, unchanged),
            step(52, register_effect(MachineRegister::Aarch64X(30), 65_552)),
        ]
    );
    assert_eq!(encoded.prologue.len(), 52);
    assert_eq!(
        encoded.epilogue_steps,
        [
            step(4, unchanged),
            step(8, register_effect(MachineRegister::Aarch64X(30), 65_552)),
            step(12, register_effect(MachineRegister::Aarch64X(19), 8)),
            step(16, adjust_effect(65_536)),
            step(20, adjust_effect(32)),
        ]
    );
}

#[test]
fn frame_past_sixteen_mebibytes_steps_its_release_and_slot_addresses() {
    let EncodedFrameProtocol {
        prologue, epilogue, ..
    } = encode_aapcs64_frame_protocol(
        physical_register_model(),
        33_554_464,
        Aarch64StackProbe {
            touches: 2_049,
            ..DARWIN_PROBE
        },
        &slots_8(&[("x19", 33_554_448), ("x30", 33_554_456)]),
    )
    .unwrap();
    let prologue = bytes_to_words(&prologue);
    assert_eq!(&prologue[..3], &[0xd100_43ff, 0xf940_03ff, 0xa900_7bf3]);
    assert!(
        prologue[3..4_099]
            .chunks(2)
            .all(|pair| pair == [0xd140_13ff, 0xf940_03ff])
    );
    assert_eq!(&prologue[4_099..4_101], &[0xd100_43ff, 0xf940_03ff]);
    assert_eq!(prologue.len(), 4_101);
    assert_eq!(
        bytes_to_words(&epilogue),
        [
            0x917f_ffff,
            0x917f_ffff,
            0x9140_0bff,
            0x9100_43ff,
            0xa940_7bf3,
            0x9100_43ff,
        ]
    );
}

#[test]
fn large_slot_address_never_clobbers_a_saved_scratch() {
    let model = physical_register_model();
    let probe = Aarch64StackProbe {
        touches: 5,
        ..DARWIN_PROBE
    };
    let slots = [frame_slot("x16", 0, 8), frame_slot("x19", 65_536, 8)];
    let plan = plan_aapcs64_frame_protocol(model, 65_552, probe, &slots).unwrap();
    assert_eq!(
        plan.address_scratch(),
        Some(17),
        "physical planning reserves the free scratch before encoding"
    );
    let EncodedFrameProtocol {
        prologue, epilogue, ..
    } = encode_planned_aapcs64_frame_protocol(model, &plan).unwrap();
    assert!(prologue.ends_with(&words_to_bytes(&[0x9140_43f1, 0xf900_0233])));
    assert_eq!(&epilogue[..8], &words_to_bytes(&[0x9140_43f1, 0xf940_0233]));
    let occupied = [slots[0], frame_slot("x17", 8, 8), slots[1]];
    assert_eq!(
        plan_aapcs64_frame_protocol(model, 65_552, probe, &occupied),
        Err(Aarch64FrameProtocolError::NonCanonicalSlots),
    );
    assert_eq!(
        encode_aapcs64_frame_protocol(model, 65_552, probe, &occupied),
        Err(Aarch64FrameProtocolError::NonCanonicalSlots),
    );
}

#[test]
fn large_frames_still_reject_invalid_slot_geometry() {
    let model = physical_register_model();
    let first = frame_slot("x19", 65_536, 8);
    let probe = Aarch64StackProbe {
        touches: 5,
        ..DARWIN_PROBE
    };
    for (offset_bytes, size_bytes) in [(65_536, 8), (65_540, 8), (65_552, 8), (65_544, 4)] {
        assert_eq!(
            encode_aapcs64_frame_protocol(
                model,
                65_552,
                probe,
                &[first, frame_slot("x30", offset_bytes, size_bytes)],
            ),
            Err(Aarch64FrameProtocolError::NonCanonicalSlots),
            "offset {offset_bytes}, size {size_bytes}",
        );
    }
}

#[test]
fn probe_roster_must_match_the_committed_frame() {
    let model = physical_register_model();
    for (frame_size, touches) in [(8_192_u64, 0), (8_192, 1), (8_192, 3), (4_096, 1), (16, 1)] {
        let probe = Aarch64StackProbe {
            interval_bytes: 4_096,
            touches,
        };
        assert_eq!(
            encode_aapcs64_frame_protocol(model, frame_size, probe, &[]),
            Err(Aarch64FrameProtocolError::NonCanonicalProbe),
            "size {frame_size} touches {touches}"
        );
    }
    for interval in [0_u64, 1, 4_000, MAX_STACK_PROBE_INTERVAL_BYTES * 2] {
        let probe = Aarch64StackProbe {
            interval_bytes: interval,
            touches: 1,
        };
        assert_eq!(
            encode_aapcs64_frame_protocol(model, 8_192, probe, &[]),
            Err(Aarch64FrameProtocolError::NonCanonicalProbe),
            "interval {interval}"
        );
    }
}

#[test]
fn adjacent_consecutive_callee_saved_slots_encode_as_stp_and_ldp_pairs() {
    let slots = slots_8(&[
        ("x19", 0),
        ("x20", 8),
        ("x21", 16),
        ("x22", 24),
        ("x23", 32),
        ("x29", 40),
        ("x30", 48),
        ("d8", 56),
        ("d9", 64),
    ]);
    let encoded =
        encode_aapcs64_frame_protocol(physical_register_model(), 80, NO_PROBE, &slots).unwrap();
    assert_eq!(
        encoded.prologue,
        words_to_bytes(&[
            0xd101_43ff, // sub sp, sp, #80
            0xa900_53f3, // stp x19, x20, [sp, #0]
            0xa901_5bf5, // stp x21, x22, [sp, #16]
            0xf900_13f7, // str x23, [sp, #32]
            0xa902_fbfd, // stp x29, x30, [sp, #40]
            0x6d03_a7e8, // stp d8, d9, [sp, #56]
        ])
    );
    assert_eq!(
        encoded.epilogue,
        words_to_bytes(&[
            0x6d43_a7e8, // ldp d8, d9, [sp, #56]
            0xa942_fbfd, // ldp x29, x30, [sp, #40]
            0xf940_13f7, // ldr x23, [sp, #32]
            0xa941_5bf5, // ldp x21, x22, [sp, #16]
            0xa940_53f3, // ldp x19, x20, [sp, #0]
            0x9101_43ff, // add sp, sp, #80
        ])
    );
    use MachineRegister::{Aarch64V as V, Aarch64X as X};
    assert_eq!(
        encoded.prologue_steps,
        [
            step(4, adjust_effect(80)),
            step(8, pair_effect(X(19), X(20), 0)),
            step(12, pair_effect(X(21), X(22), 16)),
            step(16, register_effect(X(23), 32)),
            step(20, pair_effect(X(29), X(30), 40)),
            step(24, pair_effect(V(8), V(9), 56)),
        ]
    );
    assert_eq!(
        encoded.epilogue_steps,
        [
            step(4, pair_effect(V(8), V(9), 56)),
            step(8, pair_effect(X(29), X(30), 40)),
            step(12, register_effect(X(23), 32)),
            step(16, pair_effect(X(21), X(22), 16)),
            step(20, pair_effect(X(19), X(20), 0)),
            step(24, adjust_effect(80)),
        ]
    );
}

#[test]
fn nonconsecutive_or_gapped_slots_stay_single_str_and_ldr() {
    let slots = slots_8(&[
        ("x19", 0),
        ("x21", 8),
        ("x22", 24),
        ("x20", 32),
        ("x30", 40),
        ("d8", 48),
        ("d10", 56),
    ]);
    let encoded =
        encode_aapcs64_frame_protocol(physical_register_model(), 64, NO_PROBE, &slots).unwrap();
    // 1 stack adjust + 7 individual saves = 32 bytes (none paired; x20+x30 is not save_lrpair).
    assert_eq!(encoded.prologue.len(), 32);
    assert!(
        encoded
            .prologue_steps
            .iter()
            .all(|entry| !matches!(entry.effect, FrameProtocolEffect::RegisterPair { .. }))
    );
}

#[test]
fn odd_callee_saved_gpr_pairs_with_adjacent_link_register() {
    let slots = slots_8(&[("x19", 0), ("x20", 8), ("x21", 16), ("x30", 24)]);
    let encoded =
        encode_aapcs64_frame_protocol(physical_register_model(), 32, NO_PROBE, &slots).unwrap();
    assert_eq!(
        encoded.prologue,
        words_to_bytes(&[
            0xd100_83ff, // sub sp, sp, #32
            0xa900_53f3, // stp x19, x20, [sp, #0]
            0xa901_7bf5, // stp x21, x30, [sp, #16]
        ])
    );
    assert_eq!(
        encoded.epilogue,
        words_to_bytes(&[
            0xa941_7bf5, // ldp x21, x30, [sp, #16]
            0xa940_53f3, // ldp x19, x20, [sp, #0]
            0x9100_83ff, // add sp, sp, #32
        ])
    );
    assert_eq!(
        encoded.prologue_steps[2],
        step(
            12,
            pair_effect(
                MachineRegister::Aarch64X(21),
                MachineRegister::Aarch64X(30),
                16
            ),
        )
    );
}
