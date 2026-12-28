use super::*;

const COPY: MachineAlternativeKey = MachineAlternativeKey {
    family: Family::VectorCopyBytes,
    variant: 0,
};
const ZERO: MachineAlternativeKey = MachineAlternativeKey {
    family: Family::VectorZeroBytes,
    variant: 0,
};

fn specialize(key: MachineAlternativeKey, bytes: &mut Vec<u8>, length: u64) -> Option<usize> {
    let mut constants = [None; 16];
    constants[9] = Some(length);
    let res = specialize_x86_64_vector_byte_loop(key, bytes, &constants)?;
    res.changed.then_some(9)
}

// Interpret the emitted instructions for r13 -> r12, count r9, cursor r10,
// temporary r11. Verify load/store pairing and displacement at each step.
// This checks the ordered memory trace even if the two pointers overlap.
fn check_trace(mut code: &[u8], length: usize, copy: bool) {
    if !copy {
        code = code.strip_prefix(&[0xc5, 0xf9, 0xef, 0xc0]).unwrap();
    }
    let body = code.strip_prefix(&[0x45, 0x31, 0xd2]).unwrap();
    let mut position = 0;
    let mut cursor = 0;
    let mut accessed = 0;
    let mut comparison = None;
    let mut budget = 8 * length;
    while position < body.len() {
        assert!(budget > 0);
        budget -= 1;
        let remaining = &body[position..];
        let (width, displacement, size) = match remaining {
            [
                0xc4,
                0x81,
                0x7e,
                0x6f,
                0x44,
                0x15,
                read,
                0xc4,
                0x81,
                0x7e,
                0x7f,
                0x44,
                0x14,
                write,
                ..,
            ] if copy && read == write => (32, *read, 14),
            [0xc4, 0x81, 0x7e, 0x7f, 0x44, 0x14, write, ..] if !copy => (32, *write, 7),
            [
                0x4f,
                0x8b,
                0x5c,
                0x15,
                read,
                0x4f,
                0x89,
                0x5c,
                0x14,
                write,
                ..,
            ] if copy && read == write => (8, *read, 10),
            [0x4b, 0xc7, 0x44, 0x14, write, 0, 0, 0, 0, ..] if !copy => (8, *write, 9),
            [
                0x4f,
                0x0f,
                0xb6,
                0x5c,
                0x15,
                0,
                0x47,
                0x88,
                0x5c,
                0x14,
                0,
                ..,
            ] if copy => (1, 0, 11),
            [0x43, 0xc6, 0x44, 0x14, 0, 0, ..] if !copy => (1, 0, 6),
            [0x49, 0x83, 0xc2, step @ 1..=127, ..] => {
                cursor += usize::from(*step);
                comparison = None;
                position += 4;
                continue;
            }
            [0x49, 0x83, 0xea, 0x80, ..] => {
                cursor += 128;
                comparison = None;
                position += 4;
                continue;
            }
            [0x49, 0xff, 0xc2, ..] => {
                cursor += 1;
                comparison = None;
                position += 3;
                continue;
            }
            [0x49, 0x81, 0xfa, ..] => {
                let limit = i32::from_le_bytes(remaining[3..7].try_into().unwrap());
                comparison = Some((cursor, usize::try_from(limit).unwrap()));
                position += 7;
                continue;
            }
            [0x4d, 0x39, 0xca, ..] => {
                comparison = Some((cursor, length));
                position += 3;
                continue;
            }
            [0x72, relative, ..] => {
                let (left, right) = comparison.unwrap();
                position += 2;
                if left < right {
                    position = position
                        .checked_add_signed(isize::from(*relative as i8))
                        .unwrap();
                }
                continue;
            }
            _ => panic!("unexpected instruction at {position}: {remaining:02x?}"),
        };
        assert_eq!(cursor + usize::from(displacement), accessed);
        assert_eq!(
            width,
            match length - accessed {
                32.. => 32,
                8.. => 8,
                _ => 1,
            }
        );
        accessed += width;
        position += size;
    }
    assert_eq!(position, body.len());
    assert_eq!(accessed, length);
    // The final instruction that wrote flags must be CMP at equality.
    assert_eq!(comparison, Some((length, length)));
}

#[test]
fn vector_loops_preserve_access_order_width_and_exit_flags_for_every_tail() {
    for (key, original) in [
        (COPY, copy_bytes::encode_bytes([13, 12, 9, 10, 11]).to_vec()),
        (ZERO, zero_bytes::encode_bytes([12, 9, 10]).to_vec()),
    ] {
        for length in (32..=512).chain([584, 1272, 1296, 1864, 2048, 2760, 14136]) {
            let mut bytes = original.clone();
            assert_eq!(specialize(key, &mut bytes, length), Some(9));
            assert!(bytes.len() < original.len());
            check_trace(&bytes, length as usize, key == COPY);
        }
    }
}

#[test]
fn vector_loops_reject_unknown_counts_aliases_and_noncanonical_encodings() {
    let copy = copy_bytes::encode_bytes([0, 1, 9, 2, 3]);
    let zero = zero_bytes::encode_bytes([1, 9, 2]);
    for (key, original) in [(COPY, copy.to_vec()), (ZERO, zero.to_vec())] {
        let mut bytes = original.clone();
        let dyn_res = specialize_x86_64_vector_byte_loop(key, &mut bytes, &[None; 16]).unwrap();
        assert!(!dyn_res.changed);
        assert_eq!(bytes, original);
        let rejected: &[u64] = if key == COPY {
            &[1 << 31, (1 << 32) + 64, u64::MAX]
        } else {
            &[0, 31, 1 << 31, (1 << 32) + 64, u64::MAX]
        };
        for &length in rejected {
            assert_eq!(specialize(key, &mut bytes, length), None);
            assert_eq!(bytes, original);
        }
        if key == COPY {
            for length in 0..=31u64 {
                let mut small = original.clone();
                assert_eq!(specialize(COPY, &mut small, length), Some(9));
                assert!(
                    small.len() < original.len(),
                    "length={length} len={}",
                    small.len()
                );
                if length == 0 {
                    assert!(small.is_empty());
                }
            }
        }
        for index in 0..original.len() {
            let mut damaged = original.clone();
            damaged[index] ^= 1;
            let mut candidate = damaged.clone();
            assert_eq!(specialize(key, &mut candidate, 64), None);
            assert_eq!(candidate, damaged);
        }
        assert_eq!(specialize(key, &mut bytes, i32::MAX as u64), Some(9));
    }
    for registers in [
        [0, 1, 9, 9, 3],
        [0, 1, 9, 2, 9],
        [0, 1, 9, 2, 0],
        [0, 1, 9, 4, 3],
    ] {
        let mut bytes = copy_bytes::encode_bytes(registers).to_vec();
        assert_eq!(specialize(COPY, &mut bytes, 128), None);
    }
    for registers in [[1, 9, 9], [1, 9, 1], [1, 9, 4]] {
        let mut bytes = zero_bytes::encode_bytes(registers).to_vec();
        assert_eq!(specialize(ZERO, &mut bytes, 128), None);
    }
}

#[test]
fn scalar_zero_bytes_specializes_straight_line_and_tight_loops() {
    const SCALAR_ZERO: MachineAlternativeKey = MachineAlternativeKey {
        family: Family::ZeroBytes,
        variant: 0,
    };
    for destination_register in [0u8, 12u8, 13u8] {
        let canonical = zero_bytes::encode_scalar_bytes([destination_register, 9, 10]);
        assert_eq!(canonical.len(), 54);
        for length in [0u64, 1, 3, 7, 8, 15, 16, 32, 64, 128, 129, 255, 256, 4096] {
            let mut bytes = canonical.to_vec();
            let mut constants = [None; 16];
            constants[9] = Some(length);
            let res =
                specialize_x86_64_vector_byte_loop(SCALAR_ZERO, &mut bytes, &constants).unwrap();
            assert!(res.changed, "dst={destination_register} length={length}");
            assert!(
                bytes.len() < 54,
                "dst={destination_register} length={length} len={}",
                bytes.len()
            );
            if length == 0 {
                assert!(bytes.is_empty());
                assert_eq!(res.clobbered_gpr_mask, 0);
            } else {
                assert_eq!(res.clobbered_gpr_mask, 1u16 << 10);
            }
        }
        let mut dyn_bytes = canonical.to_vec();
        let dyn_res =
            specialize_x86_64_vector_byte_loop(SCALAR_ZERO, &mut dyn_bytes, &[None; 16]).unwrap();
        assert_eq!(
            dyn_res,
            X86ByteLoopResult {
                changed: false,
                clobbered_gpr_mask: 1u16 << 10,
                count_gpr_eliminated: None,
            }
        );
    }
}
