use super::*;
use crate::selected_form_encoding::{
    assert_byte_fragility, assert_every_bit_flip_rejected, encode_x86_64_selected_form,
    validate_x86_64_selected_form_encoding,
};

#[test]
fn packed_forms_match_golden_bytes_and_reject_corruptions() {
    let physical = crate::validated_x86_64_physical_register_model();
    let v = |name| physical.model().view_named(name).unwrap().id;
    let cases: &[(Kind, Family, &[&str], &[u8])] = &[
        (
            Kind::PackedAddI16x8,
            Family::PackedAddI16x8,
            &["rdi", "rsi", "rdx"],
            &[
                0xf3, 0x0f, 0x6f, 0x07, 0xf3, 0x0f, 0x6f, 0x0e, 0x66, 0x0f, 0xfd, 0xc1, 0xf3, 0x0f,
                0x7f, 0x02,
            ],
        ),
        (
            Kind::PackedSubI16x8,
            Family::PackedSubI16x8,
            &["rdi", "rsi", "rdx"],
            &[
                0xf3, 0x0f, 0x6f, 0x07, 0xf3, 0x0f, 0x6f, 0x0e, 0x66, 0x0f, 0xf9, 0xc1, 0xf3, 0x0f,
                0x7f, 0x02,
            ],
        ),
        (
            Kind::PackedShiftRightArithmeticI16x8 { count: 4 },
            Family::PackedShiftRightArithmeticI16x8,
            &["rdi", "rsi"],
            &[
                0xf3, 0x0f, 0x6f, 0x07, 0x66, 0x0f, 0x71, 0xe0, 0x04, 0xf3, 0x0f, 0x7f, 0x06,
            ],
        ),
        (
            Kind::PackedWidenU8x8ToI16x8,
            Family::PackedWidenU8x8ToI16x8,
            &["rdi", "rsi"],
            &[
                0xf3, 0x0f, 0x7e, 0x07, 0x66, 0x0f, 0xef, 0xc9, 0x66, 0x0f, 0x60, 0xc1, 0xf3, 0x0f,
                0x7f, 0x06,
            ],
        ),
        (
            Kind::PackedNarrowI16x8ToU8x8Saturating,
            Family::PackedNarrowI16x8ToU8x8Saturating,
            &["rdi", "rsi"],
            &[
                0xf3, 0x0f, 0x6f, 0x07, 0x66, 0x0f, 0x67, 0xc0, 0x66, 0x0f, 0xd6, 0x06,
            ],
        ),
        (
            Kind::PackedMaterializeZero,
            Family::PackedMaterializeZero,
            &["xmm0"],
            &[0xc5, 0xf9, 0xef, 0xc0],
        ),
        (
            Kind::PackedAddI16x8Reg,
            Family::PackedAddI16x8Reg,
            &["xmm1", "xmm2", "xmm0"],
            &[0xc5, 0xf1, 0xfd, 0xc2],
        ),
    ];
    for &(kind, family, names, expected) in cases {
        let ops: Vec<_> = names.iter().map(|n| v(n)).collect();
        let key = MachineAlternativeKey { family, variant: 0 };
        let encoded = encode_x86_64_selected_form(physical, kind, key, &ops).unwrap();
        assert_eq!(encoded.bytes(), expected, "{kind:?}");
        assert_eq!(
            validate_x86_64_selected_form_encoding(physical, kind, key, &ops, expected).unwrap(),
            encoded
        );
        assert_every_bit_flip_rejected(expected, |b| {
            validate_x86_64_selected_form_encoding(physical, kind, key, &ops, b).is_err()
        });
        assert_byte_fragility(expected, |b| {
            validate_x86_64_selected_form_encoding(physical, kind, key, &ops, b).is_err()
        });
    }
    assert!(
        encode_x86_64_selected_form(
            physical,
            Kind::PackedShiftRightArithmeticI16x8 { count: 16 },
            MachineAlternativeKey {
                family: Family::PackedShiftRightArithmeticI16x8,
                variant: 0
            },
            &[v("rdi"), v("rsi")],
        )
        .is_err()
    );
    assert!(
        encode_x86_64_selected_form(
            physical,
            Kind::PackedShuffleGeneralI16x8 {
                lanes: [16, 0, 0, 0, 0, 0, 0, 0]
            },
            MachineAlternativeKey {
                family: Family::PackedShuffleGeneralI16x8,
                variant: 0
            },
            &[v("rdi"), v("rsi"), v("rdx"), v("r8")],
        )
        .is_err()
    );
}
