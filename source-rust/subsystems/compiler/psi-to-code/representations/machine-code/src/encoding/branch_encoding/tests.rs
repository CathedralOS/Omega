// Unit tests for branch displacement range checks, patching, and malformed-template refusal.

use super::*;
use selected_instructions::{MachineAlternativeFamily, MachineEncodedEffects};

fn template(
    field: BranchDisplacementField,
    bytes: Vec<u8>,
    offset: u32,
    reference: u32,
) -> EncodedBranchAlternative {
    EncodedBranchAlternative {
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::Jump,
            variant: 0,
        },
        bytes,
        field,
        field_offset: offset,
        reference_offset: reference,
        footprint: SelectedFormDecodedFootprint {
            register_reads: vec![],
            register_writes: vec![],
            implicit_defs: vec![],
            implicit_clobbers: vec![],
            encoded: MachineEncodedEffects::fallthrough_v1(vec![], vec![]),
        },
    }
}

#[test]
fn signed_displacement_limits_are_checked_after_reference_and_scale() {
    use BranchDisplacementField::*;
    for (row, bits, scale) in [
        (template(Relative8, vec![0x75, 0], 1, 2), 8, 1),
        (template(Relative32, vec![0xe9, 0, 0, 0, 0], 1, 5), 32, 1),
        (
            template(
                Aarch64Conditional19,
                0x54000001_u32.to_le_bytes().to_vec(),
                0,
                0,
            ),
            19,
            4,
        ),
        (
            template(Aarch64Branch26, 0x14000000_u32.to_le_bytes().to_vec(), 0, 4),
            26,
            4,
        ),
    ] {
        let reference = i64::from(row.reference_offset);
        let minimum = -(1_i64 << (bits - 1)) * scale + reference;
        let maximum = ((1_i64 << (bits - 1)) - 1) * scale + reference;
        assert_eq!(row.reaches(minimum), Ok(true));
        assert_eq!(row.reaches(maximum), Ok(true));
        assert_eq!(row.reaches(minimum - scale), Ok(false));
        assert_eq!(row.reaches(maximum + scale), Ok(false));
        assert!(row.patch(minimum).is_ok());
        assert!(row.patch(maximum).is_ok());
        assert_eq!(
            row.patch(minimum - scale),
            Err(BranchPatchError::DisplacementOverflow)
        );
        assert_eq!(
            row.patch(maximum + scale),
            Err(BranchPatchError::DisplacementOverflow)
        );
        if scale == 4 {
            assert_eq!(
                row.reaches(reference + 1),
                Err(BranchPatchError::MisalignedTarget)
            );
            assert_eq!(
                row.patch(reference + 1),
                Err(BranchPatchError::MisalignedTarget)
            );
        }
    }
}

#[test]
fn patching_preserves_opcodes_and_uses_the_supplied_reference() {
    let short = template(BranchDisplacementField::Relative8, vec![0x75, 0], 1, 2);
    assert_eq!(short.patch(0).unwrap(), [0x75, 0xfe]);
    let conditional = template(
        BranchDisplacementField::Aarch64Conditional19,
        0x54000001_u32.to_le_bytes().to_vec(),
        0,
        0,
    );
    assert_eq!(conditional.patch(-4).unwrap(), 0x54ffffe1_u32.to_le_bytes());
    let mut words = 0x54000040_u32.to_le_bytes().to_vec();
    words.extend_from_slice(&0x14000000_u32.to_le_bytes());
    let widened = template(
        BranchDisplacementField::Aarch64Branch26,
        words.clone(),
        4,
        4,
    );
    let patched = widened.patch(12).unwrap();
    assert_eq!(&patched[..4], &words[..4]);
    assert_eq!(&patched[4..], &0x14000002_u32.to_le_bytes());
    assert_eq!(widened.bytes, words);
}

#[test]
fn malformed_templates_and_arithmetic_overflow_are_refused() {
    let mut row = template(
        BranchDisplacementField::Relative32,
        vec![0xe9, 0, 0, 0, 0],
        1,
        5,
    );
    assert_eq!(
        row.patch(i64::MIN),
        Err(BranchPatchError::DisplacementOverflow)
    );
    row.bytes[1] = 1;
    assert_eq!(row.patch(5), Err(BranchPatchError::NonzeroTemplateField));
    row.bytes[1] = 0;
    row.field_offset = 2;
    assert_eq!(row.patch(5), Err(BranchPatchError::FieldOutsideEncoding));
}
