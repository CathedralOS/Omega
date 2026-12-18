// Unit tests for initialized-data relocation envelope slot validation and mutation rejection.

use super::validate_final_initialized_data_relocation_envelope;
use native_object::{
    ObjectSymbolHandle, RelocationKind, RelocationOrigin, RelocationPlan, RelocationRecord,
    SectionKind,
};
use target::NativeTarget;

fn data_relocation(offset: usize) -> RelocationRecord {
    RelocationRecord {
        origin: RelocationOrigin::Materialization {
            object_symbol_handle: ObjectSymbolHandle::invalid(),
        },
        section: SectionKind::Data,
        offset,
        byte_width: 8,
        symbol_handle: ObjectSymbolHandle::invalid(),
        addend: 0,
        kind: RelocationKind::Absolute64,
    }
}

#[test]
fn initialized_data_envelope_accepts_only_declared_slot_mutation() {
    let encoded = vec![0x5a; 24];
    let mut final_data = encoded.clone();
    crate::codec_bytes::patch_encoded(&mut final_data, 0, 0x1122_3344_5566_7788u64.to_le_bytes());
    crate::codec_bytes::patch_encoded(&mut final_data, 16, 0x8877_6655_4433_2211u64.to_le_bytes());
    let mut relocations = RelocationPlan::with_target(NativeTarget::host());
    relocations.push_record(data_relocation(0));
    relocations.push_record(data_relocation(16));

    validate_final_initialized_data_relocation_envelope(&encoded, &final_data, &relocations)
        .expect("exact declared data slots may change");

    final_data[8] ^= 1;
    assert!(
        validate_final_initialized_data_relocation_envelope(&encoded, &final_data, &relocations,)
            .is_err(),
        "mutation outside a declared slot must be rejected"
    );
}

#[test]
fn initialized_data_envelope_rejects_malformed_or_overlapping_slots() {
    let encoded = vec![0; 24];

    let mut wrong_kind = RelocationPlan::with_target(NativeTarget::host());
    let mut relocation = data_relocation(0);
    relocation.kind = RelocationKind::X86_64Relative32;
    wrong_kind.push_record(relocation);
    assert!(
        validate_final_initialized_data_relocation_envelope(&encoded, &encoded, &wrong_kind,)
            .is_err()
    );

    let mut wrong_width = RelocationPlan::with_target(NativeTarget::host());
    let mut relocation = data_relocation(0);
    relocation.byte_width = 4;
    wrong_width.push_record(relocation);
    assert!(
        validate_final_initialized_data_relocation_envelope(&encoded, &encoded, &wrong_width,)
            .is_err()
    );

    let mut misaligned = RelocationPlan::with_target(NativeTarget::host());
    misaligned.push_record(data_relocation(1));
    assert!(
        validate_final_initialized_data_relocation_envelope(&encoded, &encoded, &misaligned,)
            .is_err()
    );

    let mut overlapping = RelocationPlan::with_target(NativeTarget::host());
    overlapping.push_record(data_relocation(8));
    overlapping.push_record(data_relocation(8));
    assert!(
        validate_final_initialized_data_relocation_envelope(&encoded, &encoded, &overlapping,)
            .is_err()
    );

    let mut out_of_bounds = RelocationPlan::with_target(NativeTarget::host());
    out_of_bounds.push_record(data_relocation(24));
    assert!(
        validate_final_initialized_data_relocation_envelope(&encoded, &encoded, &out_of_bounds,)
            .is_err()
    );
}
