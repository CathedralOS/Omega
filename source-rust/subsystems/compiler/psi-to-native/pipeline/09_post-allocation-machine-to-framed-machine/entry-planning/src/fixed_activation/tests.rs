use super::*;

#[test]
fn retained_control_and_payloads_end_before_the_aligned_worker_stack() {
    let layout = FixedActivationLayout::pack(
        physical_recipes::fixed_activation::CONTROL_BYTES,
        Some(ValueShape::integer_aggregate(24, 16)),
        Some(ValueShape::integer(8, 8)),
        113,
        16,
    )
    .unwrap();
    assert_eq!(
        (
            layout.argument_offset,
            layout.result_offset,
            layout.stack_bottom,
            layout.stack_top
        ),
        (192, 216, 224, 352)
    );
    assert!(layout.fits(0x1000, 352));
    assert!(!layout.fits(0x1000, 351));
    assert!(!layout.fits(0x1008, 352));
    assert!(!layout.fits(u64::MAX - 15, 352));
    assert!(layout.fits(0x1008, 360));
    assert!(!layout.fits(0x1000, u64::MAX));
    assert!(
        FixedActivationLayout::pack(
            physical_recipes::fixed_activation::CONTROL_BYTES,
            Some(ValueShape::integer(1, 1)),
            None,
            u64::MAX,
            16
        )
        .is_err()
    );
}
