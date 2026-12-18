// Unit tests for `FixedActivationLayout::pack` offset alignment, overflow rejection, and `fits` bounds checks.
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
        (208, 232, 240, 368)
    );
    assert!(layout.fits(0x1000, 368));
    assert!(!layout.fits(0x1000, 367));
    assert!(!layout.fits(0x1008, 368));
    assert!(!layout.fits(u64::MAX - 15, 368));
    assert!(layout.fits(0x1008, 376));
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
