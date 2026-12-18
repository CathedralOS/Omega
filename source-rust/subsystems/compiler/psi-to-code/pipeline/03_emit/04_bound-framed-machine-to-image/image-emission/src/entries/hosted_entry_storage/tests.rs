// Unit tests for `hosted_entry_storage`: verifies BSS alignment padding across origins and
// overflow rejection.

use super::*;
use physical_recipes::hosted_program::PrivateRamExtent;

#[test]
fn final_bss_origin_changes_receiver_padding_without_changing_the_stack() {
    let target = target::NativeTarget::linux_x64();
    let layout = HostedStackLayout {
        stack_byte_count: 32,
        private_ram: vec![
            PrivateRamExtent {
                alignment: 64,
                contents_bytes: 3,
                observation_header_bytes: 5,
            },
            PrivateRamExtent {
                alignment: 16,
                contents_bytes: 2,
                observation_header_bytes: 1,
            },
        ],
    };
    // BSS origins 0 and 1 lead to different continuation addresses but the
    // same first private allocation; origin 32 crosses its 64-byte boundary.
    for (bss, saved, first) in [(0, 0, 64), (1, 16, 64), (32, 32, 128)] {
        let (partitions, receivers) = place(target, &layout, bss).unwrap();
        assert_eq!(partitions.saved_continuation_offset, saved);
        assert_eq!(partitions.stack_offset, saved + 16);
        assert_eq!(partitions.stack_byte_count, 32);
        assert_eq!(partitions.allocation_offset, saved + 48);
        assert_eq!(
            receivers,
            [
                PrivateRamPlacement {
                    offset: first,
                    header_offset: first + 3,
                    end: first + 8
                },
                PrivateRamPlacement {
                    offset: first + 16,
                    header_offset: first + 18,
                    end: first + 19
                },
            ]
        );
        assert_eq!(partitions.end_offset, first + 19);
    }
    assert!(place(target, &layout, u64::MAX).is_err());
    assert!(place(target, &layout, u64::MAX - 63).is_err());
}
