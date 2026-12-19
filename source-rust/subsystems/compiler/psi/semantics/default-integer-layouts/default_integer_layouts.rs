#![deny(clippy::wildcard_enum_match_arm)]
// Computes the default byte size and alignment (`StorageGeometry`) for closed
// fixed-width integers (1..=4096 bits) used by reflection and native call ABIs.
//
// Byte size is `ceil(bits / 8)`. Alignment rounds `byte_size` up to the next
// power of two, capped at 8 bytes for standalone integers and 16 bytes for
// record fields. Widths outside `1..=4096` have no default host layout and
// return `None`.
//
// Scope boundary: this crate only defines default host geometry for concrete
// fixed-width integers (and re-exports conventional record/sum packing from
// `layout_plans`). Explicit layout overrides and target-specific ABI exceptions
// live in `layout_plans` and `psi-to-code`.
#![forbid(unsafe_code)]
use layout_plans::StorageGeometry;
pub use layout_plans::packing::{conventional_record_geometry, conventional_sum_geometry};

/// A standalone integer uses the default alignment up to eight bytes.
/// The current compiler admits concrete fixed widths from 1 through 4096 bits.
pub const fn standalone_integer_geometry(bits: u16) -> Option<StorageGeometry> {
    integer_geometry(bits, 8)
}

/// A record field uses the same storage size, with alignment up to sixteen bytes.
pub const fn field_integer_geometry(bits: u16) -> Option<StorageGeometry> {
    integer_geometry(bits, 16)
}

const fn integer_geometry(bits: u16, alignment_cap: u16) -> Option<StorageGeometry> {
    if bits == 0 || bits > 4096 {
        return None;
    }
    let bytes = bits.div_ceil(8);
    // `alignment_cap` is a power of two (8 or 16), so `bytes < alignment_cap`
    // guarantees `bytes.next_power_of_two() <= alignment_cap`.
    let alignment = if bytes >= alignment_cap {
        alignment_cap
    } else {
        bytes.next_power_of_two()
    };
    Some(StorageGeometry {
        byte_size: bytes as u64,
        byte_alignment: alignment as u64,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_closed_host_widths_have_default_storage() {
        for bits in [0, 4097, u16::MAX] {
            assert_eq!(standalone_integer_geometry(bits), None);
            assert_eq!(field_integer_geometry(bits), None);
        }
        for (bits, size, standalone, field) in [
            (1, 1, 1, 1),
            (8, 1, 1, 1),
            (9, 2, 2, 2),
            (16, 2, 2, 2),
            (17, 3, 4, 4),
            (32, 4, 4, 4),
            (33, 5, 8, 8),
            (64, 8, 8, 8),
            (65, 9, 8, 16),
            (128, 16, 8, 16),
            (129, 17, 8, 16),
            (257, 33, 8, 16),
            (4096, 512, 8, 16),
        ] {
            assert_eq!(
                standalone_integer_geometry(bits),
                Some(StorageGeometry {
                    byte_size: size,
                    byte_alignment: standalone
                })
            );
            assert_eq!(
                field_integer_geometry(bits),
                Some(StorageGeometry {
                    byte_size: size,
                    byte_alignment: field
                })
            );
        }
    }
}
