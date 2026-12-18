// Unit tests verifying `PackedByteWidth` admits only exact odd/non-power-of-two widths 3, 5, 6, and 7.

use crate::PackedByteWidth;
#[test]
fn packed_widths_admit_only_exact_odd_fragments() {
    for raw in 0..=u8::MAX {
        let decoded = PackedByteWidth::from_byte_size(raw);
        assert_eq!(decoded.is_some(), matches!(raw, 3 | 5 | 6 | 7));
        if let Some(width) = decoded {
            assert_eq!(width.byte_size(), raw);
        }
    }
}
