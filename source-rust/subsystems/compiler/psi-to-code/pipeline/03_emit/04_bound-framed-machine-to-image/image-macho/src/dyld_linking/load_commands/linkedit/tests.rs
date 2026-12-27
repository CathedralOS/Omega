// Unit tests for `LC_DYLD_INFO_ONLY` rebase and bind offset encoding.

use super::write_macho_dyld_info_command;

#[test]
fn dyld_info_retains_rebase_and_bind_ranges_independently() {
    let mut output = image::OutputBuffer::with_exact_capacity(48).unwrap();
    write_macho_dyld_info_command(&mut output, 0x8000, 5, 0x8005, 0)
        .expect("valid dyld info command");
    let bytes = output.into_image_bytes().unwrap();

    let word = |offset| u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap());
    assert_eq!(word(0), 0x8000_0022);
    assert_eq!(word(8), 0x8000);
    assert_eq!(word(12), 5);
    assert_eq!(word(16), 0x8005);
    assert_eq!(word(20), 0);
}
