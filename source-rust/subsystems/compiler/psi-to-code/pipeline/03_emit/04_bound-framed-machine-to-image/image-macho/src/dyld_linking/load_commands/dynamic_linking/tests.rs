// Unit tests for `MachoDylib` command sizing and 8-byte-aligned serialization.

use super::{MachoDylib, write_macho_load_dylib_command};

#[test]
fn libsystem_command_size_matches_historical_constant() {
    assert_eq!(MachoDylib::LIBSYSTEM.command_size().unwrap(), 56);
}

#[test]
fn dylib_command_is_self_describing_and_8_byte_aligned() {
    for dylib in [MachoDylib::LIBSYSTEM, MachoDylib::LIBOBJC] {
        let mut output =
            image::OutputBuffer::with_exact_capacity(dylib.command_size().unwrap()).unwrap();
        write_macho_load_dylib_command(&mut output, &dylib).expect("valid dylib load command");
        let bytes = output.into_image_bytes().unwrap();
        let expected_size = dylib.command_size().unwrap();
        assert_eq!(bytes.len(), expected_size);
        assert_eq!(bytes.len() % 8, 0);
        assert_eq!(
            u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]) as usize,
            expected_size
        );
        assert_eq!(
            u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]),
            0xc
        );
        assert!(bytes[24..].starts_with(dylib.path.as_ref()));
        assert_eq!(bytes[24 + dylib.path.len()], 0);
    }
}
