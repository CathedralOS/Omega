// We own the macOS dynamic-loader (`dyld`) contract for Mach-O containers:
// preflighting the referenced dylib roster, installing AArch64 and x86-64
// import thunks and `__DATA` pointer slots, encoding ULEB128 bind and PIE
// rebase opcode streams, serializing Mach-O headers and load commands, and
// replaying segment mappings and loader fixups against the finished container
// bytes.

// Submodules split by responsibility: `imports` handles thunks and bind
// opcodes, `rebases` handles PIE pointer rebases, `load_commands` serializes
// headers and load commands, `loader_mapping` replays segment/section layout,
// and `loader_fixups` replays rebase/bind streams against object obligations.
// Shared ULEB128 helpers live here because both opcode streams and export
// tries use them.

pub(crate) mod imports;

pub(crate) mod load_commands;

pub(crate) mod loader_fixups;

pub(crate) mod loader_mapping;

pub(crate) mod rebases;

pub(crate) fn uleb128_len(value: u64) -> usize {
    ((64 - value.leading_zeros()).max(1) as usize).div_ceil(7)
}

pub(crate) fn write_uleb128(bytes: &mut Vec<u8>, mut value: u64) {
    if value < 0x80 {
        bytes.push(value as u8);
        return;
    }
    loop {
        let mut byte = (value & 0x7f) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        bytes.push(byte);
        if value == 0 {
            break;
        }
    }
}

#[cfg(test)]
mod uleb128_tests {
    use super::write_uleb128;

    #[test]
    fn write_uleb128_handles_single_and_multi_byte_values() {
        let mut bytes = Vec::new();
        write_uleb128(&mut bytes, 0);
        write_uleb128(&mut bytes, 0x7f);
        write_uleb128(&mut bytes, 0x80);
        write_uleb128(&mut bytes, 0x4000);
        assert_eq!(bytes, vec![0x00, 0x7f, 0x80, 0x01, 0x80, 0x80, 0x01]);
    }
}
