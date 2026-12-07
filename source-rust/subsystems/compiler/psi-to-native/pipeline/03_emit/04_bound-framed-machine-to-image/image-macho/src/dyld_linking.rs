/*
We own the macOS dynamic-loader (`dyld`) contract for Mach-O containers:
preflighting the referenced dylib roster, installing AArch64 and x86-64 import
thunks and `__DATA` pointer slots, encoding ULEB128 bind and PIE rebase opcode
streams, writing all Mach-O load commands, and replaying segment mappings and
loader fixups against the finished container bytes.
*/

pub(crate) mod imports;

pub(crate) mod load_commands;

pub(crate) mod loader_fixups;

pub(crate) mod loader_mapping;

pub(crate) mod rebases;

pub(crate) fn write_uleb128(bytes: &mut Vec<u8>, mut value: u64) {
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
