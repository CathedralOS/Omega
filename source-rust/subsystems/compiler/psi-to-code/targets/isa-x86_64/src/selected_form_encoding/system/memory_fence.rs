// Encodes x86-64 `lfence`, `sfence`, and `mfence` memory-fence instructions.

use selected_instructions::MemoryFenceKind;

pub(crate) fn encode(kind: MemoryFenceKind) -> Option<Vec<u8>> {
    let opcode = match kind {
        MemoryFenceKind::Load => 0xe8,
        MemoryFenceKind::Store => 0xf8,
        MemoryFenceKind::Full => 0xf0,
        MemoryFenceKind::Aarch64Load
        | MemoryFenceKind::Aarch64Store
        | MemoryFenceKind::Aarch64Full => return None,
    };
    Some(vec![0x0f, 0xae, opcode])
}
