#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ForeignCallFloatingControlRecord {
    pub target: target::NativeTarget,
    pub saved_slot_byte_offset: u32,
    pub save_offset: usize,
    pub save_byte_count: usize,
    pub restore_offset: usize,
    pub restore_byte_count: usize,
}
