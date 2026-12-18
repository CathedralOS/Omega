// Emitted save/restore byte intervals for floating-point control register (MXCSR/FPCR) preservation across a foreign call.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ForeignCallFloatingControlRecord {
    pub target: target::NativeTarget,
    pub saved_slot_byte_offset: u32, // Stack-frame byte offset holding the saved control word.
    pub save_offset: usize,          // Function-relative byte offset of the save instruction.
    pub save_byte_count: usize,
    pub restore_offset: usize, // Function-relative byte offset of the restore instruction.
    pub restore_byte_count: usize,
}
