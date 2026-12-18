// Compiler-private x86-64 static-interrupt token offsets and hardware arrival
// frame geometry; matching bytes alone never grants root or delivery authority.

pub const WORD_BYTES: u32 = 8;
pub const ALIGNMENT: u32 = 8;

pub mod root {
    pub const STATE: u32 = 0;
    pub const CONTEXT: u32 = 8;
    pub const INVOCATION: u32 = 16;
    pub const DEBT: u32 = 24;
    pub const COMPLETION: u32 = 32;
    pub const PROVIDER: u32 = 40;
    pub const ARRIVAL_FRAME: u32 = 48;
    pub const BYTES: u32 = 56;
    pub const ACTIVE: u64 = 2;
}

pub mod acknowledgement {
    pub const ROOT: u32 = 0;
    pub const PROVIDER: u32 = 8;
    pub const INVOCATION: u32 = 16;
    pub const COMPLETION: u32 = 24;
    pub const DEBT: u32 = 32;
    pub const BYTES: u32 = 40;
}

pub mod permit {
    pub const ROOT: u32 = 0;
    pub const INVOCATION: u32 = 8;
    pub const DEBT: u32 = 16;
    pub const BYTES: u32 = 24;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InstalledInterruptFrame {
    NoErrorCode,
    ErrorCode,
    OpaqueFatal, // Nonreturning handler reserves the 6-word shape without inspecting or resuming the CPU frame.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InstalledInterruptProtocol {
    Acknowledgement,
    FatalContext {
        anchor_gate_byte_offset: u32,
        entry_gate_byte_offset: u32,
        table_bytes: u32,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InstalledInterruptEntryPlan {
    pub frame: InstalledInterruptFrame,
    pub protocol: InstalledInterruptProtocol,
    pub root_slot_from_top: u32, // Distance in bytes to the designated timer's IST top (canonical: 56).
    pub return_frame_bytes: u32, // x86-64 5-word `IRETQ` frame size (canonical: 40).
    pub saved_register_bytes: u32, // 15 saved GPRs excluding RSP (canonical: 120).
}

impl InstalledInterruptEntryPlan {
    pub const fn new(frame: InstalledInterruptFrame) -> Self {
        Self {
            frame,
            protocol: InstalledInterruptProtocol::Acknowledgement,
            root_slot_from_top: 56,
            return_frame_bytes: 40,
            saved_register_bytes: 120,
        }
    }

    pub const fn fatal_context(
        anchor_gate_byte_offset: u32,
        entry_gate_byte_offset: u32,
        table_bytes: u32,
    ) -> Option<Self> {
        // x86-64 IDT entries are 16 bytes each (max 256 entries = 4096 bytes),
        // and the anchor and entry gates must be distinct in-bounds descriptors.
        if !anchor_gate_byte_offset.is_multiple_of(16)
            || !entry_gate_byte_offset.is_multiple_of(16)
            || anchor_gate_byte_offset == entry_gate_byte_offset
            || table_bytes < 16
            || table_bytes > 4096
            || anchor_gate_byte_offset > table_bytes - 16
            || entry_gate_byte_offset > table_bytes - 16
        {
            return None;
        }
        Some(Self {
            frame: InstalledInterruptFrame::OpaqueFatal,
            protocol: InstalledInterruptProtocol::FatalContext {
                anchor_gate_byte_offset,
                entry_gate_byte_offset,
                table_bytes,
            },
            root_slot_from_top: 56,
            return_frame_bytes: 40,
            saved_register_bytes: 120,
        })
    }

    pub const fn has_canonical_geometry(self) -> bool {
        if self.root_slot_from_top != 56
            || self.return_frame_bytes != 40
            || self.saved_register_bytes != 120
        {
            return false;
        }
        match self.protocol {
            InstalledInterruptProtocol::Acknowledgement => {
                !matches!(self.frame, InstalledInterruptFrame::OpaqueFatal)
            }
            InstalledInterruptProtocol::FatalContext {
                anchor_gate_byte_offset,
                entry_gate_byte_offset,
                table_bytes,
            } => {
                matches!(self.frame, InstalledInterruptFrame::OpaqueFatal)
                    && Self::fatal_context(
                        anchor_gate_byte_offset,
                        entry_gate_byte_offset,
                        table_bytes,
                    )
                    .is_some()
            }
        }
    }

    pub const fn hardware_frame_bytes(self) -> u32 {
        self.return_frame_bytes
            + match self.frame {
                InstalledInterruptFrame::NoErrorCode => 0,
                InstalledInterruptFrame::ErrorCode | InstalledInterruptFrame::OpaqueFatal => {
                    WORD_BYTES
                }
            }
    }
}
