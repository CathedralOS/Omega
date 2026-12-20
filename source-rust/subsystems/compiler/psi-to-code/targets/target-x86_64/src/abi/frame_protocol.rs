// Validates System V AMD64 fixed-frame geometry, stack-probe touches, and
// canonical non-overlapping slot alignment before frame emission.
use ::register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct X86_64FrameSlot {
    pub view: RegisterViewId, // Preserved register view saved in this slot.
    pub offset_bytes: u64,    // Byte offset from `rsp`; must be naturally aligned to `size_bytes`.
    pub size_bytes: u64,      // Must be 8 (GPR) or 16 (XMM).
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct X86_64StackProbe {
    pub interval_bytes: u64, // Must equal `X86_64_STACK_PROBE_INTERVAL_BYTES` (4 KiB).
    pub touches: u32, // 0 when `frame_size_bytes <= 4096`, else `ceil(frame_size_bytes / 4096)`.
}

pub const X86_64_STACK_PROBE_INTERVAL_BYTES: u64 = 4_096;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum X86_64FrameProtocolError {
    PhysicalRegisterModelMismatch,
    InvalidFrameSize,
    NonCanonicalSlots,
    NonCanonicalProbe,
    UnknownOrUnsupportedView(RegisterViewId),
    OffsetOutOfRange,
    UnsupportedTransferWidth(u8),
}

diagnostics::failed_display!(
    X86_64FrameProtocolError,
    "x86-64 frame protocol encoding failed"
);

impl std::error::Error for X86_64FrameProtocolError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86_64FrameProtocolPlan {
    model: register_model::PhysicalRegisterModelIdentity, // Bound to the canonical x86-64 physical model.
    frame_size_bytes: u64, // Bounded by `i32::MAX` so `sub rsp, imm32` and `[rsp + disp32]` stay encodable.
    probe: X86_64StackProbe,
    slots: Vec<X86_64FrameSlot>, // Sorted, non-overlapping, naturally aligned, and within `frame_size_bytes`.
    use_vex_xmm_saves: bool, // Emit VEX `vmovups` instead of legacy SSE `movups` for XMM callee-save slots.
}

pub fn plan_system_v_amd64_frame_protocol(
    model: &ValidatedPhysicalRegisterModel,
    frame_size_bytes: u64,
    probe: X86_64StackProbe,
    slots: &[X86_64FrameSlot],
) -> Result<X86_64FrameProtocolPlan, X86_64FrameProtocolError> {
    if model.identity() != crate::canonical_x86_64_physical_register_model_identity() {
        return Err(X86_64FrameProtocolError::PhysicalRegisterModelMismatch);
    }
    // Signed 32-bit bound keeps `sub rsp, imm32` and `[rsp + disp32]` encodable.
    if frame_size_bytes > i32::MAX as u64 {
        return Err(X86_64FrameProtocolError::InvalidFrameSize);
    }
    validate_probe(frame_size_bytes, probe)?;
    validate_slots(frame_size_bytes, slots)?;
    Ok(X86_64FrameProtocolPlan {
        model: model.identity(),
        frame_size_bytes,
        probe,
        slots: slots.to_vec(),
        use_vex_xmm_saves: false,
    })
}

fn validate_probe(
    frame_size_bytes: u64,
    probe: X86_64StackProbe,
) -> Result<(), X86_64FrameProtocolError> {
    let expected = if frame_size_bytes > X86_64_STACK_PROBE_INTERVAL_BYTES {
        frame_size_bytes.div_ceil(X86_64_STACK_PROBE_INTERVAL_BYTES)
    } else {
        0
    };
    if probe.interval_bytes != X86_64_STACK_PROBE_INTERVAL_BYTES
        || u64::from(probe.touches) != expected
    {
        return Err(X86_64FrameProtocolError::NonCanonicalProbe);
    }
    Ok(())
}

fn validate_slots(
    frame_size_bytes: u64,
    slots: &[X86_64FrameSlot],
) -> Result<(), X86_64FrameProtocolError> {
    let mut previous_end = 0_u64;
    for (index, slot) in slots.iter().enumerate() {
        let end = slot
            .offset_bytes
            .checked_add(slot.size_bytes)
            .ok_or(X86_64FrameProtocolError::OffsetOutOfRange)?;
        let valid_size_and_alignment = (slot.size_bytes == 8
            && slot.offset_bytes.is_multiple_of(8))
            || (slot.size_bytes == 16 && slot.offset_bytes.is_multiple_of(16));
        if !valid_size_and_alignment
            || end > frame_size_bytes
            || (index != 0 && slot.offset_bytes < previous_end)
        {
            return Err(X86_64FrameProtocolError::NonCanonicalSlots);
        }
        previous_end = end;
    }
    Ok(())
}
impl X86_64FrameProtocolPlan {
    pub fn model(&self) -> ::register_model::PhysicalRegisterModelIdentity {
        self.model
    }
    pub fn frame_size_bytes(&self) -> u64 {
        self.frame_size_bytes
    }
    pub fn probe(&self) -> X86_64StackProbe {
        self.probe
    }
    pub fn slots(&self) -> &[X86_64FrameSlot] {
        &self.slots
    }
    pub fn use_vex_xmm_saves(&self) -> bool {
        self.use_vex_xmm_saves
    }
    pub fn with_vex_xmm_saves(mut self, enabled: bool) -> Self {
        self.use_vex_xmm_saves = enabled;
        self
    }
}
