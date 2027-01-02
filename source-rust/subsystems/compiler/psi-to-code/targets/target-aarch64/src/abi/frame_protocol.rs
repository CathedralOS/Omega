// Validates fixed AArch64 stack frames, stack-probe schedules, and callee-saved
// register slots, choosing split-SP offsets and scratch registers when needed.
use ::register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Aarch64FrameSlot {
    pub view: RegisterViewId,
    pub offset_bytes: u64, // 8-byte aligned offset from the body SP; slots must be non-overlapping and ascending.
    pub size_bytes: u64,   // Canonical callee-save slots are always 8 bytes.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Aarch64StackProbe {
    pub interval_bytes: u64, // Power of two, at most `MAX_STACK_PROBE_INTERVAL_BYTES` (64 KiB).
    pub touches: u32, // 0 when `frame_size_bytes <= interval_bytes`, else `ceil(frame / interval)`.
}

pub const MAX_STACK_PROBE_INTERVAL_BYTES: u64 = 65_536;

/// Windows ARM64 unwind codes (`save_reg` / `save_freg`) address saved
/// registers at most 504 bytes above the current stack pointer.
pub const MAX_DIRECT_SAVE_OFFSET_BYTES: u64 = 504;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Aarch64FrameProtocolError {
    PhysicalRegisterModelMismatch,
    InvalidFrameSize,
    NonCanonicalSlots,
    NonCanonicalProbe,
    UnknownOrUnsupportedView(RegisterViewId),
    OffsetOutOfRange,
}

diagnostics::failed_display!(
    Aarch64FrameProtocolError,
    "AArch64 frame protocol encoding failed"
);

impl std::error::Error for Aarch64FrameProtocolError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Aarch64FrameProtocolPlan {
    model: register_model::PhysicalRegisterModelIdentity,
    frame_size_bytes: u64, // 16-byte aligned total stack frame size (fits u32).
    probe: Aarch64StackProbe,
    slots: Vec<Aarch64FrameSlot>,
    split_lower_bytes: u64, // Lower SP sub-allocation (0 if unsplit) keeping saves within 504 bytes.
    scratch: Option<u8>,    // IP0 (`x16`) or IP1 (`x17`) when a save offset exceeds 32760 bytes.
    dit_save_offset_bytes: Option<u64>, // 8-byte aligned `sp`-relative slot saving incoming `PSTATE.DIT`.
}

impl Aarch64FrameProtocolPlan {
    pub fn address_scratch(&self) -> Option<u8> {
        self.scratch
    }

    pub fn split_lower_bytes(&self) -> u64 {
        self.split_lower_bytes
    }

    pub fn dit_save_offset_bytes(&self) -> Option<u64> {
        self.dit_save_offset_bytes
    }

    pub fn with_dit_save_offset(
        mut self,
        offset: Option<u64>,
    ) -> Result<Self, Aarch64FrameProtocolError> {
        if let Some(slot_offset) = offset {
            let end = slot_offset
                .checked_add(8)
                .ok_or(Aarch64FrameProtocolError::OffsetOutOfRange)?;
            if !slot_offset.is_multiple_of(8) || end > self.frame_size_bytes {
                return Err(Aarch64FrameProtocolError::NonCanonicalSlots);
            }
            if self.slots.iter().any(|slot| {
                slot_offset < slot.offset_bytes + slot.size_bytes && end > slot.offset_bytes
            }) {
                return Err(Aarch64FrameProtocolError::NonCanonicalSlots);
            }
        }
        self.dit_save_offset_bytes = offset;
        Ok(self)
    }
}

pub fn plan_aapcs64_frame_protocol(
    model: &ValidatedPhysicalRegisterModel,
    frame_size_bytes: u64,
    probe: Aarch64StackProbe,
    slots: &[Aarch64FrameSlot],
) -> Result<Aarch64FrameProtocolPlan, Aarch64FrameProtocolError> {
    require_canonical_model(model)?;
    if !frame_size_bytes.is_multiple_of(16) || frame_size_bytes > u64::from(u32::MAX) {
        return Err(Aarch64FrameProtocolError::InvalidFrameSize);
    }
    validate_probe(frame_size_bytes, probe)?;
    validate_slots(frame_size_bytes, slots)?;
    let split_lower_bytes = split_lower_bytes(slots);
    let scratch = frame_scratch(model, slots, split_lower_bytes)?;
    Ok(Aarch64FrameProtocolPlan {
        model: model.identity(),
        frame_size_bytes,
        probe,
        slots: slots.to_vec(),
        split_lower_bytes,
        scratch,
        dit_save_offset_bytes: None,
    })
}

/// When all saved registers sit past 504 bytes from the body stack pointer but
/// span at most 504 bytes from the 16-byte boundary below the first slot, split
/// the stack allocation so the saves run against that boundary. This avoids
/// scratch-register address computation and keeps every save within the 504-byte
/// offset range of Windows ARM64 `.xdata` `save_reg`/`save_freg` unwind codes.
fn split_lower_bytes(slots: &[Aarch64FrameSlot]) -> u64 {
    let (Some(first), Some(last)) = (slots.first(), slots.last()) else {
        return 0;
    };
    if last.offset_bytes <= MAX_DIRECT_SAVE_OFFSET_BYTES {
        return 0;
    }
    let lower = first.offset_bytes & !15;
    if lower > 0 && last.offset_bytes - lower <= MAX_DIRECT_SAVE_OFFSET_BYTES {
        lower
    } else {
        0
    }
}

fn validate_probe(
    frame_size_bytes: u64,
    probe: Aarch64StackProbe,
) -> Result<(), Aarch64FrameProtocolError> {
    if !probe.interval_bytes.is_power_of_two()
        || probe.interval_bytes > MAX_STACK_PROBE_INTERVAL_BYTES
    {
        return Err(Aarch64FrameProtocolError::NonCanonicalProbe);
    }
    let expected = if frame_size_bytes > probe.interval_bytes {
        frame_size_bytes.div_ceil(probe.interval_bytes)
    } else {
        0
    };
    if u64::from(probe.touches) != expected {
        return Err(Aarch64FrameProtocolError::NonCanonicalProbe);
    }
    Ok(())
}

fn validate_slots(
    frame_size_bytes: u64,
    slots: &[Aarch64FrameSlot],
) -> Result<(), Aarch64FrameProtocolError> {
    let mut previous_end = 0_u64;
    for (index, slot) in slots.iter().enumerate() {
        let end = slot
            .offset_bytes
            .checked_add(slot.size_bytes)
            .ok_or(Aarch64FrameProtocolError::OffsetOutOfRange)?;
        if slot.size_bytes != 8
            || !slot.offset_bytes.is_multiple_of(8)
            || end > frame_size_bytes
            || (index != 0 && slot.offset_bytes < previous_end)
        {
            return Err(Aarch64FrameProtocolError::NonCanonicalSlots);
        }
        previous_end = end;
    }
    Ok(())
}

#[derive(Debug, Clone, Copy)]
pub enum Register {
    X(u8),
    D(u8),
    Q(u8),
}

pub fn require_canonical_model(
    model: &ValidatedPhysicalRegisterModel,
) -> Result<(), Aarch64FrameProtocolError> {
    if model.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(Aarch64FrameProtocolError::PhysicalRegisterModelMismatch);
    }
    Ok(())
}

pub fn register(
    model: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
) -> Result<Register, Aarch64FrameProtocolError> {
    let name = model
        .model()
        .view(view)
        .map(|row| row.name.as_ref())
        .ok_or(Aarch64FrameProtocolError::UnknownOrUnsupportedView(view))?;
    let (prefix, number) = name.split_at(1);
    let number = number
        .parse::<u8>()
        .map_err(|_| Aarch64FrameProtocolError::UnknownOrUnsupportedView(view))?;
    match (prefix, number) {
        ("x", 0..=30) => Ok(Register::X(number)),
        ("d", 0..=31) => Ok(Register::D(number)),
        ("q", 0..=31) => Ok(Register::Q(number)),
        _ => Err(Aarch64FrameProtocolError::UnknownOrUnsupportedView(view)),
    }
}

fn frame_scratch(
    model: &ValidatedPhysicalRegisterModel,
    slots: &[Aarch64FrameSlot],
    lower_bytes: u64,
) -> Result<Option<u8>, Aarch64FrameProtocolError> {
    // Unsigned scaled 64-bit `STR`/`LDR` reaches `4095 * 8 = 32760` bytes; only
    // frames with slots past that limit need an IP0 (`x16`) or IP1 (`x17`) scratch.
    if slots
        .iter()
        .all(|slot| (slot.offset_bytes - lower_bytes) / 8 <= 4095)
    {
        return Ok(None);
    }
    let mut available = [true, true];
    for slot in slots {
        match register(model, slot.view)? {
            Register::X(16) => available[0] = false,
            Register::X(17) => available[1] = false,
            Register::X(_) | Register::D(_) | Register::Q(_) => {}
        }
    }
    if available[0] {
        Ok(Some(16))
    } else if available[1] {
        Ok(Some(17))
    } else {
        Err(Aarch64FrameProtocolError::NonCanonicalSlots)
    }
}
impl Aarch64FrameProtocolPlan {
    pub fn model(&self) -> ::register_model::PhysicalRegisterModelIdentity {
        self.model
    }
    pub fn frame_size_bytes(&self) -> u64 {
        self.frame_size_bytes
    }
    pub fn probe(&self) -> Aarch64StackProbe {
        self.probe
    }
    pub fn slots(&self) -> &[Aarch64FrameSlot] {
        &self.slots
    }
}
