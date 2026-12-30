#![deny(clippy::wildcard_enum_match_arm)]

// Exhaustive frame-slot and dedicated-local-slot introspection and remapping for `SelectedInstructionKind`; `#![deny(clippy::wildcard_enum_match_arm)]` forces every new variant to be classified at compile time.

use super::SelectedInstructionKind;
use super::effect_introspection::{expand_plain_patterns, with_plain_instruction_groups};
use crate::{FrameStorageSlotId, LocalStorageSlotId};

/// How a selected instruction accesses a `FrameStorageSlotId`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameSlotAccessKind {
    /// Direct load of `byte_width` bytes from `slot + byte_offset`.
    Load { byte_width: u8 },
    /// Direct store of `byte_width` bytes to `slot + byte_offset`.
    Store { byte_width: u8 },
    /// Computes the address of `slot + byte_offset` without dereferencing it.
    Address,
}

impl FrameSlotAccessKind {
    /// Whether this access writes memory in the frame slot.
    pub const fn writes(self) -> bool {
        match self {
            Self::Store { .. } => true,
            Self::Load { .. } | Self::Address => false,
        }
    }

    /// Whether this access reads memory in the frame slot.
    pub const fn reads(self) -> bool {
        match self {
            Self::Load { .. } => true,
            Self::Store { .. } | Self::Address => false,
        }
    }

    /// Whether this access may target an `Incoming` stack parameter slot directly.
    pub const fn allows_incoming(self) -> bool {
        match self {
            Self::Load { .. } | Self::Address => true,
            Self::Store { .. } => false,
        }
    }

    /// Byte width of a direct load or store; `None` for `Address`.
    pub const fn direct_byte_width(self) -> Option<u8> {
        match self {
            Self::Load { byte_width } | Self::Store { byte_width } => Some(byte_width),
            Self::Address => None,
        }
    }
}

/// Complete description of a `FrameStorageSlotId` reference carried by an instruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FrameSlotAccess {
    pub slot: FrameStorageSlotId,
    pub byte_offset: u32,
    pub access: FrameSlotAccessKind,
}

/// Complete description of any storage slot (frame slot or dedicated local slot)
/// referenced by a `SelectedInstructionKind`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InstructionSlotRef {
    Frame(FrameSlotAccess),
    /// Dedicated local-slot operation (`HostedWriteByteI32`,
    /// `SaveFloatingControl`, `RestoreFloatingControl`).
    DedicatedLocal {
        slot: LocalStorageSlotId,
        writes: bool,
    },
}

/// Exhaustive pattern listing every `SelectedInstructionKind` variant that
/// carries a `FrameStorageSlotId` or `LocalStorageSlotId`.
macro_rules! slot_instruction_patterns {
    () => {
        SelectedInstructionKind::FrameAddress { .. }
            | SelectedInstructionKind::HostedWriteByteI32 { .. }
            | SelectedInstructionKind::Load16Frame { .. }
            | SelectedInstructionKind::Load32Frame { .. }
            | SelectedInstructionKind::Load64Frame { .. }
            | SelectedInstructionKind::Load8Frame { .. }
            | SelectedInstructionKind::LoadFloat64Frame { .. }
            | SelectedInstructionKind::PackedLoad128Frame { .. }
            | SelectedInstructionKind::PackedLoad128FramePair { .. }
            | SelectedInstructionKind::PackedLoad256Frame { .. }
            | SelectedInstructionKind::PackedLoad512Frame { .. }
            | SelectedInstructionKind::PackedStore128Frame { .. }
            | SelectedInstructionKind::PackedStore128FramePair { .. }
            | SelectedInstructionKind::PackedStore256Frame { .. }
            | SelectedInstructionKind::PackedStore512Frame { .. }
            | SelectedInstructionKind::RestoreFloatingControl { .. }
            | SelectedInstructionKind::SaveFloatingControl { .. }
            | SelectedInstructionKind::Store16Frame { .. }
            | SelectedInstructionKind::Store32Frame { .. }
            | SelectedInstructionKind::Store64 { .. }
            | SelectedInstructionKind::Store8Frame { .. }
            | SelectedInstructionKind::StoreFloat64Frame { .. }
    };
}
pub(crate) use slot_instruction_patterns;

/// Exhaustive pattern listing every `SelectedInstructionKind` variant that does
/// NOT carry a `FrameStorageSlotId` or `LocalStorageSlotId`.
macro_rules! non_slot_instruction_kinds {
    () => {
        super::effect_introspection::plain_instruction_patterns!()
            | super::effect_introspection::pointer_instruction_patterns!()
    };
}

// Matching a value copies just the fields needed by the const query. Matching
// a mutable reference passes those same fields by reference to the rewriter.
// Keep the non-slot pattern exhaustive so adding an opcode requires a decision.
macro_rules! visit_slot {
    ($kind:expr, $frame:ident, $local:ident, $absent:expr) => {{
        use FrameSlotAccessKind::{Address, Load, Store};

        match $kind {
            Self::Load8Frame { slot, byte_offset } => {
                $frame(slot, byte_offset, Load { byte_width: 1 })
            }
            Self::Load16Frame { slot, byte_offset } => {
                $frame(slot, byte_offset, Load { byte_width: 2 })
            }
            Self::Load32Frame { slot, byte_offset } => {
                $frame(slot, byte_offset, Load { byte_width: 4 })
            }
            Self::Load64Frame { slot, byte_offset }
            | Self::LoadFloat64Frame { slot, byte_offset } => {
                $frame(slot, byte_offset, Load { byte_width: 8 })
            }
            Self::PackedLoad256Frame { slot, byte_offset }
            | Self::PackedLoad128FramePair { slot, byte_offset } => {
                $frame(slot, byte_offset, Load { byte_width: 32 })
            }
            Self::PackedLoad512Frame { slot, byte_offset } => {
                $frame(slot, byte_offset, Load { byte_width: 64 })
            }
            Self::PackedLoad128Frame { slot, byte_offset } => {
                $frame(slot, byte_offset, Load { byte_width: 16 })
            }
            Self::Store8Frame { slot, byte_offset } => {
                $frame(slot, byte_offset, Store { byte_width: 1 })
            }
            Self::Store16Frame { slot, byte_offset } => {
                $frame(slot, byte_offset, Store { byte_width: 2 })
            }
            Self::Store32Frame { slot, byte_offset } => {
                $frame(slot, byte_offset, Store { byte_width: 4 })
            }
            Self::Store64 { slot, byte_offset } | Self::StoreFloat64Frame { slot, byte_offset } => {
                $frame(slot, byte_offset, Store { byte_width: 8 })
            }
            Self::PackedStore256Frame { slot, byte_offset }
            | Self::PackedStore128FramePair { slot, byte_offset } => {
                $frame(slot, byte_offset, Store { byte_width: 32 })
            }
            Self::PackedStore512Frame { slot, byte_offset } => {
                $frame(slot, byte_offset, Store { byte_width: 64 })
            }
            Self::PackedStore128Frame { slot, byte_offset } => {
                $frame(slot, byte_offset, Store { byte_width: 16 })
            }
            Self::FrameAddress { slot, byte_offset } => $frame(slot, byte_offset, Address),
            Self::SaveFloatingControl { slot } => $local(slot, true),
            Self::HostedWriteByteI32 { slot } | Self::RestoreFloatingControl { slot } => {
                $local(slot, false)
            }
            non_slot_instruction_kinds!() => $absent,
        }
    }};
}

impl SelectedInstructionKind {
    /// The frame or dedicated local referenced by this instruction.
    pub const fn slot_ref(&self) -> Option<InstructionSlotRef> {
        const fn frame(
            slot: crate::SelectedFrameSlot,
            byte_offset: u32,
            access: FrameSlotAccessKind,
        ) -> Option<InstructionSlotRef> {
            Some(InstructionSlotRef::Frame(FrameSlotAccess {
                slot: slot.expand(),
                byte_offset,
                access,
            }))
        }
        const fn local(slot: crate::SelectedLocalSlot, writes: bool) -> Option<InstructionSlotRef> {
            Some(InstructionSlotRef::DedicatedLocal {
                slot: slot.expand(),
                writes,
            })
        }
        visit_slot!(*self, frame, local, None)
    }

    /// Remap a frame or dedicated local in place and propagate any refusal.
    pub fn try_visit_slots_mut<E>(
        &mut self,
        mut visit_frame: impl FnMut(
            &mut FrameStorageSlotId,
            &mut u32,
            FrameSlotAccessKind,
        ) -> Result<(), E>,
        mut visit_local: impl FnMut(&mut LocalStorageSlotId, bool) -> Result<(), E>,
    ) -> Result<(), E> {
        let mut frame = |packed: &mut crate::SelectedFrameSlot, offset: &mut u32, access| {
            let mut slot = packed.expand();
            visit_frame(&mut slot, offset, access)?;
            *packed = slot.into();
            Ok(())
        };
        let mut local = |packed: &mut crate::SelectedLocalSlot, writes| {
            let mut slot = packed.expand();
            visit_local(&mut slot, writes)?;
            *packed = slot.into();
            Ok(())
        };
        visit_slot!(self, frame, local, Ok(()))
    }

    /// Borrow the slot and offset of a frame access for rewriting.
    pub fn frame_slot_mut(
        &mut self,
    ) -> Option<(&mut crate::SelectedFrameSlot, &mut u32, FrameSlotAccessKind)> {
        let frame = |slot, offset, access| Some((slot, offset, access));
        let local = |_, _| None;
        visit_slot!(self, frame, local, None)
    }

    /// Returns the `FrameStorageSlotId` access carried by this instruction, if any.
    pub const fn frame_slot_access(&self) -> Option<FrameSlotAccess> {
        match self.slot_ref() {
            Some(InstructionSlotRef::Frame(access)) => Some(access),
            Some(InstructionSlotRef::DedicatedLocal { .. }) | None => None,
        }
    }

    /// Returns `(slot, writes, byte_offset, byte_width)` for direct frame loads and
    /// stores (`Load*Frame`, `Store*Frame`, `Store64`, `Packed{Load,Store}128Frame`).
    pub const fn direct_frame_access(&self) -> Option<(FrameStorageSlotId, bool, u32, usize)> {
        match self.slot_ref() {
            Some(InstructionSlotRef::Frame(FrameSlotAccess {
                slot,
                byte_offset,
                access: FrameSlotAccessKind::Load { byte_width },
            })) => Some((slot, false, byte_offset, byte_width as usize)),
            Some(InstructionSlotRef::Frame(FrameSlotAccess {
                slot,
                byte_offset,
                access: FrameSlotAccessKind::Store { byte_width },
            })) => Some((slot, true, byte_offset, byte_width as usize)),
            Some(InstructionSlotRef::Frame(FrameSlotAccess {
                access: FrameSlotAccessKind::Address,
                ..
            }))
            | Some(InstructionSlotRef::DedicatedLocal { .. })
            | None => None,
        }
    }

    /// Returns the frame slot directly written by this instruction, if any.
    pub const fn writes_frame_slot(&self) -> Option<FrameStorageSlotId> {
        match self.slot_ref() {
            Some(InstructionSlotRef::Frame(FrameSlotAccess {
                slot,
                access: FrameSlotAccessKind::Store { .. },
                ..
            })) => Some(slot),
            Some(InstructionSlotRef::DedicatedLocal { slot, writes: true }) => {
                Some(FrameStorageSlotId::Local(slot))
            }
            Some(InstructionSlotRef::Frame(FrameSlotAccess {
                access: FrameSlotAccessKind::Load { .. } | FrameSlotAccessKind::Address,
                ..
            }))
            | Some(InstructionSlotRef::DedicatedLocal { writes: false, .. })
            | None => None,
        }
    }

    /// Returns the `LocalStorageSlotId` referenced by this instruction, whether via
    /// `FrameStorageSlotId::Local(slot)` or a dedicated local-slot instruction.
    pub const fn local_slot(&self) -> Option<LocalStorageSlotId> {
        match self.slot_ref() {
            Some(InstructionSlotRef::Frame(FrameSlotAccess {
                slot: FrameStorageSlotId::Local(slot),
                ..
            }))
            | Some(InstructionSlotRef::DedicatedLocal { slot, .. }) => Some(slot),
            Some(InstructionSlotRef::Frame(_)) | None => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        FrameSlotAccess, FrameSlotAccessKind, FrameStorageSlotId, InstructionSlotRef,
        LocalStorageSlotId, SelectedInstructionKind as Kind,
    };
    use crate::VirtualRegisterId;

    #[test]
    fn remapping_preserves_pair_width_and_changes_the_observed_slot() {
        let mut instruction = Kind::PackedStore128FramePair {
            slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
                register: VirtualRegisterId(3),
            })
            .into(),
            byte_offset: 16,
        };
        let new_slot = FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
            register: VirtualRegisterId(4),
        });
        instruction
            .try_visit_slots_mut(
                |slot, offset, access| {
                    assert_eq!(access, FrameSlotAccessKind::Store { byte_width: 32 });
                    *slot = new_slot;
                    *offset = 48;
                    Ok::<_, ()>(())
                },
                |_, _| Err(()),
            )
            .unwrap();
        let (slot, offset, access) = instruction.frame_slot_mut().unwrap();
        assert_eq!((slot.expand(), *offset), (new_slot, 48));
        *offset = 64;
        assert_eq!(
            instruction.frame_slot_access(),
            Some(FrameSlotAccess {
                slot: new_slot,
                byte_offset: 64,
                access
            })
        );
    }

    #[test]
    fn dedicated_locals_keep_write_direction_and_propagate_refusal() {
        let slot = LocalStorageSlotId::Spill {
            register: VirtualRegisterId(1),
        };
        for (mut inst, writes) in [
            (Kind::SaveFloatingControl { slot: slot.into() }, true),
            (Kind::RestoreFloatingControl { slot: slot.into() }, false),
            (Kind::HostedWriteByteI32 { slot: slot.into() }, false),
        ] {
            assert_eq!(
                inst.slot_ref(),
                Some(InstructionSlotRef::DedicatedLocal { slot, writes })
            );
            assert!(inst.frame_slot_mut().is_none());
            assert_eq!(
                inst.try_visit_slots_mut(|_, _, _| Ok(()), |value, write| Err((*value, write))),
                Err((slot, writes))
            );
        }
    }
}
