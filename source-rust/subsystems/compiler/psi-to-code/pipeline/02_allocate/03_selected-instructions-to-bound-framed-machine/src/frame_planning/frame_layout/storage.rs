// Low-to-high frame area packing shared by target and scalar frame planners regardless of stack growth direction.

use super::{FramePreservationPlacement, TargetFrameLayoutError, align_up_frame};

/// An area under construction. Save offsets remain relative to their area
/// until we know which side of the locals the target requires.
#[derive(Debug, Clone, Copy)]
pub(super) struct FrameArea {
    pub bytes: u64,     // Current high-water byte extent from the area base.
    pub alignment: u64, // Running maximum alignment (always a power of two).
}

impl FrameArea {
    pub fn empty() -> Self {
        Self {
            bytes: 0,
            alignment: 1,
        }
    }

    pub fn reserve(&mut self, bytes: u64, alignment: u64) -> Result<u64, TargetFrameLayoutError> {
        if !alignment.is_power_of_two() {
            return Err(TargetFrameLayoutError::NonCanonicalLayout);
        }
        let offset = align_up_frame(self.bytes, alignment)?;
        self.bytes = offset
            .checked_add(bytes)
            .ok_or(TargetFrameLayoutError::GeometryOverflow)?;
        self.alignment = self.alignment.max(alignment);
        Ok(offset)
    }
}

pub(super) struct FrameStorage {
    pub used_bytes: u64, // Unaligned total extent before target residue/stack alignment.
    pub preservation_offset: u64, // Base offset added to every relative callee-save slot offset.
    pub link_offset: Option<u64>, // Offset of the saved link register or `(fp, ra)` record, when present.
}

/// Order the outgoing area, local and spill homes, callee saves, and optional
/// link word. The target owns the final stack residue and unwind protocol.
pub(super) fn place_storage<T>(
    outgoing_bytes: u64,
    placement: FramePreservationPlacement,
    saves: FrameArea,
    saved_link_bytes: Option<u64>,
    place_locals: impl FnOnce(&mut FrameArea) -> Result<T, TargetFrameLayoutError>,
) -> Result<(FrameStorage, T), TargetFrameLayoutError> {
    let mut area = FrameArea {
        bytes: outgoing_bytes,
        alignment: 1,
    };
    let place_preserved = |area: &mut FrameArea| -> Result<_, TargetFrameLayoutError> {
        // An empty area must not round up a lone narrow outgoing payload.
        let offset = if area.bytes == outgoing_bytes && saves.bytes == 0 {
            outgoing_bytes
        } else {
            area.reserve(saves.bytes, saves.alignment.max(8))?
        };
        let link = saved_link_bytes
            .map(|size| area.reserve(size, size))
            .transpose()?;
        Ok((offset, link))
    };
    let (locals, (preservation_offset, link_offset)) = match placement {
        FramePreservationPlacement::AboveLocals => {
            let locals = place_locals(&mut area)?;
            (locals, place_preserved(&mut area)?)
        }
        FramePreservationPlacement::BelowLocals => {
            let preserved = place_preserved(&mut area)?;
            (place_locals(&mut area)?, preserved)
        }
    };
    Ok((
        FrameStorage {
            used_bytes: area.bytes,
            preservation_offset,
            link_offset,
        },
        locals,
    ))
}
