// Pointer-sized custody homes for checked activation declarations; moving
// execution custody copies an address, never the stack behind it.

use semantic_vocabulary::StructuralTypeId;
use target::NativeTarget;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExecutionOwnerHome {
    ty: StructuralTypeId,
    bytes: u32,     // Target pointer width; nonzero and a multiple of `alignment`.
    alignment: u16, // Target pointer alignment; guaranteed power of two.
}

impl ExecutionOwnerHome {
    pub const fn for_target(ty: StructuralTypeId, target: NativeTarget) -> Option<Self> {
        if target.pointer_size > u32::MAX as usize || target.pointer_alignment > u16::MAX as usize {
            return None;
        }
        let bytes = target.pointer_size as u32;
        let alignment = target.pointer_alignment as u16;
        if bytes != 0 && alignment.is_power_of_two() && bytes.is_multiple_of(alignment as u32) {
            Some(Self {
                ty,
                bytes,
                alignment,
            })
        } else {
            None
        }
    }

    pub const fn ty(self) -> StructuralTypeId {
        self.ty
    }
    pub const fn bytes(self) -> u32 {
        self.bytes
    }
    pub const fn alignment(self) -> u16 {
        self.alignment
    }
}
