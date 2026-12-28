// Maps local storage slots back to structural place declarations and checks byte-extent
// overlap for memory accesses during selected-instruction rewrites.

use selected_instructions::{
    LocalStorageSlotId, SelectedFunction, SelectedMemoryAccess, SelectedMemoryAccessRole,
};
use semantic_vocabulary::{PlaceId, StructuralPlaceKind};
use terminal_psi::StructuralPlaceDeclaration;

pub(crate) fn structural_place_declarations(
    function: &SelectedFunction,
) -> &[StructuralPlaceDeclaration] {
    function
        .structural
        .as_ref()
        .map_or(&[], |contract| contract.structural_places.as_ref())
}

pub(crate) fn local_slot_is_place_storage(
    slot: LocalStorageSlotId,
    place: PlaceId,
    structural_places: &[StructuralPlaceDeclaration],
) -> bool {
    match slot {
        LocalStorageSlotId::StructuralParameter { place: slot_place }
        | LocalStorageSlotId::StructuralBlockParameter {
            place: slot_place, ..
        } => slot_place == place,
        LocalStorageSlotId::Structural {
            operation,
            place: slot_place,
        } => {
            if slot_place != place {
                return false;
            }
            let matches_declaration = |declaration: &StructuralPlaceDeclaration| {
                declaration.id == place
                    && matches!(
                        declaration.kind,
                        StructuralPlaceKind::OperationResult { producer, .. }
                            if producer == operation
                    )
            };
            // `PlaceId` is 1-based and normally stored in declaration order; probe directly
            // in O(1) before falling back to a linear scan for sparse or reordered tables.
            if let Some(index) = (place.get() as usize).checked_sub(1)
                && let Some(declaration) = structural_places.get(index)
                && declaration.id == place
            {
                return matches_declaration(declaration);
            }
            structural_places.iter().any(matches_declaration)
        }
        LocalStorageSlotId::Spill { .. }
        | LocalStorageSlotId::Boundary { .. }
        | LocalStorageSlotId::EdgeSnapshot { .. }
        | LocalStorageSlotId::StructuralCallArgument { .. }
        | LocalStorageSlotId::InvocationArgument { .. }
        | LocalStorageSlotId::InvocationResult { .. }
        | LocalStorageSlotId::BoundaryResult { .. }
        | LocalStorageSlotId::Inlined { .. }
        | LocalStorageSlotId::WideScalar { .. }
        | LocalStorageSlotId::WideScratch { .. } => false,
    }
}
// `dynamic_reach` means the queried range extends dynamically from `byte_offset` onward
// with no upper bound, so any access ending after `byte_offset` may alias it.
pub(crate) const fn extent_intersects(
    byte_offset: u32,
    byte_count: u32,
    dynamic_reach: bool,
    access: &SelectedMemoryAccess,
) -> bool {
    if dynamic_reach {
        return (byte_offset as u64) < (access.byte_offset as u64) + (access.byte_count as u64);
    }
    (access.byte_offset as u64) < (byte_offset as u64) + (byte_count as u64)
        && (byte_offset as u64) < (access.byte_offset as u64) + (access.byte_count as u64)
}

fn resolved_sequence_position<'a>(
    access: &SelectedMemoryAccess,
    constant: impl Fn(semantic_vocabulary::ValueId) -> Option<u64>,
    instruction_rows: impl Iterator<Item = &'a SelectedMemoryAccess>,
) -> Option<u64> {
    match access.role {
        SelectedMemoryAccessRole::ReadByteSequence { index, .. }
        | SelectedMemoryAccessRole::WriteByteSequence { index, .. } => {
            return constant(index)
                .and_then(|landed| u64::from(access.byte_offset).checked_add(landed));
        }
        SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::WriteIndexedStructural { .. } => {
            return instruction_rows
                .filter(|element| element.origin == access.origin && element.place == access.place)
                .filter_map(|element| match element.role {
                    SelectedMemoryAccessRole::ReadIndexedPrimitive { index, stride, .. }
                    | SelectedMemoryAccessRole::WriteIndexedPrimitive { index, stride, .. }
                    | SelectedMemoryAccessRole::WriteIndexedStructural { index, stride, .. } => {
                        Some((index, stride))
                    }
                    SelectedMemoryAccessRole::ReadReturnedView { .. }
                    | SelectedMemoryAccessRole::ReadByteSpan { .. }
                    | SelectedMemoryAccessRole::WriteByteSpan { .. }
                    | SelectedMemoryAccessRole::WriteByteSequence { .. }
                    | SelectedMemoryAccessRole::ReadByteSequence { .. }
                    | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
                    | SelectedMemoryAccessRole::ReadElementView { .. }
                    | SelectedMemoryAccessRole::WriteElementView { .. }
                    | SelectedMemoryAccessRole::ReadPlace
                    | SelectedMemoryAccessRole::WritePlace
                    | SelectedMemoryAccessRole::ReadBacking
                    | SelectedMemoryAccessRole::WriteBacking
                    | SelectedMemoryAccessRole::ReadBackingSpan
                    | SelectedMemoryAccessRole::WriteBackingSpan
                    | SelectedMemoryAccessRole::ReadLocal { .. }
                    | SelectedMemoryAccessRole::WriteLocal { .. }
                    | SelectedMemoryAccessRole::AddressLocal { .. }
                    | SelectedMemoryAccessRole::WriteOutgoing { .. }
                    | SelectedMemoryAccessRole::AddressOutgoing { .. } => None,
                })
                .try_fold(u64::from(access.byte_offset), |landed, (index, stride)| {
                    landed.checked_add(constant(index)?.checked_mul(u64::from(stride))?)
                });
        }
        SelectedMemoryAccessRole::ReadReturnedView { .. }
        | SelectedMemoryAccessRole::ReadByteSpan { .. }
        | SelectedMemoryAccessRole::WriteByteSpan { .. }
        | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
        | SelectedMemoryAccessRole::ReadElementView { .. }
        | SelectedMemoryAccessRole::WriteElementView { .. }
        | SelectedMemoryAccessRole::ReadPlace
        | SelectedMemoryAccessRole::WritePlace
        | SelectedMemoryAccessRole::ReadBacking
        | SelectedMemoryAccessRole::WriteBacking
        | SelectedMemoryAccessRole::ReadBackingSpan
        | SelectedMemoryAccessRole::WriteBackingSpan
        | SelectedMemoryAccessRole::ReadLocal { .. }
        | SelectedMemoryAccessRole::WriteLocal { .. }
        | SelectedMemoryAccessRole::AddressLocal { .. }
        | SelectedMemoryAccessRole::WriteOutgoing { .. }
        | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
    }
    None
}

pub(crate) fn extent_reached_by<'a>(
    byte_offset: u32,
    byte_count: u32,
    dynamic_reach: bool,
    access: &SelectedMemoryAccess,
    constant: impl Fn(semantic_vocabulary::ValueId) -> Option<u64>,
    instruction_rows: impl Iterator<Item = &'a SelectedMemoryAccess>,
) -> bool {
    if let Some(position) = resolved_sequence_position(access, constant, instruction_rows) {
        let start = u64::from(byte_offset);
        return if dynamic_reach {
            position >= start
        } else {
            position >= start && position < start + u64::from(byte_count)
        };
    }
    if dynamic_reach {
        return true;
    }
    u64::from(access.byte_offset) < u64::from(byte_offset) + u64::from(byte_count)
}
