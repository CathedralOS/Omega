// Computes extended stack-slot shapes for `EstablishActivationClaim` places by
// appending an 8-byte-aligned bounded backing region to the ordinary layout.

use calling_conventions::ValueShape;
use legalized_operations::LegalizedScalarInstructionKind as K;
use selected_instructions::LocalStorageSlotId;

pub(crate) fn footprint(ordinary: ValueShape, bound: u64) -> Option<ValueShape> {
    // Round the ordinary payload up to 8 bytes, then reserve the 8-byte length
    // header and `bound` backing bytes at >= 8-byte alignment.
    let offset = ordinary.byte_size.checked_add(7)? & !7;
    Some(ValueShape {
        byte_size: offset
            .checked_add(8)?
            .checked_add(u32::try_from(bound).ok()?)?,
        alignment: ordinary.alignment.max(8),
        ..ordinary
    })
}

pub(crate) fn local_shape(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    slot: LocalStorageSlotId,
    ordinary: ValueShape,
) -> Option<ValueShape> {
    let LocalStorageSlotId::Structural { operation, place } = slot else {
        return Some(ordinary);
    };
    let mut producers = source
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter())
        .filter(|row| row.operation == operation);
    let row = producers.next()?;
    if producers.next().is_some() {
        return None;
    }
    let Some(K::EstablishActivationClaim {
        result,
        bound,
        backing_type,
        layout,
        ..
    }) = row.structural()
    else {
        return Some(ordinary);
    };
    if result.place != place || layout.shape != ordinary {
        return None;
    }
    let types = source.geometry();
    let backing = types.declaration(*backing_type).ok()?;
    if backing.owns_linear_claim
        || backing.descriptor_cleanup
        || !backing.no_code_affine_cleanup
        || backing.shape
            != terminal_psi::StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity: *bound },
            )
    {
        return None;
    }
    footprint(ordinary, *bound)
}
