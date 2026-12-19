// Maps an established primitive scalar local to its committed stack-frame byte offset after validating argument access, shape, and reference-view compatibility.

use super::super::PlanningSource;
use super::super::{Error, source};
use super::establishment::establishment;
use machine_code::StructuralSourceLocation;
use selected_instructions::{LocalStorageSlotId, SelectedFunction};
use semantic_vocabulary::{OperationId, ScalarType};
use terminal_psi::{
    StructuralAccess, StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
};

pub(in crate::internal_call_plans) fn location(
    source: &PlanningSource<'_>,
    selected: &SelectedFunction,
    argument: &target_vocabulary::TargetStructuralArgument,
    operation: OperationId,
) -> Result<StructuralSourceLocation, Error> {
    let invalid =
        || Error::Mismatch("primitive local producer, initialization or frame identity differs");
    let function = source::function_facts(source, selected.machine)?;
    let fact = function
        .primitive_local(argument.place)
        .ok_or_else(invalid)?;
    let result = &fact.result;
    let value = fact.initializer;
    let (producer_operation, size) = establishment(
        Some((fact.operation, result.clone(), value)),
        selected,
        argument.place,
    )
    .ok_or_else(invalid)?;
    let contract = selected.structural.as_ref().ok_or_else(invalid)?;
    if producer_operation != operation
        || !argument_matches_source(
            argument,
            result.structural_type,
            value.scalar_type,
            &contract.structural_types,
        )
        || argument.source_byte_offset != 0
        || !matches!(
            argument.access,
            StructuralAccess::SharedBorrow
                | StructuralAccess::MutableBorrow
                | StructuralAccess::WriteOnlyBorrow
        )
        || argument.shape
            != calling_conventions::ValueShape::borrowed_reference(
                u32::from(u16::from(size)),
                u16::from(size),
            )
        || argument.fixed_array_length.is_some()
        || argument.element_stride.is_some()
    {
        return Err(invalid());
    }
    let frame = source::frame(source, selected.machine)?.ok_or_else(invalid)?;
    let slot = LocalStorageSlotId::Structural {
        operation,
        place: argument.place,
    };
    if frame.red_zone_resident_bytes != 0 {
        return Err(invalid());
    }
    frame_location(
        &frame.local_storage_slots,
        frame.frame_size_bytes,
        slot,
        size,
    )
}

pub(super) fn frame_location(
    homes: &[machine_code::LocalStorageFrameSlot],
    frame_size_bytes: u64,
    slot: LocalStorageSlotId,
    size: u8,
) -> Result<StructuralSourceLocation, Error> {
    let invalid = || Error::Mismatch("primitive local frame identity or extent differs");
    let mut slots = homes.iter().filter(|row| row.id == slot);
    let home = slots.next().ok_or_else(invalid)?;
    if slots.next().is_some()
        || home.size_bytes != u32::from(size)
        || home.alignment_bytes != u16::from(size)
        || !home.frame_offset_bytes.is_multiple_of(u64::from(size))
        || home
            .frame_offset_bytes
            .checked_add(u64::from(size))
            .is_none_or(|end| end > frame_size_bytes)
    {
        return Err(invalid());
    }
    Ok(StructuralSourceLocation::Stack {
        byte_offset: u32::try_from(home.frame_offset_bytes).map_err(|_| Error::Overflow)?,
    })
}

pub(super) fn argument_matches_source(
    argument: &target_vocabulary::TargetStructuralArgument,
    source_type: semantic_vocabulary::StructuralTypeId,
    source_scalar: ScalarType,
    types: &[StructuralTypeDeclaration],
) -> bool {
    let scalar = |identity| {
        let mut declarations = types.iter().filter(|row| row.id == identity);
        let declaration = declarations.next()?;
        if declarations.next().is_some() {
            return None;
        }
        match declaration.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) => Some(scalar),
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => None,
        }
    };
    if argument.root_structural_type != source_type || scalar(source_type) != Some(source_scalar) {
        return false;
    }
    // A non-empty path is only admitted when it ends in `Referent`, allowing
    // `scalar_reference_view_admits` to check any view conversion on the referent.
    if !argument.path.is_empty() && argument.path.last() != Some(&StructuralPathSegment::Referent) {
        return false;
    }
    if argument.structural_type == source_type {
        return true;
    }
    argument.path.last() == Some(&StructuralPathSegment::Referent)
        && scalar(argument.structural_type).is_some_and(|target| {
            terminal_semantics::scalar_reference_view_admits(argument.access, source_scalar, target)
        })
}
