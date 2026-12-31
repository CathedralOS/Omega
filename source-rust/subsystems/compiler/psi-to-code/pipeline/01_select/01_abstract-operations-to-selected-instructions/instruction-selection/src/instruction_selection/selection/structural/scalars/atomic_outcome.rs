// Lowers the structural outcome sum of a single-attempt atomic operation (`AtomicAccess`),
// normalizing the observed carrier and storing both payload and discriminant tag.

use super::super::{
    Builder, LegalizedScalarInstructionKind, SelectedInstructionKind, SelectedMemoryAccessRole,
    VirtualRegisterId, invalid, memory, provenance, transport_register,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;

pub(crate) fn establish(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
    observed: VirtualRegisterId,
    tag: VirtualRegisterId,
    scalar: semantic_vocabulary::ClosedScalarType,
) -> Result<(), SelectedInstructionError> {
    let LegalizedScalarInstructionKind::AtomicAccess {
        outcome: Some((result, layout)),
        event,
        ..
    } = row.payload()
    else {
        return Err(invalid());
    };
    let custody = event.single_attempt_custody().ok_or_else(invalid)?;
    let integer = match scalar {
        semantic_vocabulary::ClosedScalarType::Integer(integer) => integer,
        semantic_vocabulary::ClosedScalarType::BooleanBits(_) => {
            semantic_vocabulary::ClosedIntegerType::new(
                semantic_vocabulary::IntegerSign::Unsigned,
                8,
            )
            .map_err(|_| invalid())?
        }
        semantic_vocabulary::ClosedScalarType::UnsizedBoolean
        | semantic_vocabulary::ClosedScalarType::IeeeFloat(_)
        | semantic_vocabulary::ClosedScalarType::Callable(_) => return Err(invalid()),
    };
    source.structural.as_ref().ok_or_else(invalid)?;
    let declaration = source
        .geometry()
        .declaration(result.structural_type)
        .map_err(|_| invalid())?;
    if target_vocabulary::conventional_atomic_once_layout_closed(declaration, integer, custody)
        .as_ref()
        != Some(layout)
    {
        return Err(invalid());
    }
    let normalization =
        crate::instruction_selection::selection::scalar_call_abi::integer_carrier_normalization(
            scalar,
        );
    let prior = if normalization == SelectedInstructionKind::CopyI64 {
        observed
    } else {
        let normalized = transport_register(builder, result.place, 0)?;
        builder.emit(
            normalization,
            crate::instruction_selection::selection::scalar_call_abi::normalization_constraint(
                normalization,
                builder.constraints,
            ),
            &[observed, normalized],
            provenance(row),
        )?;
        normalized
    };
    let value = match custody.observation {
        language_core::atomic::AtomicCompareExchangeObservationAxis::Observing => prior,
        language_core::atomic::AtomicCompareExchangeObservationAxis::NonObserving => {
            let terminal_psi::AtomicAccessEvent::CompareExchangeOnce { replacement, .. } = event
            else {
                return Err(invalid());
            };
            let (_, proposed, _, proposed_type) =
                builder.resolve(*replacement).ok_or_else(invalid)?;
            if proposed_type != scalar {
                return Err(invalid());
            }
            let one = super::super::fragmented_scalar::constant(builder, row, result.place, 1)?;
            let zero = super::super::fragmented_scalar::constant(builder, row, result.place, 0)?;
            builder.emit(
                SelectedInstructionKind::CompareI64,
                builder.constraints.compare_i64,
                &[tag, one],
                provenance(row),
            )?;
            let committed = transport_register(builder, result.place, 0)?;
            builder.emit(
                SelectedInstructionKind::MaterializeBooleanEqual,
                builder.constraints.materialize_boolean,
                &[committed],
                provenance(row),
            )?;
            // Branchless select: `committed` is 1 when `tag == 1` (selecting `prior`) and 0
            // otherwise (selecting `proposed`), so `0 - committed` yields `!0` or `0`.
            let mask = super::super::fragmented_scalar::binary(
                builder,
                row,
                result.place,
                SelectedInstructionKind::WrappingSubtractI64,
                zero,
                committed,
            )?;
            let difference = super::super::fragmented_scalar::binary(
                builder,
                row,
                result.place,
                SelectedInstructionKind::BitwiseXorI64,
                prior,
                proposed,
            )?;
            let selected = super::super::fragmented_scalar::binary(
                builder,
                row,
                result.place,
                SelectedInstructionKind::BitwiseAndI64,
                difference,
                mask,
            )?;
            super::super::fragmented_scalar::binary(
                builder,
                row,
                result.place,
                SelectedInstructionKind::BitwiseXorI64,
                proposed,
                selected,
            )?
        }
    };
    let pointer =
        super::super::record::initialize_storage(row, builder, result.place, layout.shape)?;
    let payload = &layout.cases[0].fields[0];
    if layout.cases[2].fields != layout.cases[0].fields
        || (custody.observation
            == language_core::atomic::AtomicCompareExchangeObservationAxis::NonObserving
            && layout.cases[1].fields != layout.cases[0].fields)
    {
        return Err(invalid());
    }
    memory(
        builder,
        row,
        result.place,
        payload.byte_offset,
        payload.shape.byte_size,
        SelectedMemoryAccessRole::WritePlace,
    )?;
    builder.emit_store(
        payload.byte_offset,
        payload.shape.byte_size as u8,
        pointer,
        value,
        provenance(row),
    )?;
    memory(
        builder,
        row,
        result.place,
        layout.tag_byte_offset,
        layout.tag_shape.byte_size,
        SelectedMemoryAccessRole::WritePlace,
    )?;
    builder.emit_store(
        layout.tag_byte_offset,
        layout.tag_shape.byte_size as u8,
        pointer,
        tag,
        provenance(row),
    )?;
    builder.transport.pointers.push((result.place, pointer));
    Ok(())
}
