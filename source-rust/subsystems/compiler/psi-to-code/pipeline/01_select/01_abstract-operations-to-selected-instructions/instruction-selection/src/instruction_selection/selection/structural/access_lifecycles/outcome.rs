// Emits branchless placement outcome decisions (range, alignment congruence, and supply compatibility) and writes typed rejection payloads.

use super::{
    Builder, ImageHome, LegalizedScalarInstruction, PlaceId, SelectedInstructionKind,
    VirtualRegisterId, fragmented_scalar,
};
use crate::instruction_selection::SelectedInstructionError;

pub(crate) fn write_word(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    home: ImageHome,
    byte_offset: u32,
    width: u32,
    value: VirtualRegisterId,
) -> Result<(), SelectedInstructionError> {
    super::ScalarImageCodec::Bytes { byte_offset, width }.write(builder, row, home, value)
}

pub(crate) struct PlacementDecision {
    pub(crate) ready: VirtualRegisterId, // 1 if range, alignment congruence, and supply all hold; 0 otherwise.
    pub(crate) outcome_tag: VirtualRegisterId, // 0 for Ready, 1 for Rejected (`1 ^ ready`).
    pub(crate) failure_tag: VirtualRegisterId, // 0 = OutOfRange, 1 = Misaligned, 2 = IncompatibleSupply (meaningful when `ready == 0`).
    pub(crate) copy_length: VirtualRegisterId, // `image_length` when ready, 0 when rejected so `CopyBytes` is a no-op on failure.
}

pub(crate) fn decide(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    owner: PlaceId,
    base: VirtualRegisterId,
    available: VirtualRegisterId,
    image_length: u64,
    modulus: VirtualRegisterId,
    residue: VirtualRegisterId,
    supply_compatible: VirtualRegisterId,
) -> Result<PlacementDecision, SelectedInstructionError> {
    macro_rules! binary {
        ($kind:expr => $left:expr => $right:expr) => {
            fragmented_scalar::binary(builder, row, owner, $kind, $left, $right)
        };
    }
    macro_rules! cmp {
        ($left:expr => $right:expr => $kind:ident) => {
            compare(
                builder,
                row,
                owner,
                $left,
                $right,
                SelectedInstructionKind::$kind,
            )
        };
    }

    let required = fragmented_scalar::constant(builder, row, owner, image_length)?;
    let range = cmp!(required => available => MaterializeBooleanU64LessOrEqual)?;
    let one = fragmented_scalar::constant(builder, row, owner, 1)?;
    let zero = fragmented_scalar::constant(builder, row, owner, 0)?;
    let modulus_mask = binary!(SelectedInstructionKind::WrappingSubtractI64 => modulus => one)?;
    let present = cmp!(one => modulus => MaterializeBooleanU64LessOrEqual)?;
    let low_bits = binary!(SelectedInstructionKind::BitwiseAndI64 => modulus => modulus_mask)?;
    let power_of_two = cmp!(low_bits => zero => MaterializeBooleanEqual)?;
    let bounded_residue = cmp!(residue => modulus_mask => MaterializeBooleanU64LessOrEqual)?;
    let valid_modulus = binary!(SelectedInstructionKind::BitwiseAndI64 => present => power_of_two)?;
    let valid_congruence = fragmented_scalar::binary(
        builder,
        row,
        owner,
        SelectedInstructionKind::BitwiseAndI64,
        valid_modulus,
        bounded_residue,
    )?;
    let actual_residue = binary!(SelectedInstructionKind::BitwiseAndI64 => base => modulus_mask)?;
    let aligned = cmp!(actual_residue => residue => MaterializeBooleanEqual)?;
    let supplied = cmp!(supply_compatible => one => MaterializeBooleanEqual)?;
    let supplied = binary!(SelectedInstructionKind::BitwiseAndI64 => supplied => valid_congruence)?;
    let range_and_supply = binary!(SelectedInstructionKind::BitwiseAndI64 => range => supplied)?;
    let ready = binary!(SelectedInstructionKind::BitwiseAndI64 => range_and_supply => aligned)?;
    let outcome_tag = binary!(SelectedInstructionKind::BitwiseXorI64 => one => ready)?;
    // Encode failure priority branchlessly: `range == 0` -> 0 (OutOfRange);
    // `range == 1 && supplied == 0` -> 2 (IncompatibleSupply);
    // `range == 1 && supplied == 1` -> 1 (Misaligned, when `ready == 0`).
    let two = fragmented_scalar::constant(builder, row, owner, 2)?;
    let supply_failure = binary!(SelectedInstructionKind::WrappingSubtractI64 => two => supplied)?;
    let failure_tag = fragmented_scalar::binary(
        builder,
        row,
        owner,
        SelectedInstructionKind::WrappingMultiplyI64,
        range,
        supply_failure,
    )?;
    let copy_length = binary!(SelectedInstructionKind::WrappingMultiplyI64 => required => ready)?;
    Ok(PlacementDecision {
        ready,
        outcome_tag,
        failure_tag,
        copy_length,
    })
}

pub(crate) fn compare(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    owner: PlaceId,
    left: VirtualRegisterId,
    right: VirtualRegisterId,
    result_kind: SelectedInstructionKind,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let output = crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register(
        builder, owner, 0,
    )?;
    builder.emit(
        SelectedInstructionKind::CompareI64,
        builder.constraints.keys.compare_i64,
        &[left, right],
        crate::instruction_selection::selection::construction::scalar_graph::structural::provenance(
            row,
        ),
    )?;
    builder.emit(
        result_kind,
        builder.constraints.keys.materialize_boolean,
        &[output],
        crate::instruction_selection::selection::construction::scalar_graph::structural::provenance(
            row,
        ),
    )?;
    Ok(output)
}

pub(crate) fn write_failure(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    home: ImageHome,
    layout: &super::result_layout::ResultLayout,
    decision: &PlacementDecision,
    range: [VirtualRegisterId; 2],
    alignment: [VirtualRegisterId; 2],
) -> Result<(), SelectedInstructionError> {
    write_word(
        builder,
        row,
        home,
        layout.failure_tag,
        4,
        decision.failure_tag,
    )?;
    for (ordinal, coordinates, words) in
        [(0, layout.range, range), (1, layout.alignment, alignment)]
    {
        let ordinal = fragmented_scalar::constant(builder, row, home.place, ordinal)?;
        let selected = compare(
            builder,
            row,
            home.place,
            decision.failure_tag,
            ordinal,
            SelectedInstructionKind::MaterializeBooleanEqual,
        )?;
        crate::instruction_selection::selection::construction::scalar_graph::operation_control::when_nonzero(
            builder,
            row,
            selected,
            |builder| {
                for (coordinate, word) in coordinates.into_iter().zip(words) {
                    write_word(builder, row, home, coordinate, 8, word)?;
                }
                Ok(())
            },
        )?;
    }
    Ok(())
}
