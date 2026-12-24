// Resolves function and non-entry block structural parameter declarations and
// validates which arrival parameters may act as store destinations.

use semantic_vocabulary::{PlaceId, StructuralPlaceKind};
use terminal_psi::{StructuralAccess, StructuralParameterDeclaration};

pub(crate) fn store_destination(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    expected: &StructuralParameterDeclaration,
) -> bool {
    let Some(signature) = source.structural.as_ref() else {
        return false;
    };
    if !matches!(
        expected.access,
        StructuralAccess::Owned | terminal_psi::exclusive_borrow_pair_pattern!()
    ) {
        return false;
    }
    if parameter(source, expected.place) != Some(expected) {
        return false;
    }
    let Some(kind) = signature
        .structural_place(expected.place)
        .map(|row| row.kind)
    else {
        return true;
    };
    match kind {
        StructuralPlaceKind::BlockParameter { block, .. } => match expected.access {
            StructuralAccess::Owned => {
                crate::instruction_selection::selection::owned_block_home_input::store_destination(
                    source, block, expected,
                )
            }
            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow => true,
            _ => false,
        },
        StructuralPlaceKind::Parameter { .. }
        | StructuralPlaceKind::Result
        | StructuralPlaceKind::OperationResult { .. }
        | StructuralPlaceKind::ByteSequenceLiteral { .. }
        | StructuralPlaceKind::ProviderAttachment { .. }
        | StructuralPlaceKind::TrivialAffineLocal { .. } => true,
    }
}

pub(crate) fn parameter<'input>(
    source: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    place: PlaceId,
) -> Option<&'input StructuralParameterDeclaration> {
    let signature = source.structural.as_ref()?;
    if let Some((places_unique, parameters_unique)) =
        crate::instruction_selection::selection::place_declaration::active_place_uniqueness(source)
        && places_unique
        && parameters_unique
    {
        let declaration = signature.structural_place(place)?;
        return match declaration.kind {
            StructuralPlaceKind::Parameter { position } => {
                let row = signature.parameters.get(position as usize)?;
                (row.semantic.place == place && row.semantic.position == position)
                    .then_some(&row.semantic)
            }
            StructuralPlaceKind::BlockParameter { block, position } => {
                if block == source.entry_block {
                    return None;
                }
                let row = source
                    .block(block)?
                    .structural_parameters
                    .get(position as usize)?;
                (row.place == place && row.position == position).then_some(row)
            }
            StructuralPlaceKind::Result
            | StructuralPlaceKind::OperationResult { .. }
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => None,
        };
    }
    let mut places = signature
        .structural_places
        .iter()
        .filter(|row| row.id == place);
    let declaration = places.next()?;
    if places.next().is_some() {
        return None;
    }
    let mut parameters = source.structural_parameters_for_place(place);
    let (_, parameter) = parameters.next()?;
    if parameters.next().is_some() {
        return None;
    }
    // Require a unique `structural_places` entry whose `Parameter` or non-entry
    // `BlockParameter` position matches the declared parameter slot.
    let matches = match declaration.kind {
        StructuralPlaceKind::Parameter { position } => {
            position == parameter.position
                && signature
                    .parameters
                    .get(position as usize)
                    .is_some_and(|row| row.semantic == *parameter)
        }
        StructuralPlaceKind::BlockParameter { block, position } => {
            block != source.entry_block
                && position == parameter.position
                && source
                    .block(block)
                    .and_then(|row| row.structural_parameters.get(position as usize))
                    == Some(parameter)
        }
        StructuralPlaceKind::Result
        | StructuralPlaceKind::OperationResult { .. }
        | StructuralPlaceKind::ByteSequenceLiteral { .. }
        | StructuralPlaceKind::ProviderAttachment { .. }
        | StructuralPlaceKind::TrivialAffineLocal { .. } => false,
    };
    matches.then_some(parameter)
}
