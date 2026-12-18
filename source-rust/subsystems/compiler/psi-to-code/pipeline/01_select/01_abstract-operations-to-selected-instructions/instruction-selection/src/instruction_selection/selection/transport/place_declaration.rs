// Queries legalized structural place declarations and block-parameter arrival
// sites for transport planning.

use legalized_operations::LegalizedStructuralContract;
use semantic_vocabulary::{BlockId, OperationId, PlaceId, StructuralPlaceKind, StructuralTypeId};
use terminal_psi::StructuralParameterDeclaration;

pub(crate) fn declares_operation_result(
    contract: &LegalizedStructuralContract,
    place: PlaceId,
    producer: OperationId,
    structural_type: StructuralTypeId,
) -> bool {
    contract
        .structural_place(place)
        .and_then(|declaration| declaration.kind.as_operation_result())
        == Some((producer, structural_type))
}

pub(crate) fn declares_block_parameter(
    contract: &LegalizedStructuralContract,
    place: PlaceId,
    block: BlockId,
    position: u32,
) -> bool {
    contract.structural_place(place).is_some_and(|declaration| {
        declaration.kind == StructuralPlaceKind::BlockParameter { block, position }
    })
}

pub(crate) fn arrivals<'a>(
    source: &'a crate::instruction_selection::native_geometry::NativeFunction<'a>,
    place: PlaceId,
) -> impl Iterator<Item = (BlockId, &'a StructuralParameterDeclaration)> + 'a {
    source.blocks.iter().flat_map(move |block| {
        block
            .structural_parameters
            .iter()
            .filter(move |parameter| parameter.place == place)
            .map(move |parameter| (block.id, parameter))
    })
}
