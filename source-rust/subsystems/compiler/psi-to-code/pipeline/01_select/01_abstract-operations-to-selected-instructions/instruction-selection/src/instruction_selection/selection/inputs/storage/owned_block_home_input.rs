// Verifies that a non-entry owned structural block parameter is uniquely
// declared, not an address join, and eligible to serve as a store destination.

use crate::instruction_selection::selection::place_declaration::declares_block_parameter;

use semantic_vocabulary::BlockId;
use terminal_psi::StructuralParameterDeclaration;

pub(crate) fn store_destination(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    block: BlockId,
    expected: &StructuralParameterDeclaration,
) -> bool {
    if block == source.entry_block {
        return false;
    }
    let Some(signature) = source.structural.as_ref() else {
        return false;
    };
    let mut matching = source.blocks.iter().flat_map(|candidate| {
        candidate
            .structural_parameters
            .iter()
            .filter(|parameter| parameter.place == expected.place)
            .map(move |parameter| (candidate.id, parameter))
    });
    matching.next() == Some((block, expected))
        && matching.next().is_none()
        && crate::instruction_selection::selection::address_join_input::join(source, expected.place)
            .is_none()
        && crate::instruction_selection::selection::aggregate_result_input::block_parameter_shape(
            source, expected,
        )
        .is_some()
        && declares_block_parameter(signature, expected.place, block, expected.position)
}
