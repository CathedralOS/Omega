// Look up the owned storage home for a block's structural parameter when lowering stores into an owned block arrival.

use crate::target_lowering::dense_id_map::DenseIdMap;
use semantic_vocabulary::{BlockId, PlaceId};
use terminal_psi::{StructuralAccess, StructuralParameterDeclaration};

pub(crate) fn block_home<'homes>(
    homes: &'homes DenseIdMap<
        PlaceId,
        crate::target_lowering::control_flow::LiveStructuralHome<'homes>,
    >,
    block: BlockId,
    parameter: &StructuralParameterDeclaration,
) -> Option<&'homes crate::target_lowering::control_flow::LiveStructuralHome<'homes>> {
    let home = homes.get(&parameter.place)?;
    (parameter.access == StructuralAccess::Owned
        && matches!(&home.origin,
        crate::target_lowering::control_flow::LiveStructuralHomeOrigin::BlockParameter { block: owner, declaration }
            if *owner == block && *declaration == parameter))
    .then_some(home)
}
