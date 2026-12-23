// Look up the owned storage home for a block's structural parameter when lowering stores into an owned block arrival.

use crate::target_lowering::dense_id_map::DenseIdMap;
use semantic_vocabulary::{BlockId, PlaceId};
use target_operations::{TargetStructuralHomeOrigin, TargetStructuralHomeRequirement};
use terminal_psi::{StructuralAccess, StructuralParameterDeclaration};

pub(crate) fn block_home<'homes>(
    homes: &'homes DenseIdMap<PlaceId, std::sync::Arc<TargetStructuralHomeRequirement>>,
    block: BlockId,
    parameter: &StructuralParameterDeclaration,
) -> Option<&'homes TargetStructuralHomeRequirement> {
    let home = homes.get(&parameter.place)?;
    (parameter.access == StructuralAccess::Owned
        && matches!(&home.origin,
        TargetStructuralHomeOrigin::BlockParameter { block: owner, declaration }
            if *owner == block && declaration == parameter))
    .then_some(home)
}
