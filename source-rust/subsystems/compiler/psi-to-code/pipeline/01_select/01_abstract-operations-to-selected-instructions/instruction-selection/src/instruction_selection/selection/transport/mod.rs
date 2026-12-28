// We own the intra-function transport analyses and post-selection cleanup
// passes that sit around scalar and structural lowering. Before selection
// emits instructions, `block_order`, `value_transport`, `parameter_use`,
// `place_declaration`, and `foreign_scalar_backings` establish block order,
// live value demand, referent liveness, and backing homes. After selection,
// `shared_parameters`, `jump_contraction`, `shifted_alu_fusion`,
// `slp_vectorize`, and `view_descriptor_loads` collapse redundant stack-slot
// copies, contract jump chains and branches, fuse target patterns, pack
// contiguous scalar stores into 128-bit SIMD windows, and eliminate redundant
// view-descriptor reloads, local-slot loads/stores, and pure SSA expressions.
//
// Everything here stays strictly within one function's legalized or selected
// IR and preserves Stage 09 memory-access, boundary-settlement, and work
// provenance contracts. Cross-function ABI planning, register allocation, and
// machine encoding belong to downstream stages.

#[path = "block_order/block_order.rs"]
pub(crate) mod block_order;
pub(crate) mod foreign_scalar_backings;
#[path = "jump_contraction/jump_contraction.rs"]
pub(crate) mod jump_contraction;
pub(crate) mod parameter_use;
pub(crate) mod place_declaration;
#[path = "shared_parameters/shared_parameters.rs"]
pub(crate) mod shared_parameters;
pub(crate) mod shifted_alu_fusion;
pub(crate) mod slp_vectorize;
pub(crate) mod value_transport;
#[path = "view_descriptor_loads/view_descriptor_loads.rs"]
pub(crate) mod view_descriptor_loads;

use selected_instructions::control_flow::Successors;
use selected_instructions::{SelectedSuccessor, SelectedTerminator, terminator_successors};

/// Transport walks repeatedly inspect the same edges by value while a block is borrowed.
#[derive(Clone, Copy)]
pub(crate) struct TerminatorSuccessors<'a>(Successors<&'a SelectedSuccessor>);

impl<'a> TerminatorSuccessors<'a> {
    #[inline]
    pub(crate) fn from_terminator(terminator: &'a SelectedTerminator) -> Self {
        Self(terminator_successors(terminator))
    }

    #[inline]
    pub(crate) fn empty() -> Self {
        Self(Successors::None)
    }

    #[inline]
    pub(crate) fn get(self, index: usize) -> Option<&'a SelectedSuccessor> {
        self.0.get(index).copied()
    }

    #[inline]
    pub(crate) fn iter(self) -> <Self as IntoIterator>::IntoIter {
        self.into_iter()
    }
}

impl<'a> IntoIterator for TerminatorSuccessors<'a> {
    type Item = &'a SelectedSuccessor;
    type IntoIter = <Successors<Self::Item> as IntoIterator>::IntoIter;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<'a> IntoIterator for &TerminatorSuccessors<'a> {
    type Item = &'a SelectedSuccessor;
    type IntoIter = <TerminatorSuccessors<'a> as IntoIterator>::IntoIter;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
