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

/// Zero-allocation stack view over a `SelectedTerminator`'s direct successors
/// (always 0, 1, or 2), replacing heap-allocating `terminator_successors`.
#[derive(Clone, Copy)]
pub(crate) struct TerminatorSuccessors<'a> {
    items: [Option<&'a selected_instructions::SelectedSuccessor>; 2],
    len: usize,
}

impl<'a> TerminatorSuccessors<'a> {
    #[inline]
    pub(crate) fn from_terminator(
        terminator: &'a selected_instructions::SelectedTerminator,
    ) -> Self {
        use selected_instructions::SelectedTerminator;
        match terminator {
            SelectedTerminator::Jump { successor, .. } => Self {
                items: [Some(successor), None],
                len: 1,
            },
            SelectedTerminator::ConditionalBranch {
                when_nonzero,
                when_zero,
                ..
            } => Self {
                items: [Some(when_nonzero), Some(when_zero)],
                len: 2,
            },
            SelectedTerminator::ConditionalBranchZero {
                when_zero,
                when_nonzero,
                ..
            } => Self {
                items: [Some(when_zero), Some(when_nonzero)],
                len: 2,
            },
            SelectedTerminator::ConditionalBranchU64LessThan {
                when_less,
                when_not_less,
                ..
            }
            | SelectedTerminator::ConditionalBranchI64LessThan {
                when_less,
                when_not_less,
                ..
            } => Self {
                items: [Some(when_less), Some(when_not_less)],
                len: 2,
            },
            SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                when_not_less,
                when_less,
                ..
            }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                when_not_less,
                when_less,
                ..
            } => Self {
                items: [Some(when_not_less), Some(when_less)],
                len: 2,
            },
            SelectedTerminator::ConditionalBranchU64LessOrEqual {
                when_less_or_equal,
                when_greater,
                ..
            } => Self {
                items: [Some(when_less_or_equal), Some(when_greater)],
                len: 2,
            },
            SelectedTerminator::ConditionalBranchU64GreaterThan {
                when_greater,
                when_less_or_equal,
                ..
            } => Self {
                items: [Some(when_greater), Some(when_less_or_equal)],
                len: 2,
            },
            SelectedTerminator::EliminateEmpty { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::Return { .. }
            | SelectedTerminator::TailCall { .. }
            | SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::HostedExitProcess { .. } => Self {
                items: [None, None],
                len: 0,
            },
        }
    }

    #[inline]
    pub(crate) fn empty() -> Self {
        Self {
            items: [None, None],
            len: 0,
        }
    }

    #[inline]
    pub(crate) fn get(self, index: usize) -> Option<&'a selected_instructions::SelectedSuccessor> {
        if index < self.len {
            self.items[index]
        } else {
            None
        }
    }

    #[inline]
    pub(crate) fn iter(self) -> TerminatorSuccessorsIter<'a> {
        TerminatorSuccessorsIter {
            items: self.items,
            len: self.len,
            pos: 0,
        }
    }
}

impl<'a> IntoIterator for TerminatorSuccessors<'a> {
    type Item = &'a selected_instructions::SelectedSuccessor;
    type IntoIter = TerminatorSuccessorsIter<'a>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'a> IntoIterator for &TerminatorSuccessors<'a> {
    type Item = &'a selected_instructions::SelectedSuccessor;
    type IntoIter = TerminatorSuccessorsIter<'a>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

pub(crate) struct TerminatorSuccessorsIter<'a> {
    items: [Option<&'a selected_instructions::SelectedSuccessor>; 2],
    len: usize,
    pos: usize,
}

impl<'a> Iterator for TerminatorSuccessorsIter<'a> {
    type Item = &'a selected_instructions::SelectedSuccessor;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.pos < self.len {
            let item = self.items[self.pos];
            self.pos += 1;
            item
        } else {
            None
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.len.saturating_sub(self.pos);
        (remaining, Some(remaining))
    }
}

impl<'a> ExactSizeIterator for TerminatorSuccessorsIter<'a> {}
