use selected_instructions::{SelectedSuccessor, SelectedTerminator};

pub(super) fn successors(
    terminator: &SelectedTerminator,
) -> impl DoubleEndedIterator<Item = &SelectedSuccessor> {
    let successors = match terminator {
        SelectedTerminator::ConditionalBranch {
            when_nonzero,
            when_zero,
            ..
        } => [Some(when_nonzero), Some(when_zero)],
        SelectedTerminator::ConditionalBranchZero {
            when_zero,
            when_nonzero,
            ..
        } => [Some(when_zero), Some(when_nonzero)],
        selected_instructions::conditional_branch_less_pair_pattern!(
            when_less,
            when_not_less,
            ..
        ) => [Some(when_less), Some(when_not_less)],
        selected_instructions::conditional_branch_greater_or_equal_pair_pattern!(
            when_not_less,
            when_less,
            ..
        ) => [Some(when_not_less), Some(when_less)],
        SelectedTerminator::Jump { successor, .. } => [Some(successor), None],
        selected_instructions::terminator_no_successor_pattern!(..) => [None, None],
    };
    successors.into_iter().flatten()
}
