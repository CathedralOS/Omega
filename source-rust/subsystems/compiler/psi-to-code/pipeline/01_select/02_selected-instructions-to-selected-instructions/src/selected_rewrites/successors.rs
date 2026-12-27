//! Inline CFG edges in the same order as the selected representation.
//! Edge ordinals identify bindings, so mutable and shared walks must agree.
use selected_instructions::{SelectedSuccessor, SelectedTerminator};

pub(super) enum Successors<Edge> {
    None,
    One([Edge; 1]),
    Two([Edge; 2]),
}

impl<Edge> std::ops::Deref for Successors<Edge> {
    type Target = [Edge];
    fn deref(&self) -> &[Edge] {
        match self {
            Self::None => &[],
            Self::One(edges) => edges,
            Self::Two(edges) => edges,
        }
    }
}

impl<Edge> std::ops::DerefMut for Successors<Edge> {
    fn deref_mut(&mut self) -> &mut [Edge] {
        match self {
            Self::None => &mut [],
            Self::One(edges) => edges,
            Self::Two(edges) => edges,
        }
    }
}

impl<Edge> IntoIterator for Successors<Edge> {
    type Item = Edge;
    type IntoIter = std::iter::Flatten<std::array::IntoIter<Option<Edge>, 2>>;
    fn into_iter(self) -> Self::IntoIter {
        self.into_options().into_iter().flatten()
    }
}

impl<Edge> Successors<Edge> {
    fn into_options(self) -> [Option<Edge>; 2] {
        match self {
            Self::None => [None, None],
            Self::One([edge]) => [Some(edge), None],
            Self::Two(edges) => edges.map(Some),
        }
    }
}

macro_rules! successors {
    ($terminator:expr) => {
        match $terminator {
            SelectedTerminator::EliminateEmpty { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::HostedExitProcess { .. }
            | SelectedTerminator::Return { .. }
            | SelectedTerminator::TailCall { .. } => Successors::None,
            SelectedTerminator::Jump { successor, .. } => Successors::One([successor]),
            SelectedTerminator::ConditionalBranch {
                when_nonzero,
                when_zero,
                ..
            } => Successors::Two([when_nonzero, when_zero]),
            SelectedTerminator::ConditionalBranchZero {
                when_zero,
                when_nonzero,
                ..
            } => Successors::Two([when_zero, when_nonzero]),
            SelectedTerminator::ConditionalBranchU64LessThan {
                when_less,
                when_not_less,
                ..
            }
            | SelectedTerminator::ConditionalBranchI64LessThan {
                when_less,
                when_not_less,
                ..
            } => Successors::Two([when_less, when_not_less]),
            SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                when_not_less,
                when_less,
                ..
            }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                when_not_less,
                when_less,
                ..
            } => Successors::Two([when_not_less, when_less]),
            SelectedTerminator::ConditionalBranchU64LessOrEqual {
                when_less_or_equal,
                when_greater,
                ..
            } => Successors::Two([when_less_or_equal, when_greater]),
            SelectedTerminator::ConditionalBranchU64GreaterThan {
                when_greater,
                when_less_or_equal,
                ..
            } => Successors::Two([when_greater, when_less_or_equal]),
        }
    };
}

pub(super) fn terminator_successors(
    terminator: &SelectedTerminator,
) -> Successors<&SelectedSuccessor> {
    successors!(terminator)
}

pub(super) fn terminator_successors_mut(
    terminator: &mut SelectedTerminator,
) -> Successors<&mut SelectedSuccessor> {
    successors!(terminator)
}

pub(super) fn terminator_successor_blocks(
    terminator: &SelectedTerminator,
) -> [Option<selected_instructions::SelectedBlockId>; 2] {
    terminator_successors(terminator)
        .into_options()
        .map(|edge| edge.map(|successor| successor.block))
}
