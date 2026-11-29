//! An inferred guarantee is tied to every normal exit and the value it returns.
use semantic_vocabulary::{EdgeId, MachineId, ObligationId, PlaceId, ValueId};

/// The value named by a normal exit in a checked private call summary.
#[doc(hidden)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InvocationReturnValue {
    Unit,
    Scalar(ValueId),
    Structural(PlaceId),
}

impl InvocationReturnValue {
    pub fn at(terminator: &crate::Terminator) -> Option<(EdgeId, Self)> {
        match *terminator {
            crate::Terminator::ReturnUnit { edge, .. } => Some((edge, Self::Unit)),
            crate::Terminator::Return { edge, value, .. } => Some((edge, Self::Scalar(value))),
            crate::Terminator::ReturnStructural { edge, source, .. } => {
                Some((edge, Self::Structural(source)))
            }
            _ => None,
        }
    }

    pub fn scalar(self) -> Option<ValueId> {
        match self {
            Self::Scalar(value) => Some(value),
            Self::Unit | Self::Structural(_) => None,
        }
    }
}

#[doc(hidden)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvocationPrivateResult {
    pub machine: MachineId,
    pub ordinal: u32,
    pub clause: crate::ContractClause,
    pub returns: Vec<(EdgeId, InvocationReturnValue, ObligationId)>,
}

impl InvocationPrivateResult {
    pub(super) fn matches(&self, machine: &crate::TerminalMachine, ordinal: usize) -> bool {
        machine.ensures.get(ordinal) == Some(&self.clause)
            && !self.returns.is_empty()
            && machine
                .blocks
                .iter()
                .filter_map(|block| InvocationReturnValue::at(&block.terminator))
                .eq(self.returns.iter().map(|&(edge, value, _)| (edge, value)))
    }
}
