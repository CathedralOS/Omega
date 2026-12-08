//! Checked relative-branch records carried with placed body evidence.
use crate::placed_body::issuer::PlacementIssuer;
use selected_instructions::{SelectedBlockId, SelectedInstructionId};
use semantic_vocabulary::MachineId;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RelativeBranchError {
    MissingFunction(MachineId),
    SourceShapeMismatch(MachineId),
    MissingTargetBlock(SelectedBlockId),
    BranchFallthroughMismatch(SelectedInstructionId),
    BranchEffectsMismatch(SelectedInstructionId),
    BranchBytes(SelectedInstructionId),
    OffsetOverflow,
    ArtifactMismatch,
}

impl std::fmt::Display for RelativeBranchError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "function-fragment frame application failed: {self:?}")
    }
}

impl std::error::Error for RelativeBranchError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedBranchSpan {
    pub instruction: SelectedInstructionId,
    pub offset: usize,
    pub checked_bytes: std::ops::Range<usize>,
}

/// Instruction identities and exact bytes proven to branch within this function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedFunctionBranches {
    function_length: usize,
    rows: Vec<CheckedBranchSpan>,
    bytes: Vec<u8>,
}

impl CheckedFunctionBranches {
    pub fn from_placement(
        _issuer: PlacementIssuer,
        function_length: usize,
        mut rows: Vec<CheckedBranchSpan>,
        bytes: Vec<u8>,
    ) -> Self {
        rows.sort_unstable_by_key(|row| row.instruction);
        Self {
            function_length,
            rows,
            bytes,
        }
    }

    pub fn verify_bytes(&self, actual: &[u8]) -> Result<(), &'static str> {
        if actual.len() != self.function_length {
            return Err("installed function length differs from its checked placement");
        }
        for row in &self.rows {
            let expected = &self.bytes[row.checked_bytes.clone()];
            if actual
                .get(row.offset..)
                .and_then(|tail| tail.get(..expected.len()))
                != Some(expected)
            {
                return Err("installed branch bytes differ from the checked placement");
            }
        }
        Ok(())
    }

    pub fn contains(&self, instruction: SelectedInstructionId) -> bool {
        self.rows
            .binary_search_by_key(&instruction, |row| row.instruction)
            .is_ok()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstalledFunctionBranches {
    pub machine: MachineId,
    pub checked: Result<CheckedFunctionBranches, RelativeBranchError>,
}
