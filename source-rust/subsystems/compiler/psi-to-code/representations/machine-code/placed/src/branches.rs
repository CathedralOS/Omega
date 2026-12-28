// Checked relative-branch spans and byte verification records carried with placed body evidence.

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
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "function-fragment frame application failed: {self:?}"
        )
    }
}

impl std::error::Error for RelativeBranchError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedBranchSpan {
    pub instruction: SelectedInstructionId,
    pub offset: usize, // Byte offset of this branch within the installed function body.
    pub checked_bytes: std::ops::Range<usize>, // Slice into `CheckedFunctionBranches::bytes`.
}

/// Instruction identities and exact bytes proven to branch within this function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedFunctionBranches {
    body_length: usize, // Byte length of the function body before trailing alignment padding.
    rows: Vec<CheckedBranchSpan>, // Always sorted by `instruction` so `contains` can binary-search.
    // Keep the canonical alignment suffix after the packed branch bytes.
    padding_start: usize, // Byte offset in `bytes` where the expected alignment padding begins.
    bytes: Vec<u8>, // Packed expected branch bytes `[0..padding_start]` followed by padding `[padding_start..]`.
}

impl CheckedFunctionBranches {
    pub fn from_placement(
        _issuer: PlacementIssuer,
        body_length: usize,
        mut rows: Vec<CheckedBranchSpan>,
        bytes: Vec<u8>,
        padding_start: usize,
    ) -> Self {
        if !rows.is_sorted_by_key(|row| row.instruction) {
            rows.sort_unstable_by_key(|row| row.instruction);
        }
        Self {
            body_length,
            rows,
            padding_start,
            bytes,
        }
    }

    pub fn verify_bytes(&self, actual: &[u8]) -> Result<(), &'static str> {
        let (body, padding) = actual
            .split_at_checked(self.body_length)
            .ok_or("installed function is shorter than its checked body")?;
        if self.bytes.get(self.padding_start..) != Some(padding) {
            return Err("installed function padding differs from its checked placement");
        }
        for row in &self.rows {
            let expected = &self.bytes[row.checked_bytes.clone()];
            if body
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
        // Try O(1) direct indexing first when branch instruction IDs are dense `0..N`,
        // falling back to binary search for sparse subsets.
        let probe = instruction.0 as usize;
        if self
            .rows
            .get(probe)
            .is_some_and(|row| row.instruction == instruction)
        {
            return true;
        }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::placed_body::issuer::PLACER;

    #[test]
    fn checked_branches_sorts_unsorted_rows_and_verifies_bytes() {
        let instruction_0 = SelectedInstructionId(0);
        let instruction_1 = SelectedInstructionId(1);
        let instruction_5 = SelectedInstructionId(5);
        let instruction_9 = SelectedInstructionId(9);

        let dense = CheckedFunctionBranches::from_placement(
            PLACER,
            8,
            vec![
                CheckedBranchSpan {
                    instruction: instruction_0,
                    offset: 0,
                    checked_bytes: 0..2,
                },
                CheckedBranchSpan {
                    instruction: instruction_1,
                    offset: 4,
                    checked_bytes: 2..4,
                },
            ],
            vec![0xeb, 0x02, 0x74, 0x04],
            4,
        );
        assert!(dense.contains(instruction_0));
        assert!(dense.contains(instruction_1));
        assert!(!dense.contains(instruction_9));
        assert!(
            dense
                .verify_bytes(&[0xeb, 0x02, 0x90, 0x90, 0x74, 0x04, 0xc3, 0x90])
                .is_ok()
        );
        assert!(dense.verify_bytes(&[0xeb, 0x02, 0x90]).is_err());
        assert!(
            dense
                .verify_bytes(&[0xeb, 0x03, 0x90, 0x90, 0x74, 0x04, 0xc3, 0x90])
                .is_err()
        );

        let sparse = CheckedFunctionBranches::from_placement(
            PLACER,
            6,
            vec![
                CheckedBranchSpan {
                    instruction: instruction_5,
                    offset: 2,
                    checked_bytes: 2..4,
                },
                CheckedBranchSpan {
                    instruction: instruction_1,
                    offset: 0,
                    checked_bytes: 0..2,
                },
            ],
            vec![0xeb, 0x00, 0x75, 0x02],
            4,
        );
        assert!(sparse.contains(instruction_1));
        assert!(sparse.contains(instruction_5));
        assert!(!sparse.contains(instruction_0));
        assert!(
            sparse
                .verify_bytes(&[0xeb, 0x00, 0x75, 0x02, 0xc3, 0x90])
                .is_ok()
        );
    }
}
