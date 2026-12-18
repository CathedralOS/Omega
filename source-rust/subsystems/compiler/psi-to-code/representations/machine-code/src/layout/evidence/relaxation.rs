// Per-sweep attempt and committed rewrite records for x86 near-to-short conditional branch relaxation.

use selected_instructions::SelectedInstructionId;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum X86BranchRelaxationPolicy {
    X86RelaxConditionalBranchesToRel8,
}

register_homes::identity_newtype! { pub struct X86BranchRelaxationRevisionIdentity([u8; 32]); }

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum X86BranchRelaxationAttemptOutcome {
    AlreadyShort,
    NearDisplacementOutsideI8,
    SelectedForRelaxation,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct X86BranchRelaxationAttempt {
    pub iteration: u64,
    pub input: X86BranchRelaxationRevisionIdentity, // Revision digest of the layout at the start of this sweep.
    pub instruction: SelectedInstructionId,
    pub offset: u64,
    pub byte_displacement: i64,
    pub encoded_bytes: u8,
    pub outcome: X86BranchRelaxationAttemptOutcome,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct X86BranchRelaxationAction {
    pub iteration: u64,
    pub input: X86BranchRelaxationRevisionIdentity,
    pub output: X86BranchRelaxationRevisionIdentity, // Revision digest after shrinking this branch and shifting downstream offsets.
    pub instruction: SelectedInstructionId,
    pub old_offset: u64,
    pub new_offset: u64,
    pub old_displacement: i64,
    pub new_displacement: i64,
    pub old_bytes: Vec<u8>,
    pub new_bytes: Vec<u8>,
}
