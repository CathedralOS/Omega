use selected_instructions::SelectedInstructionId;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum X86BranchRelaxationPolicy {
    X86RelaxConditionalBranchesToRel8V1,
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
    pub input: X86BranchRelaxationRevisionIdentity,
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
    pub output: X86BranchRelaxationRevisionIdentity,
    pub instruction: SelectedInstructionId,
    pub old_offset: u64,
    pub new_offset: u64,
    pub old_displacement: i64,
    pub new_displacement: i64,
    pub old_bytes: Vec<u8>,
    pub new_bytes: Vec<u8>,
}
