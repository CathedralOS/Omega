//! Private issuer token held only by `target-bound-program`.
#![forbid(unsafe_code)]

#[derive(Debug, Clone, Copy)]
pub struct ProgramEntryContractIssuer(());

pub const PROGRAM_ENTRY_CONTRACT_ISSUER: ProgramEntryContractIssuer =
    ProgramEntryContractIssuer(());
