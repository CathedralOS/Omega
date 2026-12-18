// Anchor for the program-entry contract issuer capability token.
//
// `ProgramEntryContractIssuer` is a zero-sized token with a private unit field
// so only `target-bound-program` (which depends on this crate) can construct
// `AdmittedPhysicalEntry` and `AdmittedHostedReceiver`.

#![forbid(unsafe_code)]

#[derive(Debug, Clone, Copy)]
pub struct ProgramEntryContractIssuer(());

pub const PROGRAM_ENTRY_CONTRACT_ISSUER: ProgramEntryContractIssuer =
    ProgramEntryContractIssuer(());
