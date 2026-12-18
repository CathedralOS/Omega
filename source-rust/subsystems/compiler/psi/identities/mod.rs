// We group all identity records used inside a `TerminalModule` into three
// layers: dense interned strings (`table::TerminalIdentityTable` indexed by
// `TerminalIdentityIndex`), declaration-level wrappers and checked machine
// descriptors (`declarations`), and the program-level vocabulary version plus
// semantic fingerprint re-exported from `psi_program_identity`.
//
// `TerminalIdentityIndex` values are local to their owning table; cross-module
// comparisons resolve text (or, for invocation-local entries, both text and
// `InvocationCodeScope` pointer identity) rather than comparing raw indices.
//
// This module owns storage and equality of interned coordinates and contract
// commitments. Parsing and validating the canonical type-identity string
// grammar lives in the `application_identity` crate.

//! Interned program and declaration identities, the vocabulary marker and semantic identity.

pub(crate) mod declarations;
pub(crate) mod table;
pub use declarations::{
    CheckedCryptoRound, CheckedMachineCapture, CheckedMachineDeclaration,
    CheckedMachineSpecialization, NominalDeclarationIdentity,
};
pub use psi_program_identity::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};
pub use table::{
    InvocationCodeScope, TerminalIdentityIndex, TerminalIdentityTable, TerminalIdentityTableBuilder,
};
