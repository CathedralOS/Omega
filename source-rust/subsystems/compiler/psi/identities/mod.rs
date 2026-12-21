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

pub use application_identity::system_boundary::SystemBoundary;

impl crate::TerminalModule {
    /// Compare the checked entry coordinate, independently of display spelling.
    pub fn has_system_boundary(
        &self,
        boundary: &crate::BoundaryMachineDeclaration,
        role: SystemBoundary,
    ) -> bool {
        let Some(checked) = &boundary.declaration else {
            return false;
        };
        checked.execution == crate::CheckedBoundaryExecution::Provider
            && checked.source.contract != [0; 32]
            // Native publication commits the owning service separately from the method.
            && checked.service_declaration != [0; 32]
            && boundary.owning_service.and_then(|service| self.service(service)).is_some()
            && checked.source.callable == boundary.identity
            && self.identities.index_of(&role.entry()) == Some(checked.source.state.identity())
    }
}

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
