#![deny(clippy::wildcard_enum_match_arm)]
// We own the sealed Terminal Psi module (`ClosedTerminalModule`), the canonical
// artifact envelope (`CanonicalTerminalArtifact`) with the execution-code views
// that borrow or retain it, synchronization admission, and entry receipts. The
// canonical wire encoding, fingerprints, structural-foundation validation, and
// companion sections live in `terminal_wire`; we re-export all of it so callers
// name one crate.
//
// Why enforce a single canonical byte encoding and run structural-foundation
// validation inside the decoder rather than trusting deserialized tables? In
// Omega's separate-compilation architecture, a `SemanticFingerprint` must
// identify the exact semantic program across hosts, caches, and package
// boundaries. Checking canonical table encodings and rejecting any byte stream
// that deviates from canonical table order, violates structural-foundation
// closure, or carries trailing bytes gives a single byte representation of
// portable semantics. The digest commits to those bytes; it does not establish
// their truth or authorize execution.
//
// Scope boundary: a native form that needs only a canonical vocabulary encoder
// (a proposition order key, a crash route, or a catalog encoding) depends on
// `terminal_wire` directly so it cannot name the sealed module. Receiving-host
// authorization of an exact producer and artifact stays outside this crate in
// `psi_authorization`, separate from decoding, structural validation, and
// carried proof data.
#![forbid(unsafe_code)]

pub use terminal_wire::*;

mod closed_module;
mod codec;
mod observation;
mod synchronization;
pub use closed_module::{
    BuildTransfer, ClosedTerminalModule, CompactPublicationFacts, DeferredEvidence, PublicationUse,
};
pub use synchronization::{
    SynchronizationReport, SynchronizationRow, admit_psi_cohort, admit_psi_preparation,
    admit_psi_publication, checked_synchronous_provider, checked_synchronous_providers,
    dormant_portable_provider_calls, first_unreviewed_publication_row, first_unreviewed_row,
    visit as visit_synchronization_rows, visit_at as visit_synchronization_rows_at,
};
#[path = "entry_receipt/entry_receipt.rs"]
pub mod entry_receipt;
pub(crate) use codec::execution_code;
#[cfg(test)]
mod qualified_cleanup_tests;

pub(crate) use ::wire::cursor;

pub use codec::{
    CanonicalTerminalArtifact, CanonicalTerminalArtifactEnvelopeError,
    CanonicalTerminalArtifactError, EncodedPsiSections, PendingOptimization,
    SavedNamedMathematicalExportsVerificationError, TerminalArtifactView,
    verify_named_mathematical_exports_from_bytes,
};
pub use execution_code::{
    InvocationTerminalCode, RetainedTerminalCode, TerminalExecutionIdentity, TerminalExecutionView,
    TerminalProgramProduct, TerminalPublication,
};

/// Release thread-local Psi wire scratch retained on this thread.
pub fn purge_thread_local_scratch() {
    terminal_wire::purge_thread_local_scratch();
}
