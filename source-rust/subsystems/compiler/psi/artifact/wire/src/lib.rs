#![deny(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We implement the canonical binary wire codec (`PSITERM\0`), cryptographic domain
// fingerprinting (`SemanticFingerprint`, `TerminalPsiIdentity`), and receiving
// structural-foundation validation for `TerminalModule` and its companion sections
// (`TerminalArtifactManifest`, `TerminalDebugMap`, `InterfaceSummarySection`,
// `ObservationProfile`, and `PsiOptimizationExecutionRecord`). The module format and
// native program identities share their declaration encodings with
// `psi-declaration-encoding`, while ingress resource budgets live in `loading`.

// This crate does not define or hand out the sealed Terminal Psi module. `terminal-codec`
// owns `ClosedTerminalModule`, the canonical artifact envelope, and entry receipts, and
// re-exports this crate through `sealing`, so callers that name only these encoders cannot
// forge a sealed module. Receiving-host authorization of an exact producer and artifact
// also stays outside this crate: decoding and structural validation verify wire form and
// carried proof structure, not host trust policy.

// Why enforce a single canonical byte encoding and run structural-foundation validation
// inside the decoder rather than trusting deserialized tables? In Omega's separate-
// compilation model, a `SemanticFingerprint` must identify the exact semantic program
// across hosts, build stores, and package boundaries. Enforcing bijective decoders,
// canonical table order, structural-foundation closure, and zero trailing bytes in one
// pass gives a single byte representation of portable semantics without re-encoding every
// decoded module. The digest commits to those bytes; it does not establish their truth or
// authorize execution.

// The lowered-form checker's accepted closure publishes canonical Psi artifacts through
// `terminal-codec`, which encodes them with this crate. The interpreter, native lowering,
// and inspection paths borrow that immutable closed module or decode external bytes at
// ingress. Spec tag tables are cross-checked against `encoding.md` in `spec_tag_tables`.

mod codecs;
mod columns;
pub mod contract_forms;
#[path = "foundation_validation/foundation_validation.rs"]
mod foundation_validation;
pub mod loading;
#[allow(unsafe_code)]
mod mapped_file;
#[path = "observation_profile/observation_profile.rs"]
mod observation_profile;
mod packed;
pub mod proof_ledger;
mod sections;
#[path = "semantic_module/semantic_module.rs"]
mod semantic_module;
pub(crate) mod sorted_lookup;
#[cfg(test)]
mod spec_tag_tables;
mod verification;

pub(crate) use codecs::{
    block_wire, module_wire, package_wire, service_schema_wire, structural_wire, term_wire,
    wire_fields,
};
pub use loading::{DEFAULT_LOAD_WORK_UNITS, LoadAccount, PsiLoadLimits};
pub use mapped_file::MappedPsiFile;
pub use module_wire::{EncodedPsiTables, encode_module_declarations_for_digest};
pub use packed::EncodedPsiTable;
pub use psi_declaration_encoding::invocations::{
    decode_callable_invocations, encode_callable_invocations,
};
pub(crate) use psi_declaration_encoding::terms::table as term_table;
pub use semantic_module::FORMAT_MARKER;
pub(crate) use semantic_module::WIRE_FORMAT_MARKER;
pub use semantic_module::machine_wire::{
    encode_machine_for_digest, encode_machine_header_for_digest,
};
pub(crate) use semantic_module::*;
pub(crate) use verification::{
    closed_types, identity_formations, mathematical_exports, mathematical_proof_actual,
    obligation_evidence, theorem_citations,
};

pub use closed_types::ClosedTypeCatalog;
pub use identity_formations::{
    ExpectedIdentityFormation, ExpectedIdentityFormations, verify_identity_formations,
};
pub use mathematical_exports::{
    ExpectedMathematicalExport, ExpectedMathematicalStatement, MathematicalKernelBudget,
    NamedMathematicalExportVerificationError, VerifiedMathematicalExportRoot,
    VerifiedNamedMathematicalExports, verify_named_mathematical_exports,
};
pub(crate) use mathematical_proof_actual::indexed_theorem_roots;
pub use theorem_citations::{
    TheoremCitationContext, theorem_citation_actual, theorem_citation_context,
    validate_theorem_parameters, validate_theorem_supply_sites,
};

pub(crate) use ::wire::codec_bytes;

/// Encodes a module without validation so a test can build malformed wire
/// for a receiver to refuse.
#[cfg(feature = "test-support")]
pub mod test_support {
    pub use crate::module_wire::encode_raw as encode_unchecked_module;
}

/// Encoding and decoding steps used by `terminal_codec::ClosedTerminalModule`
/// and its artifact envelope. The codec owns the sealed module type.
#[doc(hidden)]
pub mod sealing {
    pub use crate::foundation_validation::calls::installed_interrupts::validate as validate_installed_interrupts;
    pub use crate::module_wire::{
        EncodedMachineFragment, StreamingModuleEncoder, rebind_folded_declarations,
    };
    pub use crate::sections::artifact_manifest::manifest_for_semantic;
    pub use crate::sections::debug_map::rebind_debug_fingerprint;
    pub use crate::semantic_module::{
        close_execution_module, decode_closed_parts, decode_closed_parts_within,
        decode_verified_body_within, decode_verified_module_bytes, encode_closed_execution_module,
        encode_closed_execution_module_consuming, encoded_fingerprint, portable_semantic_identity,
        prepare_received_execution, prepare_received_execution_within,
    };
}

pub use indexed_theorem_roots::verify_indexed_theorem_roots;
pub use mathematical_proof_actual::{
    MathematicalProofActualError, mathematical_carrier_key, theorem_implication_key,
    verify_mathematical_proof_actual, verify_module_mathematical_actuals,
};
pub(crate) use psi_declaration_encoding::error as codec_error;
pub(crate) mod cursor {

    pub(crate) use ::wire::cursor::Cursor;
}
pub(crate) use ::wire::digest_encoder;

pub use codec_error::CodecError;
pub use obligation_evidence::{
    EncodedOperationEvidence, EvidenceSealList, EvidenceSealValidationError, EvidenceSealValidator,
    EvidenceSeals, ObligationEvidenceParts, ObligationEvidenceSeal,
    STAGE06_OBLIGATION_EVIDENCE_DIGEST_DOMAIN, canonical_proof_evidence_bytes,
    decode_operation_evidence, encode_operation_evidence, stage06_obligation_evidence_digest,
};
pub use observation_profile::{
    OBSERVATION_PROFILE_DOMAIN, OBSERVATION_PROFILE_SCHEMA_VERSION, ObservationBoundaryCrashSite,
    ObservationComparisonRule, ObservationCrashSite, ObservationEdgeSite,
    ObservationExternalEventKind, ObservationExternalEventSite, ObservationInputSchema,
    ObservationOperationCrashSite, ObservationOperationSite, ObservationProfile,
    ObservationProfileError, ObservationProfileMismatch, ObservationResultSchema,
    ObservationRootRow, ObservationScalarSchema, ObservationStructuralSchema,
    ObservationTerminalExternalSite, ObservationTrapDenotation, decode_observation_profile,
    derive_observation_profile, derive_observation_profile_for_validated_module,
    encode_observation_profile, verify_observation_profile,
    verify_observation_profile_for_validated_module,
};
pub use sections::artifact_manifest::{
    ArtifactManifestError, SectionFingerprint, TerminalArtifactIdentity, TerminalArtifactManifest,
    build_artifact_manifest, validate_artifact_manifest_with_publication,
};
pub use sections::debug_map::{
    DebugFileId, DebugMapError, DebugSite, DebugSourceDigest, DebugSourceFile, DebugSourceOrigin,
    DebugSourceSpan, DebugSubject, TerminalDebugMap, decode_debug_map, encode_debug_map,
    source_digest, validate_debug_map,
};
pub use sections::optimization_execution::{
    PsiOptimizationExecutionIdentity, PsiOptimizationExecutionRecord,
    PsiOptimizationExecutionRecordBuildError, PsiOptimizationExecutionRecordDecodeError,
    PsiOptimizationExecutionRecordError, append_terminal_identity,
    build_identity_optimization_execution_record, decode_psi_optimization_execution_record,
    encode_psi_optimization_execution_record,
};
pub use sections::semantic_module::canonical_order::{
    canonical_proposition_order_key, canonical_scalar_term_order_key,
};
pub use sections::semantic_module::mathematical_proof_evidence_wire::{
    DecodedMathematicalProofEvidence, NamedMathematicalAssumptionIdentity,
    NamedMathematicalAssumptionRow, NamedMathematicalExportRoot, NamedMathematicalExports,
    NamedMathematicalQuotientAssumption, decode_mathematical_proof_evidence,
    decode_named_mathematical_exports, decode_shared_mathematical_signature,
    encode_mathematical_proof_evidence, encode_named_mathematical_exports,
    encode_shared_mathematical_signature,
};
pub use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity};

pub use sections::semantic_module::{
    decode_crash_route_buckets, decode_module, encode_crash_route_buckets, encode_module,
    encode_structural_domain_declaration, encode_structural_type_declaration, module_decode_count,
    semantic_fingerprint, terminal_psi_identity,
};

pub use sections::semantic_module::module_wire::access_lifecycle_wire::{
    decode_access_lifecycle_catalog, encode_access_lifecycle_catalog,
};
pub use sections::semantic_module::module_wire::access_view_plan_wire::encode_access_view_catalog;
pub use sections::semantic_module::module_wire::access_view_wire::encode_access_view_input_catalog;
pub use sections::semantic_module::module_wire::callable_values_wire::encode_callable_catalog;
pub use sections::semantic_module::module_wire::quotient_wire::{
    decode_quotient_catalog, encode_quotient_catalog,
};

/// Release thread-local wire packing and declaration decoding scratch on this thread.
pub fn purge_thread_local_scratch() {
    packed::purge_thread_local_scratch();
    obligation_evidence::purge_thread_local_scratch();
    psi_declaration_encoding::purge_thread_local_scratch();
}
