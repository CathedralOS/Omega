//! Fail-closed in-process and disk-backed cache for modular `.psi` Section 6
//! interface summaries (`PSISUM\0\0` + naturally 64-byte-aligned `PSIALN\0\0`).
//!
//! Unchanged upstream packages load their verified Section 6 interface summaries
//! in O(interface size) instead of re-lexing, re-parsing, and re-checking
//! upstream machine bodies. Every cache read verifies container magic, version,
//! integrity digest, `PSISUM\0\0` canonical structure + `abi_hash` +
//! `content_sha256` under explicit [`terminal_codec::InterfaceSummaryTrustPolicy`],
//! and `PSIALN\0\0` 64-byte alignment + `aligned_abi_hash` + `MachineSummary`
//! parity. Any mismatch fails closed and returns a typed
//! [`InterfaceStoreMissReason`] so callers fall back to full source compilation
//! or refuse cleanly.

#![forbid(unsafe_code)]

use std::sync::{Arc, Mutex};

use checked_program_to_psi::Section6InterfaceBundle;
use symbol_resolved_trees::side_table::{
    ImportedDeclarationKind, ImportedInterfaceSummary, ImportedMachineSummary,
    ImportedPublicDeclaration,
};
use terminal_codec::{
    AdmittedInterfaceSummary, AlignedMachineSummaryBuffer, AlignedMachineSummaryView,
    InterfaceAbiDigest, InterfaceContentDigest, InterfaceSummaryError, InterfaceSummaryTrustPolicy,
    PsiLoadLimits, PublicDeclKind, TrustedInterfaceArtifact, load_psi_interface_summary,
};
use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

use crate::driver::core_store;

pub const SECTION6_STORE_SUBLANE: &str = "psi-section6";
const STORE_CONTAINER_MAGIC: &[u8; 8] = b"OMGS6C01";
const STORE_CONTAINER_VERSION: u16 = 1;
const STORE_HEADER_BYTES: usize = 8 + 2 + 2 + 2 + 2 + 32 + 32 + 32 + 32 + 8 + 8;
const STORE_TRAILER_BYTES: usize = 32;
const KEY_DOMAIN: &[u8] = b"omega-psi-section6-package-key-v1";
const ENVELOPE_DOMAIN: &[u8] = b"omega-psi-section6-envelope-v1";
const MAXIMUM_STORE_ENTRY_BYTES: usize = 32 * 1024 * 1024;
const MAX_IN_PROCESS_INTERFACES: usize = 256;

/// One upstream source file contributing to an upstream package's cryptographic
/// cache key.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UpstreamSourceUnit<'a> {
    pub relative_path: &'a str,
    pub source_text: &'a str,
}

/// Strongly-typed reason a Section 6 cache lookup or verification failed closed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InterfaceStoreMissReason {
    NotStored,
    InvalidContainerMagic,
    UnsupportedContainerVersion(u16),
    TruncatedContainer,
    IntegrityDigestMismatch,
    SummaryVerificationFailed(InterfaceSummaryError),
    AlignedViewVerificationFailed(InterfaceSummaryError),
    MachineSummaryParityMismatch {
        summary_count: usize,
        aligned_count: usize,
    },
    MachineSummaryRecordMismatch {
        index: usize,
    },
}

/// Outcome of loading or compiling an upstream package's Section 6 interface.
#[derive(Debug, Clone)]
pub enum UpstreamInterfaceLoadOutcome {
    /// Verified Section 6 `PSISUM\0\0` + `PSIALN\0\0` loaded in O(interface size)
    /// without lexing, parsing, or checking upstream bodies.
    StoreHit(Arc<RetainedUpstreamInterface>),
    /// Cache missed or failed closed (`reason`); caller fell back to full source
    /// compilation and stored the fresh verified Section 6 bundle.
    FallbackFullCompile {
        reason: InterfaceStoreMissReason,
        compiled: Arc<RetainedUpstreamInterface>,
    },
}

impl UpstreamInterfaceLoadOutcome {
    pub fn interface(&self) -> &Arc<RetainedUpstreamInterface> {
        match self {
            Self::StoreHit(interface) => interface,
            Self::FallbackFullCompile { compiled, .. } => compiled,
        }
    }

    pub const fn is_store_hit(&self) -> bool {
        matches!(self, Self::StoreHit(_))
    }
}

/// Verified upstream package Section 6 interface ready for zero-copy `PSIALN\0\0`
/// reads and O(interface size) Stage 02 symbol/summary injection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetainedUpstreamInterface {
    pub package_name: String,
    pub package_key: [u8; 32],
    pub admitted: AdmittedInterfaceSummary,
    pub section6_bytes: Vec<u8>,
    pub aligned_summaries: AlignedMachineSummaryBuffer,
    stage02_summary: ImportedInterfaceSummary,
}

impl RetainedUpstreamInterface {
    /// Exact host trust commitment for the admitted `PSISUM\0\0` summary.
    pub const fn trust_artifact(&self) -> TrustedInterfaceArtifact {
        let section = self.admitted.section();
        TrustedInterfaceArtifact {
            semantic: section.semantic,
            expected_abi_hash: section.abi_hash,
            expected_content_sha256: section.content_sha256,
        }
    }

    /// Exact host trust commitment for the 64-byte-aligned `PSIALN\0\0` view.
    pub const fn aligned_trust_artifact(&self) -> TrustedInterfaceArtifact {
        self.aligned_summaries.trusted_artifact()
    }

    /// Opens a zero-copy 64-byte-aligned read-only view over `PSIALN\0\0` under `policy`.
    pub fn open_aligned_view(
        &self,
        policy: &InterfaceSummaryTrustPolicy,
    ) -> Result<AlignedMachineSummaryView<'_>, InterfaceSummaryError> {
        AlignedMachineSummaryView::open(self.aligned_summaries.as_bytes(), policy)
    }

    /// Returns the pre-projected Stage 02 [`ImportedInterfaceSummary`] for O(interface size)
    /// symbol indexing without lexing or parsing upstream bodies.
    pub fn stage02_imported_interface(&self) -> &ImportedInterfaceSummary {
        &self.stage02_summary
    }
}

struct RetainedInterfaceSlot {
    key: [u8; 32],
    interface: Arc<RetainedUpstreamInterface>,
}

static IN_PROCESS_INTERFACES: Mutex<Vec<RetainedInterfaceSlot>> = Mutex::new(Vec::new());

/// Clears the in-process Section 6 interface summary cache (for tests/benchmarks).
pub fn clear_in_process_interface_summaries() {
    if let Ok(mut entries) = IN_PROCESS_INTERFACES.lock() {
        entries.clear();
    }
}

/// Computes the deterministic cryptographic cache key binding compiler identity,
/// package name, and exact sorted upstream source paths and bytes.
pub fn package_interface_source_key(
    package_name: &str,
    upstream_sources: &[UpstreamSourceUnit<'_>],
) -> [u8; 32] {
    let mut ordered: Vec<UpstreamSourceUnit<'_>> = upstream_sources.to_vec();
    ordered.sort_by(|left, right| {
        left.relative_path
            .cmp(right.relative_path)
            .then_with(|| left.source_text.cmp(right.source_text))
    });
    let compiler_id = core_store::compiler_binary_identity();
    let mut segments: Vec<&[u8]> = Vec::with_capacity(2 + ordered.len() * 2);
    segments.push(compiler_id.as_bytes());
    segments.push(package_name.as_bytes());
    for unit in &ordered {
        segments.push(unit.relative_path.as_bytes());
        segments.push(unit.source_text.as_bytes());
    }
    core_store::hash_domain(KEY_DOMAIN, &segments)
}

fn lookup_in_process(key: &[u8; 32]) -> Option<Arc<RetainedUpstreamInterface>> {
    let entries = IN_PROCESS_INTERFACES.lock().ok()?;
    let index = entries.binary_search_by(|slot| slot.key.cmp(key)).ok()?;
    Some(Arc::clone(&entries[index].interface))
}

fn insert_in_process_sorted(key: [u8; 32], interface: &Arc<RetainedUpstreamInterface>) {
    let Ok(mut entries) = IN_PROCESS_INTERFACES.lock() else {
        return;
    };
    match entries.binary_search_by(|slot| slot.key.cmp(&key)) {
        Ok(existing) => {
            entries[existing].interface = Arc::clone(interface);
        }
        Err(insert_index) => {
            let slot = RetainedInterfaceSlot {
                key,
                interface: Arc::clone(interface),
            };
            if entries.len() == MAX_IN_PROCESS_INTERFACES {
                entries[0] = slot;
                if insert_index > 1 {
                    entries[..insert_index].rotate_left(1);
                }
            } else {
                entries.insert(insert_index, slot);
            }
        }
    }
}

fn project_to_stage02_interface_summary(
    package_name: &str,
    admitted: &AdmittedInterfaceSummary,
    aligned_view: &AlignedMachineSummaryView<'_>,
) -> Result<ImportedInterfaceSummary, InterfaceStoreMissReason> {
    let section = admitted.section();
    if section.machine_summaries.len() != aligned_view.len() {
        return Err(InterfaceStoreMissReason::MachineSummaryParityMismatch {
            summary_count: section.machine_summaries.len(),
            aligned_count: aligned_view.len(),
        });
    }
    let mut declarations = Vec::with_capacity(section.public_decls.len());
    for decl in &section.public_decls {
        let Some(name) = section.identity_text(decl.name_index) else {
            return Err(InterfaceStoreMissReason::SummaryVerificationFailed(
                InterfaceSummaryError::InvalidIdentityIndex(decl.name_index),
            ));
        };
        let kind = match decl.kind {
            PublicDeclKind::Data => ImportedDeclarationKind::Data,
            PublicDeclKind::Machine => ImportedDeclarationKind::Machine,
            PublicDeclKind::Trait => ImportedDeclarationKind::Trait,
            PublicDeclKind::Conformance => ImportedDeclarationKind::Conformance,
            PublicDeclKind::Domain => ImportedDeclarationKind::Domain,
            PublicDeclKind::Const => ImportedDeclarationKind::Const,
            PublicDeclKind::Proposition => ImportedDeclarationKind::Proposition,
        };
        declarations.push(ImportedPublicDeclaration {
            decl_id: decl.decl_id,
            kind,
            name: name.to_owned(),
            flags: decl.flags,
            abi_hash: decl.abi_hash,
        });
    }

    let mut machines = Vec::with_capacity(section.machine_summaries.len());
    for (index, (expected_machine, content_digest)) in section
        .machine_summaries
        .iter()
        .zip(section.machine_content_digests.iter())
        .enumerate()
    {
        let Some(aligned_machine) = aligned_view.get(index) else {
            return Err(InterfaceStoreMissReason::MachineSummaryRecordMismatch { index });
        };
        if aligned_machine != *expected_machine {
            return Err(InterfaceStoreMissReason::MachineSummaryRecordMismatch { index });
        }
        machines.push(ImportedMachineSummary {
            decl_id: aligned_machine.decl_id,
            reaches_mask: aligned_machine.reaches_mask,
            write_frame: aligned_machine.write_frame,
            ret_lo: aligned_machine.ret_lo,
            ret_hi: aligned_machine.ret_hi,
            abi_hash: aligned_machine.abi_hash,
            crashes_mask: aligned_machine.crashes_mask,
            flags: aligned_machine.flags,
            frame_bytes: aligned_machine.frame_bytes,
            code_offset: aligned_machine.code_offset,
            content_sha256: *content_digest.as_bytes(),
        });
    }

    Ok(ImportedInterfaceSummary {
        package_name: package_name.to_owned(),
        program_fingerprint: *section.semantic.program_fingerprint.as_bytes(),
        abi_hash: *section.abi_hash.as_bytes(),
        content_sha256: *section.content_sha256.as_bytes(),
        declarations,
        machines,
    })
}

/// Strictly verifies raw `PSISUM\0\0` and `PSIALN\0\0` bytes under explicit host
/// trust policies (`stage_trust.md`) and projects them into a
/// [`RetainedUpstreamInterface`] ready for Stage 02 O(interface size) loading.
///
/// Fails closed on any magic, format version, vocabulary marker, alignment,
/// `abi_hash`, `content_sha256`, trust policy, or `MachineSummary` parity error.
pub fn admit_section6_interface_bytes(
    package_name: &str,
    package_key: [u8; 32],
    section6_bytes: &[u8],
    aligned_bytes: &[u8],
    summary_policy: &InterfaceSummaryTrustPolicy,
    aligned_policy: &InterfaceSummaryTrustPolicy,
) -> Result<RetainedUpstreamInterface, InterfaceStoreMissReason> {
    let admitted =
        load_psi_interface_summary(section6_bytes, summary_policy, PsiLoadLimits::default())
            .map_err(InterfaceStoreMissReason::SummaryVerificationFailed)?;
    let aligned_summaries =
        AlignedMachineSummaryBuffer::from_bytes_verified(aligned_bytes, aligned_policy)
            .map_err(InterfaceStoreMissReason::AlignedViewVerificationFailed)?;
    let aligned_view =
        AlignedMachineSummaryView::open(aligned_summaries.as_bytes(), aligned_policy)
            .map_err(InterfaceStoreMissReason::AlignedViewVerificationFailed)?;
    let stage02_summary =
        project_to_stage02_interface_summary(package_name, &admitted, &aligned_view)?;
    Ok(RetainedUpstreamInterface {
        package_name: package_name.to_owned(),
        package_key,
        admitted,
        section6_bytes: section6_bytes.to_vec(),
        aligned_summaries,
        stage02_summary,
    })
}

/// Encodes a verified [`RetainedUpstreamInterface`] into the persistent `OMGS6C01`
/// cache envelope with cryptographic integrity commitment bound to `package_key`.
pub fn encode_store_envelope(interface: &RetainedUpstreamInterface) -> Vec<u8> {
    let section = interface.admitted.section();
    let aligned_bytes = interface.aligned_summaries.as_bytes();
    let payload_len = STORE_HEADER_BYTES + interface.section6_bytes.len() + aligned_bytes.len();
    let mut bytes = Vec::with_capacity(payload_len + STORE_TRAILER_BYTES);
    bytes.extend_from_slice(STORE_CONTAINER_MAGIC);
    bytes.extend_from_slice(&STORE_CONTAINER_VERSION.to_le_bytes());
    bytes.extend_from_slice(&0u16.to_le_bytes());
    bytes.extend_from_slice(&section.semantic.vocabulary_marker.get().to_le_bytes());
    bytes.extend_from_slice(&0u16.to_le_bytes());
    bytes.extend_from_slice(section.semantic.program_fingerprint.as_bytes());
    bytes.extend_from_slice(section.abi_hash.as_bytes());
    bytes.extend_from_slice(interface.aligned_summaries.abi_hash().as_bytes());
    bytes.extend_from_slice(section.content_sha256.as_bytes());
    bytes.extend_from_slice(&(interface.section6_bytes.len() as u64).to_le_bytes());
    bytes.extend_from_slice(&(aligned_bytes.len() as u64).to_le_bytes());
    bytes.extend_from_slice(&interface.section6_bytes);
    bytes.extend_from_slice(aligned_bytes);
    let digest = core_store::hash_domain(ENVELOPE_DOMAIN, &[&interface.package_key, &bytes]);
    bytes.extend_from_slice(&digest);
    bytes
}

/// Decodes and strictly verifies a persistent `OMGS6C01` cache envelope bound to
/// `package_key`, failing closed on any magic, version, truncation, digest,
/// `abi_hash`, `content_sha256`, or alignment error.
pub fn decode_and_verify_store_envelope(
    package_name: &str,
    package_key: [u8; 32],
    envelope_bytes: &[u8],
) -> Result<RetainedUpstreamInterface, InterfaceStoreMissReason> {
    if envelope_bytes.len() < STORE_HEADER_BYTES + STORE_TRAILER_BYTES {
        return Err(InterfaceStoreMissReason::TruncatedContainer);
    }
    let body_len = envelope_bytes.len() - STORE_TRAILER_BYTES;
    let (body, trailing_digest) = envelope_bytes.split_at(body_len);
    if &body[0..8] != STORE_CONTAINER_MAGIC {
        return Err(InterfaceStoreMissReason::InvalidContainerMagic);
    }
    let version = u16::from_le_bytes([body[8], body[9]]);
    if version != STORE_CONTAINER_VERSION {
        return Err(InterfaceStoreMissReason::UnsupportedContainerVersion(
            version,
        ));
    }
    let reserved_a = u16::from_le_bytes([body[10], body[11]]);
    let vocab_raw = u16::from_le_bytes([body[12], body[13]]);
    let reserved_b = u16::from_le_bytes([body[14], body[15]]);
    if reserved_a != 0 || reserved_b != 0 {
        return Err(InterfaceStoreMissReason::IntegrityDigestMismatch);
    }
    let expected_digest = core_store::hash_domain(ENVELOPE_DOMAIN, &[&package_key, body]);
    if trailing_digest != expected_digest {
        return Err(InterfaceStoreMissReason::IntegrityDigestMismatch);
    }
    let mut fingerprint_bytes = [0u8; 32];
    fingerprint_bytes.copy_from_slice(&body[16..48]);
    let mut section6_abi_bytes = [0u8; 32];
    section6_abi_bytes.copy_from_slice(&body[48..80]);
    let mut aligned_abi_bytes = [0u8; 32];
    aligned_abi_bytes.copy_from_slice(&body[80..112]);
    let mut content_bytes = [0u8; 32];
    content_bytes.copy_from_slice(&body[112..144]);
    let section6_len =
        u64::from_le_bytes(body[144..152].try_into().expect("8-byte length")) as usize;
    let aligned_len =
        u64::from_le_bytes(body[152..160].try_into().expect("8-byte length")) as usize;
    let expected_body_len = STORE_HEADER_BYTES
        .checked_add(section6_len)
        .and_then(|value| value.checked_add(aligned_len))
        .ok_or(InterfaceStoreMissReason::TruncatedContainer)?;
    if expected_body_len != body.len() {
        return Err(InterfaceStoreMissReason::TruncatedContainer);
    }
    let section6_bytes = &body[STORE_HEADER_BYTES..STORE_HEADER_BYTES + section6_len];
    let aligned_bytes = &body[STORE_HEADER_BYTES + section6_len..];

    let semantic = TerminalPsiIdentity {
        vocabulary_marker: VocabularyMarker::new(vocab_raw).ok_or(
            InterfaceStoreMissReason::SummaryVerificationFailed(
                InterfaceSummaryError::UnsupportedVocabularyMarker(vocab_raw),
            ),
        )?,
        program_fingerprint: SemanticFingerprint::from_bytes(fingerprint_bytes),
    };
    let summary_policy = InterfaceSummaryTrustPolicy::authorize_exact(TrustedInterfaceArtifact {
        semantic,
        expected_abi_hash: InterfaceAbiDigest::from_bytes(section6_abi_bytes),
        expected_content_sha256: InterfaceContentDigest::from_bytes(content_bytes),
    });
    let aligned_policy = InterfaceSummaryTrustPolicy::authorize_exact(TrustedInterfaceArtifact {
        semantic,
        expected_abi_hash: InterfaceAbiDigest::from_bytes(aligned_abi_bytes),
        expected_content_sha256: InterfaceContentDigest::from_bytes(content_bytes),
    });
    admit_section6_interface_bytes(
        package_name,
        package_key,
        section6_bytes,
        aligned_bytes,
        &summary_policy,
        &aligned_policy,
    )
}

/// Persists a freshly emitted Stage 07 [`Section6InterfaceBundle`] into both the
/// in-process flat sorted cache and the registered [`core_store::CoreArtifactBackend`]
/// disk sublane (`psi-section6`).
pub fn store_retained_upstream_interface(
    package_name: &str,
    upstream_sources: &[UpstreamSourceUnit<'_>],
    bundle: &Section6InterfaceBundle,
) -> Result<Arc<RetainedUpstreamInterface>, InterfaceStoreMissReason> {
    let package_key = package_interface_source_key(package_name, upstream_sources);
    let summary_policy = InterfaceSummaryTrustPolicy::authorize_exact(bundle.trust_artifact());
    let aligned_policy =
        InterfaceSummaryTrustPolicy::authorize_exact(bundle.aligned_trust_artifact());
    let verified = Arc::new(admit_section6_interface_bytes(
        package_name,
        package_key,
        &bundle.section6_bytes,
        bundle.aligned_summaries.as_bytes(),
        &summary_policy,
        &aligned_policy,
    )?);
    insert_in_process_sorted(package_key, &verified);
    if let Some(backend) = core_store::backend()
        && backend.is_writable()
    {
        let envelope = encode_store_envelope(&verified);
        if envelope.len() <= MAXIMUM_STORE_ENTRY_BYTES {
            let key_hex = core_store::format_hex_digest(&package_key);
            backend.write_entry(SECTION6_STORE_SUBLANE, &key_hex, &envelope);
        }
    }
    Ok(verified)
}

/// Attempts to load a verified Section 6 interface summary for `package_name`
/// from the in-process or disk cache in O(interface size).
///
/// Fails closed on any cache miss, tampering, or verification error.
pub fn load_retained_upstream_interface(
    package_name: &str,
    upstream_sources: &[UpstreamSourceUnit<'_>],
) -> Result<Arc<RetainedUpstreamInterface>, InterfaceStoreMissReason> {
    let package_key = package_interface_source_key(package_name, upstream_sources);
    if let Some(cached) = lookup_in_process(&package_key) {
        return Ok(cached);
    }
    let Some(backend) = core_store::backend() else {
        return Err(InterfaceStoreMissReason::NotStored);
    };
    let key_hex = core_store::format_hex_digest(&package_key);
    let Some(envelope_bytes) =
        backend.read_entry(SECTION6_STORE_SUBLANE, &key_hex, MAXIMUM_STORE_ENTRY_BYTES)
    else {
        return Err(InterfaceStoreMissReason::NotStored);
    };
    let verified = Arc::new(decode_and_verify_store_envelope(
        package_name,
        package_key,
        &envelope_bytes,
    )?);
    insert_in_process_sorted(package_key, &verified);
    Ok(verified)
}

/// Loads an unchanged upstream package's Section 6 interface in O(interface size),
/// or falls back cleanly to full source compilation (`compile_upstream`) on any
/// cache miss or fail-closed verification error, storing the fresh Stage 07
/// [`Section6InterfaceBundle`] for subsequent compilations.
pub fn load_or_compile_upstream_interface<E>(
    package_name: &str,
    upstream_sources: &[UpstreamSourceUnit<'_>],
    compile_upstream: impl FnOnce() -> Result<Section6InterfaceBundle, E>,
) -> Result<UpstreamInterfaceLoadOutcome, E> {
    match load_retained_upstream_interface(package_name, upstream_sources) {
        Ok(cached) => Ok(UpstreamInterfaceLoadOutcome::StoreHit(cached)),
        Err(reason) => {
            let bundle = compile_upstream()?;
            let compiled =
                store_retained_upstream_interface(package_name, upstream_sources, &bundle)
                    .expect("freshly emitted Stage 07 Section 6 bundle must self-verify");
            Ok(UpstreamInterfaceLoadOutcome::FallbackFullCompile { reason, compiled })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;
    use symbol_resolved_trees::side_table::ResolveRefusalKind;
    use syntax_trees_to_symbol_resolved_trees::{
        ResolutionRequest, resolve_to_side_table_with_imported_interfaces,
    };

    fn compile_standalone_section6_bundle(source_text: &str) -> Section6InterfaceBundle {
        let mut syntax = syntax_trees::SyntaxTrees::default();
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add_with_metadata(
                std::path::PathBuf::from("upstream.omg"),
                source_text.to_owned(),
                std::path::PathBuf::new(),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let mut scratch = tokens::TokenScratch::default();
        let lexed = source_lexer::lex_unit_reusing(source_text, &mut scratch)
            .expect("upstream lex succeeds");
        source_parser::parse_with_origin(
            &mut syntax,
            source_id,
            Arc::from(source_text),
            None,
            &lexed,
        )
        .expect("upstream parse succeeds");
        let mut request = crate::SideTablePipelineRequest::from_syntax_trees(syntax);
        request.resolution.sources = Some(Arc::new(sources));
        let checked = crate::check_syntax_via_side_tables(request)
            .expect("upstream check_syntax_via_side_tables succeeds");
        checked_program_to_psi::emit_section6_interface_bundle_from_checked_program(
            checked.checked.program(),
        )
        .expect("Stage 07 Section 6 bundle emission succeeds")
    }

    fn synthesize_upstream_package(machine_count: usize) -> String {
        let mut source = String::with_capacity(machine_count * 220);
        source.push_str("public data Accumulator [copy] {\n    left: u64;\n    right: u64;\n}\n");
        for index in 0..machine_count {
            let offset = (index as u64) + 1;
            source.push_str(&format!(
                "public machine compute_{index}(value: u64) -> u64 {{\n\
                 \x20   let step_a: u64 = value +% {offset};\n\
                 \x20   let step_b: u64 = step_a +% 1;\n\
                 \x20   let acc: Accumulator = Accumulator {{ left: step_a, right: step_b }};\n\
                 \x20   acc.left +% acc.right\n\
                 }}\n"
            ));
        }
        source
    }

    #[test]
    fn section6_stage07_emit_cache_and_stage02_load_roundtrip() {
        let upstream_source = synthesize_upstream_package(8);
        let upstream_units = [UpstreamSourceUnit {
            relative_path: "upstream.omg",
            source_text: &upstream_source,
        }];

        // 1. Cold compile: misses cache, emits Stage 07 Section 6 bundle, and caches it.
        let mut compile_calls = 0usize;
        let first = load_or_compile_upstream_interface(
            "test_pkg_roundtrip",
            &upstream_units,
            || -> Result<Section6InterfaceBundle, String> {
                compile_calls += 1;
                Ok(compile_standalone_section6_bundle(&upstream_source))
            },
        )
        .expect("cold compile succeeds");
        assert!(!first.is_store_hit());
        assert_eq!(compile_calls, 1);

        // 2. Warm load: hits cache in O(interface size) with zero upstream compilation.
        let second = load_or_compile_upstream_interface(
            "test_pkg_roundtrip",
            &upstream_units,
            || -> Result<Section6InterfaceBundle, String> {
                compile_calls += 1;
                Ok(compile_standalone_section6_bundle(&upstream_source))
            },
        )
        .expect("warm cache hit succeeds");
        assert!(second.is_store_hit());
        assert_eq!(compile_calls, 1, "cache hit must not recompile upstream");

        let cached = second.interface();
        assert_eq!(
            cached.admitted.section().machine_summaries.len(),
            8,
            "Section 6 summary must record all 8 upstream machines"
        );
        let aligned_policy =
            InterfaceSummaryTrustPolicy::authorize_exact(cached.aligned_trust_artifact());
        let aligned_view = cached
            .open_aligned_view(&aligned_policy)
            .expect("64-byte-aligned PSIALN view opens with zero copies");
        assert_eq!(aligned_view.len(), 8);

        // 3. Downstream Stage 02 loads ONLY downstream source + cached Section 6 summary.
        let downstream_source = "public machine main_entry() -> u64 { 42 }";
        let request =
            crate::SideTablePipelineRequest::from_downstream_with_retained_upstream_interfaces(
                &[("downstream.omg", downstream_source)],
                &[Arc::clone(cached)],
            )
            .expect("downstream parse succeeds");
        assert_eq!(
            request.resolution.syntax.root_item_count(),
            1,
            "upstream AST must NOT be lexed or parsed when loading cached Section 6 interface"
        );
        let resolved = resolve_to_side_table_with_imported_interfaces(
            request.resolution,
            &request.imported_interfaces,
        );
        assert!(
            resolved.is_ok(),
            "Stage 02 resolution with imported Section 6 interface must succeed: {:?}",
            resolved.resolution_diagnostics()
        );
        assert_eq!(resolved.side_table.imported_interface_count(), 1);
        assert_eq!(resolved.side_table.imported_machine_summaries.len(), 8);
        for binding in &resolved.side_table.imported_symbol_bindings {
            assert_eq!(
                resolved.side_table.lookup_imported_symbol(binding.symbol),
                Some(binding)
            );
        }
        for machine in &resolved.side_table.imported_machine_summaries {
            assert_eq!(
                resolved
                    .side_table
                    .lookup_imported_machine_summary(machine.symbol),
                Some(machine)
            );
        }
    }

    #[test]
    fn section6_persistent_envelope_roundtrip_and_source_change_invalidation() {
        let upstream_v1 = synthesize_upstream_package(4);
        let units_v1 = [UpstreamSourceUnit {
            relative_path: "lib.omg",
            source_text: &upstream_v1,
        }];
        let bundle = compile_standalone_section6_bundle(&upstream_v1);
        let stored = store_retained_upstream_interface("test_pkg_envelope", &units_v1, &bundle)
            .expect("store succeeds");

        let envelope = encode_store_envelope(&stored);
        let decoded =
            decode_and_verify_store_envelope("test_pkg_envelope", stored.package_key, &envelope)
                .expect("persistent envelope roundtrip verifies cleanly");
        assert_eq!(decoded, *stored);

        // Changing a single byte in upstream source invalidates the cache key.
        let upstream_v2 = format!("{upstream_v1}\n// changed");
        let units_v2 = [UpstreamSourceUnit {
            relative_path: "lib.omg",
            source_text: &upstream_v2,
        }];
        assert_ne!(
            package_interface_source_key("test_pkg_envelope", &units_v1),
            package_interface_source_key("test_pkg_envelope", &units_v2)
        );
        assert_eq!(
            load_retained_upstream_interface("test_pkg_envelope", &units_v2),
            Err(InterfaceStoreMissReason::NotStored)
        );
    }

    #[test]
    fn section6_fail_closed_on_tampered_magic_version_abi_hash_content_sha256_and_untrusted() {
        let upstream = synthesize_upstream_package(3);
        let units = [UpstreamSourceUnit {
            relative_path: "tamper.omg",
            source_text: &upstream,
        }];
        let bundle = compile_standalone_section6_bundle(&upstream);
        let stored = store_retained_upstream_interface("test_pkg_tamper", &units, &bundle)
            .expect("store succeeds");
        let envelope = encode_store_envelope(&stored);

        // 1. Bad container magic -> fail closed.
        let mut bad_magic = envelope.clone();
        bad_magic[0] ^= 0xff;
        assert_eq!(
            decode_and_verify_store_envelope("test_pkg_tamper", stored.package_key, &bad_magic),
            Err(InterfaceStoreMissReason::InvalidContainerMagic)
        );

        // 2. Unsupported container version -> fail closed.
        let mut bad_version = envelope.clone();
        bad_version[8..10].copy_from_slice(&99u16.to_le_bytes());
        assert_eq!(
            decode_and_verify_store_envelope("test_pkg_tamper", stored.package_key, &bad_version),
            Err(InterfaceStoreMissReason::UnsupportedContainerVersion(99))
        );

        // 3. Truncated container -> fail closed.
        assert_eq!(
            decode_and_verify_store_envelope(
                "test_pkg_tamper",
                stored.package_key,
                &envelope[..32]
            ),
            Err(InterfaceStoreMissReason::TruncatedContainer)
        );

        // 4. Tampered payload byte -> integrity digest mismatch.
        let mut bad_digest = envelope.clone();
        bad_digest[STORE_HEADER_BYTES] ^= 0x01;
        assert_eq!(
            decode_and_verify_store_envelope("test_pkg_tamper", stored.package_key, &bad_digest),
            Err(InterfaceStoreMissReason::IntegrityDigestMismatch)
        );

        // 5. Direct PSISUM / PSIALN trust & tampering twins.
        let summary_policy = InterfaceSummaryTrustPolicy::authorize_exact(bundle.trust_artifact());
        let aligned_policy =
            InterfaceSummaryTrustPolicy::authorize_exact(bundle.aligned_trust_artifact());

        // 5a. Bad PSISUM magic.
        let mut bad_psisum_magic = bundle.section6_bytes.clone();
        bad_psisum_magic[0] = b'X';
        assert_eq!(
            admit_section6_interface_bytes(
                "test_pkg_tamper",
                stored.package_key,
                &bad_psisum_magic,
                bundle.aligned_summaries.as_bytes(),
                &summary_policy,
                &aligned_policy,
            ),
            Err(InterfaceStoreMissReason::SummaryVerificationFailed(
                InterfaceSummaryError::InvalidMagic
            ))
        );

        // 5b. Bad PSISUM version.
        let mut bad_psisum_version = bundle.section6_bytes.clone();
        bad_psisum_version[8..10].copy_from_slice(&77u16.to_le_bytes());
        assert_eq!(
            admit_section6_interface_bytes(
                "test_pkg_tamper",
                stored.package_key,
                &bad_psisum_version,
                bundle.aligned_summaries.as_bytes(),
                &summary_policy,
                &aligned_policy,
            ),
            Err(InterfaceStoreMissReason::SummaryVerificationFailed(
                InterfaceSummaryError::UnsupportedFormatMarker(77)
            ))
        );

        // 5c. Wrong abi_hash in trust policy -> fail closed.
        let mut wrong_abi = *bundle.trust_artifact().expected_abi_hash.as_bytes();
        wrong_abi[0] ^= 0x55;
        let wrong_abi_policy =
            InterfaceSummaryTrustPolicy::authorize_exact(TrustedInterfaceArtifact {
                semantic: bundle.trust_artifact().semantic,
                expected_abi_hash: InterfaceAbiDigest::from_bytes(wrong_abi),
                expected_content_sha256: bundle.trust_artifact().expected_content_sha256,
            });
        assert!(matches!(
            admit_section6_interface_bytes(
                "test_pkg_tamper",
                stored.package_key,
                &bundle.section6_bytes,
                bundle.aligned_summaries.as_bytes(),
                &wrong_abi_policy,
                &aligned_policy,
            ),
            Err(InterfaceStoreMissReason::SummaryVerificationFailed(
                InterfaceSummaryError::AbiHashMismatch { .. }
            ))
        ));

        // 5d. Wrong content_sha256 in trust policy -> fail closed.
        let mut wrong_sha = *bundle.trust_artifact().expected_content_sha256.as_bytes();
        wrong_sha[0] ^= 0xaa;
        let wrong_sha_policy =
            InterfaceSummaryTrustPolicy::authorize_exact(TrustedInterfaceArtifact {
                semantic: bundle.trust_artifact().semantic,
                expected_abi_hash: bundle.trust_artifact().expected_abi_hash,
                expected_content_sha256: InterfaceContentDigest::from_bytes(wrong_sha),
            });
        assert!(matches!(
            admit_section6_interface_bytes(
                "test_pkg_tamper",
                stored.package_key,
                &bundle.section6_bytes,
                bundle.aligned_summaries.as_bytes(),
                &wrong_sha_policy,
                &aligned_policy,
            ),
            Err(InterfaceStoreMissReason::SummaryVerificationFailed(
                InterfaceSummaryError::ContentDigestMismatch { .. }
            ))
        ));

        // 5e. Untrusted empty policy -> fail closed.
        assert!(matches!(
            admit_section6_interface_bytes(
                "test_pkg_tamper",
                stored.package_key,
                &bundle.section6_bytes,
                bundle.aligned_summaries.as_bytes(),
                &InterfaceSummaryTrustPolicy::default(),
                &aligned_policy,
            ),
            Err(InterfaceStoreMissReason::SummaryVerificationFailed(
                InterfaceSummaryError::UntrustedArtifact(_)
            ))
        ));

        // 5f. Bad PSIALN magic -> fail closed.
        let mut bad_psialn_magic = bundle.aligned_summaries.as_bytes().to_vec();
        bad_psialn_magic[0] = b'Z';
        assert_eq!(
            admit_section6_interface_bytes(
                "test_pkg_tamper",
                stored.package_key,
                &bundle.section6_bytes,
                &bad_psialn_magic,
                &summary_policy,
                &aligned_policy,
            ),
            Err(InterfaceStoreMissReason::AlignedViewVerificationFailed(
                InterfaceSummaryError::InvalidMagic
            ))
        );

        // 5g. Tampered 64-byte MachineSummary record inside PSIALN -> AbiHashMismatch.
        let mut bad_psialn_body = bundle.aligned_summaries.as_bytes().to_vec();
        bad_psialn_body[terminal_codec::ALIGNED_MACHINE_SUMMARY_HEADER_BYTES] ^= 0x01;
        assert!(matches!(
            admit_section6_interface_bytes(
                "test_pkg_tamper",
                stored.package_key,
                &bundle.section6_bytes,
                &bad_psialn_body,
                &summary_policy,
                &aligned_policy,
            ),
            Err(InterfaceStoreMissReason::AlignedViewVerificationFailed(
                InterfaceSummaryError::AbiHashMismatch { .. }
            ))
        ));

        // 6. Stage 02 negative twin: zero abi_hash commitment -> InvalidImportedInterface refusal.
        let mut invalid_stage02 = stored.stage02_imported_interface().clone();
        invalid_stage02.abi_hash = [0u8; 32];
        let resolved_invalid = resolve_to_side_table_with_imported_interfaces(
            ResolutionRequest::new(syntax_trees::SyntaxTrees::default()),
            &[invalid_stage02],
        );
        assert!(!resolved_invalid.is_ok());
        assert_eq!(
            resolved_invalid.side_table.resolve_refusals[0].kind,
            ResolveRefusalKind::InvalidImportedInterface
        );
    }

    #[test]
    fn section6_upstream_interface_loading_benchmark() {
        let upstream_source = synthesize_upstream_package(64);
        let downstream_source = "public machine downstream_entry() -> u64 { 7 }";
        let units = [UpstreamSourceUnit {
            relative_path: "upstream_64.omg",
            source_text: &upstream_source,
        }];

        // Warm up & produce verified Section 6 bundle + persistent envelope.
        let bundle = compile_standalone_section6_bundle(&upstream_source);
        let stored = store_retained_upstream_interface("bench_upstream_64", &units, &bundle)
            .expect("store succeeds");
        let envelope = encode_store_envelope(&stored);

        let iterations = 5usize;

        // BEFORE: full source compile of upstream + downstream (lex + parse + Stage 02..06).
        let before_start = Instant::now();
        for _ in 0..iterations {
            let _ = compile_standalone_section6_bundle(&upstream_source);
        }
        let before_us = before_start.elapsed().as_micros() / (iterations as u128);

        // AFTER (cold disk envelope decode + verify + Stage 02 downstream resolve):
        let after_disk_start = Instant::now();
        for _ in 0..iterations {
            let loaded = decode_and_verify_store_envelope(
                "bench_upstream_64",
                stored.package_key,
                &envelope,
            )
            .expect("envelope decode verifies");
            let request =
                crate::SideTablePipelineRequest::from_downstream_with_retained_upstream_interfaces(
                    &[("downstream.omg", downstream_source)],
                    &[Arc::new(loaded)],
                )
                .expect("downstream parse succeeds");
            let resolved = resolve_to_side_table_with_imported_interfaces(
                request.resolution,
                &request.imported_interfaces,
            );
            assert!(resolved.is_ok());
            assert_eq!(resolved.side_table.imported_machine_summaries.len(), 64);
        }
        let after_disk_us = after_disk_start.elapsed().as_micros() / (iterations as u128);

        // AFTER (warm in-process cache hit + Stage 02 downstream resolve):
        let after_mem_start = Instant::now();
        for _ in 0..iterations {
            let cached = load_retained_upstream_interface("bench_upstream_64", &units)
                .expect("in-process cache hit");
            let request =
                crate::SideTablePipelineRequest::from_downstream_with_retained_upstream_interfaces(
                    &[("downstream.omg", downstream_source)],
                    &[cached],
                )
                .expect("downstream parse succeeds");
            let resolved = resolve_to_side_table_with_imported_interfaces(
                request.resolution,
                &request.imported_interfaces,
            );
            assert!(resolved.is_ok());
            assert_eq!(resolved.side_table.imported_machine_summaries.len(), 64);
        }
        let after_mem_us = after_mem_start.elapsed().as_micros() / (iterations as u128);

        eprintln!(
            "SECTION6_BENCH (64 upstream machines): before_full_compile={} us/iter | after_disk_envelope_load={} us/iter ({:.1}x) | after_in_process_hit={} us/iter ({:.1}x) | psisum_bytes={} | psialn_bytes={}",
            before_us,
            after_disk_us,
            (before_us as f64) / (after_disk_us.max(1) as f64),
            after_mem_us,
            (before_us as f64) / (after_mem_us.max(1) as f64),
            bundle.section6_bytes.len(),
            bundle.aligned_summaries.as_bytes().len(),
        );
        assert!(
            after_disk_us < before_us,
            "Section 6 envelope load ({after_disk_us} us) should beat full source compile ({before_us} us)"
        );
    }
}
