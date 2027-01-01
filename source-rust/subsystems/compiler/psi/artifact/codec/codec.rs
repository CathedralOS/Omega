// Owns whole-artifact envelope encoding (`CanonicalTerminalArtifact`) and
// retained execution-code views (`execution_code`). An immutable
// `ClosedTerminalModule` is the single source of semantic identity; borrowing
// or retaining it through `Arc` never creates a second module/identity pair
// that a later consumer has to reconcile.
//
// On wire (`PSIART\0\0`), an artifact packs the semantic module, optimization
// execution record, optional debug map, and optional
// publication section (entry metadata plus operation evidence seals). On
// decode, we charge one `LoadAccount` for the whole envelope and every
// section's parse + re-encode pass, then reject any section whose canonical
// re-encoding differs byte-for-byte from the received slice.
//
// Scope boundary: portable artifacts (`CanonicalTerminalArtifact`) refuse
// invocation-local code (`invocation_scope().is_some()`), while
// `InvocationTerminalCode` requires an invocation scope so local-code owners
// can never leak into a portable artifact envelope.

use crate::cursor::Cursor;
use terminal_psi::TerminalModule;

use crate::{
    ArtifactManifestError, ClosedTerminalModule, CodecError, DebugMapError,
    PsiOptimizationExecutionRecord, PsiOptimizationExecutionRecordDecodeError,
    TerminalArtifactManifest, TerminalDebugMap, decode_psi_optimization_execution_record,
    encode_debug_map, encode_psi_optimization_execution_record,
};

// @Volatile: magic and format markers must match the envelope table in
// `../wire/encoding.md` (enforced by `wire_guide_lists_both_artifact_envelopes`).
const ARTIFACT_MAGIC: &[u8; 8] = b"PSIART\0\0";
const ARTIFACT_FORMAT_MARKER: u16 = 5;

/// Borrowed ranges of one saved Psi envelope, including any proof ledger.
/// Parsing validates the envelope and host byte limit only. The ranges
/// contain encoded, untrusted data until decode checks their contents.
/// The caller may supply a read-only mapping or an in-memory slice.
pub struct EncodedPsiSections<'input> {
    bytes: &'input [u8],
    semantic_bytes: &'input [u8],
    optimization_bytes: &'input [u8],
    debug_bytes: Option<&'input [u8]>,
    publication: Option<&'input [u8]>,
    named_mathematical_exports: Option<&'input [u8]>,
    ledger: &'input [u8],
    account: terminal_wire::LoadAccount,
}

impl<'input> EncodedPsiSections<'input> {
    pub fn parse(
        bytes: &'input [u8],
        limits: terminal_wire::PsiLoadLimits,
    ) -> Result<Self, CanonicalTerminalArtifactError> {
        let account = terminal_wire::LoadAccount::open(limits, bytes.len())
            .map_err(CanonicalTerminalArtifactError::Semantic)?;
        let mut cursor = Cursor::new(bytes);
        if cursor.take(ARTIFACT_MAGIC.len())? != ARTIFACT_MAGIC {
            return Err(CanonicalTerminalArtifactEnvelopeError::InvalidMagic.into());
        }
        let marker = cursor.u16()?;
        if marker != ARTIFACT_FORMAT_MARKER {
            return Err(
                CanonicalTerminalArtifactEnvelopeError::UnsupportedFormatMarker(marker).into(),
            );
        }
        let semantic_len = section_len(&mut cursor, "semantic")?;
        let optimization_len = section_len(&mut cursor, "optimization")?;
        let debug_len = match cursor.byte()? {
            0 => None,
            1 => Some(section_len(&mut cursor, "debug")?),
            tag => return Err(CanonicalTerminalArtifactEnvelopeError::InvalidDebugTag(tag).into()),
        };
        let publication_len = section_len(&mut cursor, "publication")?;
        let named_mathematical_exports_len =
            section_len(&mut cursor, "named mathematical exports")?;
        let semantic_bytes = cursor.take(semantic_len)?;
        let optimization_bytes = cursor.take(optimization_len)?;
        let debug_bytes = debug_len.map(|len| cursor.take(len)).transpose()?;
        let publication = (publication_len != 0)
            .then(|| cursor.take(publication_len))
            .transpose()?;
        let named_mathematical_exports = (named_mathematical_exports_len != 0)
            .then(|| cursor.take(named_mathematical_exports_len))
            .transpose()?;
        let remaining = cursor.remaining();
        let prefix = bytes.len() - remaining;
        if remaining != 0 && !bytes[prefix..].starts_with(b"PSIALN\0\0") {
            return Err(CanonicalTerminalArtifactEnvelopeError::TrailingBytes(remaining).into());
        }

        Ok(Self {
            bytes,
            semantic_bytes,
            optimization_bytes,
            debug_bytes,
            publication,
            named_mathematical_exports,
            ledger: &bytes[prefix..],
            account,
        })
    }

    pub fn semantic(&self) -> &'input [u8] {
        self.semantic_bytes
    }
    pub fn optimization(&self) -> &'input [u8] {
        self.optimization_bytes
    }
    pub fn debug(&self) -> Option<&'input [u8]> {
        self.debug_bytes
    }
    pub fn publication(&self) -> Option<&'input [u8]> {
        self.publication
    }
    pub fn named_mathematical_exports(&self) -> Option<&'input [u8]> {
        self.named_mathematical_exports
    }
    pub fn ledger(&self) -> &'input [u8] {
        self.ledger
    }

    pub fn decode(self) -> Result<CanonicalTerminalArtifact, CanonicalTerminalArtifactError> {
        CanonicalTerminalArtifact::decode_sections(self)
    }
}

/// Facts needed to reopen a published program after the producing process exits.
///
/// Stores the canonical compressed `metadata_len || metadata || PSIOEVD\0` wire
/// section directly and populates `evidence` lazily on demand so published
/// artifacts never hold hundreds of megabytes of unpacked proof seals in RAM.
#[derive(Debug, Clone)]
struct PublicationSection {
    metadata: std::sync::Arc<psi_publication_records::PublishedEntryMetadata>,
    metadata_bytes: std::sync::Arc<[u8]>, // Eagerly encoded & limit-checked entry metadata bytes.
    has_evidence: bool,
    seals_origin: Option<std::sync::Weak<Vec<crate::ObligationEvidenceSeal>>>, // Zero-retention identity token for `with_publication_from_prior`.
    evidence: std::sync::Arc<std::sync::OnceLock<crate::EncodedOperationEvidence>>,
    wire_bytes: std::sync::Arc<std::sync::OnceLock<Vec<u8>>>, // Canonical `metadata_len || metadata || PSIOEVD\0`.
    rebind_seed: Option<(
        std::sync::Arc<std::sync::OnceLock<Vec<u8>>>,
        terminal_psi::TerminalPsiIdentity,
    )>, // Optional prior lazily-encoded section sharing identical seal bytes (patch 34-byte header only).
}

#[derive(Debug, Clone, Copy)]
pub struct TerminalArtifactView<'artifact> {
    closed: &'artifact ClosedTerminalModule,
}

impl<'artifact> TerminalArtifactView<'artifact> {
    pub fn module(self) -> &'artifact TerminalModule {
        self.closed.module()
    }

    pub const fn closed_module(self) -> &'artifact ClosedTerminalModule {
        self.closed
    }

    pub fn identity(self) -> terminal_psi::TerminalPsiIdentity {
        self.closed.identity()
    }
}

/// A rewrite commits to the checked input before its storage is released.
/// Binding the output later requires only this identity and the selections.
#[derive(Clone, Debug)]
pub struct PendingOptimization {
    selections: optimization::PsiOptimizationSelections,
    input: terminal_psi::TerminalPsiIdentity,
}

impl PendingOptimization {
    pub fn new(
        selections: optimization::PsiOptimizationSelections,
        input: &TerminalModule,
    ) -> Result<Self, CodecError> {
        if selections.is_empty() {
            return Err(CodecError::MalformedStructuralFoundation(
                "a rewrite requires selected optimizations",
            ));
        }
        Ok(Self {
            selections,
            input: terminal_wire::terminal_psi_identity(input)?,
        })
    }
}

struct ArtifactHeaders {
    optimization_bytes: Vec<u8>,
    optimization: PsiOptimizationExecutionRecord,
    base_manifest: TerminalArtifactManifest,
}

impl ArtifactHeaders {
    fn new(
        semantic: terminal_psi::TerminalPsiIdentity,
        optimization: PsiOptimizationExecutionRecord,
        debug: Option<&[u8]>,
    ) -> Result<Self, CanonicalTerminalArtifactError> {
        let base_manifest =
            terminal_wire::sealing::manifest_for_semantic(semantic, &optimization, None, debug)
                .map_err(CanonicalTerminalArtifactError::Manifest)?;
        Ok(Self {
            optimization_bytes: encode_psi_optimization_execution_record(&optimization),
            optimization,
            base_manifest,
        })
    }
}

#[derive(Debug, Clone)]
struct NamedMathematicalExportsSection {
    exports: std::sync::Arc<crate::NamedMathematicalExports>,
    wire_bytes: std::sync::Arc<[u8]>,
}

#[derive(Clone)]
#[must_use = "a canonical Terminal artifact owns the Psi-to-Omega handoff bytes"]
pub struct CanonicalTerminalArtifact {
    ledger_bytes: Option<std::sync::Arc<std::sync::OnceLock<Vec<u8>>>>,
    ledger: Option<std::sync::Arc<crate::proof_ledger::ProofLedger>>,
    headers: std::sync::Arc<std::sync::OnceLock<ArtifactHeaders>>,
    pending: Option<PendingOptimization>,
    debug_bytes: Option<std::sync::Arc<[u8]>>, // Validated canonical debug-map bytes, if present.
    published_manifest: std::sync::Arc<std::sync::OnceLock<TerminalArtifactManifest>>, // Lazily populated when `publication` or `named_mathematical_exports` is present.
    publication: Option<PublicationSection>,
    named_mathematical_exports: Option<NamedMathematicalExportsSection>,
    semantic_module: std::sync::Arc<ClosedTerminalModule>, // Always portable (`invocation_scope().is_none()`).
}

// Cloned artifacts share immutable `Arc<[u8]>` buffers, so pointer+length
// equality avoids scanning megabytes of identical bytes.
fn slice_eq_fast(left: &[u8], right: &[u8]) -> bool {
    (left.len() == right.len() && left.as_ptr() == right.as_ptr()) || left == right
}

impl PartialEq for CanonicalTerminalArtifact {
    fn eq(&self, other: &Self) -> bool {
        let debug_eq = match (&self.debug_bytes, &other.debug_bytes) {
            (None, None) => true,
            (Some(left), Some(right)) => slice_eq_fast(left, right),
            _ => false,
        };
        let exports_eq = match (
            &self.named_mathematical_exports,
            &other.named_mathematical_exports,
        ) {
            (None, None) => true,
            (Some(left), Some(right)) => slice_eq_fast(&left.wire_bytes, &right.wire_bytes),
            _ => false,
        };
        self.manifest() == other.manifest()
            && slice_eq_fast(self.semantic_bytes(), other.semantic_bytes())
            && slice_eq_fast(self.optimization_bytes(), other.optimization_bytes())
            && debug_eq
            && exports_eq
    }
}

impl Eq for CanonicalTerminalArtifact {}

impl std::fmt::Debug for CanonicalTerminalArtifact {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("CanonicalTerminalArtifact")
            .field(
                "manifest",
                &self.headers.get().map(|headers| headers.base_manifest),
            )
            .field("has_publication", &self.publication.is_some())
            .field(
                "has_named_mathematical_exports",
                &self.named_mathematical_exports.is_some(),
            )
            .field(
                "debug_byte_count",
                &self.debug_bytes.as_deref().map(<[u8]>::len),
            )
            .finish_non_exhaustive()
    }
}

impl CanonicalTerminalArtifact {
    pub fn from_parts(
        semantic_module: TerminalModule,
        optimization: PsiOptimizationExecutionRecord,
        debug_map: Option<&TerminalDebugMap>,
    ) -> Result<Self, CanonicalTerminalArtifactError> {
        let closed = ClosedTerminalModule::new(semantic_module)
            .map_err(CanonicalTerminalArtifactError::Semantic)?;
        Self::from_closed_parts(closed, optimization, debug_map)
    }

    pub fn from_closed_parts(
        closed: ClosedTerminalModule,
        optimization: PsiOptimizationExecutionRecord,
        debug_map: Option<&TerminalDebugMap>,
    ) -> Result<Self, CanonicalTerminalArtifactError> {
        Self::require_portable_scope(&closed)?;
        let debug_bytes = debug_map
            .map(|map| encode_debug_map(closed.module(), map))
            .transpose()
            .map_err(CanonicalTerminalArtifactError::Debug)?;
        Self::from_validated_sections(closed, optimization, debug_bytes.map(Into::into))
    }

    /// Derive the target image from this artifact's own validated debug
    /// section. Publication evidence is rebound separately by the caller.
    pub fn with_folded_constants(
        &self,
        folded: terminal_psi::FoldedConstantClosure,
    ) -> Result<Self, CanonicalTerminalArtifactError> {
        let closed = self
            .closed_module()
            .with_folded_constants(folded)
            .map_err(CanonicalTerminalArtifactError::Semantic)?;
        let identity = closed.identity();
        let record = PsiOptimizationExecutionRecord::new(Default::default(), identity, identity)
            .map_err(|error| {
                CanonicalTerminalArtifactError::Manifest(ArtifactManifestError::Optimization(error))
            })?;
        let debug = self
            .debug_bytes
            .as_ref()
            .map(|bytes| {
                let prior = self.view().identity();
                if prior == identity {
                    return Ok(bytes.clone());
                }
                terminal_wire::sealing::rebind_debug_fingerprint(
                    bytes,
                    prior,
                    identity.program_fingerprint,
                )
            })
            .transpose()
            .map_err(CanonicalTerminalArtifactError::Debug)?;
        let mut rebound = Self::from_validated_sections(closed, record, debug)?;
        rebound.named_mathematical_exports = self.named_mathematical_exports.clone();
        Ok(rebound)
    }

    /// Rebind this artifact's primary entry root for `target_name` to `entry`
    /// so a single entry from a checked test cohort can be isolated without
    /// re-running source compilation.
    pub fn with_program_entry(
        &self,
        target_name: &str,
        entry: semantic_vocabulary::MachineId,
    ) -> Result<Self, CanonicalTerminalArtifactError> {
        let closed = self
            .closed_module()
            .with_program_entry(target_name, entry)
            .map_err(CanonicalTerminalArtifactError::Semantic)?;
        let identity = closed.identity();
        let record = PsiOptimizationExecutionRecord::new(Default::default(), identity, identity)
            .map_err(|error| {
                CanonicalTerminalArtifactError::Manifest(ArtifactManifestError::Optimization(error))
            })?;
        let debug = self
            .debug_bytes
            .as_ref()
            .map(|bytes| {
                let prior = self.view().identity();
                if prior == identity {
                    return Ok(bytes.clone());
                }
                terminal_wire::sealing::rebind_debug_fingerprint(
                    bytes,
                    prior,
                    identity.program_fingerprint,
                )
            })
            .transpose()
            .map_err(CanonicalTerminalArtifactError::Debug)?;
        let mut rebound = Self::from_validated_sections(closed, record, debug)?;
        rebound.named_mathematical_exports = self.named_mathematical_exports.clone();
        if let Some(prior_section) = &self.publication {
            if !rebound.validate_publication_metadata(&prior_section.metadata) {
                return Err(CanonicalTerminalArtifactEnvelopeError::InvalidPublication.into());
            }
            let _ = Self::publication_bytes(prior_section);
            rebound.publication = Some(PublicationSection {
                metadata: std::sync::Arc::clone(&prior_section.metadata),
                metadata_bytes: std::sync::Arc::clone(&prior_section.metadata_bytes),
                has_evidence: prior_section.has_evidence,
                seals_origin: prior_section.seals_origin.clone(),
                evidence: std::sync::Arc::new(std::sync::OnceLock::new()),
                wire_bytes: std::sync::Arc::new(std::sync::OnceLock::new()),
                rebind_seed: Some((std::sync::Arc::clone(&prior_section.wire_bytes), identity)),
            });
        }
        Ok(rebound)
    }

    fn require_portable_scope(
        closed: &ClosedTerminalModule,
    ) -> Result<(), CanonicalTerminalArtifactError> {
        if !closed.is_portable() {
            return Err(CanonicalTerminalArtifactError::Semantic(
                CodecError::MalformedStructuralFoundation(
                    "invocation code cannot enter a portable Terminal artifact",
                ),
            ));
        }
        Ok(())
    }

    fn from_validated_sections(
        closed: ClosedTerminalModule,
        optimization: PsiOptimizationExecutionRecord,
        debug_bytes: Option<std::sync::Arc<[u8]>>,
    ) -> Result<Self, CanonicalTerminalArtifactError> {
        // Independently supplied sections must agree before admission.
        let headers =
            ArtifactHeaders::new(closed.identity(), optimization, debug_bytes.as_deref())?;
        Ok(Self {
            headers: std::sync::Arc::new(std::sync::OnceLock::from(headers)),
            pending: None,
            debug_bytes,
            published_manifest: Default::default(),
            publication: None,
            named_mathematical_exports: None,
            ledger: None,
            ledger_bytes: None,
            semantic_module: std::sync::Arc::new(closed),
        })
    }

    /// For a local check the execution record names this exact output by construction.
    pub fn from_checked_output(
        closed: ClosedTerminalModule,
        pending: Option<PendingOptimization>,
    ) -> Result<Self, CanonicalTerminalArtifactError> {
        Self::require_portable_scope(&closed)?;
        if closed.requires_host_trust() {
            return Err(CanonicalTerminalArtifactEnvelopeError::InvalidPublication.into());
        }
        Ok(Self {
            headers: Default::default(),
            pending,
            debug_bytes: None,
            published_manifest: Default::default(),
            publication: None,
            named_mathematical_exports: None,
            ledger: None,
            ledger_bytes: None,
            semantic_module: std::sync::Arc::new(closed),
        })
    }

    fn headers(&self) -> &ArtifactHeaders {
        self.headers.get_or_init(|| {
            let output = self.semantic_module.identity();
            let (selections, input) = match &self.pending {
                Some(pending) => (pending.selections.clone(), pending.input),
                None => (Default::default(), output),
            };
            let record = PsiOptimizationExecutionRecord::new(selections, input, output)
                .expect("unchanged identity or nonempty rewrite");
            ArtifactHeaders::new(output, record, None).expect("record names this exact output")
        })
    }

    fn publication_bytes(section: &PublicationSection) -> &[u8] {
        section.wire_bytes.get_or_init(|| {
            if let Some((prior_wire, target_identity)) = &section.rebind_seed
                && let Some(prior_bytes) = prior_wire.get()
            {
                let mut cloned = prior_bytes.clone();
                if section.has_evidence {
                    // Offset: 8 (metadata_len) + metadata_bytes + 8 (PSIOEVD\0) + 2 (format marker).
                    let identity_offset = 8 + section.metadata_bytes.len() + 10;
                    debug_assert!(cloned.len() >= identity_offset + 34);
                    cloned[identity_offset..identity_offset + 2]
                        .copy_from_slice(&target_identity.vocabulary_marker.get().to_le_bytes());
                    cloned[identity_offset + 2..identity_offset + 34]
                        .copy_from_slice(target_identity.program_fingerprint.as_bytes());
                }
                return cloned;
            }
            let mut bytes = Vec::with_capacity(8 + section.metadata_bytes.len());
            encode_section_len(&mut bytes, section.metadata_bytes.len());
            bytes.extend_from_slice(&section.metadata_bytes);
            if section.has_evidence
                && let Some(encoded) = section.evidence.get()
            {
                let encoded_bytes = crate::encode_operation_evidence(encoded.evidence())
                    .expect("validated operation evidence must encode canonically");
                bytes.extend_from_slice(&encoded_bytes);
            }
            bytes
        })
    }

    fn validate_publication_metadata(
        &self,
        metadata: &psi_publication_records::PublishedEntryMetadata,
    ) -> bool {
        if let Some(facts) = self.semantic_module.publication_facts() {
            let entry_ids: Vec<terminal_psi::TerminalIdentityIndex> =
                facts.entry_declarations.iter().map(|&(id, _)| id).collect();
            let calling_ids: Vec<Option<terminal_psi::TerminalIdentityIndex>> = facts
                .calling_policy_requests
                .iter()
                .map(|row| row.as_ref().map(|&(id, _)| id))
                .collect();
            return metadata.validate_declarations_against_facts(
                &facts.machine_ids,
                &facts.unoptimized_machine_ids,
                &entry_ids,
                &calling_ids,
            );
        }
        metadata.validate_declarations(self.semantic_module())
    }

    pub fn with_publication(
        mut self,
        metadata: std::sync::Arc<psi_publication_records::PublishedEntryMetadata>,
        evidence: Option<std::sync::Arc<crate::EvidenceSeals>>,
    ) -> Result<Self, CanonicalTerminalArtifactError> {
        if self.publication.is_some()
            || !self.validate_publication_metadata(&metadata)
            || evidence
                .as_ref()
                .is_some_and(|evidence| evidence.module != self.view().identity())
        {
            return Err(CanonicalTerminalArtifactEnvelopeError::InvalidPublication.into());
        }
        let encode_metadata = || {
            record_storage::encode(metadata.as_ref(), Default::default()).map_err(|error| {
                CanonicalTerminalArtifactError::Publication(error.to_string().into())
            })
        };
        let has_evidence = evidence.is_some();
        let seals_origin = evidence.as_ref().map(|ev| ev.seals.downgrade());
        // Keep the serial path single-buffered. Parallel encoders own separate
        // buffers and commit in wire order, with metadata errors taking precedence.
        let (metadata_bytes, bytes) = if worker_budget::current_workers() > 1
            && let Some(evidence) = evidence
        {
            let (metadata_result, evidence_result) = worker_budget::join(encode_metadata, || {
                let mut encoded = Vec::new();
                crate::EncodedOperationEvidence::encode_into_bytes(evidence, &mut encoded)?;
                Ok::<_, CodecError>(encoded)
            });
            let metadata_bytes = metadata_result?;
            let encoded = evidence_result.map_err(CanonicalTerminalArtifactError::Semantic)?;
            let mut bytes = Vec::with_capacity(8 + metadata_bytes.len() + encoded.len());
            encode_section_len(&mut bytes, metadata_bytes.len());
            bytes.extend_from_slice(&metadata_bytes);
            bytes.extend_from_slice(&encoded);
            (metadata_bytes, bytes)
        } else {
            let metadata_bytes = encode_metadata()?;
            let mut bytes = Vec::with_capacity(8 + metadata_bytes.len());
            encode_section_len(&mut bytes, metadata_bytes.len());
            bytes.extend_from_slice(&metadata_bytes);
            if let Some(evidence) = evidence {
                crate::EncodedOperationEvidence::encode_into_bytes(evidence, &mut bytes)
                    .map_err(CanonicalTerminalArtifactError::Semantic)?;
            }
            (metadata_bytes, bytes)
        };
        let metadata_bytes: std::sync::Arc<[u8]> = metadata_bytes.into();
        let wire_bytes = std::sync::OnceLock::new();
        let _ = wire_bytes.set(bytes);
        self.published_manifest = std::sync::Arc::new(std::sync::OnceLock::new());
        self.ledger = None;
        self.ledger_bytes = None;
        self.publication = Some(PublicationSection {
            metadata,
            metadata_bytes,
            has_evidence,
            seals_origin,
            evidence: std::sync::Arc::new(std::sync::OnceLock::new()),
            wire_bytes: std::sync::Arc::new(wire_bytes),
            rebind_seed: None,
        });
        Ok(self)
    }

    /// Reattaches publication metadata and an unchanged immutable seal bundle
    /// from `prior` without re-encoding metadata, re-verifying seals, or
    /// re-encoding the `PSIOEVD\0` seal payload.
    pub fn with_publication_from_prior(
        mut self,
        prior: &Self,
        evidence: Option<std::sync::Arc<crate::EvidenceSeals>>,
    ) -> Result<Self, CanonicalTerminalArtifactError> {
        let Some(prior_section) = &prior.publication else {
            return Err(CanonicalTerminalArtifactEnvelopeError::InvalidPublication.into());
        };
        let target_identity = self.view().identity();
        if self.publication.is_some()
            || !self.validate_publication_metadata(&prior_section.metadata)
            || evidence
                .as_ref()
                .is_some_and(|evidence| evidence.module != target_identity)
        {
            return Err(CanonicalTerminalArtifactEnvelopeError::InvalidPublication.into());
        }
        if prior_section.has_evidence != evidence.is_some() {
            return Err(CanonicalTerminalArtifactEnvelopeError::InvalidPublication.into());
        }
        let evidence_cell = std::sync::Arc::new(std::sync::OnceLock::new());
        let seals_origin = if let Some(new_evidence) = evidence {
            let origin = new_evidence.seals.downgrade();
            if let Some(prior_encoded) = prior_section.evidence.get() {
                let rebound = prior_encoded
                    .rebind_module(new_evidence)
                    .ok_or(CanonicalTerminalArtifactEnvelopeError::InvalidPublication)?;
                let _ = evidence_cell.set(rebound);
            } else if prior_section
                .seals_origin
                .as_ref()
                .is_some_and(|weak| new_evidence.seals.matches_weak(weak))
                && prior_section.wire_bytes.get().is_some()
            {
                // `prior` already verified and compressed this exact seal
                // allocation into `prior_section.wire_bytes`; keep `evidence_cell`
                // empty so rebinding retains zero unpacked seals in RAM.
            } else {
                return Err(CanonicalTerminalArtifactEnvelopeError::InvalidPublication.into());
            }
            Some(origin)
        } else {
            None
        };
        let rebind_seed = Some((
            std::sync::Arc::clone(&prior_section.wire_bytes),
            target_identity,
        ));
        self.published_manifest = std::sync::Arc::new(std::sync::OnceLock::new());
        self.ledger = None;
        self.ledger_bytes = None;
        self.publication = Some(PublicationSection {
            metadata: std::sync::Arc::clone(&prior_section.metadata),
            metadata_bytes: std::sync::Arc::clone(&prior_section.metadata_bytes),
            has_evidence: prior_section.has_evidence,
            seals_origin,
            evidence: evidence_cell,
            wire_bytes: std::sync::Arc::new(std::sync::OnceLock::new()),
            rebind_seed,
        });
        Ok(self)
    }

    pub fn publication_metadata(
        &self,
    ) -> Option<&std::sync::Arc<psi_publication_records::PublishedEntryMetadata>> {
        self.publication.as_ref().map(|section| &section.metadata)
    }

    /// Attaches the optional versioned `PSIMEX\0\0` named mathematical exports
    /// section to this artifact, hashing it into `TerminalArtifactManifest` and
    /// preserving it independently of Section 6 `PSIALN\0\0`.
    pub fn with_named_mathematical_exports(
        mut self,
        exports: std::sync::Arc<crate::NamedMathematicalExports>,
    ) -> Result<Self, CanonicalTerminalArtifactError> {
        if self.named_mathematical_exports.is_some() {
            return Err(CanonicalTerminalArtifactEnvelopeError::InvalidPublication.into());
        }
        let wire_bytes = crate::encode_named_mathematical_exports(exports.as_ref())
            .map_err(CanonicalTerminalArtifactError::Semantic)?;
        self.published_manifest = std::sync::Arc::new(std::sync::OnceLock::new());
        self.ledger = None;
        self.ledger_bytes = None;
        self.named_mathematical_exports = Some(NamedMathematicalExportsSection {
            exports,
            wire_bytes: wire_bytes.into(),
        });
        Ok(self)
    }

    pub fn named_mathematical_exports(
        &self,
    ) -> Option<&std::sync::Arc<crate::NamedMathematicalExports>> {
        self.named_mathematical_exports
            .as_ref()
            .map(|section| &section.exports)
    }

    pub fn named_mathematical_exports_bytes(&self) -> Option<&[u8]> {
        self.named_mathematical_exports
            .as_ref()
            .map(|section| section.wire_bytes.as_ref())
    }

    pub fn calling_declaration_owner(
        &self,
        subject: crate::TerminalExecutionView<'_>,
        declaration: terminal_psi::TerminalIdentityIndex,
    ) -> Result<semantic_vocabulary::compiler_evaluation::DeclarationCustody, String> {
        if !std::ptr::eq(subject.module(), self.semantic_module()) {
            return Err(
                "source declaration custody belongs to another program or invocation".into(),
            );
        }
        self.publication_metadata()
            .ok_or_else(|| {
                "saved Psi lacks calling declaration owners; recompile it to publish them"
                    .to_owned()
            })?
            .calling_schema_custody(declaration)
    }

    pub fn published_evidence(&self) -> Option<&std::sync::Arc<crate::EvidenceSeals>> {
        self.encoded_evidence()
            .map(crate::EncodedOperationEvidence::evidence)
    }

    pub fn encoded_evidence(&self) -> Option<&crate::EncodedOperationEvidence> {
        let section = self.publication.as_ref()?;
        if !section.has_evidence {
            return None;
        }
        Some(section.evidence.get_or_init(|| {
            let wire = Self::publication_bytes(section);
            let psioevd_offset = 8 + section.metadata_bytes.len();
            crate::EncodedOperationEvidence::decode(&wire[psioevd_offset..])
                .expect("validated publication PSIOEVD section must decode")
        }))
    }

    /// This is a proof-search input only. No host trust is inherited.
    pub fn proof_ledger(&self) -> Option<&std::sync::Arc<crate::proof_ledger::ProofLedger>> {
        self.ledger.as_ref()
    }

    pub fn with_proof_ledger(mut self, ledger: crate::proof_ledger::ProofLedger) -> Self {
        self.ledger = None;
        self.ledger_bytes = None;
        self.ledger_bytes = self.with_encoded_sections(|sections| {
            ledger
                .encode(sections, self.view().identity())
                .map(|bytes| std::sync::Arc::new(std::sync::OnceLock::from(bytes)))
        });
        self
    }

    /// Borrows every wire section of this artifact in canonical envelope order
    /// without concatenating them into a contiguous buffer.
    pub fn with_encoded_sections<Result>(
        &self,
        consume: impl FnOnce(&[&[u8]]) -> Result,
    ) -> Result {
        let semantic = self.semantic_bytes();
        let optimization = self.optimization_bytes();
        let debug = self.debug_bytes.as_deref();
        let publication = self.publication.as_ref().map(Self::publication_bytes);
        let named_mathematical_exports = self.named_mathematical_exports_bytes();
        // Maximum header size: 8 magic + 2 marker + 8 sem_len + 8 opt_len + 9 debug_hdr + 8 pub_len + 8 math_exports_len = 51.
        let mut header = [0u8; 51];
        let mut cursor = 0usize;
        let push = |header: &mut [u8; 51], cursor: &mut usize, slice: &[u8]| {
            header[*cursor..*cursor + slice.len()].copy_from_slice(slice);
            *cursor += slice.len();
        };
        let push_len = |header: &mut [u8; 51], cursor: &mut usize, len: usize| {
            let bytes = u64::try_from(len)
                .expect("an in-memory Terminal artifact section fits u64")
                .to_le_bytes();
            header[*cursor..*cursor + bytes.len()].copy_from_slice(&bytes);
            *cursor += bytes.len();
        };
        push(&mut header, &mut cursor, ARTIFACT_MAGIC);
        push(
            &mut header,
            &mut cursor,
            &ARTIFACT_FORMAT_MARKER.to_le_bytes(),
        );
        push_len(&mut header, &mut cursor, semantic.len());
        push_len(&mut header, &mut cursor, optimization.len());
        match debug {
            None => push(&mut header, &mut cursor, &[0]),
            Some(debug_bytes) => {
                push(&mut header, &mut cursor, &[1]);
                push_len(&mut header, &mut cursor, debug_bytes.len());
            }
        }
        push_len(&mut header, &mut cursor, publication.map_or(0, <[u8]>::len));
        push_len(
            &mut header,
            &mut cursor,
            named_mathematical_exports.map_or(0, <[u8]>::len),
        );
        let mut sections: [&[u8]; 7] = [
            &header[..cursor],
            semantic,
            optimization,
            &[],
            &[],
            &[],
            &[],
        ];
        let mut section_count = 3usize;
        if let Some(debug_bytes) = debug {
            sections[section_count] = debug_bytes;
            section_count += 1;
        }
        if let Some(publication_bytes) = publication {
            sections[section_count] = publication_bytes;
            section_count += 1;
        }
        if let Some(exports_bytes) = named_mathematical_exports {
            sections[section_count] = exports_bytes;
            section_count += 1;
        }
        if let Some(ledger) = &self.ledger_bytes {
            let encoded = ledger.get_or_init(|| {
                self.ledger
                    .as_ref()
                    .expect("received ledger")
                    .encode(&sections[..section_count], self.view().identity())
                    .expect("validated ledger must encode")
            });
            sections[section_count] = encoded;
            section_count += 1;
        }
        consume(&sections[..section_count])
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        self.with_encoded_sections(|sections| {
            let capacity = sections
                .iter()
                .fold(0usize, |total, section| total.saturating_add(section.len()));
            let mut bytes = Vec::with_capacity(capacity);
            for section in sections {
                bytes.extend_from_slice(section);
            }
            bytes
        })
    }

    fn parse_ledger_prefix_and_identity(
        bytes: &[u8],
        limits: terminal_wire::PsiLoadLimits,
        charge_work: bool,
    ) -> Option<(usize, terminal_psi::TerminalPsiIdentity, Option<Box<[u8]>>)> {
        let mut sections = EncodedPsiSections::parse(bytes, limits).ok()?;
        let remaining = sections.ledger.len();
        if remaining == 0 {
            return None;
        }
        if charge_work {
            sections
                .account
                .charge(
                    "decode proof ledger",
                    u64::try_from(bytes.len()).unwrap_or(u64::MAX),
                )
                .ok()?;
        }
        let prefix = bytes.len() - remaining;
        let identity =
            terminal_wire::sealing::portable_semantic_identity(sections.semantic_bytes).ok()?;
        // Section 6's whole-file BLAKE3 commitment already covers Section 4
        // (`publication`). Retain its raw `PSIOEVD\0` slice lazily so Pass 2
        // can reuse post-optimization operation seals on warm builds without
        // paying any decode cost when Pass 1 certificates already match.
        let publication_psioevd = sections.publication().and_then(|publication| {
            let mut fields = Cursor::new(publication);
            let metadata_len = section_len(&mut fields, "publication declarations").ok()?;
            fields.take(metadata_len).ok()?;
            if fields.remaining() == 0 {
                return None;
            }
            fields.take(fields.remaining()).ok().map(Box::<[u8]>::from)
        });
        Some((prefix, identity, publication_psioevd))
    }

    /// Decodes only the optional Section 6 proof ledger (`PSIALN\0\0`) from a
    /// published artifact envelope without unpacking the semantic tables.
    /// Validates envelope framing, portable `PSITERM\0` header and fingerprint,
    /// full-file BLAKE3 commitment, aligned rows, CSR graphs, and canonical
    /// `PSIOEVD\0` seal integrity; returns `None` on any mismatch or damage.
    /// Decoded certificates carry no execution authority and are always checked
    /// by the proof kernel against current goals and live dominating premises.
    pub fn decode_proof_ledger(
        bytes: &[u8],
    ) -> Option<std::sync::Arc<crate::proof_ledger::ProofLedger>> {
        let (prefix, identity, publication_psioevd) =
            Self::parse_ledger_prefix_and_identity(bytes, Default::default(), true)?;
        let mut ledger = crate::proof_ledger::ProofLedger::decode(bytes, prefix, identity)?;
        if let Some(psioevd_bytes) = publication_psioevd {
            ledger = ledger.with_publication_evidence(psioevd_bytes, identity);
        }
        Some(std::sync::Arc::new(ledger))
    }

    /// Zero-copy `mmap` variant of [`Self::decode_proof_ledger`] that borrows
    /// the mapped file directly without copying the whole artifact onto the heap.
    pub fn decode_proof_ledger_mapped(
        mapped: std::sync::Arc<crate::MappedPsiFile>,
    ) -> Option<std::sync::Arc<crate::proof_ledger::ProofLedger>> {
        let (prefix, identity, publication_psioevd) =
            Self::parse_ledger_prefix_and_identity(mapped.as_bytes(), Default::default(), true)?;
        let mut ledger = crate::proof_ledger::ProofLedger::decode_mapped(mapped, prefix, identity)?;
        if let Some(psioevd_bytes) = publication_psioevd {
            ledger = ledger.with_publication_evidence(psioevd_bytes, identity);
        }
        Some(std::sync::Arc::new(ledger))
    }

    /// Opens a verified lazy proof ledger over any memory-mapped Format 332
    /// Product `.psi` artifact (Mode A user-package modular artifact when
    /// `expected_source_digest` is `None`, or Mode B shipped stdlib artifact
    /// when `Some(digest)`) without unpacking semantic tables or eagerly
    /// materializing unused machine seals. Fails closed on any BLAKE3, compiler
    /// identity, live source digest, or Build-companion mismatch.
    pub fn open_verified_proof_ledger(
        mapped: std::sync::Arc<crate::MappedPsiFile>,
        expected_compiler: [u8; 32],
        expected_source_digest: Option<[u8; 32]>,
    ) -> Option<std::sync::Arc<crate::proof_ledger::MappedProofLedger>> {
        let (prefix, identity, _) =
            Self::parse_ledger_prefix_and_identity(mapped.as_bytes(), Default::default(), false)?;
        let ledger = crate::proof_ledger::MappedProofLedger::open_verified_with_source_digest(
            mapped,
            prefix,
            identity,
            expected_compiler,
            expected_source_digest,
        )?;
        Some(std::sync::Arc::new(ledger))
    }

    /// Byte-slice variant of [`Self::open_verified_proof_ledger`] for in-memory
    /// callers, explicit `ComponentSuppliers` publications, and tests.
    pub fn decode_verified_proof_ledger(
        bytes: &[u8],
        expected_compiler: [u8; 32],
        expected_source_digest: Option<[u8; 32]>,
    ) -> Option<std::sync::Arc<crate::proof_ledger::MappedProofLedger>> {
        let (prefix, identity, _) =
            Self::parse_ledger_prefix_and_identity(bytes, Default::default(), false)?;
        let ledger =
            crate::proof_ledger::MappedProofLedger::from_owned_verified_with_source_digest(
                std::sync::Arc::from(bytes),
                prefix,
                identity,
                expected_compiler,
                expected_source_digest,
            )?;
        Some(std::sync::Arc::new(ledger))
    }

    /// Extracts a verified [`MappedProofLedger`] handle from an already-decoded
    /// or freshly sealed artifact without unpacking semantic tables or copying
    /// the artifact envelope into a temporary `Vec<u8>`.
    pub fn verified_proof_ledger(
        &self,
        expected_compiler: [u8; 32],
    ) -> Option<std::sync::Arc<crate::proof_ledger::MappedProofLedger>> {
        if let Some(ledger) = self.ledger.as_ref() {
            return ledger
                .to_mapped_proof_ledger(expected_compiler)
                .map(std::sync::Arc::new);
        }
        if self.ledger_bytes.is_some() {
            let identity = self.view().identity();
            return self.with_encoded_sections(|sections| {
                let (ledger_section, prefix_sections) = sections.split_last()?;
                crate::proof_ledger::MappedProofLedger::open_verified_sections(
                    prefix_sections,
                    ledger_section,
                    identity,
                    expected_compiler,
                    None,
                )
                .map(std::sync::Arc::new)
            });
        }
        None
    }

    /// Decodes a verified shipped stdlib Build Format 332 artifact from a
    /// memory-mapped byte slice after verifying whole-file BLAKE3, compiler
    /// binary identity, live source digest, and presence of the Build companion.
    pub fn decode_verified_stdlib_build(
        bytes: &[u8],
        expected_compiler: [u8; 32],
        expected_source_digest: [u8; 32],
    ) -> Option<(
        TerminalModule,
        crate::ClosedTypeCatalog,
        std::sync::Arc<crate::proof_ledger::ProofLedger>,
    )> {
        if expected_source_digest == [0; 32] {
            return None;
        }
        let mut sections = EncodedPsiSections::parse(bytes, Default::default()).ok()?;
        let remaining = sections.ledger.len();
        if remaining == 0 {
            return None;
        }
        let prefix = bytes.len() - remaining;
        let identity =
            terminal_wire::sealing::portable_semantic_identity(sections.semantic_bytes).ok()?;
        let ledger = crate::proof_ledger::ProofLedger::decode(bytes, prefix, identity)?;
        if ledger.index.compiler_binary_identity != expected_compiler
            || ledger.index.source_digest != expected_source_digest
            || ledger.build_companion.is_none()
        {
            return None;
        }
        let (module, types) = terminal_wire::sealing::decode_verified_body_within(
            sections.semantic_bytes,
            &mut sections.account,
        )
        .ok()?;
        Some((module, types, std::sync::Arc::new(ledger)))
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, CanonicalTerminalArtifactError> {
        Self::from_bytes_within(bytes, Default::default())
    }

    /// Decodes a received envelope under the receiving host's load limits.
    /// The size limit applies to the whole envelope before anything is read,
    /// and one work account covers every section, their canonical
    /// checks and, at authorization, execution preparation.
    pub fn from_bytes_within(
        bytes: &[u8],
        limits: terminal_wire::PsiLoadLimits,
    ) -> Result<Self, CanonicalTerminalArtifactError> {
        EncodedPsiSections::parse(bytes, limits)?.decode()
    }

    fn decode_sections(
        sections: EncodedPsiSections<'_>,
    ) -> Result<Self, CanonicalTerminalArtifactError> {
        let EncodedPsiSections {
            bytes,
            semantic_bytes,
            optimization_bytes,
            debug_bytes,
            publication,
            named_mathematical_exports,
            ledger,
            mut account,
        } = sections;
        let remaining = ledger.len();
        let prefix = bytes.len() - remaining;
        let publication_len = publication.map_or(0, <[u8]>::len);
        let named_mathematical_exports_len = named_mathematical_exports.map_or(0, <[u8]>::len);
        // Charge the companion parse and canonical checks before reading any rows.
        let companion_bytes = optimization_bytes.len()
            + debug_bytes.map_or(0, <[u8]>::len)
            + publication_len
            + named_mathematical_exports_len
            + remaining;
        account
            .charge(
                "parse and re-encode artifact sections",
                u64::try_from(companion_bytes)
                    .unwrap_or(u64::MAX)
                    .saturating_mul(2),
            )
            .map_err(CanonicalTerminalArtifactError::Semantic)?;
        // The semantic format marker takes precedence over errors in a
        // companion encoded for a retired vocabulary. Borrow any available
        // seals now and report companion errors in section order below.
        let decoded_publication = publication
            .map(|section| -> Result<_, CanonicalTerminalArtifactError> {
                let mut fields = Cursor::new(section);
                let metadata_len = section_len(&mut fields, "publication declarations")?;
                let metadata = fields.take(metadata_len)?;
                let evidence = if fields.remaining() == 0 {
                    None
                } else {
                    let evidence =
                        crate::EncodedOperationEvidence::decode(fields.take(fields.remaining())?)
                            .map_err(CanonicalTerminalArtifactError::Semantic)?;
                    Some(evidence)
                };
                Ok((section, metadata, evidence))
            })
            .transpose();
        let seals = match &decoded_publication {
            Ok(Some((_, _, Some(evidence)))) => evidence.evidence().seals.as_slice(),
            _ => &[],
        };
        let closed = ClosedTerminalModule::decode_within(semantic_bytes, &mut account, seals)
            .map_err(|error| {
                if let CodecError::InvalidOperationEvidence(reason) = error {
                    CanonicalTerminalArtifactError::Publication(std::sync::Arc::from(
                        reason.as_ref(),
                    ))
                } else {
                    CanonicalTerminalArtifactError::Semantic(error)
                }
            })?;
        let semantic_module = closed.module();
        let optimization = decode_psi_optimization_execution_record(optimization_bytes)
            .map_err(CanonicalTerminalArtifactError::Optimization)?;
        let canonical_debug = debug_bytes
            .map(|bytes| TerminalDebugMap::validated_section(semantic_module, bytes))
            .transpose()
            .map_err(CanonicalTerminalArtifactError::Debug)?;
        Self::require_portable_scope(&closed)?;
        let mut artifact =
            Self::from_validated_sections(closed, optimization, canonical_debug.map(Into::into))?;
        if let Some((section, metadata, evidence)) = decoded_publication? {
            let declarations: psi_publication_records::PublishedEntryMetadata =
                record_storage::decode(metadata, Default::default()).map_err(|error| {
                    CanonicalTerminalArtifactError::Publication(error.to_string().into())
                })?;
            if !declarations.validate_declarations(artifact.semantic_module())
                || evidence
                    .as_ref()
                    .is_some_and(|encoded| encoded.evidence().module != artifact.view().identity())
            {
                return Err(CanonicalTerminalArtifactEnvelopeError::InvalidPublication.into());
            }
            let canonical =
                record_storage::encode(&declarations, Default::default()).map_err(|error| {
                    CanonicalTerminalArtifactError::Publication(error.to_string().into())
                })?;
            if canonical != metadata {
                return Err(CanonicalTerminalArtifactEnvelopeError::NonCanonicalSections.into());
            }
            // Evidence and the semantic tables already checked their unique
            // spellings. Commit the original section without assembling a copy.
            let manifest = artifact.headers().base_manifest.with_publication(section);
            artifact.published_manifest = std::sync::Arc::new(std::sync::OnceLock::from(manifest));
            let has_evidence = evidence.is_some();
            let seals_origin = evidence
                .as_ref()
                .map(|encoded| encoded.evidence().seals.downgrade());
            let evidence_cell = std::sync::OnceLock::new();
            if let Some(encoded) = evidence {
                let _ = evidence_cell.set(encoded);
            }
            artifact.publication = Some(PublicationSection {
                metadata: std::sync::Arc::new(declarations),
                metadata_bytes: canonical.into(),
                has_evidence,
                seals_origin,
                evidence: std::sync::Arc::new(evidence_cell),
                wire_bytes: Default::default(),
                rebind_seed: None,
            });
        }
        if let Some(exports_bytes) = named_mathematical_exports {
            let decoded_exports = crate::decode_named_mathematical_exports(exports_bytes)
                .map_err(CanonicalTerminalArtifactError::Semantic)?;
            let manifest = artifact
                .published_manifest
                .get()
                .copied()
                .unwrap_or_else(|| artifact.headers().base_manifest)
                .with_named_mathematical_exports(exports_bytes);
            artifact.published_manifest = std::sync::Arc::new(std::sync::OnceLock::from(manifest));
            artifact.named_mathematical_exports = Some(NamedMathematicalExportsSection {
                exports: std::sync::Arc::new(decoded_exports),
                wire_bytes: exports_bytes.into(),
            });
        }
        if artifact.optimization_bytes() != optimization_bytes {
            return Err(CanonicalTerminalArtifactEnvelopeError::NonCanonicalSections.into());
        }
        if remaining != 0 {
            let ledger =
                crate::proof_ledger::ProofLedger::decode(bytes, prefix, artifact.view().identity())
                    .ok_or(CanonicalTerminalArtifactEnvelopeError::NonCanonicalSections)?;
            artifact.ledger = Some(std::sync::Arc::new(ledger));
            artifact.ledger_bytes = Some(Default::default());
        }
        Ok(artifact)
    }

    pub fn semantic_bytes(&self) -> &[u8] {
        self.semantic_module.semantic_bytes()
    }

    /// Whether these bytes were received rather than produced in this
    /// process; see [`ClosedTerminalModule::requires_host_trust`].
    pub fn requires_host_trust(&self) -> bool {
        self.semantic_module.requires_host_trust()
    }

    /// Records the receiving host's acceptance of this exact artifact.
    ///
    /// This is the authorization crate's hook, not an embedding API: call
    /// `psi_authorization::authorize_terminal_artifact` instead, which
    /// requires the host's producer trust. A repository test refuses any
    /// other caller. The returned artifact has the same bytes and identity;
    /// the received original stays non-executable. A received artifact also
    /// passes its execution-only checks here, and fails if the lowered-form
    /// checker would have refused it.
    #[doc(hidden)]
    pub fn record_host_authorization(
        self: &std::sync::Arc<Self>,
    ) -> Result<std::sync::Arc<Self>, CodecError> {
        if !self.requires_host_trust() {
            return Ok(std::sync::Arc::clone(self));
        }
        Ok(std::sync::Arc::new(Self {
            headers: self.headers.clone(),
            pending: self.pending.clone(),
            debug_bytes: self.debug_bytes.clone(),
            published_manifest: std::sync::Arc::clone(&self.published_manifest),
            publication: self.publication.clone(),
            named_mathematical_exports: self.named_mathematical_exports.clone(),
            ledger: self.ledger.clone(),
            ledger_bytes: self.ledger_bytes.clone(),
            semantic_module: std::sync::Arc::new(self.semantic_module.host_admitted()?),
        }))
    }

    /// Whether the host admitted this artifact only for contained
    /// interpretation, without producer trust.
    pub fn admitted_for_contained_interpretation(&self) -> bool {
        self.semantic_module.admitted_for_contained_interpretation()
    }

    /// Records the receiving host's admission of this exact artifact for
    /// contained interpretation, without producer trust.
    ///
    /// This is the authorization crate's hook: call
    /// `psi_authorization::admit_contained_interpretation` instead. A
    /// repository test refuses any other caller. The artifact passes the same
    /// execution-only checks as an authorized one and still requires host
    /// trust for every trusted route.
    #[doc(hidden)]
    pub fn record_contained_admission(
        self: &std::sync::Arc<Self>,
    ) -> Result<std::sync::Arc<Self>, CodecError> {
        if self.admitted_for_contained_interpretation() {
            return Ok(std::sync::Arc::clone(self));
        }
        Ok(std::sync::Arc::new(Self {
            headers: self.headers.clone(),
            pending: self.pending.clone(),
            debug_bytes: self.debug_bytes.clone(),
            published_manifest: std::sync::Arc::clone(&self.published_manifest),
            publication: self.publication.clone(),
            named_mathematical_exports: self.named_mathematical_exports.clone(),
            ledger: self.ledger.clone(),
            ledger_bytes: self.ledger_bytes.clone(),
            semantic_module: std::sync::Arc::new(self.semantic_module.contained_admitted()?),
        }))
    }

    pub fn view(&self) -> TerminalArtifactView<'_> {
        TerminalArtifactView {
            closed: &self.semantic_module,
        }
    }

    /// Compact the embedded `ClosedTerminalModule` and `PublicationSection` to
    /// their canonical wire bytes so downstream stages and finished products do
    /// not hold the unpacked `TerminalModule` or unpacked `EvidenceSeals` in RAM.
    pub fn compact_to_wire(&self) -> Result<Self, CodecError> {
        let compacted = std::sync::Arc::new(self.semantic_module.compact_to_wire()?);
        let publication = self.publication.as_ref().map(|section| {
            let _ = Self::publication_bytes(section);
            PublicationSection {
                metadata: std::sync::Arc::clone(&section.metadata),
                metadata_bytes: std::sync::Arc::clone(&section.metadata_bytes),
                has_evidence: section.has_evidence,
                seals_origin: section.seals_origin.clone(),
                evidence: std::sync::Arc::new(std::sync::OnceLock::new()),
                wire_bytes: std::sync::Arc::clone(&section.wire_bytes),
                rebind_seed: None,
            }
        });
        Ok(Self {
            ledger_bytes: self.ledger_bytes.clone(),
            ledger: self.ledger.clone(),
            headers: std::sync::Arc::clone(&self.headers),
            pending: self.pending.clone(),
            debug_bytes: self.debug_bytes.clone(),
            published_manifest: std::sync::Arc::clone(&self.published_manifest),
            publication,
            named_mathematical_exports: self.named_mathematical_exports.clone(),
            semantic_module: compacted,
        })
    }

    pub fn into_semantics(self) -> ClosedTerminalModule {
        std::sync::Arc::unwrap_or_clone(self.semantic_module)
    }

    pub fn retain_code(&self) -> crate::RetainedTerminalCode {
        crate::RetainedTerminalCode::new(std::sync::Arc::clone(&self.semantic_module))
    }

    pub fn semantic_module(&self) -> &TerminalModule {
        self.semantic_module.module()
    }

    pub fn semantic_module_arc(&self) -> std::sync::Arc<TerminalModule> {
        self.semantic_module.module_arc()
    }

    pub fn admit_psi_preparation(&self) -> Result<(), String> {
        self.semantic_module.admit_psi_preparation()
    }

    /// Admits this artifact for portable `.psi` publication. Executable modules
    /// require full `admit_psi_publication`; a mathematics-only package carrying
    /// checked `PSIMEX\0\0` exports with zero machines and no entry is checked
    /// via `review_inventory` so global obligations still fail closed.
    pub fn admit_psi_publication(&self) -> Result<(), String> {
        if self.named_mathematical_exports.is_some()
            && self.semantic_module.module().machines.is_empty()
            && self.semantic_module.module().entry.is_none()
        {
            return crate::synchronization::review_inventory(self.semantic_module.module());
        }
        self.semantic_module.admit_psi_publication()
    }

    pub fn first_unreviewed_publication_row(
        &self,
        root: Option<terminal_psi::TargetMachineCallable>,
    ) -> Option<(u64, u8)> {
        self.semantic_module.first_unreviewed_publication_row(root)
    }

    /// Unwraps uniquely-owned `TerminalModule` and `ObligationEvidenceSeal` tables
    /// so callers with worker pools can tear down both large payloads in parallel.
    pub fn into_drop_parts(
        self,
    ) -> (
        Option<TerminalModule>,
        Option<Vec<crate::ObligationEvidenceSeal>>,
    ) {
        let Self {
            headers,
            pending: _,
            ledger: _,
            ledger_bytes: _,
            debug_bytes,
            published_manifest,
            publication,
            named_mathematical_exports: _,
            semantic_module,
        } = self;
        drop(headers);
        drop(debug_bytes);
        drop(published_manifest);
        let evidence_seals = publication.and_then(|section| {
            let PublicationSection {
                metadata,
                metadata_bytes,
                has_evidence: _,
                seals_origin: _,
                evidence,
                wire_bytes,
                rebind_seed,
            } = section;
            drop(metadata);
            drop(metadata_bytes);
            drop(wire_bytes);
            drop(rebind_seed);
            let encoded = std::sync::Arc::into_inner(evidence)?.into_inner()?;
            let evidence_arc = std::sync::Arc::clone(encoded.evidence());
            drop(encoded);
            let evidence_seals = std::sync::Arc::into_inner(evidence_arc)?;
            Some(evidence_seals.seals.into_vec())
        });
        let module = std::sync::Arc::into_inner(semantic_module)
            .and_then(ClosedTerminalModule::into_unique_module);
        (module, evidence_seals)
    }

    pub fn closed_module(&self) -> &ClosedTerminalModule {
        &self.semantic_module
    }

    pub fn optimization_bytes(&self) -> &[u8] {
        &self.headers().optimization_bytes
    }

    pub fn optimization(&self) -> &PsiOptimizationExecutionRecord {
        &self.headers().optimization
    }

    pub fn debug_bytes(&self) -> Option<&[u8]> {
        self.debug_bytes.as_deref()
    }

    pub fn manifest(&self) -> TerminalArtifactManifest {
        if self.publication.is_none() && self.named_mathematical_exports.is_none() {
            return self.headers().base_manifest;
        }
        *self.published_manifest.get_or_init(|| {
            let mut manifest = self.headers().base_manifest;
            if let Some(section) = &self.publication {
                manifest = manifest.with_publication(Self::publication_bytes(section));
            }
            if let Some(exports) = &self.named_mathematical_exports {
                manifest = manifest.with_named_mathematical_exports(&exports.wire_bytes);
            }
            manifest
        })
    }
}

#[derive(Debug)]
pub enum SavedNamedMathematicalExportsVerificationError {
    Envelope(CanonicalTerminalArtifactError),
    Verification(crate::NamedMathematicalExportVerificationError),
}

impl std::fmt::Display for SavedNamedMathematicalExportsVerificationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Envelope(error) => write!(formatter, "{error}"),
            Self::Verification(error) => write!(formatter, "{error}"),
        }
    }
}

impl std::error::Error for SavedNamedMathematicalExportsVerificationError {}

/// Independently decodes and verifies the optional `PSIMEX\0\0` named
/// mathematical exports section of a saved `PSIART\0\0` v5 artifact in a fresh
/// kernel context under `limits` and `budget`. Works identically with or
/// without a trailing Section 6 `PSIALN\0\0` proof ledger.
pub fn verify_named_mathematical_exports_from_bytes(
    bytes: &[u8],
    limits: terminal_wire::PsiLoadLimits,
    expected: &[crate::ExpectedMathematicalExport],
    budget: &mut crate::MathematicalKernelBudget,
) -> Result<
    (
        TerminalArtifactManifest,
        crate::VerifiedNamedMathematicalExports,
    ),
    SavedNamedMathematicalExportsVerificationError,
> {
    let artifact = CanonicalTerminalArtifact::from_bytes_within(bytes, limits)
        .map_err(SavedNamedMathematicalExportsVerificationError::Envelope)?;
    let Some(exports) = artifact.named_mathematical_exports() else {
        return Err(
            SavedNamedMathematicalExportsVerificationError::Verification(
                crate::NamedMathematicalExportVerificationError::MissingSection,
            ),
        );
    };
    let verified = crate::verify_named_mathematical_exports(exports.as_ref(), expected, budget)
        .map_err(SavedNamedMathematicalExportsVerificationError::Verification)?;
    Ok((artifact.manifest(), verified))
}

fn encode_section_len(bytes: &mut Vec<u8>, len: usize) {
    bytes.extend_from_slice(
        &u64::try_from(len)
            .expect("an in-memory Terminal artifact section fits u64")
            .to_le_bytes(),
    );
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CanonicalTerminalArtifactError {
    Semantic(CodecError),
    Optimization(PsiOptimizationExecutionRecordDecodeError),
    Debug(DebugMapError),
    Manifest(ArtifactManifestError),
    Publication(std::sync::Arc<str>),
    Envelope(CanonicalTerminalArtifactEnvelopeError),
}

::wire::truncated_from_adapter!(CanonicalTerminalArtifactError => Self::Envelope(CanonicalTerminalArtifactEnvelopeError::UnexpectedEnd));

impl From<CanonicalTerminalArtifactEnvelopeError> for CanonicalTerminalArtifactError {
    fn from(error: CanonicalTerminalArtifactEnvelopeError) -> Self {
        Self::Envelope(error)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CanonicalTerminalArtifactEnvelopeError {
    InvalidMagic,
    InvalidPublication,
    UnsupportedFormatMarker(u16),
    InvalidDebugTag(u8),
    SectionTooLong(&'static str),
    UnexpectedEnd,
    TrailingBytes(usize),
    NonCanonicalSections,
}

impl std::fmt::Display for CanonicalTerminalArtifactError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use CanonicalTerminalArtifactEnvelopeError as Envelope;
        match self {
            Self::Semantic(error) => write!(formatter, "invalid Psi program: {error}"),
            Self::Optimization(error) => write!(formatter, "{error}"),
            Self::Debug(error) => write!(formatter, "invalid debug map: {error}"),
            Self::Manifest(error) => write!(formatter, "invalid Psi manifest: {error}"),
            Self::Publication(message) => formatter.write_str(message),
            Self::Envelope(error) => match error {
                Envelope::InvalidMagic => formatter.write_str("missing Psi artifact header"),
                Envelope::InvalidPublication => formatter.write_str("invalid Psi publication kind"),
                Envelope::UnsupportedFormatMarker(marker) => {
                    write!(formatter, "unsupported Psi format {marker}")
                }
                Envelope::InvalidDebugTag(tag) => {
                    write!(formatter, "invalid debug section tag {tag}")
                }
                Envelope::SectionTooLong(section) => {
                    write!(formatter, "Psi section {section} is too long")
                }
                Envelope::UnexpectedEnd => formatter.write_str("unexpected end of Psi artifact"),
                Envelope::TrailingBytes(count) => {
                    write!(formatter, "{count} trailing bytes after Psi artifact")
                }
                Envelope::NonCanonicalSections => {
                    formatter.write_str("noncanonical Psi artifact sections")
                }
            },
        }
    }
}

impl std::error::Error for CanonicalTerminalArtifactError {}

impl CanonicalTerminalArtifactError {
    /// Whether the receiving host's input size or work limit refused the
    /// artifact, as opposed to malformed input.
    pub const fn is_resource_refusal(&self) -> bool {
        matches!(self, Self::Semantic(error) if error.is_resource_refusal())
    }
}

::wire::truncated_from_adapter!(CanonicalTerminalArtifactEnvelopeError => Self::UnexpectedEnd);

fn section_len(
    cursor: &mut Cursor,
    section: &'static str,
) -> Result<usize, CanonicalTerminalArtifactEnvelopeError> {
    usize::try_from(cursor.u64()?)
        .map_err(|_| CanonicalTerminalArtifactEnvelopeError::SectionTooLong(section))
}

pub(crate) mod execution_code {

    use crate::{
        CanonicalTerminalArtifact, CanonicalTerminalArtifactError, ClosedTerminalModule,
        TerminalArtifactView,
    };
    use std::sync::Arc;
    use terminal_psi::{TerminalModule, TerminalPsiIdentity};

    #[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
    pub enum TerminalPublication {
        #[default]
        Portable,
        Invocation,
        /// A selected fixed-layout policy may record private callback placements.
        LayoutPolicyInvocation,
    }

    #[derive(Debug, Clone, Copy)]
    pub struct TerminalExecutionView<'code>(&'code ClosedTerminalModule);

    impl<'code> TerminalExecutionView<'code> {
        pub fn custody_identity(self) -> TerminalExecutionIdentity {
            TerminalExecutionIdentity {
                semantic: SemanticCustody::Local(self.0.image.clone()),
                invocation: self.0.invocation_scope().cloned(),
            }
        }
        pub fn same_custody(self, other: Self) -> bool {
            (self.0.image.same_storage(&other.0.image) || self.identity() == other.identity())
                && self.0.invocation_scope() == other.0.invocation_scope()
        }
        pub fn module(self) -> &'code TerminalModule {
            self.0.module()
        }
        pub const fn closed_module(self) -> &'code ClosedTerminalModule {
            self.0
        }
        pub const fn closed_types(self) -> &'code crate::ClosedTypeCatalog {
            self.0.closed_types()
        }
        pub fn identity(self) -> TerminalPsiIdentity {
            self.0.identity()
        }
    }

    #[derive(Debug, Clone)]
    enum SemanticCustody {
        Portable(TerminalPsiIdentity),
        Local(crate::closed_module::SemanticBody),
    }

    #[derive(Debug, Clone)]
    pub struct TerminalExecutionIdentity {
        semantic: SemanticCustody,
        invocation: Option<terminal_psi::InvocationCodeScope>,
    }

    impl PartialEq for TerminalExecutionIdentity {
        fn eq(&self, other: &Self) -> bool {
            if self.invocation != other.invocation {
                return false;
            }
            if let (SemanticCustody::Local(left), SemanticCustody::Local(right)) =
                (&self.semantic, &other.semantic)
                && left.same_storage(right)
            {
                return true;
            }
            self.semantic() == other.semantic()
        }
    }

    impl Eq for TerminalExecutionIdentity {}

    impl TerminalExecutionIdentity {
        pub const fn portable(semantic: TerminalPsiIdentity) -> Self {
            Self {
                semantic: SemanticCustody::Portable(semantic),
                invocation: None,
            }
        }

        pub fn semantic(&self) -> TerminalPsiIdentity {
            match &self.semantic {
                SemanticCustody::Local(image) => image.identity(),
                SemanticCustody::Portable(identity) => *identity,
            }
        }
    }

    impl<'code> From<TerminalArtifactView<'code>> for TerminalExecutionView<'code> {
        fn from(artifact: TerminalArtifactView<'code>) -> Self {
            Self(artifact.closed_module())
        }
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct RetainedTerminalCode(Arc<ClosedTerminalModule>);

    impl RetainedTerminalCode {
        pub(crate) fn new(module: Arc<ClosedTerminalModule>) -> Self {
            Self(module)
        }
        pub fn view(&self) -> TerminalExecutionView<'_> {
            TerminalExecutionView(&self.0)
        }
    }

    #[derive(Debug, PartialEq, Eq)]
    pub struct InvocationTerminalCode(RetainedTerminalCode);

    impl InvocationTerminalCode {
        pub fn new(module: TerminalModule) -> Result<Self, crate::CodecError> {
            Self::from_closed_module(ClosedTerminalModule::new(module)?)
        }

        pub fn from_closed_module(module: ClosedTerminalModule) -> Result<Self, crate::CodecError> {
            if module.module().identities.invocation_scope().is_none() {
                return Err(crate::CodecError::MalformedStructuralFoundation(
                    "invocation code requires a retained local-code owner",
                ));
            }
            Ok(Self(RetainedTerminalCode::new(Arc::new(module))))
        }

        pub fn view(&self) -> TerminalExecutionView<'_> {
            self.0.view()
        }

        pub fn retain_code(&self) -> RetainedTerminalCode {
            self.0.clone()
        }
    }

    #[derive(Debug, PartialEq, Eq)]
    pub enum TerminalProgramProduct {
        Portable(CanonicalTerminalArtifact),
        Invocation(InvocationTerminalCode),
    }

    impl TerminalProgramProduct {
        pub fn retain_code(&self) -> RetainedTerminalCode {
            match self {
                Self::Portable(artifact) => artifact.retain_code(),
                Self::Invocation(code) => code.retain_code(),
            }
        }

        pub fn view(&self) -> TerminalExecutionView<'_> {
            match self {
                Self::Portable(artifact) => artifact.view().into(),
                Self::Invocation(code) => code.view(),
            }
        }

        pub fn semantic_byte_count(&self) -> usize {
            match self {
                Self::Portable(artifact) => artifact.semantic_bytes().len(),
                Self::Invocation(code) => code.0.0.semantic_bytes().len(),
            }
        }

        pub fn portable(
            &self,
        ) -> Result<&CanonicalTerminalArtifact, CanonicalTerminalArtifactError> {
            match self {
                Self::Portable(artifact) => Ok(artifact),
                Self::Invocation(_) => Err(private_publication_error()),
            }
        }

        pub fn into_portable(
            self,
        ) -> Result<CanonicalTerminalArtifact, CanonicalTerminalArtifactError> {
            match self {
                Self::Portable(artifact) => Ok(artifact),
                Self::Invocation(_) => Err(private_publication_error()),
            }
        }
    }

    fn private_publication_error() -> CanonicalTerminalArtifactError {
        CanonicalTerminalArtifactError::Semantic(crate::CodecError::MalformedStructuralFoundation(
            "invocation code is not a portable Terminal artifact",
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{InvocationTerminalCode, TerminalExecutionView, decode_debug_map};
    use terminal_psi::TerminalIdentityTableBuilder;

    fn closed_module(invocation: bool) -> ClosedTerminalModule {
        let mut module = TerminalModule::declarations();
        if invocation {
            let mut identities = TerminalIdentityTableBuilder::for_invocation();
            identities
                .intern_invocation_local("local_callable")
                .unwrap();
            module.identities = identities.build();
        }
        ClosedTerminalModule::new(module).unwrap()
    }

    fn optimization_record(module: &ClosedTerminalModule) -> PsiOptimizationExecutionRecord {
        PsiOptimizationExecutionRecord::new(
            optimization::PsiOptimizationSelections::default(),
            module.identity(),
            module.identity(),
        )
        .unwrap()
    }

    #[test]
    fn checked_output_shares_custody_without_building_a_manifest() {
        let closed = closed_module(false);
        let artifact =
            CanonicalTerminalArtifact::from_checked_output(closed.clone(), None).unwrap();
        let other = artifact.clone();
        let view = crate::TerminalExecutionView::from(artifact.view());
        assert_eq!(
            view.custody_identity(),
            crate::TerminalExecutionView::from(other.view()).custody_identity()
        );
        assert!(artifact.headers.get().is_none());
        let original = CanonicalTerminalArtifact::from_closed_parts(
            closed.clone(),
            optimization_record(&closed),
            None,
        )
        .unwrap();
        assert_eq!(artifact.to_bytes(), original.to_bytes());
        assert_eq!(other.manifest(), original.manifest());
        assert!(std::ptr::eq(artifact.optimization(), other.optimization()));
    }

    #[test]
    fn optimization_receipt_preserves_the_checked_input_across_artifact_clones() {
        let input = closed_module(false);
        let mut rewritten = input.module().clone();
        let mut identities = rewritten.identities.into_builder();
        identities.intern("rewritten");
        rewritten.identities = identities.build();
        let output = ClosedTerminalModule::new(rewritten).unwrap();
        let selections = optimization::PsiOptimizationSelections::new([
            optimization::PsiOptimization::ControlFlowCleanup,
        ])
        .unwrap();
        let pending = PendingOptimization::new(selections, input.module()).unwrap();
        let artifact =
            CanonicalTerminalArtifact::from_checked_output(output.clone(), Some(pending)).unwrap();
        let shared = artifact.clone();
        assert_ne!(input.identity(), output.identity());
        assert_eq!(shared.optimization().input_semantic(), input.identity());
        assert_eq!(shared.optimization().output_semantic(), output.identity());
        assert_eq!(artifact.manifest(), shared.manifest());
        assert!(std::ptr::eq(artifact.optimization(), shared.optimization()));
    }

    #[test]
    fn artifact_envelope_requires_v5_with_or_without_publication_and_named_math_exports() {
        let closed = closed_module(false);
        let record = optimization_record(&closed);
        let bare = CanonicalTerminalArtifact::from_closed_parts(closed, record, None).unwrap();
        let metadata = psi_publication_records::PublishedEntryMetadata::new(
            Default::default(),
            false,
            vec![],
            Ok(vec![]),
            vec![],
        );
        let published = bare
            .clone()
            .with_publication(metadata.into(), None)
            .unwrap();
        let mut arena = mathematical_kernel::TermArena::new();
        let two = arena.insert(mathematical_kernel::Term::Two);
        let two_zero = arena.insert(mathematical_kernel::Term::TwoZero);
        let exports = std::sync::Arc::new(crate::NamedMathematicalExports {
            arena,
            declarations: vec![mathematical_kernel::Declaration {
                level_arity: 0,
                ty: two,
                body: Some(two_zero),
                kind: mathematical_kernel::DeclarationKind::Ordinary,
            }]
            .into_boxed_slice(),
            assumptions: Box::new([]),
            roots: vec![crate::NamedMathematicalExportRoot {
                package_identity: None,
                module_path: Box::from("cantor.omg"),
                canonical_name: Box::from("diagonal"),
                source_content_digest: [0x55; 32],
                declaration_index: 0,
                assumption_indices: Box::new([]),
            }]
            .into_boxed_slice(),
        });
        let with_exports = published
            .clone()
            .with_named_mathematical_exports(exports)
            .unwrap();
        assert_ne!(
            with_exports.manifest().identity(),
            published.manifest().identity()
        );
        assert!(
            with_exports
                .manifest()
                .named_mathematical_exports()
                .is_some()
        );
        assert!(published.manifest().named_mathematical_exports().is_none());

        for artifact in [bare, published, with_exports.clone()] {
            let bytes = artifact.to_bytes();
            assert_eq!(&bytes[8..10], &5u16.to_le_bytes());
            let row = r"| canonical artifact | `PSIART\0\0` | 5 | no |";
            assert!(
                include_str!("../wire/encoding.md")
                    .lines()
                    .any(|line| line == row)
            );
            let decoded = CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
            assert_eq!(decoded, artifact);
            assert_eq!(decoded.to_bytes(), bytes);
            for marker in [0u16, 1, 2, 3, 4, 6, u16::MAX] {
                let mut header = bytes[..10].to_vec();
                header[8..].copy_from_slice(&marker.to_le_bytes());
                assert_eq!(
                    CanonicalTerminalArtifact::from_bytes(&header),
                    Err(
                        CanonicalTerminalArtifactEnvelopeError::UnsupportedFormatMarker(marker)
                            .into()
                    )
                );
            }
        }

        // Negative twin: tampered byte in the named mathematical exports section fails closed.
        let mut tampered = with_exports.to_bytes();
        let last = tampered.len() - 1;
        tampered[last] ^= 0x01;
        assert!(CanonicalTerminalArtifact::from_bytes(&tampered).is_err());

        // Negative twin: exhausted input byte budget fails closed.
        let bytes = with_exports.to_bytes();
        let tight_limits = terminal_wire::PsiLoadLimits {
            max_input_bytes: Some((bytes.len() - 1) as u64),
            ..Default::default()
        };
        assert!(
            CanonicalTerminalArtifact::from_bytes_within(&bytes, tight_limits)
                .unwrap_err()
                .is_resource_refusal()
        );
    }

    fn program_with_debug_site() -> (CanonicalTerminalArtifact, TerminalDebugMap) {
        use crate::{
            DebugFileId, DebugSite, DebugSourceFile, DebugSourceOrigin, DebugSourceSpan,
            DebugSubject,
        };

        let program = CanonicalTerminalArtifact::from_bytes(include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        ))
        .unwrap();
        let closed = ClosedTerminalModule::new(program.semantic_module().clone()).unwrap();
        let identity = closed.identity();
        let file = DebugFileId::new(1).unwrap();
        let span = DebugSourceSpan {
            file,
            start: 0,
            end: 1,
        };
        let map = TerminalDebugMap {
            semantic: identity,
            files: vec![DebugSourceFile {
                id: file,
                origin: DebugSourceOrigin::User,
                byte_len: 1,
                digest: crate::source_digest(b"x"),
                path: "x.omg".into(),
            }],
            sites: vec![DebugSite {
                subject: DebugSubject::Machine(closed.module().machines[0].id),
                span,
            }],
        };
        let authored = CanonicalTerminalArtifact::from_closed_parts(
            closed,
            program.optimization().clone(),
            Some(&map),
        )
        .unwrap();
        (authored, map)
    }

    #[test]
    fn folded_constants_match_full_encoding_and_rebind_only_the_debug_fingerprint() {
        use terminal_psi::{
            FoldedConstantClosure, FoldedConstantDependency, TerminalIdentityIndex,
        };
        let (original, mut map) = program_with_debug_site();
        let target = "linux_x86_64";
        let bound = FoldedConstantClosure {
            target: Some(target.into()),
            dependencies: vec![FoldedConstantDependency {
                target: target.into(),
                requirement: TerminalIdentityIndex(1),
                plan: [1; 32],
                candidate: None,
            }],
        };
        let mut prior = original.clone();
        // Cover an unchanged closure, insertion, and removal from a packed table.
        for folded in [
            FoldedConstantClosure::default(),
            bound,
            FoldedConstantClosure::default(),
        ] {
            let before = TerminalDebugMap::validation_count();
            let actual = prior.with_folded_constants(folded.clone()).unwrap();
            assert_eq!(TerminalDebugMap::validation_count(), before);
            let mut module = prior.semantic_module().clone();
            module.scalars.folded_constants = folded;
            let closed = ClosedTerminalModule::new(module).unwrap();
            map.semantic = closed.identity();
            let record = optimization_record(&closed);
            let expected =
                CanonicalTerminalArtifact::from_closed_parts(closed, record, Some(&map)).unwrap();
            assert_eq!(actual.semantic_bytes(), expected.semantic_bytes());
            assert_eq!(actual.debug_bytes(), expected.debug_bytes());
            assert_eq!(actual.view().identity(), expected.view().identity());
            assert_eq!(actual.semantic_module(), expected.semantic_module());
            assert_eq!(actual.to_bytes(), expected.to_bytes());
            assert_eq!(
                decode_debug_map(actual.semantic_module(), actual.debug_bytes().unwrap()).unwrap(),
                map
            );
            let decoded = CanonicalTerminalArtifact::from_bytes(&actual.to_bytes()).unwrap();
            assert_eq!(decoded.semantic_module(), expected.semantic_module());
            assert_eq!(decoded.view().identity(), map.semantic);
            assert!(std::ptr::eq(
                actual.semantic_module().machines[0].blocks.as_ptr(),
                original.semantic_module().machines[0].blocks.as_ptr()
            ));
            prior = actual;
        }
        assert_eq!(prior.semantic_bytes(), original.semantic_bytes());
        assert_eq!(prior.debug_bytes(), original.debug_bytes());
    }

    #[test]
    fn received_debug_section_is_validated_once_and_retained_byte_for_byte() {
        use crate::DebugSubject;
        let (authored, map) = program_with_debug_site();
        let identity = map.semantic;
        let bytes = authored.to_bytes();
        let before = TerminalDebugMap::validation_count();
        let loaded = CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
        assert_eq!(TerminalDebugMap::validation_count() - before, 1);
        assert_eq!(loaded.to_bytes(), bytes);
        assert_eq!(loaded.manifest(), authored.manifest());

        let refusal = |map: &TerminalDebugMap| {
            let mut malformed = authored.clone();
            malformed.debug_bytes = Some(map.encode_unchecked().into());
            CanonicalTerminalArtifact::from_bytes(&malformed.to_bytes()).unwrap_err()
        };
        let mut wrong = map.clone();
        wrong.semantic = closed_module(false).identity();
        assert_eq!(
            refusal(&wrong),
            CanonicalTerminalArtifactError::Debug(DebugMapError::SemanticIdentityMismatch {
                expected: identity,
                actual: wrong.semantic
            })
        );
        let mut unknown = map.clone();
        let subject = DebugSubject::Machine(semantic_vocabulary::MachineId::new(u64::MAX).unwrap());
        unknown.sites[0].subject = subject;
        assert_eq!(
            refusal(&unknown),
            CanonicalTerminalArtifactError::Debug(DebugMapError::UnknownSubject(subject))
        );
        let mut overrun = map.clone();
        overrun.sites[0].span.end = 2;
        assert_eq!(
            refusal(&overrun),
            CanonicalTerminalArtifactError::Debug(DebugMapError::InvalidSpan(
                overrun.sites[0].span
            ))
        );
        let mut duplicate = map;
        duplicate.sites.push(duplicate.sites[0]);
        assert_eq!(
            refusal(&duplicate),
            CanonicalTerminalArtifactError::Debug(DebugMapError::NonCanonicalOrder(
                "debug sites by subject"
            ))
        );
    }

    #[test]
    fn application_checks_view_identity_and_retains_portability_errors_on_the_receipt() {
        use crate::entry_receipt::application::{
            TerminalApplicationCustody, TerminalCompositionRoots,
        };
        use psi_publication_records::TerminalMachineProvenance;
        use terminal_psi::PreparedNominalRoot;

        let closed = closed_module(false);
        let record = optimization_record(&closed);
        let artifact = CanonicalTerminalArtifact::from_closed_parts(closed, record, None).unwrap();
        let invocation = InvocationTerminalCode::from_closed_module(closed_module(true)).unwrap();
        let provenance = TerminalMachineProvenance::default();
        let selected = TerminalApplicationCustody::prepare(
            Ok(PreparedNominalRoot::new("Root", "Root", None).unwrap()),
            Some([7; 32]),
            Some(TerminalCompositionRoots::default()),
        );

        let mismatch = selected.attach(invocation.view(), Ok(&artifact), &provenance);
        assert!(mismatch.is_err());
        let local = selected
            .attach(
                invocation.view(),
                Err(CanonicalTerminalArtifactError::Publication(
                    "invocation only".into(),
                )),
                &provenance,
            )
            .unwrap();
        assert_eq!(local.roots.len(), 1);
        let error = local.entry_receipt.unwrap().check().unwrap_err();
        assert!(error[0].message.contains("invocation only"));

        let empty = TerminalApplicationCustody::prepare(
            Err(vec![diagnostics::Diagnostic::error("unused entry")]),
            None,
            None,
        );
        let attached = empty
            .attach(artifact.view().into(), Ok(&artifact), &provenance)
            .unwrap();
        assert!(attached.roots.is_empty());
        assert!(attached.entry_receipt.is_none());
    }

    // The pre-namespace specimen was saved under semantic format marker 289.
    // Format 290 (#5035) retired its sealed byte reader, and the encoding
    // rejects older markers before reading their payload
    // (source-rust/subsystems/compiler/psi/artifact/wire/encoding.md#machine-rows).
    #[test]
    fn pre_namespace_linux_program_is_refused_by_its_retired_format_marker() {
        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.pre_namespace.psi"
        );
        assert!(matches!(
            CanonicalTerminalArtifact::from_bytes(bytes),
            Err(CanonicalTerminalArtifactError::Semantic(
                CodecError::UnsupportedFormatMarker(289)
            ))
        ));
    }

    #[test]
    fn encoded_sections_borrow_the_input_and_do_not_authorize_the_payload() {
        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let sections = EncodedPsiSections::parse(bytes, Default::default()).unwrap();
        for range in [
            Some(sections.semantic()),
            Some(sections.optimization()),
            sections.debug(),
            sections.publication(),
            Some(sections.ledger()),
        ]
        .into_iter()
        .flatten()
        {
            assert!(range.as_ptr_range().start >= bytes.as_ptr_range().start);
            assert!(range.as_ptr_range().end <= bytes.as_ptr_range().end);
        }
        let semantic = sections.semantic();
        let mut account = crate::LoadAccount::open(Default::default(), bytes.len()).unwrap();
        let tables = crate::EncodedPsiTables::parse(semantic, &mut account).unwrap();
        let mut previous = semantic.as_ptr();
        for table in [
            tables.identities,
            tables.declarations,
            tables.proofs,
            tables.machines,
            tables.blocks,
            tables.operations,
        ] {
            let mut check = |part: &[u8]| {
                assert!(part.as_ptr_range().start >= previous);
                assert!(part.as_ptr_range().end <= semantic.as_ptr_range().end);
                previous = part.as_ptr_range().end;
            };
            match table {
                crate::EncodedPsiTable::Inline(data) => check(data),
                crate::EncodedPsiTable::Compressed { pages, .. } => {
                    for page in pages {
                        check(page);
                    }
                }
            }
        }
        assert_eq!(previous, semantic.as_ptr_range().end);
        let offset = sections.semantic().as_ptr() as usize - bytes.as_ptr() as usize;
        let mut damaged = bytes.to_vec();
        damaged[offset] ^= 1;
        assert!(matches!(
            EncodedPsiSections::parse(&damaged, Default::default())
                .unwrap()
                .decode(),
            Err(CanonicalTerminalArtifactError::Semantic(
                CodecError::InvalidMagic
            ))
        ));
        for prefix in 0..offset {
            assert!(EncodedPsiSections::parse(&bytes[..prefix], Default::default()).is_err());
        }
    }

    /// Measure the six published programs from #30806. Each input is one
    /// complete artifact, including all sections outside the semantic image.
    #[test]
    #[ignore = "requires the six emitted artifacts in OMEGA_PSI_MEASURE_DIR"]
    fn measure_published_id_widths() {
        use terminal_wire::{EncodedPsiTable, EncodedPsiTables, LoadAccount};
        let directory =
            std::path::PathBuf::from(std::env::var_os("OMEGA_PSI_MEASURE_DIR").unwrap());
        for program in [
            "generic_ring_buffer",
            "game_of_life",
            "omega_lexer",
            "complexity",
            "generics_heavy",
            "codegen_heavy",
        ] {
            let bytes = std::fs::read(directory.join(format!("{program}.psi"))).unwrap();
            let received = CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
            let used = received.closed_module().load_account().unwrap().used();
            let semantic = received.semantic_bytes();
            std::fs::write(directory.join(format!("{program}.semantic")), semantic).unwrap();
            let mut account = LoadAccount::open(Default::default(), semantic.len()).unwrap();
            let tables = EncodedPsiTables::parse(semantic, &mut account).unwrap();
            let mut expanded = bytes.len() - semantic.len() + 12;
            for table in [
                tables.identities,
                tables.declarations,
                tables.proofs,
                tables.machines,
                tables.blocks,
                tables.operations,
            ] {
                let length = match table {
                    EncodedPsiTable::Inline(data) => data.len(),
                    EncodedPsiTable::Compressed { length, .. } => length,
                };
                expanded +=
                    length + (usize::BITS - length.leading_zeros()).div_ceil(7).max(1) as usize;
            }
            let closed = ClosedTerminalModule::new(received.semantic_module().clone()).unwrap();
            assert!(closed.semantic_bytes() == semantic, "{program}");
            println!(
                "{program} expanded={expanded} packed={} load_work={used}",
                bytes.len()
            );
        }
    }

    #[test]
    fn saved_linux_program_reencodes_from_its_decoded_module_and_publication() {
        use ::wire::digest_encoder::{content_identity, hex};

        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let received = CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
        assert!(!received.closed_module().image.wire_is_deferred());
        assert!(
            received
                .publication
                .as_ref()
                .unwrap()
                .wire_bytes
                .get()
                .is_none()
        );
        let _ = received.manifest();
        assert!(!received.closed_module().image.wire_is_deferred());
        assert!(
            received
                .publication
                .as_ref()
                .unwrap()
                .wire_bytes
                .get()
                .is_none()
        );
        // Independently encode the decoded fields and compare with the retained input.
        let closed = ClosedTerminalModule::new(received.semantic_module().clone()).unwrap();
        assert!(closed.semantic_bytes() == received.semantic_bytes());
        let semantic_digest = hex(&content_identity(closed.semantic_bytes()));
        let fingerprint = closed.identity().program_fingerprint.to_string();
        let debug = received
            .debug_bytes()
            .map(|bytes| decode_debug_map(closed.module(), bytes))
            .transpose()
            .unwrap();
        let mut rebuilt = CanonicalTerminalArtifact::from_closed_parts(
            closed,
            received.optimization().clone(),
            debug.as_ref(),
        )
        .unwrap()
        .with_publication(
            received.publication_metadata().unwrap().clone(),
            received.published_evidence().cloned(),
        )
        .unwrap();
        if let Some(ledger) = received.proof_ledger() {
            rebuilt = rebuilt.with_proof_ledger(crate::proof_ledger::ProofLedger::new(
                ledger.index.clone(),
                ledger.decode_all_seals().unwrap(),
            ));
        }
        let encoded = rebuilt.to_bytes();
        assert!(encoded.as_slice() == bytes);
        // Report all four identities together when republishing this fixture.
        assert_eq!(
            [
                semantic_digest.as_str(),
                fingerprint.as_str(),
                rebuilt.manifest().identity().to_string().as_str(),
                hex(&content_identity(&encoded)).as_str(),
            ],
            [
                "a0d215c660937ec4f7de3bacaeb727313a3ca9dfa659ec781ca4a7fdda771d6f",
                "1868a9a31c4077e2f9a9258a066baeef1106cc7880dcea53d033acd73c3c7ee1",
                "c8030e864a42f6f0728a23e6a6f8f05ae4df29b51ff67762d7dcac66fdaf4a20",
                "0add2abaf6dfa1066d0ecddb549cfa5eeb6eea08a560cccf8af74d629adbc66a",
            ]
        );
    }

    /// A real emitted program loads under host limits that admit it. A
    /// smaller input cap or work budget refuses it as a resource refusal,
    /// before reading it or before the phase that would overrun, and both
    /// differ from malformed input.
    #[test]
    fn host_load_limits_admit_or_refuse_a_saved_program_by_resource() {
        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let size = bytes.len() as u64;
        let admitted = CanonicalTerminalArtifact::from_bytes_within(
            bytes,
            terminal_wire::PsiLoadLimits {
                max_input_bytes: Some(size),
                ..Default::default()
            },
        )
        .unwrap();
        let used = admitted.closed_module().load_account().unwrap().used();
        // Parsing alone pays for every byte, so the account saw at least the input.
        assert!(used >= size);

        let capped = CanonicalTerminalArtifact::from_bytes_within(
            bytes,
            terminal_wire::PsiLoadLimits {
                max_input_bytes: Some(size - 1),
                ..Default::default()
            },
        )
        .unwrap_err();
        assert!(capped.is_resource_refusal());
        assert!(matches!(
            capped,
            CanonicalTerminalArtifactError::Semantic(CodecError::InputTooLarge { limit, actual })
                if limit == size - 1 && actual == size
        ));

        let exhausted = CanonicalTerminalArtifact::from_bytes_within(
            bytes,
            terminal_wire::PsiLoadLimits {
                max_input_bytes: None,
                work_units: used - 1,
            },
        )
        .unwrap_err();
        assert!(exhausted.is_resource_refusal());
        assert!(matches!(
            exhausted,
            CanonicalTerminalArtifactError::Semantic(CodecError::LoadWorkExhausted { limit, .. })
                if limit == used - 1
        ));
        let reloaded = CanonicalTerminalArtifact::from_bytes_within(
            bytes,
            terminal_wire::PsiLoadLimits {
                max_input_bytes: None,
                work_units: used,
            },
        )
        .unwrap();
        assert!(reloaded.requires_host_trust());

        let truncated =
            CanonicalTerminalArtifact::from_bytes(&bytes[..bytes.len() - 1]).unwrap_err();
        assert!(!truncated.is_resource_refusal());
    }

    #[test]
    fn host_identity_commits_to_the_exact_publication_section() {
        let closed = closed_module(false);
        let record = optimization_record(&closed);
        let unpublished =
            CanonicalTerminalArtifact::from_closed_parts(closed, record, None).unwrap();
        let base = unpublished.manifest();
        let published = base.with_publication(b"declared owners");
        assert_eq!(published.with_publication(b"declared owners"), published);
        assert_ne!(published.identity(), base.identity());
        for (section, expected) in [
            (Some(&b"declared owners"[..]), true),
            (Some(&b"different owners"[..]), false),
            (None, false),
        ] {
            assert_eq!(
                crate::validate_artifact_manifest_with_publication(
                    unpublished.semantic_module(),
                    unpublished.optimization(),
                    None,
                    None,
                    section,
                    published,
                )
                .is_ok(),
                expected
            );
        }
        assert_eq!(
            CanonicalTerminalArtifact::from_bytes(&unpublished.to_bytes())
                .unwrap()
                .manifest(),
            base
        );
    }

    #[test]
    fn every_portable_handoff_uses_the_closed_modules_identity_and_storage() {
        let closed = closed_module(false);
        let identity = closed.identity();
        let record = optimization_record(&closed);
        let artifact = CanonicalTerminalArtifact::from_closed_parts(closed, record, None).unwrap();
        let retained = artifact.retain_code();
        let execution: TerminalExecutionView<'_> = artifact.view().into();
        assert_eq!(artifact.view().identity(), identity);
        assert_eq!(artifact.manifest().semantic(), identity);
        assert_eq!(execution.identity(), identity);
        assert_eq!(retained.view().identity(), identity);
        assert!(std::ptr::eq(execution.module(), retained.view().module()));

        let decoded = CanonicalTerminalArtifact::from_bytes(&artifact.to_bytes()).unwrap();
        assert_eq!(decoded.view().identity(), identity);
        assert_eq!(decoded.semantic_bytes(), artifact.semantic_bytes());

        let transferred = artifact.into_semantics();
        assert_eq!(transferred.identity(), identity);
        assert!(std::ptr::eq(transferred.module(), retained.view().module()));
        drop(transferred);
        assert_eq!(retained.view().identity(), identity);
        assert_eq!(retained.view().closed_module().identity(), identity);
    }

    #[test]
    fn a_manifest_cannot_substitute_another_modules_semantic_identity() {
        let record = optimization_record(&closed_module(false));
        let mut changed = TerminalModule::declarations();
        let mut identities = TerminalIdentityTableBuilder::default();
        identities.intern("different_program");
        changed.identities = identities.build();
        let changed = ClosedTerminalModule::new(changed).unwrap();
        assert!(matches!(
            CanonicalTerminalArtifact::from_closed_parts(changed, record, None),
            Err(CanonicalTerminalArtifactError::Manifest(
                ArtifactManifestError::Optimization(
                    crate::PsiOptimizationExecutionRecordError::OutputMismatch
                )
            ))
        ));
    }

    #[test]
    fn retained_invocation_code_preserves_its_owner_without_becoming_portable() {
        let first = InvocationTerminalCode::from_closed_module(closed_module(true)).unwrap();
        let second = InvocationTerminalCode::from_closed_module(closed_module(true)).unwrap();
        assert_eq!(first.view().identity(), second.view().identity());
        assert_ne!(
            first.view().custody_identity(),
            second.view().custody_identity()
        );

        let identity = first.view().custody_identity();
        let retained = first.retain_code();
        let clone = retained.clone();
        assert!(std::ptr::eq(
            first.view().module(),
            retained.view().module()
        ));
        drop(first);
        drop(retained);
        assert_eq!(clone.view().custody_identity(), identity);
        assert_eq!(
            clone.view().identity(),
            clone.view().closed_module().identity()
        );

        let closed = closed_module(true);
        let record = optimization_record(&closed);
        assert!(CanonicalTerminalArtifact::from_closed_parts(closed, record, None).is_err());
        assert!(InvocationTerminalCode::from_closed_module(closed_module(false)).is_err());
    }

    #[test]
    fn cloned_artifacts_share_immutable_sections_and_custody_check() {
        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let received = std::sync::Arc::new(CanonicalTerminalArtifact::from_bytes(bytes).unwrap());
        let cloned = (*received).clone();
        assert_eq!(*received, cloned);
        assert!(std::ptr::eq(
            received.semantic_bytes(),
            cloned.semantic_bytes()
        ));
        assert!(std::ptr::eq(
            received.optimization_bytes(),
            cloned.optimization_bytes()
        ));
        if let (Some(a), Some(b)) = (received.debug_bytes(), cloned.debug_bytes()) {
            assert!(std::ptr::eq(a, b));
        }

        let view_a: TerminalExecutionView<'_> = received.view().into();
        let view_b: TerminalExecutionView<'_> = cloned.view().into();
        assert!(view_a.same_custody(view_b));
        let inv_a = InvocationTerminalCode::from_closed_module(closed_module(true)).unwrap();
        let inv_b = InvocationTerminalCode::from_closed_module(closed_module(true)).unwrap();
        assert!(inv_a.view().same_custody(inv_a.view()));
        assert!(!inv_a.view().same_custody(inv_b.view()));
        assert!(!view_a.same_custody(inv_a.view()));
    }

    #[test]
    fn received_and_rebound_publications_match_fresh_encoding_and_fail_closed() {
        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let received = CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
        let metadata = received.publication_metadata().unwrap().clone();
        let evidence = received.published_evidence().cloned();

        let base_a = CanonicalTerminalArtifact::from_closed_parts(
            received.closed_module().clone(),
            received.optimization().clone(),
            None,
        )
        .unwrap();
        let lazy = base_a
            .with_publication(metadata.clone(), evidence.clone())
            .unwrap();
        // Before any manifest() call, the publication manifest hash stays deferred.
        assert!(lazy.published_manifest.get().is_none());
        let encoded = lazy.to_bytes();
        let decoded = CanonicalTerminalArtifact::from_bytes(&encoded).unwrap();
        assert_eq!(lazy.manifest(), decoded.manifest());
        assert_eq!(encoded, decoded.to_bytes());

        // Rebinding onto a different module identity must match fresh encoding
        // whether or not `prior`'s wire bytes were already materialized.
        let mut changed = received.semantic_module().clone();
        changed.scalars.folded_constants.target = Some("linux_x86_64".into());
        let changed_closed = ClosedTerminalModule::new(changed).unwrap();
        let changed_record = optimization_record(&changed_closed);
        let changed_evidence = evidence
            .as_ref()
            .map(|ev| std::sync::Arc::new(changed_closed.evidence_seals(ev.seals.clone())));
        let fresh = CanonicalTerminalArtifact::from_closed_parts(
            changed_closed.clone(),
            changed_record.clone(),
            None,
        )
        .unwrap()
        .with_publication(metadata.clone(), changed_evidence.clone())
        .unwrap();
        let rebound_from_encoded = CanonicalTerminalArtifact::from_closed_parts(
            changed_closed.clone(),
            changed_record.clone(),
            None,
        )
        .unwrap()
        .with_publication_from_prior(&lazy, changed_evidence.clone())
        .unwrap();
        assert_eq!(rebound_from_encoded.manifest(), fresh.manifest());
        assert_eq!(rebound_from_encoded.to_bytes(), fresh.to_bytes());

        // Two independent decodes are not the same seal allocation, even
        // when their bytes agree. Only the originating bundle can be rebound.
        if changed_evidence.is_some() {
            let unrelated = CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
            let base = CanonicalTerminalArtifact::from_closed_parts(
                changed_closed.clone(),
                changed_record.clone(),
                None,
            )
            .unwrap();
            assert!(
                base.with_publication_from_prior(&unrelated, changed_evidence.clone())
                    .is_err()
            );
        }
        assert!(
            received
                .publication
                .as_ref()
                .unwrap()
                .wire_bytes
                .get()
                .is_none()
        );
        let rebound_from_lazy =
            CanonicalTerminalArtifact::from_closed_parts(changed_closed, changed_record, None)
                .unwrap()
                .with_publication_from_prior(&received, changed_evidence)
                .unwrap();
        assert_eq!(rebound_from_lazy.manifest(), fresh.manifest());
        assert_eq!(rebound_from_lazy.to_bytes(), fresh.to_bytes());

        // Tampered seal fingerprint must still fail closed inside `with_publication`.
        if let Some(valid_ev) = evidence
            && !valid_ev.seals.is_empty()
        {
            let mut tampered = (*valid_ev).clone();
            tampered.seals[0].fingerprint[0] ^= 0xff;
            let tampered_base = CanonicalTerminalArtifact::from_closed_parts(
                received.closed_module().clone(),
                received.optimization().clone(),
                None,
            )
            .unwrap();
            assert!(
                tampered_base
                    .with_publication(
                        received.publication_metadata().unwrap().clone(),
                        Some(std::sync::Arc::new(tampered)),
                    )
                    .is_err()
            );
        }
    }

    #[test]
    fn decode_proof_ledger_matches_full_decode_and_rejects_tampered_semantic_bytes() {
        let closed = closed_module(false);
        let record = optimization_record(&closed);
        let base = CanonicalTerminalArtifact::from_closed_parts(closed, record, None).unwrap();
        let bare_bytes = base.to_bytes();
        assert!(CanonicalTerminalArtifact::decode_proof_ledger(&bare_bytes).is_none());

        let ledger = crate::proof_ledger::ProofLedger::new(
            crate::proof_ledger::ProofIndex {
                compiler_binary_identity: [0x11; 32],
                declarations_digest: [0x22; 32],
                source_digest: [0x55; 32],
                machines: vec![crate::proof_ledger::MachineKey {
                    abi_hash: [0x33; 32],
                    content_sha256: [0x44; 32],
                    identity_hash: [0x66; 32],
                }],
                abi_rev: vec![Vec::new()],
                body_rev: vec![Vec::new()],
            },
            vec![Vec::new()],
        );
        let with_ledger = base.with_proof_ledger(ledger);
        let bytes = with_ledger.to_bytes();

        let direct = CanonicalTerminalArtifact::decode_proof_ledger(&bytes)
            .expect("direct ledger decode succeeds on valid artifact");
        let full = CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
        assert_eq!(direct.index, full.proof_ledger().unwrap().index);
        assert_eq!(
            direct.decode_all_seals().unwrap(),
            full.proof_ledger().unwrap().decode_all_seals().unwrap()
        );
        assert!(
            CanonicalTerminalArtifact::decode_verified_proof_ledger(
                &bytes,
                [0x11; 32],
                Some([0x55; 32]),
            )
            .is_some()
        );
        // Verify direct section-backed `verified_proof_ledger` works on Mode B stdlib artifacts too.
        let sealed_stdlib = with_ledger
            .verified_proof_ledger([0x11; 32])
            .expect("sealed stdlib artifact exposes verified proof ledger directly from sections");
        assert_eq!(sealed_stdlib.source_digest(), [0x55; 32]);
        assert_eq!(sealed_stdlib.machines().len(), 1);
        assert_eq!(sealed_stdlib.decode_machine_seals(0), Some(Vec::new()));
        assert!(
            CanonicalTerminalArtifact::decode_verified_proof_ledger(
                &bytes,
                [0x12; 32],
                Some([0x55; 32]),
            )
            .is_none()
        );
        assert!(
            CanonicalTerminalArtifact::decode_verified_proof_ledger(
                &bytes,
                [0x11; 32],
                Some([0x56; 32]),
            )
            .is_none()
        );
        assert!(
            CanonicalTerminalArtifact::decode_verified_proof_ledger(
                &bytes,
                [0x11; 32],
                Some([0; 32]),
            )
            .is_none()
        );

        // Flipping a byte inside the semantic section and recomputing the
        // trailing BLAKE3 commitment must still fail closed because the
        // semantic fingerprint no longer matches the embedded PSIOEVD\0 binding.
        let mut tampered_semantic = bytes.clone();
        let semantic_offset = 43usize;
        tampered_semantic[semantic_offset] ^= 0x01;
        let payload_len = tampered_semantic.len() - 32;
        let commitment = *wire::crypto::blake3::hash(&tampered_semantic[..payload_len]).as_bytes();
        tampered_semantic[payload_len..].copy_from_slice(&commitment);
        assert!(CanonicalTerminalArtifact::decode_proof_ledger(&tampered_semantic).is_none());

        // Flipping the trailing commitment or truncating must fail closed.
        let mut bad_commitment = bytes.clone();
        *bad_commitment.last_mut().unwrap() ^= 0x01;
        assert!(CanonicalTerminalArtifact::decode_proof_ledger(&bad_commitment).is_none());
        assert!(
            CanonicalTerminalArtifact::decode_proof_ledger(&bytes[..bytes.len() - 1]).is_none()
        );
    }

    #[test]
    fn verified_proof_ledger_opens_user_modular_artifacts_and_rejects_mismatched_compiler() {
        let closed = closed_module(false);
        let record = optimization_record(&closed);
        let base = CanonicalTerminalArtifact::from_closed_parts(closed, record, None).unwrap();
        assert!(base.verified_proof_ledger([0x11; 32]).is_none());

        let ledger = crate::proof_ledger::ProofLedger::new(
            crate::proof_ledger::ProofIndex {
                compiler_binary_identity: [0x11; 32],
                declarations_digest: [0x22; 32],
                source_digest: [0; 32],
                machines: vec![crate::proof_ledger::MachineKey {
                    abi_hash: [0x33; 32],
                    content_sha256: [0x44; 32],
                    identity_hash: [0x66; 32],
                }],
                abi_rev: vec![Vec::new()],
                body_rev: vec![Vec::new()],
            },
            vec![Vec::new()],
        );
        let sealed = base.with_proof_ledger(ledger);
        let bytes = sealed.to_bytes();

        // Works both from freshly sealed artifact and reopened artifact.
        let from_sealed = sealed
            .verified_proof_ledger([0x11; 32])
            .expect("sealed modular artifact exposes verified proof ledger");
        assert_eq!(from_sealed.source_digest(), [0; 32]);
        assert_eq!(from_sealed.machines().len(), 1);
        assert_eq!(from_sealed.machines()[0].identity_hash, [0x66; 32]);
        assert_eq!(from_sealed.machines()[0].abi_hash, [0x33; 32]);
        assert_eq!(from_sealed.machines()[0].content_sha256, [0x44; 32]);
        assert!(sealed.verified_proof_ledger([0x12; 32]).is_none());

        let reopened = CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
        let from_reopened = reopened
            .verified_proof_ledger([0x11; 32])
            .expect("reopened modular artifact exposes zero-copy verified proof ledger");
        assert_eq!(from_reopened.machines(), from_sealed.machines());
        assert!(reopened.verified_proof_ledger([0x12; 32]).is_none());

        let direct =
            CanonicalTerminalArtifact::decode_verified_proof_ledger(&bytes, [0x11; 32], None)
                .expect("direct modular proof ledger decode succeeds");
        assert_eq!(direct.machines(), from_sealed.machines());
        assert!(
            CanonicalTerminalArtifact::decode_verified_proof_ledger(&bytes, [0x12; 32], None)
                .is_none()
        );
        assert!(
            CanonicalTerminalArtifact::decode_verified_proof_ledger(
                &bytes[..bytes.len() - 1],
                [0x11; 32],
                None,
            )
            .is_none()
        );
    }
}
