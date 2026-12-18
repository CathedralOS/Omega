// Builds and validates `TerminalArtifactManifest` commitments binding a semantic module, optimization receipt, and optional installation, debug, and publication sections.

use terminal_psi::TerminalModule;

use crate::{
    CodecError, PsiOptimizationExecutionIdentity, PsiOptimizationExecutionRecord,
    PsiOptimizationExecutionRecordError, TerminalPsiIdentity, terminal_psi_identity,
};

// @Volatile: format marker and domain separators are hashed directly into
// `TerminalArtifactIdentity`; changing any value invalidates existing manifests.
const MANIFEST_FORMAT_MARKER: u16 = 4;
const INSTALLATION_DOMAIN: &[u8] = b"psi-terminal-installation-section\0";
const DEBUG_DOMAIN: &[u8] = b"psi-terminal-debug-section\0";
const ARTIFACT_DOMAIN: &[u8] = b"psi-terminal-artifact-manifest\0";

macro_rules! hex_digest_type {
    ($($name:ident),* $(,)?) => {$(
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name([u8; 32]);

        impl $name {
            pub const fn as_bytes(&self) -> &[u8; 32] {
                &self.0
            }
        }

        impl std::fmt::Debug for $name {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                std::fmt::Display::fmt(self, formatter)
            }
        }

        impl std::fmt::Display for $name {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                super::write_hex_32(formatter, &self.0)
            }
        }
    )*};
}
hex_digest_type!(SectionFingerprint, TerminalArtifactIdentity);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TerminalArtifactManifest {
    semantic: TerminalPsiIdentity,
    optimization: PsiOptimizationExecutionIdentity,
    installation: Option<SectionFingerprint>,
    debug: Option<SectionFingerprint>,
    publication: Option<SectionFingerprint>, // Layered over the unpublished identity via `with_publication`.
    identity: TerminalArtifactIdentity, // Commits to all present sections; re-derived on publication.
}

impl TerminalArtifactManifest {
    pub const fn semantic(self) -> TerminalPsiIdentity {
        self.semantic
    }
    pub const fn optimization(self) -> PsiOptimizationExecutionIdentity {
        self.optimization
    }
    pub const fn installation(self) -> Option<SectionFingerprint> {
        self.installation
    }
    pub const fn debug(self) -> Option<SectionFingerprint> {
        self.debug
    }
    pub const fn publication(self) -> Option<SectionFingerprint> {
        self.publication
    }
    pub const fn identity(self) -> TerminalArtifactIdentity {
        self.identity
    }

    /// Publication facts participate in host authorization even when executable code is identical.
    pub fn with_publication(mut self, section: &[u8]) -> Self {
        let publication_fingerprint = hash_section(b"psi-publication-section\0", section);
        let mut identity_input = [0u8; 64];
        // Recompute the unpublished base if a publication section was already attached
        // so calling `with_publication` repeatedly replaces rather than double-hashing it.
        let unpublished_identity = if self.publication.is_some() {
            artifact_identity(
                self.semantic,
                self.optimization,
                self.installation,
                self.debug,
            )
        } else {
            self.identity
        };
        identity_input[..32].copy_from_slice(unpublished_identity.as_bytes());
        self.publication = Some(publication_fingerprint);
        identity_input[32..].copy_from_slice(publication_fingerprint.as_bytes());
        self.identity =
            TerminalArtifactIdentity(hash(b"psi-published-artifact\0", &identity_input));
        self
    }
}

pub fn build_artifact_manifest(
    semantic_module: &TerminalModule,
    optimization: &PsiOptimizationExecutionRecord,
    installation_record: Option<&[u8]>,
    debug_maps: Option<&[u8]>,
) -> Result<TerminalArtifactManifest, ArtifactManifestError> {
    let semantic =
        terminal_psi_identity(semantic_module).map_err(ArtifactManifestError::Semantic)?;
    manifest_for_semantic(semantic, optimization, installation_record, debug_maps)
}

pub fn manifest_for_semantic(
    semantic: TerminalPsiIdentity,
    optimization: &PsiOptimizationExecutionRecord,
    installation_record: Option<&[u8]>,
    debug_maps: Option<&[u8]>,
) -> Result<TerminalArtifactManifest, ArtifactManifestError> {
    optimization
        .validate_output(semantic)
        .map_err(ArtifactManifestError::Optimization)?;
    let installation = installation_record.map(|bytes| hash_section(INSTALLATION_DOMAIN, bytes));
    let debug = debug_maps.map(|bytes| hash_section(DEBUG_DOMAIN, bytes));
    let optimization_identity = optimization.identity();
    let identity = artifact_identity(semantic, optimization_identity, installation, debug);
    Ok(TerminalArtifactManifest {
        semantic,
        optimization: optimization_identity,
        installation,
        debug,
        publication: None,
        identity,
    })
}

pub fn validate_artifact_manifest_with_publication(
    semantic_module: &TerminalModule,
    optimization: &PsiOptimizationExecutionRecord,
    installation_record: Option<&[u8]>,
    debug_maps: Option<&[u8]>,
    publication: Option<&[u8]>,
    manifest: TerminalArtifactManifest,
) -> Result<(), ArtifactManifestError> {
    let base = build_artifact_manifest(
        semantic_module,
        optimization,
        installation_record,
        debug_maps,
    )?;
    let expected = publication.map_or(base, |section| base.with_publication(section));
    if expected != manifest {
        return Err(ArtifactManifestError::ManifestMismatch);
    }
    Ok(())
}

fn hash_section(domain: &[u8], bytes: &[u8]) -> SectionFingerprint {
    SectionFingerprint(hash(domain, bytes))
}

fn artifact_identity(
    semantic: TerminalPsiIdentity,
    optimization: PsiOptimizationExecutionIdentity,
    installation: Option<SectionFingerprint>,
    debug: Option<SectionFingerprint>,
) -> TerminalArtifactIdentity {
    // 2 (format) + 2 (vocabulary) + 32 (semantic) + 32 (optimization) + 2 * (1 + 32) = 134 bytes max.
    let mut identity_bytes = [0u8; 134];
    identity_bytes[0..2].copy_from_slice(&MANIFEST_FORMAT_MARKER.to_le_bytes());
    identity_bytes[2..4].copy_from_slice(&semantic.vocabulary_marker.get().to_le_bytes());
    identity_bytes[4..36].copy_from_slice(semantic.program_fingerprint.as_bytes());
    identity_bytes[36..68].copy_from_slice(optimization.as_bytes());
    let mut used_byte_count = 68;
    for fingerprint in [installation, debug] {
        match fingerprint {
            None => {
                identity_bytes[used_byte_count] = 0;
                used_byte_count += 1;
            }
            Some(section_fingerprint) => {
                identity_bytes[used_byte_count] = 1;
                identity_bytes[used_byte_count + 1..used_byte_count + 33]
                    .copy_from_slice(section_fingerprint.as_bytes());
                used_byte_count += 33;
            }
        }
    }
    TerminalArtifactIdentity(hash(ARTIFACT_DOMAIN, &identity_bytes[..used_byte_count]))
}

fn hash(domain: &[u8], bytes: &[u8]) -> [u8; 32] {
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(domain);
    let byte_len = u64::try_from(bytes.len()).expect("artifact section fits the digest domain");
    digest.raw(&byte_len.to_le_bytes());
    digest.raw(bytes);
    digest.finish()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ArtifactManifestError {
    Semantic(CodecError),
    Optimization(PsiOptimizationExecutionRecordError),
    ManifestMismatch,
}

impl std::fmt::Display for ArtifactManifestError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{self:?}")
    }
}

impl std::error::Error for ArtifactManifestError {}
