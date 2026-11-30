use terminal_psi::TerminalModule;

use crate::{
    CodecError, PsiOptimizationExecutionIdentity, PsiOptimizationExecutionRecord,
    PsiOptimizationExecutionRecordError, TerminalPsiIdentity, terminal_psi_identity,
};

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
                write_hex(formatter, &self.0)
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
    publication: Option<SectionFingerprint>,
    identity: TerminalArtifactIdentity,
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
        let fingerprint = hash_section(b"psi-publication-section\0", section);
        let mut subject = [0u8; 64];
        let base = if self.publication.is_some() {
            artifact_identity(
                self.semantic,
                self.optimization,
                self.installation,
                self.debug,
            )
        } else {
            self.identity
        };
        subject[..32].copy_from_slice(base.as_bytes());
        self.publication = Some(fingerprint);
        subject[32..].copy_from_slice(fingerprint.as_bytes());
        self.identity = TerminalArtifactIdentity(hash(b"psi-published-artifact\0", &subject));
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

pub fn validate_artifact_manifest(
    semantic_module: &TerminalModule,
    optimization: &PsiOptimizationExecutionRecord,
    installation_record: Option<&[u8]>,
    debug_maps: Option<&[u8]>,
    manifest: TerminalArtifactManifest,
) -> Result<(), ArtifactManifestError> {
    validate_artifact_manifest_with_publication(
        semantic_module,
        optimization,
        installation_record,
        debug_maps,
        None,
        manifest,
    )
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
    let mut bytes = Vec::new();
    crate::codec_bytes::push_encoded(&mut bytes, MANIFEST_FORMAT_MARKER.to_le_bytes());
    crate::codec_bytes::push_encoded(&mut bytes, semantic.vocabulary_marker.get().to_le_bytes());
    bytes.extend_from_slice(semantic.program_fingerprint.as_bytes());
    bytes.extend_from_slice(optimization.as_bytes());
    for fingerprint in [installation, debug] {
        match fingerprint {
            None => bytes.push(0),
            Some(fp) => {
                bytes.push(1);
                bytes.extend_from_slice(fp.as_bytes());
            }
        }
    }
    TerminalArtifactIdentity(hash(ARTIFACT_DOMAIN, &bytes))
}

fn hash(domain: &[u8], bytes: &[u8]) -> [u8; 32] {
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(domain);
    let byte_len = u64::try_from(bytes.len()).expect("artifact section fits the digest domain");
    digest.raw(&byte_len.to_le_bytes());
    digest.raw(bytes);
    digest.finish()
}

fn write_hex(formatter: &mut std::fmt::Formatter<'_>, bytes: &[u8; 32]) -> std::fmt::Result {
    for byte in bytes {
        write!(formatter, "{byte:02x}")?;
    }
    Ok(())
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
