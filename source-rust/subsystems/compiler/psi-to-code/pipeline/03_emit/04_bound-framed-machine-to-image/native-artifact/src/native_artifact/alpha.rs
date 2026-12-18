// Retains an emitted Alpha bootstrap tape alongside its canonical Terminal Psi artifact, provider admission, and domain-separated BLAKE3 identity.
use super::NativeImageProviders;
use std::sync::Arc;
use terminal_codec::CanonicalTerminalArtifact;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AlphaTapeIdentity([u8; 32]);

impl std::fmt::Display for AlphaTapeIdentity {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for byte in self.0 {
            write!(formatter, "{byte:02x}")?;
        }
        Ok(())
    }
}

pub struct AlphaTape {
    psi: Arc<CanonicalTerminalArtifact>,
    bytes: Vec<u8>,                  // Non-empty emitted Alpha tape payload.
    providers: NativeImageProviders, // Must match `TargetProfile::AlphaBootstrap` and `psi.view().identity()`.
    identity: AlphaTapeIdentity, // Domain-separated BLAKE3 over `psi` manifest identity and `bytes`.
}

impl std::fmt::Debug for AlphaTape {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("AlphaTape")
            .field("identity", &self.identity)
            .field("byte_count", &self.bytes.len())
            .finish_non_exhaustive()
    }
}

impl AlphaTape {
    pub const FILE_NAME: &'static str = "omega-program.tape";

    pub fn from_emitted(
        psi: Arc<CanonicalTerminalArtifact>,
        bytes: Vec<u8>,
        providers: NativeImageProviders,
    ) -> Result<Self, &'static str> {
        if providers.profile != target::TargetProfile::AlphaBootstrap
            || providers.psi != psi.view().identity()
        {
            return Err("Alpha tape requires matching Psi and Alpha provider admission");
        }
        if bytes.is_empty() {
            return Err("Alpha emission produced an empty tape");
        }
        let mut digest = wire::digest_encoder::DomainDigestEncoder::new(
            b"omega.alpha-bootstrap-tape.blake3.v1\0",
        );
        digest.bytes(psi.manifest().identity().as_bytes());
        digest.bytes(&bytes);
        Ok(Self {
            psi,
            bytes,
            providers,
            identity: AlphaTapeIdentity(digest.finish()),
        })
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn psi_artifact(&self) -> &CanonicalTerminalArtifact {
        &self.psi
    }

    pub fn psi_arc(&self) -> Arc<CanonicalTerminalArtifact> {
        Arc::clone(&self.psi)
    }

    pub const fn providers(&self) -> &NativeImageProviders {
        &self.providers
    }

    pub const fn identity(&self) -> AlphaTapeIdentity {
        self.identity
    }
}
