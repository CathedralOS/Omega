// Seals and replays the non-installable Dynamic-ELF native artifact (`DynamicElfNativeArtifact`), keeping its identity domain-separated from direct `NativeArtifactIdentity`.

use super::identity::derive_native_artifact_identity;
use super::{NativeArtifactParts, NativeProviderExecution, NativeSelectedProviderPlan};
use ::boundary_applications::TerminalBoundaryApplicationCoverage;
const DYNAMIC_ELF_NATIVE_ARTIFACT_IDENTITY_DOMAIN: &[u8] =
    b"omega.dynamic-elf-native-artifact.blake3.v1\0";

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DynamicElfNativeArtifactIdentity([u8; 32]);

impl DynamicElfNativeArtifactIdentity {
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl std::fmt::Debug for DynamicElfNativeArtifactIdentity {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(self, formatter)
    }
}

impl std::fmt::Display for DynamicElfNativeArtifactIdentity {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&crate::digest_encoder::hex(&self.0))
    }
}

#[derive(Debug)]
#[must_use = "dynamic ELF native custody is non-installable and must be replayed"]
pub struct DynamicElfNativeArtifact(RetainedDynamicElfArtifact);

/// The sealed image and its read-only inspection operations.
#[derive(Debug)]
pub struct RetainedDynamicElfArtifact {
    parts: DynamicElfNativeArtifactParts,
    identity: DynamicElfNativeArtifactIdentity, // Domain-separated over `derive_native_artifact_identity` so dynamic ELF artifacts cannot collide with direct `NativeArtifactIdentity`.
}

pub type DynamicElfNativeArtifactParts =
    NativeArtifactParts<image_emission::RequestedDynamicElfImage>;

impl std::ops::Deref for DynamicElfNativeArtifact {
    type Target = RetainedDynamicElfArtifact;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl DynamicElfNativeArtifact {
    /// Seal the emitted image directly, as the direct product does; no
    /// physical evidence derivation runs on emission.
    pub(crate) fn from_emitted_parts(parts: DynamicElfNativeArtifactParts) -> Self {
        let mut artifact = RetainedDynamicElfArtifact {
            parts,
            identity: DynamicElfNativeArtifactIdentity([0; 32]),
        };
        artifact.identity = artifact.recomputed_identity();
        Self(artifact)
    }

    pub fn into_retained(self) -> RetainedDynamicElfArtifact {
        self.0
    }

    pub fn into_parts(self) -> DynamicElfNativeArtifactParts {
        self.0.parts
    }
}

impl RetainedDynamicElfArtifact {
    pub fn validate(&self) -> Result<(), &'static str> {
        let semantic = self.parts.psi_artifact.manifest().semantic();
        if self.parts.object.psi() != semantic {
            return Err("dynamic native artifact semantic identity disagrees with its object");
        }
        if self.parts.object.target() != self.parts.target
            || self.parts.image.emission().admitted().image().target != self.parts.target
        {
            return Err("dynamic native artifact target disagrees with its object or image");
        }
        if self.parts.image.artifact() != &self.parts.object {
            return Err("dynamic native artifact image retained a substituted object");
        }
        image_emission::validate_requested_dynamic_elf_image(&self.parts.object, &self.parts.image)
            .map_err(|_| "dynamic native artifact failed exact requested-image replay")?;
        if !self.parts.terminal_authority_closure_matches() {
            return Err(
                "dynamic native artifact closure receipt drifted from its exact realization inputs",
            );
        }
        self.parts.validate_admitted_facts()?;
        if self.parts.selected_provider_closure_report_identity == 0 {
            return Err(
                "dynamic native artifact selected provider closure has the reserved zero identity",
            );
        }

        super::provider_execution::replay_provider_executions(
            &self.parts.object.emission_facts().admission,
            self.parts.object.boundary_settlements(),
            self.parts.object.foreign_calls(),
            &self.parts.selected_provider_plans,
            &self.parts.provider_executions,
            &self.parts.native_bindings,
            &self.parts.native_calling,
        )
        .map_err(super::provider_execution::ProviderExecutionReplayError::dynamic_message)?;
        let final_image_symbol_digest = *self.final_image_symbol_digest().as_bytes();
        // As for direct artifacts, the receiver re-verifies physical spans and
        // custody without computing throwaway digests that validate discards.
        self.parts.audit_physical_evidence(
            self.parts.image.output(),
            final_image_symbol_digest,
            false,
        )?;
        if self.identity != self.recomputed_identity_with_symbol_digest(final_image_symbol_digest) {
            return Err("dynamic native artifact identity disagrees with retained custody");
        }
        Ok(())
    }

    fn final_image_symbol_digest(&self) -> image::FinalImageSymbolDigest {
        image::final_image_symbol_digest(self.parts.image.emission().admitted().image())
    }

    fn recomputed_identity(&self) -> DynamicElfNativeArtifactIdentity {
        self.recomputed_identity_with_symbol_digest(*self.final_image_symbol_digest().as_bytes())
    }

    fn recomputed_identity_with_symbol_digest(
        &self,
        final_image_symbol_digest: [u8; 32],
    ) -> DynamicElfNativeArtifactIdentity {
        let base = derive_native_artifact_identity(self.parts.identity_fields(
            self.parts.image.output(),
            final_image_symbol_digest,
            self.parts.object.foreign_calls(),
            None,
        ));
        let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
            DYNAMIC_ELF_NATIVE_ARTIFACT_IDENTITY_DOMAIN,
        );
        digest.raw(base.as_bytes());
        DynamicElfNativeArtifactIdentity(digest.finish())
    }

    pub const fn target(&self) -> target::NativeTarget {
        self.parts.target
    }

    pub fn psi_artifact(&self) -> &terminal_codec::CanonicalTerminalArtifact {
        &self.parts.psi_artifact
    }

    pub fn shared_psi_artifact(
        &self,
    ) -> &std::sync::Arc<terminal_codec::CanonicalTerminalArtifact> {
        &self.parts.psi_artifact
    }

    pub const fn object(&self) -> &image_emission::ObjectArtifact {
        &self.parts.object
    }

    pub const fn image(&self) -> &image_emission::RequestedDynamicElfImage {
        &self.parts.image
    }

    /// Renders the `omega-symbols.tsv` sidecar mapping emitted symbol names
    /// back to Terminal machine IDs, `.text` offsets, sizes, provenance labels,
    /// and declaration identities.
    pub fn machine_symbol_map_tsv(&self) -> String {
        super::symbol_map::render_machine_symbol_map(&self.parts.psi_artifact, &self.parts.object)
    }

    pub const fn identity(&self) -> DynamicElfNativeArtifactIdentity {
        self.identity
    }

    pub fn parallel_drop(self) {
        self.parts.parallel_drop();
    }

    pub fn selected_provider_plans(&self) -> &[NativeSelectedProviderPlan] {
        &self.parts.selected_provider_plans
    }

    pub fn provider_executions(&self) -> &[NativeProviderExecution] {
        &self.parts.provider_executions
    }

    pub const fn boundary_application_coverage(
        &self,
    ) -> Option<&TerminalBoundaryApplicationCoverage> {
        self.parts.boundary_application_coverage.as_ref()
    }
}
