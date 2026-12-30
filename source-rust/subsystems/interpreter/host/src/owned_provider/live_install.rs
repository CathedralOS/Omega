// Live admitted-artifact installation for `ProviderLoader::load_provider`
// (`wiki/spec/build/component_publication.md#owned-runtime-providers` and
// `wiki/spec/build/executable_installation.md#placement-lifecycle`).
//
// Admits freshly compiled, previously unknown `Build::export_provider` Psi
// artifacts and verified component descriptions at runtime, optionally
// materializing and installing their native machine code through OS-backed
// hardware-enforced W^X `OsCodePlacement` (`Writable -> Materialized -> Frozen
// -> Validated -> Installed -> Retired | Quarantined`).

use std::sync::Arc;

use access_admission::{
    CodePlacementPhase, InstallationAudience, PlacementId, admit_executable_artifact,
};
use access_vocabulary::extent_contracts::ExtentQualificationId;
use native_provider_runtime::{OsCodePlacement, compute_code_placement_digest};
use psi_authorization::{AuthorizedTerminalArtifact, HostProducerTrust, authorize_terminal_artifact};
use semantic_vocabulary::BoundaryMachineId;
use terminal_codec::CanonicalTerminalArtifact;
use terminal_interpreter::TerminalRuntimeSupplyRequest;
use terminal_psi::TerminalIdentityIndex;

use super::{
    OwnedPsiProvider, OwnedPsiProviderRetirement, ProviderLoaderRegistry, PsiProviderRecord,
    policy::{
        PROVIDER_CUSTODY_ERR_ACTIVE_BORROW_LOAN, PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN,
        PROVIDER_CUSTODY_OK, compute_provider_bytes_digest,
    },
};

/// Native code payload bundled with an admitted `Build::export_provider`
/// component for OS W^X `OsCodePlacement` installation.
#[derive(Debug, Clone, Copy)]
pub struct AdmittedNativeCodeImage<'a> {
    pub code_bytes: &'a [u8],
    pub expected_blake3_digest: [u8; 32],
    pub entry_offset: usize,
    pub relocation_count: u32,
    pub audience: InstallationAudience,
}

/// Live installed owned provider backing both verified Psi invocation
/// (`OwnedPsiProvider::get`) and optional OS W^X `OsCodePlacement` native
/// machine code.
pub struct LiveInstalledProvider {
    era_pin: u64,
    receiver: terminal_psi::TerminalPsiIdentity,
    schema_declaration: TerminalIdentityIndex,
    schema_application: TerminalIdentityIndex,
    image_digest: [u8; 32],
    description_digest: [u8; 32],
    provider: OwnedPsiProvider,
    code_placement: Option<OsCodePlacement>,
    entry_offset: usize,
}

impl LiveInstalledProvider {
    /// Admit a freshly compiled, unknown `Build::export_provider` Psi image +
    /// verified component description (+ optional native W^X code image) at
    /// runtime with BLAKE3 and receiver contract verification.
    pub fn load(
        era_pin: u64,
        receiver: &AuthorizedTerminalArtifact,
        declaration: TerminalIdentityIndex,
        application: TerminalIdentityIndex,
        image_bytes: &[u8],
        description_bytes: &[u8],
        trust: Option<&HostProducerTrust>,
        native_code: Option<AdmittedNativeCodeImage<'_>>,
        environment: TerminalRuntimeSupplyRequest<'_>,
    ) -> Result<Self, String> {
        if era_pin == 0 {
            return Err("live provider installation requires a non-zero era pin".into());
        }
        if image_bytes.is_empty() || description_bytes.is_empty() {
            return Err("live provider load requires non-empty image and description bytes".into());
        }
        let image_digest = compute_provider_bytes_digest(image_bytes);
        let description_digest = compute_provider_bytes_digest(description_bytes);

        let decoded = CanonicalTerminalArtifact::from_bytes(image_bytes)
            .map_err(|err| format!("failed to decode supplier Psi artifact: {err:?}"))?;
        let authorized = authorize_terminal_artifact(Arc::new(decoded), trust)
            .map_err(|err| format!("supplier artifact authorization failed: {err:?}"))?;

        let provider = OwnedPsiProvider::load(
            receiver,
            declaration,
            application,
            authorized,
            description_bytes,
            environment,
        )?;

        let (code_placement, entry_offset) = match native_code {
            Some(native) => {
                let installed = install_native_wx_placement(
                    era_pin,
                    image_digest,
                    description_digest,
                    native,
                    false,
                )?;
                (Some(installed), native.entry_offset)
            }
            None => (None, 0),
        };

        Ok(Self {
            era_pin,
            receiver: receiver.artifact().view().identity(),
            schema_declaration: declaration,
            schema_application: application,
            image_digest,
            description_digest,
            provider,
            code_placement,
            entry_offset,
        })
    }

    pub const fn era_pin(&self) -> u64 {
        self.era_pin
    }

    pub const fn image_digest(&self) -> [u8; 32] {
        self.image_digest
    }

    pub const fn description_digest(&self) -> [u8; 32] {
        self.description_digest
    }

    pub fn get(
        &self,
        receiver: &AuthorizedTerminalArtifact,
    ) -> Result<PsiProviderRecord<'_>, String> {
        self.provider.get(receiver)
    }

    pub fn native_entry_pointer(&self) -> Option<*const u8> {
        self.code_placement
            .as_ref()
            .and_then(|placement| placement.entry_pointer(self.entry_offset))
    }

    pub fn code_placement_phase(&self) -> Option<&CodePlacementPhase> {
        self.code_placement.as_ref().map(OsCodePlacement::phase)
    }

    /// Sequentially replace this live provider with a freshly admitted unknown
    /// candidate. Refusal leaves `self` completely intact and callable.
    pub fn replace(
        &mut self,
        next_era_pin: u64,
        receiver: &AuthorizedTerminalArtifact,
        image_bytes: &[u8],
        description_bytes: &[u8],
        trust: Option<&HostProducerTrust>,
        native_code: Option<AdmittedNativeCodeImage<'_>>,
        environment: TerminalRuntimeSupplyRequest<'_>,
    ) -> Result<OwnedPsiProviderRetirement, String> {
        if next_era_pin == 0 || next_era_pin == self.era_pin {
            return Err("replacement requires a fresh non-zero era pin".into());
        }
        if receiver.artifact().view().identity() != self.receiver {
            return Err("replacement receiver differs from installed live provider".into());
        }
        if image_bytes.is_empty() || description_bytes.is_empty() {
            return Err("replacement requires non-empty image and description bytes".into());
        }
        let image_digest = compute_provider_bytes_digest(image_bytes);
        let description_digest = compute_provider_bytes_digest(description_bytes);
        let decoded = CanonicalTerminalArtifact::from_bytes(image_bytes)
            .map_err(|err| format!("replacement Psi decode failed: {err:?}"))?;
        let authorized = authorize_terminal_artifact(Arc::new(decoded), trust)
            .map_err(|err| format!("replacement authorization failed: {err:?}"))?;

        let next_provider = self.provider.replace_from(
            receiver,
            self.schema_declaration,
            self.schema_application,
            authorized,
            description_bytes,
            environment,
        )?;

        let (next_placement, next_entry_offset) = match native_code {
            Some(native) => {
                let installed = install_native_wx_placement(
                    next_era_pin,
                    image_digest,
                    description_digest,
                    native,
                    true,
                )?;
                (Some(installed), native.entry_offset)
            }
            None => (None, 0),
        };

        // Commit replacement atomically and retire the superseded era cleanly.
        let old_provider = std::mem::replace(&mut self.provider, next_provider);
        let old_placement = std::mem::replace(&mut self.code_placement, next_placement);
        self.era_pin = next_era_pin;
        self.image_digest = image_digest;
        self.description_digest = description_digest;
        self.entry_offset = next_entry_offset;

        if let Some(placement) = old_placement {
            let _ = placement
                .retire(true)
                .map_err(|(_, err)| format!("superseded OS placement retire failed: {err}"))?;
        }
        old_provider.retire()
    }

    /// Retire this live provider. When `quiescent == false` and an OS W^X
    /// placement is installed, transitions the OS pages to `PROT_NONE`
    /// (`Quarantined`) and rejects retirement.
    pub fn retire(self, quiescent: bool) -> Result<OwnedPsiProviderRetirement, String> {
        if let Some(placement) = self.code_placement {
            placement
                .retire(quiescent)
                .map_err(|(_quarantined, err)| err.message)?;
        }
        if !quiescent {
            return Err("incomplete retirement drain left live provider non-quiescent".into());
        }
        self.provider.retire()
    }
}

fn install_native_wx_placement(
    era_pin: u64,
    image_digest: [u8; 32],
    description_digest: [u8; 32],
    native: AdmittedNativeCodeImage<'_>,
    replacement_quiescence_proved: bool,
) -> Result<OsCodePlacement, String> {
    if native.code_bytes.is_empty() {
        return Err("admitted native code image must be non-empty".into());
    }
    if native.entry_offset >= native.code_bytes.len() {
        return Err("admitted native entry offset exceeds code image footprint".into());
    }
    let actual_code_digest = compute_code_placement_digest(native.code_bytes);
    if actual_code_digest != native.expected_blake3_digest {
        return Err("admitted native code BLAKE3 digest mismatch (possible tampering)".into());
    }
    let placement_id = PlacementId::from_compatibility_fingerprint(era_pin)
        .ok_or_else(|| "invalid zero placement id".to_owned())?;
    let qual_id = ExtentQualificationId::from_normalized_identity(era_pin)
        .map_err(|_| "invalid zero qualification id".to_owned())?;
    let mut evidence_input = Vec::with_capacity(64);
    evidence_input.extend_from_slice(&image_digest);
    evidence_input.extend_from_slice(&description_digest);
    let evidence_digest = compute_code_placement_digest(&evidence_input);

    let artifact = admit_executable_artifact(
        qual_id,
        actual_code_digest,
        evidence_digest,
        native.relocation_count,
        native.code_bytes.len() as u64,
        placement_id,
    )
    .map_err(|diag| diag.0)?;

    let capacity = (native.code_bytes.len() as u64).max(4096);
    OsCodePlacement::new_writable(placement_id, capacity)
        .map_err(|err| err.message)?
        .materialize(&artifact, native.code_bytes)
        .map_err(|(_, err)| err.message)?
        .freeze()
        .map_err(|(_, err)| err.message)?
        .validate_final_bytes(native.expected_blake3_digest)
        .map_err(|(_, err)| err.message)?
        .install(native.audience, replacement_quiescence_proved)
        .map_err(|(_, err)| err.message)
}

impl ProviderLoaderRegistry {
    /// Admit and install a freshly compiled, previously unknown
    /// `Build::export_provider` component directly through the registry
    /// custody table, returning a `LiveInstalledProvider` pinned to its
    /// registered era pin.
    pub fn load_admitted_component(
        &self,
        boundary_id: BoundaryMachineId,
        requirement_id: u64,
        target_profile: u8,
        receiver: &AuthorizedTerminalArtifact,
        declaration: TerminalIdentityIndex,
        application: TerminalIdentityIndex,
        image_bytes: &[u8],
        description_bytes: &[u8],
        trust: Option<&HostProducerTrust>,
        native_code: Option<AdmittedNativeCodeImage<'_>>,
        environment: TerminalRuntimeSupplyRequest<'_>,
    ) -> Result<LiveInstalledProvider, String> {
        let era_pin = self.reserve_live_era_pin()?;
        let live = LiveInstalledProvider::load(
            era_pin,
            receiver,
            declaration,
            application,
            image_bytes,
            description_bytes,
            trust,
            native_code,
            environment,
        )?;
        self.register_live_slot(
            era_pin,
            boundary_id,
            requirement_id,
            target_profile,
            live.image_digest(),
            live.description_digest(),
        );
        Ok(live)
    }

    /// Replace a live admitted component in place, enforcing active-borrow
    /// custody checks before admitting the replacement candidate.
    pub fn replace_admitted_component(
        &self,
        live: &mut LiveInstalledProvider,
        receiver: &AuthorizedTerminalArtifact,
        image_bytes: &[u8],
        description_bytes: &[u8],
        trust: Option<&HostProducerTrust>,
        native_code: Option<AdmittedNativeCodeImage<'_>>,
        environment: TerminalRuntimeSupplyRequest<'_>,
    ) -> Result<OwnedPsiProviderRetirement, String> {
        let old_era = live.era_pin();
        let Some(slot) = self.slot_by_era_pin(old_era) else {
            return Err(format!(
                "live provider replacement rejected: missing era pin {old_era} (code {PROVIDER_CUSTODY_ERR_MISSING_ERA_PIN})"
            ));
        };
        if slot.retired {
            return Err("live provider replacement rejected: era is already retired".into());
        }
        if slot.active_borrow_loans > 0 || slot.active_extracted_callable_loans > 0 {
            return Err(format!(
                "live provider replacement rejected while borrow loan is active (code {PROVIDER_CUSTODY_ERR_ACTIVE_BORROW_LOAN})"
            ));
        }
        let next_era = self.reserve_live_era_pin()?;
        let retirement = live.replace(
            next_era,
            receiver,
            image_bytes,
            description_bytes,
            trust,
            native_code,
            environment,
        )?;
        let retire_status = self.retire(old_era);
        debug_assert_eq!(retire_status, PROVIDER_CUSTODY_OK);
        self.register_live_slot(
            next_era,
            slot.boundary_id,
            slot.requirement_id,
            slot.target_profile,
            live.image_digest(),
            live.description_digest(),
        );
        Ok(retirement)
    }
}
