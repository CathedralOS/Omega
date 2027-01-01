// Host receiver-admission gate for executable installation (`wiki/spec/build/executable_installation.md`).
//
// Wires `access_admission::{AdmittedExecutableQualification, CodePlacement,
// CodePlacementPhase, InstallationAudience, InstallationProviderReport,
// PlacementId, RetirementCompletionFacts, WriteXorExecuteMode,
// admit_executable_artifact}` into `terminal-runtime` receiver admission.
//
// Ordinary AOT compilation needs no receiving policy and grants no install or
// execute authority. Whenever the host places an executable component in memory,
// `HostExecutableReceiverGate` enforces the linear `CodePlacement` lifecycle
// (`Writable -> Materialized -> Frozen -> Validated -> Installed -> Retired` or
// `Quarantined`), checks exact content and final-byte digests, enforces
// `HardwareEnforced` / `ConventionOnly` W^X (rejecting `Unsupported`), enforces
// audience visibility and replacement quiescence, and quarantines any placement
// whose retirement drain is incomplete or still has live entry pins.

use access_admission::{
    AdmittedExecutableQualification, CodePlacement, CodePlacementPhase, InstallationAudience,
    InstallationProviderReport, PlacementId, RetirementCompletionFacts, WriteXorExecuteMode,
    admit_executable_artifact,
};
use access_vocabulary::extent_contracts::ExtentQualificationId;
use native_provider_runtime::{
    EntryPinGuard, OsCodePlacement, OsCodePlacementError, OsCodePlacementPhase,
    OsWriteXorExecuteMode, StagedPlacementLedger,
};

use crate::owned_provider::policy::{
    WX_CONVENTION_ONLY, WX_HARDWARE_ENFORCED, WX_UNSUPPORTED, compute_provider_bytes_digest,
};

/// Fail-closed diagnostic codes for host receiver-admission executable
/// installation and retirement.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HostExecutableInstallationError {
    EmptyArtifactBytes,
    ZeroEvidenceDigest,
    ZeroCapacity,
    MutatedArtifact,
    PlacementMismatch,
    FootprintExceedsCapacity,
    EmptyMaterializedBytes,
    InvalidPhaseTransition,
    FinalBytesDigestMismatch,
    UnsupportedWriteXorExecute,
    MissingAudienceVisibilityOrQuiescence,
    QuarantinedOnIncompleteDrain,
    PlacementQuarantined,
    NoActiveEntryPins,
    OsPlacement(OsCodePlacementError),
}

/// Receiver-side admission parameters for installing a materialized executable
/// artifact through the linear `CodePlacement` lifecycle.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HostExecutableInstallationRequest {
    pub placement_id: PlacementId,
    pub capacity_bytes: u64,
    pub provider_report: InstallationProviderReport,
}

/// Convert a policy W^X tag into `access_admission::WriteXorExecuteMode`.
/// Unknown tags fail closed to `WriteXorExecuteMode::Unsupported`.
#[inline]
pub const fn wx_mode_from_policy_tag(tag: u8) -> WriteXorExecuteMode {
    match tag {
        WX_HARDWARE_ENFORCED => WriteXorExecuteMode::HardwareEnforced,
        WX_CONVENTION_ONLY => WriteXorExecuteMode::ConventionOnly,
        WX_UNSUPPORTED => WriteXorExecuteMode::Unsupported,
        _ => WriteXorExecuteMode::Unsupported,
    }
}

/// Convert `native_provider_runtime::OsWriteXorExecuteMode` into
/// `access_admission::WriteXorExecuteMode`.
#[inline]
pub const fn wx_mode_from_os_mode(mode: OsWriteXorExecuteMode) -> WriteXorExecuteMode {
    match mode {
        OsWriteXorExecuteMode::HardwareEnforced => WriteXorExecuteMode::HardwareEnforced,
        OsWriteXorExecuteMode::ConventionOnly => WriteXorExecuteMode::ConventionOnly,
        OsWriteXorExecuteMode::Unsupported => WriteXorExecuteMode::Unsupported,
    }
}

/// Convert `access_admission::WriteXorExecuteMode` into its policy tag.
#[inline]
pub const fn wx_mode_to_policy_tag(mode: WriteXorExecuteMode) -> u8 {
    match mode {
        WriteXorExecuteMode::HardwareEnforced => WX_HARDWARE_ENFORCED,
        WriteXorExecuteMode::ConventionOnly => WX_CONVENTION_ONLY,
        WriteXorExecuteMode::Unsupported => WX_UNSUPPORTED,
    }
}

/// Admit an immutable executable artifact by binding its exact content digest,
/// receiver evidence digest, relocation count, footprint, and target placement.
pub fn admit_host_executable_artifact(
    qualification_id: ExtentQualificationId,
    artifact_bytes: &[u8],
    evidence_digest: [u8; 32],
    relocation_count: u32,
    placement_id: PlacementId,
) -> Result<AdmittedExecutableQualification, HostExecutableInstallationError> {
    if artifact_bytes.is_empty() {
        return Err(HostExecutableInstallationError::EmptyArtifactBytes);
    }
    if evidence_digest == [0; 32] {
        return Err(HostExecutableInstallationError::ZeroEvidenceDigest);
    }
    let content_digest = compute_provider_bytes_digest(artifact_bytes);
    admit_executable_artifact(
        qualification_id,
        content_digest,
        evidence_digest,
        relocation_count,
        artifact_bytes.len() as u64,
        placement_id,
    )
    .map_err(|_| HostExecutableInstallationError::EmptyArtifactBytes)
}

/// Linear host receiver-admission gate wrapping `access_admission::CodePlacement`
/// and tracking live entry pins that must drain before retirement can restore
/// writable custody.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostExecutableReceiverGate {
    placement: CodePlacement,
    active_entry_pins: u64,
}

impl HostExecutableReceiverGate {
    /// Allocate a fresh writable (non-executable) host code placement.
    pub fn new_writable(
        placement_id: PlacementId,
        capacity_bytes: u64,
    ) -> Result<Self, HostExecutableInstallationError> {
        let placement = CodePlacement::new_writable(placement_id, capacity_bytes)
            .map_err(|_| HostExecutableInstallationError::ZeroCapacity)?;
        Ok(Self {
            placement,
            active_entry_pins: 0,
        })
    }

    pub const fn placement(&self) -> &CodePlacement {
        &self.placement
    }

    pub const fn phase(&self) -> &CodePlacementPhase {
        self.placement.phase()
    }

    pub const fn active_entry_pins(&self) -> u64 {
        self.active_entry_pins
    }

    pub const fn is_installed(&self) -> bool {
        matches!(self.placement.phase(), CodePlacementPhase::Installed { .. })
    }

    pub const fn is_quarantined(&self) -> bool {
        matches!(
            self.placement.phase(),
            CodePlacementPhase::Quarantined { .. }
        )
    }

    pub const fn is_writable(&self) -> bool {
        matches!(self.placement.phase(), CodePlacementPhase::Writable)
    }

    /// Materialize sections and relocations from a borrowed admitted executable
    /// qualification into this writable placement. Failed transitions return
    /// the original gate untouched.
    pub fn materialize(
        self,
        artifact: &AdmittedExecutableQualification,
        materialized_bytes: &[u8],
    ) -> Result<Self, (Self, HostExecutableInstallationError)> {
        if self.is_quarantined() {
            return Err((self, HostExecutableInstallationError::PlacementQuarantined));
        }
        if !matches!(self.placement.phase(), CodePlacementPhase::Writable) {
            return Err((
                self,
                HostExecutableInstallationError::InvalidPhaseTransition,
            ));
        }
        if !artifact.is_valid() {
            return Err((self, HostExecutableInstallationError::MutatedArtifact));
        }
        if artifact.placement() != self.placement.placement() {
            return Err((self, HostExecutableInstallationError::PlacementMismatch));
        }
        if artifact.footprint_bytes() > self.placement.capacity_bytes() {
            return Err((
                self,
                HostExecutableInstallationError::FootprintExceedsCapacity,
            ));
        }
        if materialized_bytes.is_empty() {
            return Err((
                self,
                HostExecutableInstallationError::EmptyMaterializedBytes,
            ));
        }
        let materialized_digest = compute_provider_bytes_digest(materialized_bytes);
        let active_entry_pins = self.active_entry_pins;
        match self.placement.materialize(artifact, materialized_digest) {
            Ok(placement) => Ok(Self {
                placement,
                active_entry_pins,
            }),
            Err((placement, _)) => Err((
                Self {
                    placement,
                    active_entry_pins,
                },
                HostExecutableInstallationError::InvalidPhaseTransition,
            )),
        }
    }

    /// Freeze a materialized placement into immutable readable, non-executable
    /// storage.
    pub fn freeze(self) -> Result<Self, (Self, HostExecutableInstallationError)> {
        if self.is_quarantined() {
            return Err((self, HostExecutableInstallationError::PlacementQuarantined));
        }
        let active_entry_pins = self.active_entry_pins;
        match self.placement.freeze() {
            Ok(placement) => Ok(Self {
                placement,
                active_entry_pins,
            }),
            Err((placement, _)) => Err((
                Self {
                    placement,
                    active_entry_pins,
                },
                HostExecutableInstallationError::InvalidPhaseTransition,
            )),
        }
    }

    /// Validate final bytes and footprint of a frozen placement before
    /// installation. Tampered final bytes fail closed and leave the placement
    /// frozen.
    pub fn validate_final_bytes(
        self,
        final_bytes: &[u8],
    ) -> Result<Self, (Self, HostExecutableInstallationError)> {
        if self.is_quarantined() {
            return Err((self, HostExecutableInstallationError::PlacementQuarantined));
        }
        let CodePlacementPhase::Frozen {
            materialized_bytes_digest,
            ..
        } = self.placement.phase()
        else {
            return Err((
                self,
                HostExecutableInstallationError::InvalidPhaseTransition,
            ));
        };
        let expected_digest = *materialized_bytes_digest;
        let final_digest = compute_provider_bytes_digest(final_bytes);
        let footprint_bytes = final_bytes.len() as u64;
        if final_digest != expected_digest {
            return Err((
                self,
                HostExecutableInstallationError::FinalBytesDigestMismatch,
            ));
        }
        if footprint_bytes == 0 || footprint_bytes > self.placement.capacity_bytes() {
            return Err((
                self,
                HostExecutableInstallationError::FootprintExceedsCapacity,
            ));
        }
        let active_entry_pins = self.active_entry_pins;
        match self
            .placement
            .validate_final_bytes(final_digest, footprint_bytes)
        {
            Ok(placement) => Ok(Self {
                placement,
                active_entry_pins,
            }),
            Err((placement, _)) => Err((
                Self {
                    placement,
                    active_entry_pins,
                },
                HostExecutableInstallationError::FinalBytesDigestMismatch,
            )),
        }
    }

    /// Install a validated placement into readable, executable code, enforcing
    /// `HardwareEnforced` / `ConventionOnly` W^X and audience visibility /
    /// quiescence gates.
    pub fn install(
        self,
        report: InstallationProviderReport,
    ) -> Result<Self, (Self, HostExecutableInstallationError)> {
        if self.is_quarantined() {
            return Err((self, HostExecutableInstallationError::PlacementQuarantined));
        }
        if !matches!(self.placement.phase(), CodePlacementPhase::Validated { .. }) {
            return Err((
                self,
                HostExecutableInstallationError::InvalidPhaseTransition,
            ));
        }
        match report.wx_mode {
            WriteXorExecuteMode::HardwareEnforced | WriteXorExecuteMode::ConventionOnly => {}
            WriteXorExecuteMode::Unsupported => {
                return Err((
                    self,
                    HostExecutableInstallationError::UnsupportedWriteXorExecute,
                ));
            }
        }
        let audience_ok = match report.audience {
            InstallationAudience::DormantOrLocal => report.local_installation_complete,
            InstallationAudience::FutureRemoteFetcher => {
                report.local_installation_complete && report.visibility_complete
            }
            InstallationAudience::ActiveExecutorReplacement => {
                report.local_installation_complete
                    && report.visibility_complete
                    && report.replacement_quiescence_proved
            }
        };
        if !audience_ok {
            return Err((
                self,
                HostExecutableInstallationError::MissingAudienceVisibilityOrQuiescence,
            ));
        }
        let active_entry_pins = self.active_entry_pins;
        match self.placement.install(report) {
            Ok(placement) => Ok(Self {
                placement,
                active_entry_pins,
            }),
            Err((placement, _)) => Err((
                Self {
                    placement,
                    active_entry_pins,
                },
                HostExecutableInstallationError::InvalidPhaseTransition,
            )),
        }
    }

    /// Drive the complete linear installation lifecycle
    /// (`Writable -> Materialized -> Frozen -> Validated -> Installed`) for an
    /// admitted artifact under receiver admission policy.
    pub fn install_from_admitted_bytes(
        request: HostExecutableInstallationRequest,
        artifact: &AdmittedExecutableQualification,
        materialized_bytes: &[u8],
        final_bytes: &[u8],
    ) -> Result<Self, HostExecutableInstallationError> {
        let writable = Self::new_writable(request.placement_id, request.capacity_bytes)?;
        let materialized = writable
            .materialize(artifact, materialized_bytes)
            .map_err(|(_, error)| error)?;
        let frozen = materialized.freeze().map_err(|(_, error)| error)?;
        let validated = frozen
            .validate_final_bytes(final_bytes)
            .map_err(|(_, error)| error)?;
        validated
            .install(request.provider_report)
            .map_err(|(_, error)| error)
    }

    /// Record a live entry root or borrow pin against installed code.
    pub fn pin_entry(&mut self) -> Result<u64, HostExecutableInstallationError> {
        if self.is_quarantined() {
            return Err(HostExecutableInstallationError::PlacementQuarantined);
        }
        if !self.is_installed() {
            return Err(HostExecutableInstallationError::InvalidPhaseTransition);
        }
        self.active_entry_pins = self.active_entry_pins.saturating_add(1);
        Ok(self.active_entry_pins)
    }

    /// Release a previously recorded entry pin.
    pub fn unpin_entry(&mut self) -> Result<u64, HostExecutableInstallationError> {
        if self.active_entry_pins == 0 {
            return Err(HostExecutableInstallationError::NoActiveEntryPins);
        }
        self.active_entry_pins -= 1;
        Ok(self.active_entry_pins)
    }

    /// Retire installed code back to writable custody. Any remaining live entry
    /// pins or missing retirement completion facts transition the placement to
    /// `Quarantined` without reclaiming or reusing its address space.
    pub fn retire(
        self,
        facts: RetirementCompletionFacts,
    ) -> Result<Self, (Self, HostExecutableInstallationError)> {
        if self.is_quarantined() {
            return Err((self, HostExecutableInstallationError::PlacementQuarantined));
        }
        if !self.is_installed() {
            return Err((
                self,
                HostExecutableInstallationError::InvalidPhaseTransition,
            ));
        }
        let active_entry_pins = self.active_entry_pins;
        let effective_facts = RetirementCompletionFacts {
            quiescent: facts.quiescent && active_entry_pins == 0,
            execute_removed: facts.execute_removed,
            write_restored: facts.write_restored,
            provider_completed: facts.provider_completed,
        };
        match self.placement.retire(effective_facts) {
            Ok(placement) => Ok(Self {
                placement,
                active_entry_pins: 0,
            }),
            Err((quarantined, _)) => Err((
                Self {
                    placement: quarantined,
                    active_entry_pins,
                },
                HostExecutableInstallationError::QuarantinedOnIncompleteDrain,
            )),
        }
    }
}

fn map_os_placement_error(error: OsCodePlacementError) -> HostExecutableInstallationError {
    match error {
        OsCodePlacementError::ZeroCapacity => HostExecutableInstallationError::ZeroCapacity,
        OsCodePlacementError::UnsupportedWriteXorExecute => {
            HostExecutableInstallationError::UnsupportedWriteXorExecute
        }
        OsCodePlacementError::EmptyBytes => HostExecutableInstallationError::EmptyMaterializedBytes,
        OsCodePlacementError::FootprintExceedsCapacity => {
            HostExecutableInstallationError::FootprintExceedsCapacity
        }
        OsCodePlacementError::FinalBytesDigestMismatch => {
            HostExecutableInstallationError::FinalBytesDigestMismatch
        }
        OsCodePlacementError::InvalidPhase => {
            HostExecutableInstallationError::InvalidPhaseTransition
        }
        OsCodePlacementError::IncompleteDrainQuarantined => {
            HostExecutableInstallationError::QuarantinedOnIncompleteDrain
        }
        OsCodePlacementError::PlacementQuarantined => {
            HostExecutableInstallationError::PlacementQuarantined
        }
        OsCodePlacementError::PlacementMismatch => {
            HostExecutableInstallationError::PlacementMismatch
        }
        OsCodePlacementError::Overflow
        | OsCodePlacementError::OsAllocationFailed(_)
        | OsCodePlacementError::OsProtectionFailed(_)
        | OsCodePlacementError::ActiveEntryPins(_)
        | OsCodePlacementError::EntryOutOfBounds
        | OsCodePlacementError::EntryMisaligned
        | OsCodePlacementError::UnsupportedArgumentCount(_) => {
            HostExecutableInstallationError::OsPlacement(error)
        }
    }
}

/// Safe (`#![forbid(unsafe_code)]`) linear host executable installation gate
/// coupling the pure-value `HostExecutableReceiverGate` contract with real OS
/// W^X `OsCodePlacement` pages and `StagedPlacementLedger` accounting.
#[derive(Debug)]
pub struct NativeCodePlacementGate {
    receiver_gate: HostExecutableReceiverGate,
    os_placement: OsCodePlacement,
}

impl NativeCodePlacementGate {
    /// Allocate a fresh writable (non-executable) logical and OS code placement.
    pub fn new_writable(
        placement_id: PlacementId,
        capacity_bytes: usize,
        ledger: StagedPlacementLedger,
    ) -> Result<Self, HostExecutableInstallationError> {
        let os_placement = OsCodePlacement::allocate_writable(capacity_bytes, ledger)
            .map_err(map_os_placement_error)?;
        let receiver_gate = HostExecutableReceiverGate::new_writable(
            placement_id,
            os_placement.capacity_bytes() as u64,
        )?;
        Ok(Self {
            receiver_gate,
            os_placement,
        })
    }

    pub const fn receiver_gate(&self) -> &HostExecutableReceiverGate {
        &self.receiver_gate
    }

    pub const fn os_placement(&self) -> &OsCodePlacement {
        &self.os_placement
    }

    pub const fn phase(&self) -> &CodePlacementPhase {
        self.receiver_gate.phase()
    }

    pub const fn os_phase(&self) -> OsCodePlacementPhase {
        self.os_placement.phase()
    }

    pub const fn is_installed(&self) -> bool {
        self.receiver_gate.is_installed()
            && matches!(self.os_placement.phase(), OsCodePlacementPhase::Installed)
    }

    pub const fn is_quarantined(&self) -> bool {
        self.receiver_gate.is_quarantined()
            || matches!(self.os_placement.phase(), OsCodePlacementPhase::Quarantined)
    }

    pub const fn is_writable(&self) -> bool {
        self.receiver_gate.is_writable()
            && matches!(self.os_placement.phase(), OsCodePlacementPhase::Writable)
    }

    pub fn active_entry_pins(&self) -> u64 {
        self.os_placement
            .active_entry_pins()
            .saturating_add(self.receiver_gate.active_entry_pins())
    }

    /// Copy admitted bytes into writable OS pages and advance the receiver gate
    /// to `Materialized`. Failed transitions return both handles untouched.
    pub fn materialize(
        self,
        artifact: &AdmittedExecutableQualification,
        materialized_bytes: &[u8],
    ) -> Result<Self, (Self, HostExecutableInstallationError)> {
        let Self {
            receiver_gate,
            os_placement,
        } = self;
        let receiver_gate = match receiver_gate.materialize(artifact, materialized_bytes) {
            Ok(gate) => gate,
            Err((gate, error)) => {
                return Err((
                    Self {
                        receiver_gate: gate,
                        os_placement,
                    },
                    error,
                ));
            }
        };
        match os_placement.materialize(materialized_bytes) {
            Ok(os_placement) => Ok(Self {
                receiver_gate,
                os_placement,
            }),
            Err((os_placement, error)) => Err((
                Self {
                    receiver_gate,
                    os_placement,
                },
                map_os_placement_error(error),
            )),
        }
    }

    /// Freeze both the logical placement and underlying OS pages to read-only,
    /// non-executable memory.
    pub fn freeze(self) -> Result<Self, (Self, HostExecutableInstallationError)> {
        let Self {
            receiver_gate,
            os_placement,
        } = self;
        let os_placement = match os_placement.freeze() {
            Ok(placement) => placement,
            Err((placement, error)) => {
                return Err((
                    Self {
                        receiver_gate,
                        os_placement: placement,
                    },
                    map_os_placement_error(error),
                ));
            }
        };
        match receiver_gate.freeze() {
            Ok(receiver_gate) => Ok(Self {
                receiver_gate,
                os_placement,
            }),
            Err((receiver_gate, error)) => Err((
                Self {
                    receiver_gate,
                    os_placement,
                },
                error,
            )),
        }
    }

    /// Validate both the logical final-bytes commitment and the BLAKE3 hash of
    /// the actual mapped frozen OS pages.
    pub fn validate_frozen_bytes(
        self,
        expected_final_bytes: &[u8],
    ) -> Result<Self, (Self, HostExecutableInstallationError)> {
        let Self {
            receiver_gate,
            os_placement,
        } = self;
        let expected_digest = compute_provider_bytes_digest(expected_final_bytes);
        let os_placement = match os_placement.validate_frozen_bytes(expected_digest) {
            Ok(placement) => placement,
            Err((placement, error)) => {
                return Err((
                    Self {
                        receiver_gate,
                        os_placement: placement,
                    },
                    map_os_placement_error(error),
                ));
            }
        };
        match receiver_gate.validate_final_bytes(expected_final_bytes) {
            Ok(receiver_gate) => Ok(Self {
                receiver_gate,
                os_placement,
            }),
            Err((receiver_gate, error)) => Err((
                Self {
                    receiver_gate,
                    os_placement,
                },
                error,
            )),
        }
    }

    /// Transition both the logical gate and real OS pages to readable,
    /// executable memory with OS I-cache invalidation and audience visibility.
    pub fn install(
        self,
        audience: InstallationAudience,
        local_installation_complete: bool,
        visibility_complete: bool,
        replacement_quiescence_proved: bool,
    ) -> Result<Self, (Self, HostExecutableInstallationError)> {
        let Self {
            receiver_gate,
            os_placement,
        } = self;
        let provider_report = InstallationProviderReport {
            wx_mode: wx_mode_from_os_mode(os_placement.wx_mode()),
            audience,
            local_installation_complete,
            visibility_complete,
            replacement_quiescence_proved,
        };
        let receiver_gate = match receiver_gate.install(provider_report) {
            Ok(gate) => gate,
            Err((gate, error)) => {
                return Err((
                    Self {
                        receiver_gate: gate,
                        os_placement,
                    },
                    error,
                ));
            }
        };
        match os_placement.install() {
            Ok(os_placement) => Ok(Self {
                receiver_gate,
                os_placement,
            }),
            Err((os_placement, error)) => Err((
                Self {
                    receiver_gate,
                    os_placement,
                },
                map_os_placement_error(error),
            )),
        }
    }

    /// Pin an active entry root against this installed placement.
    pub fn pin_entry(&mut self) -> Result<EntryPinGuard, HostExecutableInstallationError> {
        if self.is_quarantined() {
            return Err(HostExecutableInstallationError::PlacementQuarantined);
        }
        if !self.is_installed() {
            return Err(HostExecutableInstallationError::InvalidPhaseTransition);
        }
        self.os_placement
            .pin_entry()
            .map_err(map_os_placement_error)
    }

    /// Invoke a 0..=6 integer/pointer argument native entry in the installed OS
    /// placement while holding an RAII entry pin.
    pub fn invoke_ptr_args(
        &mut self,
        entry_offset: usize,
        arguments: &[u64],
    ) -> Result<u64, HostExecutableInstallationError> {
        if !self.is_installed() {
            return Err(if self.is_quarantined() {
                HostExecutableInstallationError::PlacementQuarantined
            } else {
                HostExecutableInstallationError::InvalidPhaseTransition
            });
        }
        self.os_placement
            .invoke_ptr_args(entry_offset, arguments)
            .map_err(map_os_placement_error)
    }

    /// Retire both the OS placement and logical receiver gate back to writable
    /// custody, or quarantine both on incomplete drain or active entry pins.
    pub fn retire(
        self,
        facts: RetirementCompletionFacts,
    ) -> Result<Self, (Self, HostExecutableInstallationError)> {
        let Self {
            receiver_gate,
            os_placement,
        } = self;
        if receiver_gate.is_quarantined()
            || matches!(os_placement.phase(), OsCodePlacementPhase::Quarantined)
        {
            return Err((
                Self {
                    receiver_gate,
                    os_placement,
                },
                HostExecutableInstallationError::PlacementQuarantined,
            ));
        }
        let effective_quiescent = facts.quiescent
            && os_placement.active_entry_pins() == 0
            && receiver_gate.active_entry_pins() == 0;
        let effective_facts = RetirementCompletionFacts {
            quiescent: effective_quiescent,
            execute_removed: facts.execute_removed,
            write_restored: facts.write_restored,
            provider_completed: facts.provider_completed,
        };
        let os_result = os_placement.retire(
            effective_facts.quiescent,
            effective_facts.execute_removed,
            effective_facts.write_restored,
            effective_facts.provider_completed,
        );
        let receiver_result = receiver_gate.retire(effective_facts);
        match (receiver_result, os_result) {
            (Ok(receiver_gate), Ok(os_placement)) => Ok(Self {
                receiver_gate,
                os_placement,
            }),
            (Ok(receiver_gate), Err((os_placement, error))) => Err((
                Self {
                    receiver_gate,
                    os_placement,
                },
                map_os_placement_error(error),
            )),
            (Err((receiver_gate, error)), Ok(os_placement)) => Err((
                Self {
                    receiver_gate,
                    os_placement,
                },
                error,
            )),
            (Err((receiver_gate, error)), Err((os_placement, _))) => Err((
                Self {
                    receiver_gate,
                    os_placement,
                },
                error,
            )),
        }
    }

    /// Reclaim the underlying OS pages when non-quarantined.
    pub fn reclaim(self) {
        self.os_placement.reclaim();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_qualification_id() -> ExtentQualificationId {
        ExtentQualificationId::from_normalized_identity(19).expect("nonzero qualification id")
    }

    fn test_placement_id() -> PlacementId {
        access_admission::executable_placement_id(0x9001_u64).expect("nonzero placement id")
    }

    #[test]
    fn host_receiver_gate_full_lifecycle_passes_under_hardware_and_convention_wx() {
        let artifact_bytes = b"OMEGA-ADMITTED-COMPONENT-BYTES";
        let evidence_digest = [0xA5; 32];
        let placement_id = test_placement_id();
        let artifact = admit_host_executable_artifact(
            test_qualification_id(),
            artifact_bytes,
            evidence_digest,
            3,
            placement_id,
        )
        .expect("admit artifact");

        for wx_mode in [
            WriteXorExecuteMode::HardwareEnforced,
            WriteXorExecuteMode::ConventionOnly,
        ] {
            let gate = HostExecutableReceiverGate::install_from_admitted_bytes(
                HostExecutableInstallationRequest {
                    placement_id,
                    capacity_bytes: 4096,
                    provider_report: InstallationProviderReport {
                        wx_mode,
                        audience: InstallationAudience::FutureRemoteFetcher,
                        local_installation_complete: true,
                        visibility_complete: true,
                        replacement_quiescence_proved: false,
                    },
                },
                &artifact,
                artifact_bytes,
                artifact_bytes,
            )
            .expect("full lifecycle installation must pass");
            assert!(gate.is_installed());
            assert!(matches!(
                gate.phase(),
                CodePlacementPhase::Installed {
                    wx_mode: observed_wx,
                    audience: InstallationAudience::FutureRemoteFetcher,
                    ..
                } if *observed_wx == wx_mode
            ));

            let mut pinned = gate;
            assert_eq!(pinned.pin_entry().expect("pin entry"), 1);
            assert_eq!(pinned.unpin_entry().expect("unpin entry"), 0);

            let retired = pinned
                .retire(RetirementCompletionFacts {
                    quiescent: true,
                    execute_removed: true,
                    write_restored: true,
                    provider_completed: true,
                })
                .expect("quiescent retirement restores writable custody");
            assert!(retired.is_writable());
        }
    }

    #[test]
    fn host_receiver_gate_rejects_unsupported_wx() {
        let artifact_bytes = b"OMEGA-WX-CHECK";
        let placement_id = test_placement_id();
        let artifact = admit_host_executable_artifact(
            test_qualification_id(),
            artifact_bytes,
            [0x12; 32],
            0,
            placement_id,
        )
        .expect("admit");

        let validated = HostExecutableReceiverGate::new_writable(placement_id, 4096)
            .expect("writable")
            .materialize(&artifact, artifact_bytes)
            .expect("materialize")
            .freeze()
            .expect("freeze")
            .validate_final_bytes(artifact_bytes)
            .expect("validate");

        let (still_validated, error) = validated
            .install(InstallationProviderReport {
                wx_mode: WriteXorExecuteMode::Unsupported,
                audience: InstallationAudience::DormantOrLocal,
                local_installation_complete: true,
                visibility_complete: true,
                replacement_quiescence_proved: true,
            })
            .expect_err("Unsupported W^X must reject");
        assert_eq!(
            error,
            HostExecutableInstallationError::UnsupportedWriteXorExecute
        );
        assert!(matches!(
            still_validated.phase(),
            CodePlacementPhase::Validated { .. }
        ));
        assert_eq!(
            wx_mode_from_policy_tag(99),
            WriteXorExecuteMode::Unsupported
        );
    }

    #[test]
    fn host_receiver_gate_rejects_mutated_artifact_and_tampered_final_bytes() {
        let artifact_bytes = b"OMEGA-ORIGINAL-BYTES";
        let tampered_bytes = b"OMEGA-TAMPERED-BYTES";
        let placement_id = test_placement_id();
        let mut artifact = admit_host_executable_artifact(
            test_qualification_id(),
            artifact_bytes,
            [0x34; 32],
            1,
            placement_id,
        )
        .expect("admit");

        let frozen = HostExecutableReceiverGate::new_writable(placement_id, 4096)
            .expect("writable")
            .materialize(&artifact, artifact_bytes)
            .expect("materialize")
            .freeze()
            .expect("freeze");
        let (still_frozen, error) = frozen
            .validate_final_bytes(tampered_bytes)
            .expect_err("tampered final bytes must reject");
        assert_eq!(
            error,
            HostExecutableInstallationError::FinalBytesDigestMismatch
        );
        assert!(matches!(
            still_frozen.phase(),
            CodePlacementPhase::Frozen { .. }
        ));

        artifact.invalidate_on_mutation();
        let (still_writable, error) = HostExecutableReceiverGate::new_writable(placement_id, 4096)
            .expect("writable")
            .materialize(&artifact, artifact_bytes)
            .expect_err("mutated artifact must reject");
        assert_eq!(error, HostExecutableInstallationError::MutatedArtifact);
        assert!(still_writable.is_writable());
    }

    #[test]
    fn host_receiver_gate_rejects_out_of_order_transitions() {
        let artifact_bytes = b"OMEGA-ORDER-CHECK";
        let placement_id = test_placement_id();
        let artifact = admit_host_executable_artifact(
            test_qualification_id(),
            artifact_bytes,
            [0x56; 32],
            0,
            placement_id,
        )
        .expect("admit");

        let writable =
            HostExecutableReceiverGate::new_writable(placement_id, 4096).expect("writable");
        let (writable, error) = writable
            .install(InstallationProviderReport {
                wx_mode: WriteXorExecuteMode::HardwareEnforced,
                audience: InstallationAudience::DormantOrLocal,
                local_installation_complete: true,
                visibility_complete: true,
                replacement_quiescence_proved: true,
            })
            .expect_err("install before validate must reject");
        assert_eq!(
            error,
            HostExecutableInstallationError::InvalidPhaseTransition
        );

        let frozen = writable
            .materialize(&artifact, artifact_bytes)
            .expect("materialize")
            .freeze()
            .expect("freeze");
        let (frozen, error) = frozen
            .materialize(&artifact, artifact_bytes)
            .expect_err("write after freeze must reject");
        assert_eq!(
            error,
            HostExecutableInstallationError::InvalidPhaseTransition
        );
        let (_, error) = frozen
            .install(InstallationProviderReport {
                wx_mode: WriteXorExecuteMode::HardwareEnforced,
                audience: InstallationAudience::DormantOrLocal,
                local_installation_complete: true,
                visibility_complete: true,
                replacement_quiescence_proved: true,
            })
            .expect_err("install directly from frozen must reject");
        assert_eq!(
            error,
            HostExecutableInstallationError::InvalidPhaseTransition
        );
    }

    #[test]
    fn host_receiver_gate_quarantines_incomplete_drain_and_blocks_reuse() {
        let artifact_bytes = b"OMEGA-DRAIN-CHECK";
        let placement_id = test_placement_id();
        let artifact = admit_host_executable_artifact(
            test_qualification_id(),
            artifact_bytes,
            [0x78; 32],
            2,
            placement_id,
        )
        .expect("admit");

        let mut installed = HostExecutableReceiverGate::install_from_admitted_bytes(
            HostExecutableInstallationRequest {
                placement_id,
                capacity_bytes: 4096,
                provider_report: InstallationProviderReport {
                    wx_mode: WriteXorExecuteMode::HardwareEnforced,
                    audience: InstallationAudience::ActiveExecutorReplacement,
                    local_installation_complete: true,
                    visibility_complete: true,
                    replacement_quiescence_proved: true,
                },
            },
            &artifact,
            artifact_bytes,
            artifact_bytes,
        )
        .expect("install");

        // Live pin prevents quiescence even if caller claims `quiescent: true`.
        assert_eq!(installed.pin_entry().expect("pin"), 1);
        let (mut quarantined, error) = installed
            .retire(RetirementCompletionFacts {
                quiescent: true,
                execute_removed: true,
                write_restored: true,
                provider_completed: true,
            })
            .expect_err("live pins must quarantine on retirement");
        assert_eq!(
            error,
            HostExecutableInstallationError::QuarantinedOnIncompleteDrain
        );
        assert!(quarantined.is_quarantined());

        // Quarantined placement can never be pinned, re-materialized, or retired.
        assert_eq!(
            quarantined.pin_entry(),
            Err(HostExecutableInstallationError::PlacementQuarantined)
        );
        let (quarantined, error) = quarantined
            .materialize(&artifact, artifact_bytes)
            .expect_err("quarantined placement must never be reused");
        assert_eq!(error, HostExecutableInstallationError::PlacementQuarantined);
        let (_, error) = quarantined
            .retire(RetirementCompletionFacts {
                quiescent: true,
                execute_removed: true,
                write_restored: true,
                provider_completed: true,
            })
            .expect_err("quarantined placement cannot retire back to writable");
        assert_eq!(error, HostExecutableInstallationError::PlacementQuarantined);
    }

    fn host_return_77_machine_code() -> Vec<u8> {
        #[cfg(target_arch = "aarch64")]
        {
            // mov x0, #77; ret
            let mut bytes = Vec::new();
            bytes.extend_from_slice(&0xd280_09a0_u32.to_le_bytes());
            bytes.extend_from_slice(&0xd65f_03c0_u32.to_le_bytes());
            bytes
        }
        #[cfg(target_arch = "x86_64")]
        {
            // mov eax, 77; ret
            vec![0xb8, 77, 0, 0, 0, 0xc3]
        }
    }

    #[test]
    fn native_code_placement_gate_drives_real_os_wx_under_forbid_unsafe() {
        let ledger = StagedPlacementLedger::new();
        let code = host_return_77_machine_code();
        let placement_id = test_placement_id();
        let artifact = admit_host_executable_artifact(
            test_qualification_id(),
            &code,
            [0x91; 32],
            0,
            placement_id,
        )
        .expect("admit native code artifact");

        let mut gate =
            NativeCodePlacementGate::new_writable(placement_id, code.len(), ledger.clone())
                .expect("allocate OS + logical placement")
                .materialize(&artifact, &code)
                .expect("materialize")
                .freeze()
                .expect("freeze")
                .validate_frozen_bytes(&code)
                .expect("validate real frozen OS bytes")
                .install(InstallationAudience::FutureRemoteFetcher, true, true, false)
                .expect("install RX");
        let allocated_bytes = gate.os_placement().capacity_bytes() as u64;
        assert!(gate.is_installed());
        assert_eq!(
            gate.invoke_ptr_args(0, &[]).expect("invoke installed code"),
            77
        );

        let retired = gate
            .retire(RetirementCompletionFacts {
                quiescent: true,
                execute_removed: true,
                write_restored: true,
                provider_completed: true,
            })
            .expect("retire back to writable");
        assert!(retired.is_writable());
        retired.reclaim();

        let accounting = ledger.snapshot();
        assert_eq!(accounting.live_placements, 0);
        assert_eq!(accounting.live_bytes, 0);
        assert_eq!(accounting.reclaimed_placements, 1);
        assert_eq!(accounting.reclaimed_bytes, allocated_bytes);
    }

    #[test]
    fn native_code_placement_gate_quarantines_both_layers_on_active_pin() {
        let ledger = StagedPlacementLedger::new();
        let code = host_return_77_machine_code();
        let placement_id = test_placement_id();
        let artifact = admit_host_executable_artifact(
            test_qualification_id(),
            &code,
            [0x92; 32],
            0,
            placement_id,
        )
        .expect("admit native code artifact");

        let mut gate =
            NativeCodePlacementGate::new_writable(placement_id, code.len(), ledger.clone())
                .expect("allocate")
                .materialize(&artifact, &code)
                .expect("materialize")
                .freeze()
                .expect("freeze")
                .validate_frozen_bytes(&code)
                .expect("validate")
                .install(
                    InstallationAudience::ActiveExecutorReplacement,
                    true,
                    true,
                    true,
                )
                .expect("install");
        let allocated_bytes = gate.os_placement().capacity_bytes() as u64;

        let active_pin = gate.pin_entry().expect("pin active entry");
        assert_eq!(gate.active_entry_pins(), 1);
        let (quarantined, error) = gate
            .retire(RetirementCompletionFacts {
                quiescent: true,
                execute_removed: true,
                write_restored: true,
                provider_completed: true,
            })
            .expect_err("active pin must quarantine both receiver gate and OS placement");
        assert_eq!(
            error,
            HostExecutableInstallationError::QuarantinedOnIncompleteDrain
        );
        assert!(quarantined.is_quarantined());
        assert_eq!(quarantined.os_phase(), OsCodePlacementPhase::Quarantined);
        drop(active_pin);
        drop(quarantined);

        let accounting = ledger.snapshot();
        assert_eq!(accounting.live_placements, 0);
        assert_eq!(accounting.quarantined_placements, 1);
        assert_eq!(accounting.quarantined_bytes, allocated_bytes);
    }
}
