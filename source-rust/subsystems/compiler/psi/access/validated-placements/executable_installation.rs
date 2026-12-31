// Sealed `Artifact::AdmittedExecutable` qualification, linear `CodePlacement`
// lifecycle, and W^X provider enforcement (`wiki/spec/build/executable_installation.md`).
//
// An immutable reusable artifact becomes eligible for installation only through
// `admit_executable_artifact`, binding exact content digest, qualification
// identity, relocation count, required evidence digest, footprint, and
// validated placement identity. `CodePlacement` progresses strictly through
// `Writable -> Materialized -> Frozen -> Validated -> Installed -> Retired`:
// materialization borrows the admitted artifact, installation consumes the
// validated placement while enforcing `HardwareEnforced` or `ConventionOnly`
// W^X (rejecting `Unsupported`), and retirement restores writable custody only
// after proving quiescence, execute removal, restored write authority, and
// provider completion.
//
// Scope: pure value-level admission and linear state-machine validation. No
// OS page protection calls or `unsafe` code live here.

use crate::{AccessPlanDiagnostic, PlacementId};
use access_vocabulary::extent_contracts::ExtentQualificationId;

/// Provider W^X enforcement capability reported at installation
/// (`wiki/spec/build/executable_installation.md#visibility-and-retirement`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum WriteXorExecuteMode {
    HardwareEnforced,
    ConventionOnly,
    Unsupported,
}

/// Target execution audience determining installation visibility and retirement
/// gates (`wiki/spec/build/executable_installation.md#visibility-and-retirement`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum InstallationAudience {
    DormantOrLocal,
    FutureRemoteFetcher,
    ActiveExecutorReplacement,
}

/// Sealed qualification granting an immutable artifact eligibility for
/// `CodePlacement` materialization (`Artifact::AdmittedExecutable`).
///
/// Private fields prevent packages from constructing or forging the
/// qualification outside `admit_executable_artifact`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedExecutableQualification {
    identity: ExtentQualificationId,
    content_digest: [u8; 32],
    evidence_digest: [u8; 32],
    relocation_count: u32,
    footprint_bytes: u64,
    placement: PlacementId,
    mutated: bool,
}

impl AdmittedExecutableQualification {
    pub const fn identity(&self) -> ExtentQualificationId {
        self.identity
    }

    pub const fn content_digest(&self) -> [u8; 32] {
        self.content_digest
    }

    pub const fn evidence_digest(&self) -> [u8; 32] {
        self.evidence_digest
    }

    pub const fn relocation_count(&self) -> u32 {
        self.relocation_count
    }

    pub const fn footprint_bytes(&self) -> u64 {
        self.footprint_bytes
    }

    pub const fn placement(&self) -> PlacementId {
        self.placement
    }

    pub const fn is_valid(&self) -> bool {
        !self.mutated
    }

    /// Mutation of the underlying artifact destroys its `AdmittedExecutable`
    /// qualification immediately.
    pub fn invalidate_on_mutation(&mut self) {
        self.mutated = true;
    }
}

/// Construct a non-zero `PlacementId` for a receiver-admitted executable
/// placement. Rejects zero.
pub fn executable_placement_id(raw_id: u64) -> Result<PlacementId, AccessPlanDiagnostic> {
    if raw_id == 0 {
        return Err(AccessPlanDiagnostic(
            "executable code placement identity must be non-zero".into(),
        ));
    }
    Ok(PlacementId(raw_id))
}

/// Seal an immutable artifact as `Artifact::AdmittedExecutable` after canonical
/// decode and receiver contract/evidence admission.
pub fn admit_executable_artifact(
    identity: ExtentQualificationId,
    content_digest: [u8; 32],
    evidence_digest: [u8; 32],
    relocation_count: u32,
    footprint_bytes: u64,
    placement: PlacementId,
) -> Result<AdmittedExecutableQualification, AccessPlanDiagnostic> {
    if content_digest == [0; 32] {
        return Err(AccessPlanDiagnostic(
            "admitted executable artifact requires a non-zero content digest".into(),
        ));
    }
    if evidence_digest == [0; 32] {
        return Err(AccessPlanDiagnostic(
            "admitted executable artifact requires a non-zero evidence digest".into(),
        ));
    }
    if footprint_bytes == 0 {
        return Err(AccessPlanDiagnostic(
            "admitted executable artifact requires a non-zero footprint".into(),
        ));
    }
    Ok(AdmittedExecutableQualification {
        identity,
        content_digest,
        evidence_digest,
        relocation_count,
        footprint_bytes,
        placement,
        mutated: false,
    })
}

/// Phase-specific state of a linear `CodePlacement`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CodePlacementPhase {
    Writable,
    Materialized {
        artifact_identity: ExtentQualificationId,
        artifact_content_digest: [u8; 32],
        materialized_bytes_digest: [u8; 32],
        relocation_count: u32,
    },
    Frozen {
        artifact_identity: ExtentQualificationId,
        materialized_bytes_digest: [u8; 32],
        relocation_count: u32,
    },
    Validated {
        artifact_identity: ExtentQualificationId,
        final_bytes_digest: [u8; 32],
        validated_footprint_bytes: u64,
    },
    Installed {
        artifact_identity: ExtentQualificationId,
        final_bytes_digest: [u8; 32],
        wx_mode: WriteXorExecuteMode,
        audience: InstallationAudience,
    },
    Quarantined {
        artifact_identity: ExtentQualificationId,
        final_bytes_digest: [u8; 32],
    },
}

/// Linear code placement composing extent authority and footprint constraints
/// (`wiki/spec/build/executable_installation.md#placement-lifecycle`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodePlacement {
    placement: PlacementId,
    capacity_bytes: u64,
    phase: CodePlacementPhase,
}

/// Provider completion facts required to install a validated placement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InstallationProviderReport {
    pub wx_mode: WriteXorExecuteMode,
    pub audience: InstallationAudience,
    pub local_installation_complete: bool,
    pub visibility_complete: bool,
    pub replacement_quiescence_proved: bool,
}

/// Provider completion facts required to retire installed code back to writable
/// placement custody.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RetirementCompletionFacts {
    pub quiescent: bool,
    pub execute_removed: bool,
    pub write_restored: bool,
    pub provider_completed: bool,
}

impl CodePlacement {
    /// Create a fresh writable (non-executable) linear `CodePlacement`.
    pub fn new_writable(
        placement: PlacementId,
        capacity_bytes: u64,
    ) -> Result<Self, AccessPlanDiagnostic> {
        if capacity_bytes == 0 {
            return Err(AccessPlanDiagnostic(
                "code placement capacity must be non-zero".into(),
            ));
        }
        Ok(Self {
            placement,
            capacity_bytes,
            phase: CodePlacementPhase::Writable,
        })
    }

    pub const fn placement(&self) -> PlacementId {
        self.placement
    }

    pub const fn capacity_bytes(&self) -> u64 {
        self.capacity_bytes
    }

    pub const fn phase(&self) -> &CodePlacementPhase {
        &self.phase
    }

    /// Materialize sections and relocations from a borrowed
    /// `AdmittedExecutableQualification` into this writable placement.
    /// Failed transitions return the original placement untouched.
    pub fn materialize(
        self,
        artifact: &AdmittedExecutableQualification,
        materialized_bytes_digest: [u8; 32],
    ) -> Result<Self, (Self, AccessPlanDiagnostic)> {
        if !matches!(self.phase, CodePlacementPhase::Writable) {
            return Err((
                self,
                AccessPlanDiagnostic("only a writable code placement can materialize code".into()),
            ));
        }
        if !artifact.is_valid() {
            return Err((
                self,
                AccessPlanDiagnostic(
                    "mutated artifact lost its AdmittedExecutable qualification".into(),
                ),
            ));
        }
        if artifact.placement != self.placement {
            return Err((
                self,
                AccessPlanDiagnostic(
                    "admitted executable placement identity does not match code placement".into(),
                ),
            ));
        }
        if artifact.footprint_bytes > self.capacity_bytes {
            return Err((
                self,
                AccessPlanDiagnostic(
                    "admitted executable footprint exceeds code placement capacity".into(),
                ),
            ));
        }
        if materialized_bytes_digest == [0; 32] {
            return Err((
                self,
                AccessPlanDiagnostic("materialized code requires a non-zero byte digest".into()),
            ));
        }
        Ok(Self {
            placement: self.placement,
            capacity_bytes: self.capacity_bytes,
            phase: CodePlacementPhase::Materialized {
                artifact_identity: artifact.identity,
                artifact_content_digest: artifact.content_digest,
                materialized_bytes_digest,
                relocation_count: artifact.relocation_count,
            },
        })
    }

    /// Freeze a materialized placement into immutable readable, non-executable
    /// storage.
    pub fn freeze(self) -> Result<Self, (Self, AccessPlanDiagnostic)> {
        let CodePlacementPhase::Materialized {
            artifact_identity,
            materialized_bytes_digest,
            relocation_count,
            ..
        } = self.phase
        else {
            return Err((
                self,
                AccessPlanDiagnostic("only a materialized code placement can be frozen".into()),
            ));
        };
        Ok(Self {
            placement: self.placement,
            capacity_bytes: self.capacity_bytes,
            phase: CodePlacementPhase::Frozen {
                artifact_identity,
                materialized_bytes_digest,
                relocation_count,
            },
        })
    }

    /// Validate final bytes and footprint of a frozen placement before
    /// installation. Validation binds strictly to those exact bytes.
    pub fn validate_final_bytes(
        self,
        expected_final_bytes_digest: [u8; 32],
        footprint_bytes: u64,
    ) -> Result<Self, (Self, AccessPlanDiagnostic)> {
        let CodePlacementPhase::Frozen {
            artifact_identity,
            materialized_bytes_digest,
            ..
        } = self.phase
        else {
            return Err((
                self,
                AccessPlanDiagnostic(
                    "only a frozen code placement can validate final bytes".into(),
                ),
            ));
        };
        if expected_final_bytes_digest != materialized_bytes_digest {
            return Err((
                self,
                AccessPlanDiagnostic(
                    "final-byte digest mismatch during code placement validation".into(),
                ),
            ));
        }
        if footprint_bytes == 0 || footprint_bytes > self.capacity_bytes {
            return Err((
                self,
                AccessPlanDiagnostic(
                    "validated code footprint is zero or exceeds placement capacity".into(),
                ),
            ));
        }
        Ok(Self {
            placement: self.placement,
            capacity_bytes: self.capacity_bytes,
            phase: CodePlacementPhase::Validated {
                artifact_identity,
                final_bytes_digest: materialized_bytes_digest,
                validated_footprint_bytes: footprint_bytes,
            },
        })
    }

    /// Install a validated placement into readable, executable code through a
    /// contracted provider call. Rejects `WriteXorExecuteMode::Unsupported` and
    /// missing audience visibility/quiescence gates.
    pub fn install(
        self,
        report: InstallationProviderReport,
    ) -> Result<Self, (Self, AccessPlanDiagnostic)> {
        let CodePlacementPhase::Validated {
            artifact_identity,
            final_bytes_digest,
            ..
        } = self.phase
        else {
            return Err((
                self,
                AccessPlanDiagnostic("only a validated code placement can be installed".into()),
            ));
        };
        match report.wx_mode {
            WriteXorExecuteMode::HardwareEnforced | WriteXorExecuteMode::ConventionOnly => {}
            WriteXorExecuteMode::Unsupported => {
                return Err((
                    self,
                    AccessPlanDiagnostic(
                        "executable installation rejected: provider W^X mode is Unsupported".into(),
                    ),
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
                AccessPlanDiagnostic(
                    "executable installation lacks required audience visibility or quiescence gate"
                        .into(),
                ),
            ));
        }
        Ok(Self {
            placement: self.placement,
            capacity_bytes: self.capacity_bytes,
            phase: CodePlacementPhase::Installed {
                artifact_identity,
                final_bytes_digest,
                wx_mode: report.wx_mode,
                audience: report.audience,
            },
        })
    }

    /// Retire installed code back to writable placement custody. Proving
    /// quiescence, execute removal, write restoration, and provider completion
    /// returns `Writable`; incomplete drain quarantines the placement without
    /// restoring writable access.
    pub fn retire(
        self,
        facts: RetirementCompletionFacts,
    ) -> Result<Self, (Self, AccessPlanDiagnostic)> {
        let CodePlacementPhase::Installed {
            artifact_identity,
            final_bytes_digest,
            ..
        } = self.phase
        else {
            return Err((
                self,
                AccessPlanDiagnostic("only installed code can be retired".into()),
            ));
        };
        if !(facts.quiescent
            && facts.execute_removed
            && facts.write_restored
            && facts.provider_completed)
        {
            let quarantined = Self {
                placement: self.placement,
                capacity_bytes: self.capacity_bytes,
                phase: CodePlacementPhase::Quarantined {
                    artifact_identity,
                    final_bytes_digest,
                },
            };
            return Err((
                quarantined,
                AccessPlanDiagnostic(
                    "incomplete retirement drain left installed realization quarantined".into(),
                ),
            ));
        }
        Ok(Self {
            placement: self.placement,
            capacity_bytes: self.capacity_bytes,
            phase: CodePlacementPhase::Writable,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_placement_id() -> PlacementId {
        PlacementId(0x55aa_1234)
    }

    fn test_qual_id() -> ExtentQualificationId {
        ExtentQualificationId::from_normalized_identity(7).expect("nonzero qualification id")
    }

    #[test]
    fn executable_installation_lifecycle_accepts_hardware_and_convention_wx() {
        for wx_mode in [
            WriteXorExecuteMode::HardwareEnforced,
            WriteXorExecuteMode::ConventionOnly,
        ] {
            let placement_id = test_placement_id();
            let artifact = admit_executable_artifact(
                test_qual_id(),
                [0x11; 32],
                [0x22; 32],
                4,
                4096,
                placement_id,
            )
            .expect("admit artifact");
            let placement = CodePlacement::new_writable(placement_id, 8192)
                .expect("writable placement")
                .materialize(&artifact, [0x33; 32])
                .expect("materialize")
                .freeze()
                .expect("freeze")
                .validate_final_bytes([0x33; 32], 4096)
                .expect("validate")
                .install(InstallationProviderReport {
                    wx_mode,
                    audience: InstallationAudience::FutureRemoteFetcher,
                    local_installation_complete: true,
                    visibility_complete: true,
                    replacement_quiescence_proved: false,
                })
                .expect("install");
            assert!(matches!(
                placement.phase(),
                CodePlacementPhase::Installed {
                    wx_mode: mode,
                    ..
                } if *mode == wx_mode
            ));
            let retired = placement
                .retire(RetirementCompletionFacts {
                    quiescent: true,
                    execute_removed: true,
                    write_restored: true,
                    provider_completed: true,
                })
                .expect("retire");
            assert_eq!(retired.phase(), &CodePlacementPhase::Writable);
        }
    }

    #[test]
    fn executable_installation_rejects_unsupported_wx_tampered_bytes_mutation_and_incomplete_drain()
    {
        let placement_id = test_placement_id();
        let mut artifact = admit_executable_artifact(
            test_qual_id(),
            [0x11; 32],
            [0x22; 32],
            2,
            4096,
            placement_id,
        )
        .expect("admit");
        let validated = CodePlacement::new_writable(placement_id, 8192)
            .expect("writable")
            .materialize(&artifact, [0x44; 32])
            .expect("materialize")
            .freeze()
            .expect("freeze");
        // Final-byte tamper rejects and preserves the frozen placement.
        let (frozen, error) = validated
            .validate_final_bytes([0x99; 32], 4096)
            .expect_err("tampered final bytes must reject");
        assert!(error.0.contains("digest mismatch"));
        let validated = frozen
            .validate_final_bytes([0x44; 32], 4096)
            .expect("exact digest passes");
        // Unsupported W^X rejects and preserves the validated placement.
        let (validated, error) = validated
            .install(InstallationProviderReport {
                wx_mode: WriteXorExecuteMode::Unsupported,
                audience: InstallationAudience::DormantOrLocal,
                local_installation_complete: true,
                visibility_complete: true,
                replacement_quiescence_proved: true,
            })
            .expect_err("Unsupported W^X must reject");
        assert!(error.0.contains("Unsupported"));
        // Active replacement without quiescence rejects.
        let (validated, error) = validated
            .install(InstallationProviderReport {
                wx_mode: WriteXorExecuteMode::HardwareEnforced,
                audience: InstallationAudience::ActiveExecutorReplacement,
                local_installation_complete: true,
                visibility_complete: true,
                replacement_quiescence_proved: false,
            })
            .expect_err("missing quiescence must reject");
        assert!(error.0.contains("quiescence"));
        let installed = validated
            .install(InstallationProviderReport {
                wx_mode: WriteXorExecuteMode::HardwareEnforced,
                audience: InstallationAudience::ActiveExecutorReplacement,
                local_installation_complete: true,
                visibility_complete: true,
                replacement_quiescence_proved: true,
            })
            .expect("complete active replacement installs");
        // Incomplete retirement drain quarantines without restoring Writable.
        let (quarantined, error) = installed
            .retire(RetirementCompletionFacts {
                quiescent: false,
                execute_removed: true,
                write_restored: true,
                provider_completed: true,
            })
            .expect_err("non-quiescent retirement must quarantine");
        assert!(error.0.contains("quarantined"));
        assert!(matches!(
            quarantined.phase(),
            CodePlacementPhase::Quarantined { .. }
        ));
        // Mutating the artifact destroys AdmittedExecutable.
        artifact.invalidate_on_mutation();
        let (_, error) = CodePlacement::new_writable(placement_id, 8192)
            .expect("writable")
            .materialize(&artifact, [0x44; 32])
            .expect_err("mutated artifact must not materialize");
        assert!(error.0.contains("AdmittedExecutable"));
    }

    #[test]
    fn executable_installation_rejects_out_of_order_transitions_and_quarantined_reuse() {
        let placement_id = test_placement_id();
        let artifact = admit_executable_artifact(
            test_qual_id(),
            [0x11; 32],
            [0x22; 32],
            1,
            4096,
            placement_id,
        )
        .expect("admit");
        let writable = CodePlacement::new_writable(placement_id, 8192).expect("writable");
        // Cannot freeze, validate, install, or retire before materializing.
        let (writable, _) = writable.freeze().expect_err("freeze before materialize");
        let (writable, _) = writable
            .validate_final_bytes([0x55; 32], 4096)
            .expect_err("validate before freeze");
        let (writable, _) = writable
            .install(InstallationProviderReport {
                wx_mode: WriteXorExecuteMode::HardwareEnforced,
                audience: InstallationAudience::DormantOrLocal,
                local_installation_complete: true,
                visibility_complete: true,
                replacement_quiescence_proved: true,
            })
            .expect_err("install before validate");
        let materialized = writable
            .materialize(&artifact, [0x55; 32])
            .expect("materialize");
        // Cannot validate before freeze.
        let (materialized, _) = materialized
            .validate_final_bytes([0x55; 32], 4096)
            .expect_err("validate before freeze");
        let frozen = materialized.freeze().expect("freeze");
        // Cannot materialize (write) after freeze or install before validate.
        let (frozen, _) = frozen
            .materialize(&artifact, [0x66; 32])
            .expect_err("write after freeze");
        let (frozen, _) = frozen
            .install(InstallationProviderReport {
                wx_mode: WriteXorExecuteMode::HardwareEnforced,
                audience: InstallationAudience::DormantOrLocal,
                local_installation_complete: true,
                visibility_complete: true,
                replacement_quiescence_proved: true,
            })
            .expect_err("install before validate");
        let installed = frozen
            .validate_final_bytes([0x55; 32], 4096)
            .expect("validate")
            .install(InstallationProviderReport {
                wx_mode: WriteXorExecuteMode::HardwareEnforced,
                audience: InstallationAudience::DormantOrLocal,
                local_installation_complete: true,
                visibility_complete: true,
                replacement_quiescence_proved: true,
            })
            .expect("install");
        let (quarantined, _) = installed
            .retire(RetirementCompletionFacts {
                quiescent: false,
                execute_removed: true,
                write_restored: true,
                provider_completed: true,
            })
            .expect_err("incomplete drain must quarantine");
        // Quarantined placement can never be re-materialized, installed, or retired.
        let (quarantined, _) = quarantined
            .materialize(&artifact, [0x55; 32])
            .expect_err("quarantined placement must not be reused");
        let (quarantined, _) = quarantined
            .install(InstallationProviderReport {
                wx_mode: WriteXorExecuteMode::HardwareEnforced,
                audience: InstallationAudience::DormantOrLocal,
                local_installation_complete: true,
                visibility_complete: true,
                replacement_quiescence_proved: true,
            })
            .expect_err("quarantined placement must not install");
        let (_, _) = quarantined
            .retire(RetirementCompletionFacts {
                quiescent: true,
                execute_removed: true,
                write_restored: true,
                provider_completed: true,
            })
            .expect_err("quarantined placement must not retire back to writable");
    }
}
