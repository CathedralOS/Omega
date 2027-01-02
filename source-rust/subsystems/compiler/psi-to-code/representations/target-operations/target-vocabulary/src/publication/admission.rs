// Closed entry, installation, and emission-facts records carried after executable source and target graphs are dropped.

use std::sync::Arc;

use provider_cohorts::{AdmittedInstalledInterruptCohort, AdmittedNativeCallbackCohort};

use super::{EmissionProgramFacts, NativeEntryFacts, OptimizedProgramProjection};

/// Closed entry, installation and execution-scope facts. This record contains
/// neither an artifact nor a source lookup capability.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmissionAdmission {
    calls: Option<Arc<crate::foreign_calls::BoundaryCalls>>,
    program_entry: Option<Arc<crate::program_entry::ProgramEntryFacts>>,
    entry: Arc<NativeEntryFacts>,
    native_callbacks: AdmittedNativeCallbackCohort,
    installed_interrupts: AdmittedInstalledInterruptCohort,
    x86_features: target::X86FeatureSet,
    x86_disabled_features: target::X86FeatureSet,
    aarch64_features: target::Aarch64FeatureSet,
    aarch64_disabled_features: target::Aarch64FeatureSet,
    crypto_rounds: Arc<
        [(
            semantic_vocabulary::MachineId,
            terminal_psi::CheckedCryptoRound,
        )],
    >,
}

impl EmissionAdmission {
    pub fn from_parts(
        entry: NativeEntryFacts,
        native_callbacks: AdmittedNativeCallbackCohort,
        installed_interrupts: AdmittedInstalledInterruptCohort,
        x86_features: target::X86FeatureSet,
    ) -> Self {
        Self {
            entry: Arc::new(entry),
            native_callbacks,
            installed_interrupts,
            x86_features,
            x86_disabled_features: target::X86FeatureSet::EMPTY,
            aarch64_features: target::Aarch64FeatureSet::EMPTY,
            aarch64_disabled_features: target::Aarch64FeatureSet::EMPTY,
            calls: None,
            program_entry: None,
            crypto_rounds: Arc::from([]),
        }
    }

    pub const fn x86_features(&self) -> target::X86FeatureSet {
        self.x86_features
    }

    pub const fn with_x86_disabled_features(mut self, features: target::X86FeatureSet) -> Self {
        self.x86_disabled_features = features;
        self
    }

    pub const fn x86_disabled_features(&self) -> target::X86FeatureSet {
        self.x86_disabled_features
    }

    pub const fn with_aarch64_features(mut self, features: target::Aarch64FeatureSet) -> Self {
        self.aarch64_features = features;
        self
    }

    pub const fn aarch64_features(&self) -> target::Aarch64FeatureSet {
        self.aarch64_features
    }

    pub const fn with_aarch64_disabled_features(
        mut self,
        features: target::Aarch64FeatureSet,
    ) -> Self {
        self.aarch64_disabled_features = features;
        self
    }

    pub const fn aarch64_disabled_features(&self) -> target::Aarch64FeatureSet {
        self.aarch64_disabled_features
    }

    pub fn with_calls(mut self, calls: Arc<crate::foreign_calls::BoundaryCalls>) -> Self {
        self.calls = Some(calls);
        self
    }

    pub fn calls(&self) -> Option<&crate::foreign_calls::BoundaryCalls> {
        self.calls.as_deref()
    }

    pub fn with_program_entry(
        mut self,
        entry: Option<Arc<crate::program_entry::ProgramEntryFacts>>,
    ) -> Self {
        self.program_entry = entry;
        self
    }

    pub fn program_entry(&self) -> Option<&crate::program_entry::ProgramEntryFacts> {
        self.program_entry.as_deref()
    }

    pub fn with_crypto_rounds(
        mut self,
        rounds: impl Into<
            Arc<
                [(
                    semantic_vocabulary::MachineId,
                    terminal_psi::CheckedCryptoRound,
                )],
            >,
        >,
    ) -> Self {
        self.crypto_rounds = rounds.into();
        self
    }

    pub fn crypto_rounds(
        &self,
    ) -> &[(
        semantic_vocabulary::MachineId,
        terminal_psi::CheckedCryptoRound,
    )] {
        &self.crypto_rounds
    }

    pub fn entry_facts(&self) -> &NativeEntryFacts {
        &self.entry
    }

    pub const fn native_callbacks(&self) -> &AdmittedNativeCallbackCohort {
        &self.native_callbacks
    }

    pub const fn installed_interrupts(&self) -> &AdmittedInstalledInterruptCohort {
        &self.installed_interrupts
    }
}

#[derive(Debug, Clone)]
pub struct SemanticEmissionFacts {
    pub admission: EmissionAdmission,
    pub program: EmissionProgramFacts,
    pub projection: OptimizedProgramProjection,
    target_audit: Option<Arc<()>>, // Per-compilation capability token matched by `Arc::ptr_eq`, excluded from `PartialEq`.
}

impl SemanticEmissionFacts {
    pub fn new(
        admission: EmissionAdmission,
        program: EmissionProgramFacts,
        projection: OptimizedProgramProjection,
    ) -> Self {
        Self {
            admission,
            program,
            projection,
            target_audit: None,
        }
    }

    pub const fn retains_stage_inputs(&self) -> bool {
        self.target_audit.is_some()
    }

    pub fn release_target_audit(&mut self) {
        self.target_audit = None;
    }

    /// Mint the per-compilation target replay token. Checked by `check-boundary`
    /// so only `verified-optimization-input`'s target replay record calls it.
    pub fn issue_target_audit(&mut self) -> Result<(), &'static str> {
        if self.target_audit.is_some() {
            return Err("semantic emission facts already issued a target audit token");
        }
        self.target_audit = Some(Arc::new(()));
        Ok(())
    }

    pub fn same_target_audit(&self, other: &Self) -> bool {
        self.target_audit
            .as_ref()
            .zip(other.target_audit.as_ref())
            .is_some_and(|(expected, offered)| Arc::ptr_eq(expected, offered))
    }
}

// Explicit replay custody is a per-compilation capability. Semantic equality
// still compares the same three portable facts across independent compiles.
impl PartialEq for SemanticEmissionFacts {
    fn eq(&self, other: &Self) -> bool {
        self.admission == other.admission
            && self.program == other.program
            && self.projection == other.projection
    }
}

impl Eq for SemanticEmissionFacts {}
