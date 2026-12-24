// Role: defines the unvalidated `NativeProgramEntrySettlement` input, sealed `ValidatedNativeProgramEntrySettlement` record, and settlement error enum.

use super::PhysicalProgramEntry;
use super::calling_plans::validate_paired_calling_plans;
use calling_conventions::{
    BoundaryCallingApplication, BoundaryEntryPlan, ValidatedBoundaryEntryPlan,
};
use program_entry_contracts::{SelectedProgramEntrySignature, SelectedProgramStorageEntryPlan};
use psi_entry_memory::CheckedPrivateEntryRamRecipe;
use psi_publication_records::CheckedProgramEntryTerminalReceipt;
use terminal_semantics::entry_values::TerminalAccessViewEstablishment;

#[derive(Debug, Clone, Copy)]
pub struct NativeProgramEntrySettlement<'entry> {
    pub checked_entry: Option<&'entry CheckedProgramEntryTerminalReceipt>,
    pub(super) physical_adapter: Option<&'entry PhysicalProgramEntry>,
    pub source: &'entry SelectedProgramEntrySignature,
    pub semantic_calling_application: Option<&'entry BoundaryCallingApplication>,
    pub physical_calling_application: Option<&'entry BoundaryCallingApplication>,
    pub storage_entry: Option<&'entry SelectedProgramStorageEntryPlan>,
}

impl<'entry> NativeProgramEntrySettlement<'entry> {
    pub const fn new(
        source: &'entry SelectedProgramEntrySignature,
        calling_plans: Option<(
            &'entry BoundaryCallingApplication,
            &'entry BoundaryCallingApplication,
            &'entry SelectedProgramStorageEntryPlan,
        )>,
    ) -> Self {
        let (semantic_calling_application, physical_calling_application, storage_entry) =
            match calling_plans {
                Some((semantic, physical, storage)) => {
                    (Some(semantic), Some(physical), Some(storage))
                }
                None => (None, None, None),
            };
        Self {
            checked_entry: None,
            physical_adapter: None,
            source,
            semantic_calling_application,
            physical_calling_application,
            storage_entry,
        }
    }

    pub const fn with_checked_entry(
        mut self,
        checked_entry: &'entry CheckedProgramEntryTerminalReceipt,
    ) -> Self {
        self.checked_entry = Some(checked_entry);
        self
    }

    pub const fn source(self) -> &'entry SelectedProgramEntrySignature {
        self.source
    }

    pub const fn physical_adapter(self) -> Option<&'entry PhysicalProgramEntry> {
        self.physical_adapter
    }

    pub const fn semantic_boundary_entry_plan(self) -> Option<&'entry BoundaryEntryPlan> {
        match self.semantic_calling_application {
            Some(application) => Some(application.plan.plan()),
            None => None,
        }
    }

    pub const fn semantic_calling_application(self) -> Option<&'entry BoundaryCallingApplication> {
        self.semantic_calling_application
    }

    pub const fn physical_calling_application(self) -> Option<&'entry BoundaryCallingApplication> {
        self.physical_calling_application
    }

    pub const fn storage_entry(self) -> Option<&'entry SelectedProgramStorageEntryPlan> {
        self.storage_entry
    }

    pub(crate) fn validate_for_target(
        self,
        target: target::NativeTarget,
    ) -> Result<Option<ValidatedNativeProgramEntryCallingPlans>, String> {
        let slot = self.source.target_slot();
        if slot.owner.native_target() != target {
            return Err(format!(
                "selected ProgramEntry target profile `{}` does not own native target {target:?}",
                slot.owner.target_name(),
            ));
        }
        let declares_two_surfaces = slot.boundary_schema.is_some()
            || slot.physical_arrival_requirement.is_some()
            || slot.physical_contract_package.is_some()
            || slot.physical_calling_convention.is_some()
            || slot.semantic_calling_convention.is_some();
        match (
        declares_two_surfaces,
        self.semantic_calling_application,
        self.physical_calling_application,
        self.storage_entry,
    ) {
        (false, None, None, None) => Ok(None),
        (true, Some(semantic), Some(physical), Some(storage)) => {
            validate_paired_calling_plans(self.source, semantic, physical, storage)
                .map(Some)
        }
        _ => Err(
            "selected ProgramEntry lost its exact paired semantic/physical calling-plan custody"
                .into(),
        ),
    }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ValidatedNativeProgramEntryCallingPlans {
    pub(crate) semantic: ValidatedBoundaryEntryPlan,
    pub(crate) physical: ValidatedBoundaryEntryPlan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedNativeProgramEntrySettlement {
    pub(crate) artifact: terminal_codec::TerminalArtifactIdentity, // Canonical artifact identity sealed at validation time.
    pub(crate) checked_entry: CheckedProgramEntryTerminalReceipt, // Checked entry receipt whose Terminal entry was verified unique.
    pub(crate) physical_adapter: Option<PhysicalProgramEntry>, // Selected physical arrival adapter, bound after initial settlement if needed.
    pub(crate) direct_physical_inbound_ordinals: Option<Vec<u32>>, // Populated only for `UefiPhysicalImage` direct entries (no separate adapter).
    pub(crate) target: target::NativeTarget, // Native target owned by `source.target_slot()`.
    pub(crate) source: SelectedProgramEntrySignature, // Source-level entry signature and target slot declaration.
    pub(crate) semantic_calling_application: Option<BoundaryCallingApplication>, // Present iff the target slot declares two calling surfaces.
    pub(crate) admitted_calling_plans: Option<ValidatedNativeProgramEntryCallingPlans>, // Paired semantic/physical plans validated from the two surfaces.
    pub(crate) physical_calling_application: Option<BoundaryCallingApplication>, // Present iff the target slot declares two calling surfaces.
    pub(crate) storage_entry: Option<SelectedProgramStorageEntryPlan>, // Storage contract backing hosted or two-surface entry admission.
    pub(crate) access_view_establishments: Vec<TerminalAccessViewEstablishment>, // Access-view establishments attached after settlement.
    pub(crate) private_entry_ram: Vec<CheckedPrivateEntryRamRecipe>, // Private entry RAM recipes attached after settlement.
}

impl ValidatedNativeProgramEntrySettlement {
    pub const fn artifact_identity(&self) -> terminal_codec::TerminalArtifactIdentity {
        self.artifact
    }

    pub fn target_callable(&self) -> terminal_psi::TargetMachineCallable {
        terminal_psi::TargetMachineCallable::Machine(
            self.physical_adapter()
                .map_or(self.checked_entry().terminal_entry(), |adapter| {
                    adapter.machine()
                }),
        )
    }

    /// Machine invoked directly by the generated UEFI physical entry shell:
    /// either the selected `UefiPhysicalEntry` adapter (`uefi_x86_64::ProgramEntry`)
    /// or the bound entry itself (`uefi_x86_64::PhysicalEntry`).
    pub fn physical_entry_machine(&self) -> Option<semantic_vocabulary::MachineId> {
        if let Some(adapter) = self.physical_adapter() {
            Some(adapter.machine())
        } else if self.source.target_slot().schema == target::ProgramEntrySchema::UefiPhysicalImage
        {
            Some(self.checked_entry.terminal_entry())
        } else {
            None
        }
    }

    pub fn bind_physical_adapter(
        &mut self,
        artifact: &terminal_codec::CanonicalTerminalArtifact,
        providers: &build_providers::selections::SelectedProviderPlanFacts,
        adapters: &crate::SelectedProviderAdapters,
    ) -> Result<(), String> {
        if artifact.manifest().identity() != self.artifact {
            return Err("physical adapter belongs to another canonical artifact".into());
        }
        adapters.require_selection(providers)?;
        self.physical_adapter = Some(PhysicalProgramEntry::bind(
            artifact, self, providers, adapters,
        )?);
        Ok(())
    }

    pub fn as_settlement(&self) -> NativeProgramEntrySettlement<'_> {
        NativeProgramEntrySettlement {
            checked_entry: Some(&self.checked_entry),
            physical_adapter: self.physical_adapter.as_ref(),
            source: &self.source,
            semantic_calling_application: self.semantic_calling_application.as_ref(),
            physical_calling_application: self.physical_calling_application.as_ref(),
            storage_entry: self.storage_entry.as_ref(),
        }
    }

    pub const fn checked_entry(&self) -> &CheckedProgramEntryTerminalReceipt {
        &self.checked_entry
    }

    pub const fn physical_adapter(&self) -> Option<&PhysicalProgramEntry> {
        self.physical_adapter.as_ref()
    }

    pub const fn target(&self) -> target::NativeTarget {
        self.target
    }

    pub const fn source(&self) -> &SelectedProgramEntrySignature {
        &self.source
    }

    pub const fn semantic_boundary_entry_plan(&self) -> Option<&BoundaryEntryPlan> {
        match self.semantic_calling_application.as_ref() {
            Some(application) => Some(application.plan.plan()),
            None => None,
        }
    }

    pub const fn semantic_calling_application(&self) -> Option<&BoundaryCallingApplication> {
        self.semantic_calling_application.as_ref()
    }

    pub const fn physical_calling_plan(&self) -> Option<&ValidatedBoundaryEntryPlan> {
        match self.admitted_calling_plans.as_ref() {
            Some(plans) => Some(&plans.physical),
            None => None,
        }
    }

    pub const fn physical_calling_application(&self) -> Option<&BoundaryCallingApplication> {
        self.physical_calling_application.as_ref()
    }

    pub const fn storage_entry(&self) -> Option<&SelectedProgramStorageEntryPlan> {
        self.storage_entry.as_ref()
    }

    pub fn private_entry_ram(&self) -> &[CheckedPrivateEntryRamRecipe] {
        &self.private_entry_ram
    }

    pub fn with_private_entry_ram(mut self, recipes: &[CheckedPrivateEntryRamRecipe]) -> Self {
        self.private_entry_ram = recipes.to_vec();
        self
    }

    pub fn access_view_establishments(&self) -> &[TerminalAccessViewEstablishment] {
        &self.access_view_establishments
    }

    pub fn with_access_view_establishments(
        mut self,
        establishments: &[TerminalAccessViewEstablishment],
    ) -> Self {
        self.access_view_establishments = establishments.to_vec();
        self
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NativeProgramEntrySettlementError {
    UnsuppliedErasedInputs {
        machine: semantic_vocabulary::MachineId,
        reason: &'static str,
    },
    TargetContext(std::sync::Arc<str>),
    TargetDrift,
    CallingPlanPairingDrift,
    SourceSignatureSubstitution,
    SourceMachineSubstitution,
    TerminalPsiSubstitution,
    PhysicalEntrySubstitution,
    TerminalEntryMultiplicity(usize),
}

diagnostics::debug_display!(NativeProgramEntrySettlementError);

impl std::error::Error for NativeProgramEntrySettlementError {}
