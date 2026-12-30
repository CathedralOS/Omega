// Carries read-only program, entry, and component-call facts from Omega 00
// lowering into provider admission without exposing sealed admission tokens.

use abstract_operations::AbstractOperationPlan;
use calling_conventions::BoundaryCallingApplication;
use component_description::VerifiedComponent;
use psi_provider_selections::AdmittedComponentProvider;
use psi_target_layouts::TerminalTargetContext;
use semantic_vocabulary::provider_identity::ProviderPlanDigest;
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use terminal_psi::TerminalModule;

#[derive(Debug, Clone, Copy)]
pub struct AdmissionSource<'a> {
    pub plan: &'a AbstractOperationPlan, // Lowered abstract operation plan whose `psi` matches `closed_module`.
    pub closed_module: &'a terminal_codec::ClosedTerminalModule,
    pub target_context: Option<&'a TerminalTargetContext>,
    pub private_entry_ram: &'a [psi_entry_memory::CheckedPrivateEntryRamRecipe],
}

impl<'a> AdmissionSource<'a> {
    pub const fn plan(&self) -> &'a AbstractOperationPlan {
        self.plan
    }

    pub fn module(&self) -> &'a TerminalModule {
        self.closed_module.module()
    }

    pub const fn closed_module(&self) -> &'a terminal_codec::ClosedTerminalModule {
        self.closed_module
    }

    pub const fn target_context(&self) -> Option<&'a TerminalTargetContext> {
        self.target_context
    }

    pub const fn private_entry_ram(&self) -> &'a [psi_entry_memory::CheckedPrivateEntryRamRecipe] {
        self.private_entry_ram
    }

    pub fn selected_calling_abi_identity(
        &self,
        boundary: BoundaryMachineId,
    ) -> Result<semantic_vocabulary::CallingAbiIdentity, String> {
        self.module().calling_abi_identity(boundary)
    }
}

/// Membership shared by interrupt and access checks.
pub(crate) struct ReachedOperations<'plan> {
    pub(crate) sites: &'plan [(MachineId, semantic_vocabulary::OperationId)],
}
impl ReachedOperations<'_> {
    pub(crate) fn sites(&self) -> &[(MachineId, semantic_vocabulary::OperationId)] {
        self.sites
    }
}

#[derive(Debug, Clone, Copy)]
pub struct ComponentCallFacts<'a> {
    pub selection: &'a AdmittedComponentProvider,
    pub component: &'a VerifiedComponent,
    pub application: &'a BoundaryCallingApplication,
    pub plan_digest: &'a ProviderPlanDigest,
}

impl<'a> ComponentCallFacts<'a> {
    pub const fn selection(&self) -> &'a AdmittedComponentProvider {
        self.selection
    }

    pub const fn component(&self) -> &'a VerifiedComponent {
        self.component
    }

    pub const fn application(&self) -> &'a BoundaryCallingApplication {
        self.application
    }

    pub const fn plan_digest(&self) -> &'a ProviderPlanDigest {
        self.plan_digest
    }
}
