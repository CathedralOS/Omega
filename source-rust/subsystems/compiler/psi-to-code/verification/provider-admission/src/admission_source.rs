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
    pub program_entry: Option<AdmittedProgramEntryCall>,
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

    pub const fn selected_program_entry_call(&self) -> Option<&AdmittedProgramEntryCall> {
        self.program_entry.as_ref()
    }

    pub const fn private_entry_ram(&self) -> &'a [psi_entry_memory::CheckedPrivateEntryRamRecipe] {
        self.private_entry_ram
    }

    pub(crate) fn reached_operations(&self) -> ReachedOperations<'_> {
        ReachedOperations {
            plan: self.plan(),
            sites: std::cell::OnceCell::new(),
        }
    }

    pub fn selected_calling_abi_identity(
        &self,
        boundary: BoundaryMachineId,
    ) -> Result<semantic_vocabulary::CallingAbiIdentity, String> {
        self.module().calling_abi_identity(boundary)
    }
}

/// Interrupts and access plans share the same operation membership test. Leave
/// the plan untouched until one of those checks actually asks about a site.
pub(crate) struct ReachedOperations<'plan> {
    plan: &'plan AbstractOperationPlan,
    sites: std::cell::OnceCell<Vec<(MachineId, semantic_vocabulary::OperationId)>>,
}

impl ReachedOperations<'_> {
    pub(crate) fn sites(&self) -> &[(MachineId, semantic_vocabulary::OperationId)] {
        self.sites.get_or_init(|| self.collect_sites())
    }

    /// The Psi operations present in this lowering, ordered by machine and operation.
    fn collect_sites(&self) -> Vec<(MachineId, semantic_vocabulary::OperationId)> {
        let mut reached: Vec<_> = self
            .plan
            .functions
            .iter()
            .flat_map(|function| {
                function.operations().filter_map(move |row| {
                    row.psi_operation()
                        .map(|operation| (function.machine, operation))
                })
            })
            .collect();
        if reached.len() > 1 {
            if !reached.is_sorted() {
                reached.sort_unstable();
            }
            reached.dedup();
        }
        reached
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AdmittedProgramEntryCall {
    pub boundary: BoundaryMachineId,
    pub entry: MachineId,
    pub provider_plan: ProviderPlanDigest,
}

impl AdmittedProgramEntryCall {
    pub const fn boundary(&self) -> BoundaryMachineId {
        self.boundary
    }

    pub const fn entry(&self) -> MachineId {
        self.entry
    }

    pub const fn provider_plan(&self) -> ProviderPlanDigest {
        self.provider_plan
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
