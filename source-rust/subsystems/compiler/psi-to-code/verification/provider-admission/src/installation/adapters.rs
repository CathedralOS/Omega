// Selected provider adapter retention and synchronous call-graph construction
// bound to a receiver's admitted provider selections.
//
// Source custody qualifies whole plans before release, and the selected closure
// carries Terminal-derived specialization and family aliases.
// `retain_selected_provider_adapters` preserves those joins without reopening
// source facts or merging selecting declarations that share a realizing
// machine.
//
// `AdmittedProgramProviderContext` and `selected_synchronous_call_graph` join an
// inspection call graph to this receiver's admitted provider choices so a
// private body realized under a smaller executable provider scope can still
// inspect the original entry without installing providers in that body.

use psi_provider_selections::AdmittedProviderSelections;
use psi_target_layouts::TerminalTargetContext;
use semantic_vocabulary::{BoundaryMachineId, MachineId};
pub use target_bound_program::retain_selected_provider_adapters;
use terminal_psi::TerminalModule;
use terminal_semantics::ModuleAnalyses;
use terminal_semantics::synchronous_calls::SynchronousCallGraph;

#[derive(Debug)]
pub struct AdmittedProgramProviderContext {
    psi: terminal_psi::TerminalPsiIdentity,
    profile: target::TargetProfile,
    selected_plans: [u8; 32], // Closure digest; distinguishes different selecting declarations even when they share a realizing machine.
    providers: Option<AdmittedProviderSelections>,
}

impl AdmittedProgramProviderContext {
    pub(crate) fn new(
        psi: terminal_psi::TerminalPsiIdentity,
        profile: target::TargetProfile,
        selected_plans: &build_providers::selections::SelectedProviderPlanFacts,
        providers: Option<&AdmittedProviderSelections>,
    ) -> Self {
        Self {
            psi,
            profile,
            selected_plans: *selected_plans.identity_digest().as_bytes(),
            providers: providers.cloned(),
        }
    }

    pub fn require(
        &self,
        psi: terminal_psi::TerminalPsiIdentity,
        profile: target::TargetProfile,
        selected_plans: &build_providers::selections::SelectedProviderPlanFacts,
    ) -> Result<(), String> {
        if self.psi != psi {
            return Err("program provider context names another Terminal artifact".into());
        }
        if self.profile != profile {
            return Err("program provider context names another target profile".into());
        }
        if self.selected_plans != *selected_plans.identity_digest().as_bytes() {
            return Err("program provider context names another selected-plan closure".into());
        }
        Ok(())
    }

    pub const fn profile(&self) -> target::TargetProfile {
        self.profile
    }

    pub const fn providers(&self) -> Option<&AdmittedProviderSelections> {
        self.providers.as_ref()
    }
}

/// `analyses` are the admitted program's shared analyses; `None` when they
/// could not be built, and the graph then refuses as it always has.
pub fn selected_synchronous_call_graph<'module>(
    artifact: terminal_codec::TerminalArtifactView<'module>,
    analyses: Option<&'module ModuleAnalyses<'_>>,
    target_members: Option<&'module TerminalTargetContext>,
    installation: Option<&AdmittedProviderSelections>,
    profile: target::TargetProfile,
) -> Result<SynchronousCallGraph<'module>, String> {
    let identity = artifact.identity();
    let module = artifact.module();
    if target_members.is_some_and(|members| {
        members.terminal_psi() != identity || members.target() != profile.target_name()
    }) {
        return Err("synchronous provider graph has another artifact or target selection".into());
    }
    let mut calls = Vec::new();
    if let Some(installation) = installation {
        if installation.terminal_psi() != identity {
            return Err("synchronous provider graph has another provider installation".into());
        }
        calls.extend(installation.providers());
        for &(_, machine) in &calls {
            let callable = terminal_psi::TargetMachineCallable::Machine(machine);
            if let Some(members) = target_members {
                members
                    .entry(identity, module, callable)
                    .map_err(|error| format!("synchronous provider body target: {error:?}"))?;
            }
        }
    }
    admission_call_graph(module, analyses, calls)
}

/// Reuse the receiver's checked callable values when they are available.
/// All boundary bodies are validated together by the graph.
pub(crate) fn admission_call_graph<'module>(
    module: &'module TerminalModule,
    analyses: Option<&'module ModuleAnalyses<'_>>,
    calls: Vec<(BoundaryMachineId, MachineId)>,
) -> Result<SynchronousCallGraph<'module>, String> {
    match analyses {
        Some(analyses) => analyses.calls().with_boundary_calls(calls),
        None => SynchronousCallGraph::new(module)?.with_boundary_calls(calls),
    }
}

#[cfg(test)]
mod tests;
