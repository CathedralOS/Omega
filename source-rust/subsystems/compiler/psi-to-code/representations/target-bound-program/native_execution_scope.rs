//! Keep each entry's reachable machines with the program and provider choices used to find them.
// Role: binds native roots, scope sources, assembly call/hardware-entry plans, and scoped provider selections into a `NativeExecutionScope`.
use crate::entry_settlement::ValidatedNativeProgramEntrySettlement;
use crate::{SelectedProviderAdapter, SelectedProviderAdapters, TargetBoundReach};
use build_providers::selections::SelectedProviderPlanFacts;
use diagnostics::Diagnostic;
use native_execution_reach::ExecutionReach;
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use std::sync::Arc;
use terminal_codec::{CanonicalTerminalArtifact, TerminalArtifactIdentity, TerminalArtifactView};

/// The external nomination that justifies traversing a native body without a parent.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NativeRoot {
    Program(ValidatedNativeProgramEntrySettlement),
    Component {
        target: target::TargetProfile,
        export: psi_provider_selections::AdmittedComponentProvider,
    },
    SharedLibrary {
        target: target::TargetProfile,
        entry: MachineId,
        extra_roots: Vec<MachineId>,
    },
}

impl NativeRoot {
    pub fn target(&self) -> target::TargetProfile {
        match self {
            Self::Program(entry) => entry.source().target_slot().owner,
            Self::Component { target, .. } | Self::SharedLibrary { target, .. } => *target,
        }
    }

    pub fn callable(&self) -> terminal_psi::TargetMachineCallable {
        match self {
            Self::Program(entry) => entry.target_callable(),
            Self::Component { export, .. } => {
                terminal_psi::TargetMachineCallable::Machine(export.candidate())
            }
            Self::SharedLibrary { entry, .. } => {
                terminal_psi::TargetMachineCallable::Machine(*entry)
            }
        }
    }

    pub fn semantic_entry(&self) -> MachineId {
        match self {
            Self::Program(entry) => entry.checked_entry().terminal_entry(),
            Self::Component { export, .. } => export.candidate(),
            Self::SharedLibrary { entry, .. } => *entry,
        }
    }

    pub fn extra_roots(&self) -> &[MachineId] {
        match self {
            Self::SharedLibrary { extra_roots, .. } => extra_roots,
            Self::Program(_) | Self::Component { .. } => &[],
        }
    }

    pub const fn program(&self) -> Option<&ValidatedNativeProgramEntrySettlement> {
        match self {
            Self::Program(entry) => Some(entry),
            Self::Component { .. } | Self::SharedLibrary { .. } => None,
        }
    }
}

/// These inputs are fixed when the native proposal is published. Private entries reuse them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeScopeSource {
    artifact: TerminalArtifactIdentity, // Canonical artifact identity every binding and scope must match.
    root: NativeRoot, // Top-level external nomination (program, component export, or shared library).
    cohort_extra_roots: Vec<MachineId>, // Extra free `Unit` roots admitted for cohort program builds.
    extra_program_roots: Vec<MachineId>, // Combined admitted extra program roots (cohort tests + provider exports).
    selection: Arc<SelectedProviderPlanFacts>, // Proposal-time provider selection shared across all entries in this scope.
    adapters: SelectedProviderAdapters, // Local provider adapters verified against `selection`.
    callbacks: Arc<[provider_correspondence::callbacks::TerminalCallbackOccurrenceProposal]>, // Settled callback occurrence proposals.
    native_bindings: [u8; 32], // Digest of the native binding inputs fixed at proposal time.
}

impl NativeScopeSource {
    pub fn admit(
        authorization: &psi_authorization::AdmittedTerminalArtifact,
        root: NativeRoot,
        selection: Arc<SelectedProviderPlanFacts>,
        adapters: SelectedProviderAdapters,
        callbacks: Arc<[provider_correspondence::callbacks::TerminalCallbackOccurrenceProposal]>,
        native_bindings: [u8; 32],
        executions: &[Vec<Option<native_intrinsics::CompilerIntrinsicExecutionIdentity>>],
    ) -> Result<Self, Vec<Diagnostic>> {
        let artifact = authorization.artifact();
        adapters.require_selection(&selection).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ExecutionScopeInvalid),
            ]
        })?;
        match &root {
            NativeRoot::Program(program) => {
                if program.artifact_identity() != authorization.identity() {
                    return Err(vec![
                        Diagnostic::error("native proposal belongs to another canonical artifact")
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::ExecutionScopeInvalid,
                            ),
                    ]);
                }
                if program
                    .physical_adapter()
                    .is_some_and(|entry| entry.provider_selection != adapters.selection_digest())
                {
                    return Err(vec![
                        Diagnostic::error(
                            "physical program entry belongs to another provider selection",
                        )
                        .with_refusal_kind(diagnostics::NativeRefusalKind::ExecutionScopeInvalid),
                    ]);
                }
                // A program's provider facts and selected intrinsic rows
                // must describe the same plans before reach is computed.
                let plans = selection.plans();
                if plans.len() != executions.len() {
                    return Err(vec![
                        Diagnostic::error(
                            "program provider plan count differs from intrinsic execution rows",
                        )
                        .with_refusal_kind(diagnostics::NativeRefusalKind::ExecutionScopeInvalid),
                    ]);
                }
                for (plan, rows) in plans.iter().zip(executions) {
                    if plan.rows.len() != rows.len() {
                        return Err(vec![
                            Diagnostic::error(format!(
                                "program intrinsic rows do not match provider plan `{}`",
                                plan.name
                            ))
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::ExecutionScopeInvalid,
                            ),
                        ]);
                    }
                }
            }
            NativeRoot::Component { export, .. } => {
                if export.provider() != artifact.view().identity() {
                    return Err(vec![
                        Diagnostic::error("component export belongs to another supplier")
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::ExecutionScopeInvalid,
                            ),
                    ]);
                }
            }
            NativeRoot::SharedLibrary { .. } => {}
        };
        Ok(Self {
            artifact: authorization.identity(),
            root,
            cohort_extra_roots: Vec::new(),
            extra_program_roots: Vec::new(),
            selection,
            adapters,
            callbacks,
            native_bindings,
        })
    }

    /// Synchronization checks every exit, including those in dormant bodies.
    /// Request their providers without making the callers execution roots.
    pub fn provider_exit_boundaries(
        module: &terminal_psi::TerminalModule,
    ) -> Vec<BoundaryMachineId> {
        let candidates = &module.interfaces.provider_candidates;
        let mut exits = Vec::new();
        if candidates.is_empty()
            || !module.interfaces.boundary_machines.iter().any(|row| {
                matches!(
                    row.completion,
                    terminal_psi::BoundaryCompletion::External(_)
                )
            })
        {
            return exits;
        }
        for (machine_slot, machine) in module.machines.iter().enumerate() {
            if let Some((slab, span)) = module.machine_body(machine_slot) {
                for block_row in slab.blocks(span) {
                    if slab.terminator(block_row).term_tag()
                        == Some(terminal_psi::machines::body_slab::TermTag::ExternalCompletion)
                        && let terminal_psi::Terminator::ExternalCompletion { boundary, .. } =
                            slab.terminator(block_row).decode_terminator(slab)
                        && candidates
                            .binary_search_by_key(&boundary, |candidate| candidate.boundary)
                            .is_ok()
                    {
                        exits.push(boundary);
                    }
                }
            } else {
                for block in &machine.blocks {
                    if let terminal_psi::Terminator::ExternalCompletion { boundary, .. } =
                        block.terminator
                        && candidates
                            .binary_search_by_key(&boundary, |candidate| candidate.boundary)
                            .is_ok()
                    {
                        exits.push(boundary);
                    }
                }
            }
        }
        exits.sort_unstable();
        exits.dedup();
        exits
    }

    pub fn with_cohort_extra_roots(
        mut self,
        authorization: &psi_authorization::AdmittedTerminalArtifact,
        extra_roots: Vec<MachineId>,
    ) -> Result<Self, Vec<Diagnostic>> {
        if extra_roots.is_empty() {
            return Ok(self);
        }
        let refuse = |message: &str| {
            vec![
                Diagnostic::error(message)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ExecutionScopeInvalid),
            ]
        };
        if self.artifact != authorization.identity() || !matches!(self.root, NativeRoot::Program(_))
        {
            return Err(refuse(
                "cohort extra entries require an owned free Program root belonging to this artifact",
            ));
        }
        let module = authorization.artifact().semantic_module();
        for &machine_id in &extra_roots {
            let Some(machine) = module.machine(machine_id) else {
                return Err(refuse(
                    "cohort extra entry is absent from its Terminal module",
                ));
            };
            if !machine.parameters.is_empty()
                || !machine.structural_parameters.is_empty()
                || machine.result != terminal_psi::TerminalMachineResult::Unit
            {
                return Err(refuse("cohort extra entry must be a free Unit machine"));
            }
        }
        self.cohort_extra_roots = extra_roots.clone();
        for machine_id in extra_roots {
            if !self.extra_program_roots.contains(&machine_id) {
                self.extra_program_roots.push(machine_id);
            }
        }
        Ok(self)
    }

    pub fn with_provider_export_roots(
        mut self,
        authorization: &psi_authorization::AdmittedTerminalArtifact,
        provider_export_roots: Vec<MachineId>,
    ) -> Result<Self, Vec<Diagnostic>> {
        if provider_export_roots.is_empty() {
            return Ok(self);
        }
        let refuse = |message: &str| {
            vec![
                Diagnostic::error(message)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ExecutionScopeInvalid),
            ]
        };
        if self.artifact != authorization.identity() || !matches!(self.root, NativeRoot::Program(_))
        {
            return Err(refuse(
                "provider export extra roots require an owned Program root belonging to this artifact",
            ));
        }
        let module = authorization.artifact().semantic_module();
        for export in &module.interfaces.provider_exports {
            export.check_members(module).map_err(refuse)?;
        }
        for machine_id in provider_export_roots {
            if module.machine(machine_id).is_none() {
                return Err(refuse(
                    "provider export extra root is absent from its Terminal module",
                ));
            }
            let declared = module.interfaces.provider_exports.iter().any(|export| {
                export
                    .members
                    .iter()
                    .any(|member| member.machine == machine_id)
            });
            if !declared {
                return Err(refuse(
                    "provider export extra root is not declared in module provider exports",
                ));
            }
            if !self.extra_program_roots.contains(&machine_id) {
                self.extra_program_roots.push(machine_id);
            }
        }
        Ok(self)
    }

    fn extra_roots(&self) -> &[MachineId] {
        if self.extra_program_roots.is_empty() {
            self.root.extra_roots()
        } else {
            &self.extra_program_roots
        }
    }

    pub const fn root(&self) -> &NativeRoot {
        &self.root
    }

    pub fn program<'a>(
        self: &'a Arc<Self>,
        authorization: &'a psi_authorization::AdmittedTerminalArtifact,
    ) -> Result<NativeScopeBinding<'a>, Vec<Diagnostic>> {
        if self.artifact != authorization.identity() {
            return Err(vec![
                Diagnostic::error("native proposal belongs to another canonical artifact")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ExecutionScopeInvalid),
            ]);
        }
        NativeScopeBinding::checked(authorization.artifact(), self, self.root.callable(), None)
    }
}

/// The internal convention selected for an assembly body and its proved scalar result view.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssemblyCallingPlan {
    pub machine: MachineId,
    pub result: terminal_psi::AsmRegisterView,
    pub assembly_register_versions: Vec<operation_operands::values::AssemblyRegisterVersion>,
    pub call: calling_conventions::CallPlan,
}

/// The exact-control hardware-entry arrival contract bound for a reached x86-64 `asm machine`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AssemblyHardwareEntryPlan {
    pub machine: MachineId,
    pub entry: terminal_psi::AssemblyHardwareEntry,
}

/// A root or private entry, resolved against one target before the traversal starts.
pub struct NativeScopeBinding<'a> {
    artifact: TerminalArtifactView<'a>,
    entry: MachineId,
    targets: psi_target_layouts::TerminalTargetContext,
    source: &'a Arc<NativeScopeSource>,
    parent: Option<&'a NativeExecutionScope>,
}

impl<'a> NativeScopeBinding<'a> {
    fn checked(
        artifact: &'a CanonicalTerminalArtifact,
        source: &'a Arc<NativeScopeSource>,
        root: terminal_psi::TargetMachineCallable,
        parent: Option<&'a NativeExecutionScope>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let view = artifact.view();
        let target = source.root.target();
        let targets = psi_target_layouts::terminal_target_context(view, target.target_name());
        let entry = targets
            .entry(view.identity(), view.module(), root)
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason.to_string())
                        .with_refusal_kind(diagnostics::NativeRefusalKind::ExecutionScopeInvalid),
                ]
            })?;
        Ok(Self {
            artifact: view,
            entry,
            targets,
            source,
            parent,
        })
    }

    pub fn target(&self) -> &str {
        self.targets.target()
    }

    pub fn artifact(&self) -> TerminalArtifactView<'a> {
        self.artifact
    }

    pub fn callbacks(
        &self,
    ) -> &[provider_correspondence::callbacks::TerminalCallbackOccurrenceProposal] {
        &self.source.callbacks
    }

    pub const fn entry(&self) -> MachineId {
        self.entry
    }

    pub fn extra_roots(&self) -> &[MachineId] {
        if self.parent.is_some() {
            &[]
        } else {
            self.source.extra_roots()
        }
    }

    pub fn selected_exit_boundaries(&self) -> Vec<BoundaryMachineId> {
        if self.parent.is_some() || !matches!(self.source.root, NativeRoot::Program(_)) {
            return Vec::new();
        }
        let module = self.artifact.module();
        if !self.source.cohort_extra_roots.is_empty() {
            return NativeScopeSource::provider_exit_boundaries(module);
        }
        // An ordinary native build requests only reachable providers. Keep
        // additional exit sites only when demand selected their adapter.
        let adapters = self.local_adapters();
        if adapters.is_empty() {
            return Vec::new();
        }
        let mut exits = NativeScopeSource::provider_exit_boundaries(module);
        exits.retain(|&boundary| {
            module
                .boundary_machine(boundary)
                .and_then(|row| module.identities.text(row.identity))
                .is_some_and(|requirement| {
                    adapters
                        .iter()
                        .any(|row| row.requirement_identity.as_ref() == requirement)
                })
        });
        exits
    }

    pub fn local_adapters(&self) -> &[SelectedProviderAdapter] {
        self.source.adapters.rows()
    }

    pub fn profile(&self) -> target::TargetProfile {
        self.source.root.target()
    }

    pub fn bind_target_reach(
        self,
        emitted: ExecutionReach,
        direct_only: Vec<MachineId>,
        selected_candidate_positions: Vec<usize>,
        mut assembly_returns: Vec<AssemblyCallingPlan>,
        mut assembly_hardware_entries: Vec<AssemblyHardwareEntryPlan>,
        mut verbatim_machines: Vec<MachineId>,
        mut prepared_workers: Vec<crate::PreparedWorker>,
    ) -> Result<NativeExecutionScope, String> {
        if assembly_returns.len() > 1 && !assembly_returns.is_sorted_by_key(|plan| plan.machine) {
            assembly_returns.sort_unstable_by_key(|plan| plan.machine);
        }
        if assembly_hardware_entries.len() > 1
            && !assembly_hardware_entries.is_sorted_by_key(|plan| plan.machine)
        {
            assembly_hardware_entries.sort_unstable_by_key(|plan| plan.machine);
        }
        if verbatim_machines.len() > 1 && !verbatim_machines.is_sorted() {
            verbatim_machines.sort_unstable();
        }
        verbatim_machines.dedup();
        if !prepared_workers.is_empty() {
            if prepared_workers.len() > 1
                && !prepared_workers.is_sorted_by_key(|worker| worker.shape().selected.preparation)
            {
                prepared_workers.sort_unstable_by_key(|worker| worker.shape().selected.preparation);
            }
            if prepared_workers.iter().any(|worker| {
                let selected = worker.shape().selected;
                !worker.matches(self.artifact.identity())
                    || !emitted.contains_boundary(selected.preparation)
                    || !emitted.contains_machine(selected.entry_machine)
            }) || (prepared_workers.len() > 1
                && prepared_workers.windows(2).any(|pair| {
                    pair[0].shape().selected.preparation == pair[1].shape().selected.preparation
                }))
            {
                return Err("native preparation does not belong to the reached program".into());
            }
        }
        let reach = TargetBoundReach::bind(
            self.artifact,
            self.targets,
            self.source.root.target(),
            self.entry,
            emitted,
            selected_candidate_positions,
            &prepared_workers,
            self.parent.map(NativeExecutionScope::reach),
        )?;
        Ok(NativeExecutionScope {
            direct_only,
            assembly_returns,
            assembly_hardware_entries,
            verbatim_machines,
            prepared_workers,
            reach,
            source: Arc::clone(self.source),
            program_entry: self.parent.is_none(),
            selected_provider_closure: self.parent.map_or_else(
                || *self.source.adapters.selection_digest().as_bytes(),
                NativeExecutionScope::selected_provider_closure,
            ),
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeExecutionScope {
    direct_only: Vec<MachineId>, // Sorted machine IDs eligible for extended arguments (program entry only); binary-searched.
    assembly_returns: Vec<AssemblyCallingPlan>, // Sorted by `machine` for binary search in `assembly_call_plan`.
    assembly_hardware_entries: Vec<AssemblyHardwareEntryPlan>, // Sorted by `machine` for binary search in `assembly_hardware_entry`.
    verbatim_machines: Vec<MachineId>, // Sorted reachable `asm machine` IDs declaring `verbatim`.
    prepared_workers: Vec<crate::PreparedWorker>, // Sorted and deduplicated by `shape().selected.preparation`.
    reach: TargetBoundReach, // Target-bound reach, layouts, and scalar demand for this entry.
    source: Arc<NativeScopeSource>, // Shared immutable proposal inputs.
    program_entry: bool, // True for the root deployment scope; false for private callable scopes.
    selected_provider_closure: [u8; 32], // Digest of the verified direct-provider closure bound to this scope.
}

impl NativeExecutionScope {
    /// Test entries and library exports remain externally reachable even if their
    /// last internal caller disappears during optimization.
    pub fn additional_exports(&self) -> &[MachineId] {
        if self.program_entry {
            self.source.extra_roots()
        } else {
            &[]
        }
    }

    pub fn permits_extended_arguments(&self, machine: MachineId) -> bool {
        // UEFI shares COFF geometry with Windows, but has no private Win64 ABI.
        self.program_entry
            && self.source.root.target() != target::TargetProfile::UefiX64
            && self.direct_only.binary_search(&machine).is_ok()
    }

    pub fn prepared_worker(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<&crate::PreparedWorker> {
        self.prepared_workers
            .binary_search_by_key(&boundary, |worker| worker.shape().selected.preparation)
            .ok()
            .map(|worker_index| &self.prepared_workers[worker_index])
    }

    pub fn assembly_call_plan(&self, machine: MachineId) -> Option<&AssemblyCallingPlan> {
        self.assembly_returns
            .binary_search_by_key(&machine, |plan| plan.machine)
            .ok()
            .map(|index| &self.assembly_returns[index])
    }

    pub fn assembly_hardware_entry(
        &self,
        machine: MachineId,
    ) -> Option<terminal_psi::AssemblyHardwareEntry> {
        self.assembly_hardware_entries
            .binary_search_by_key(&machine, |plan| plan.machine)
            .ok()
            .map(|index| self.assembly_hardware_entries[index].entry)
    }

    pub fn is_assembly_verbatim(&self, machine: MachineId) -> bool {
        self.verbatim_machines.binary_search(&machine).is_ok()
    }

    pub fn artifact_identity(&self) -> TerminalArtifactIdentity {
        self.source.artifact
    }
    pub fn require_source_input(
        &self,
        artifact: &CanonicalTerminalArtifact,
        entry: MachineId,
        profile: target::TargetProfile,
        selection: &build_providers::selections::SelectedProviderPlanFacts,
        adapters: &[SelectedProviderAdapter],
    ) -> Result<(), &'static str> {
        if artifact.manifest().identity() != self.artifact_identity()
            || entry != self.reach.entry()
            || profile.target_name() != self.reach.target_context().target()
            || selection != self.source.selection.as_ref()
            || adapters != self.source.adapters.rows()
        {
            return Err("native preparation differs from its checked proposal inputs");
        }
        Ok(())
    }

    pub fn callbacks(
        &self,
    ) -> &[provider_correspondence::callbacks::TerminalCallbackOccurrenceProposal] {
        &self.source.callbacks
    }

    pub const fn reach(&self) -> &TargetBoundReach {
        &self.reach
    }

    pub fn checked_entry(
        &self,
    ) -> Option<&psi_publication_records::CheckedProgramEntryTerminalReceipt> {
        self.source
            .root
            .program()
            .map(|entry| entry.checked_entry())
    }

    pub fn source_native_bindings(&self) -> [u8; 32] {
        self.source.native_bindings
    }

    pub fn source_provider_selection(
        &self,
    ) -> &build_providers::selections::SelectedProviderPlanFacts {
        self.source.selection.as_ref()
    }

    pub fn local_adapters(&self) -> &[SelectedProviderAdapter] {
        self.source.adapters.rows()
    }
    pub const fn selected_provider_closure(&self) -> [u8; 32] {
        self.selected_provider_closure
    }

    pub fn require_source(&self, source: &Arc<NativeScopeSource>) -> Result<(), Vec<Diagnostic>> {
        if self.reach.target_context().target() != source.root.target().target_name() {
            return Err(vec![
                Diagnostic::error("native execution belongs to another target")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ExecutionScopeInvalid),
            ]);
        }
        if !Arc::ptr_eq(&self.source, source) && &self.source != source {
            return Err(vec![
                Diagnostic::error("native execution belongs to another checked proposal context")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ExecutionScopeInvalid),
            ]);
        }
        Ok(())
    }
}

/// The authorized program and the providers selected for its reachable boundaries.
pub struct ScopedProviderSelection {
    authorization: psi_authorization::AdmittedTerminalArtifact,
    scope: NativeExecutionScope,
    selection: Arc<SelectedProviderPlanFacts>,
}

impl ScopedProviderSelection {
    pub fn bind(
        authorization: &psi_authorization::AdmittedTerminalArtifact,
        source: &Arc<NativeScopeSource>,
        mut scope: NativeExecutionScope,
        leaves: &[direct_boundary_bindings::DirectBoundaryLeaf],
        verified: direct_boundary_bindings::VerifiedDirectProviderSelection<'_>,
    ) -> Result<Self, Vec<Diagnostic>> {
        if authorization.identity() != source.artifact {
            return Err(vec![
                Diagnostic::error("native proposal belongs to another canonical artifact")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ExecutionScopeInvalid),
            ]);
        }
        scope.require_source(source)?;
        let selection = verified
            .into_selection(
                authorization.artifact().semantic_module(),
                &source.selection,
                leaves,
                scope.reach.emitted_reach(),
            )
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::NativeRefusalKind::ExecutionScopeInvalid),
                ]
            })?;
        scope.selected_provider_closure = *selection.identity_digest().as_bytes();
        Ok(Self {
            authorization: authorization.clone(),
            scope,
            selection: Arc::new(selection),
        })
    }

    pub const fn authorization(&self) -> &psi_authorization::AdmittedTerminalArtifact {
        &self.authorization
    }
    pub const fn scope(&self) -> &NativeExecutionScope {
        &self.scope
    }
    pub const fn selection(&self) -> &Arc<SelectedProviderPlanFacts> {
        &self.selection
    }

    pub fn callable<'a>(
        &'a self,
        artifact: &'a CanonicalTerminalArtifact,
        source: &'a Arc<NativeScopeSource>,
        entry: terminal_psi::TargetMachineCallable,
    ) -> Result<NativeScopeBinding<'a>, Vec<Diagnostic>> {
        self.authorization
            .require_artifact(artifact)
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason.to_string())
                        .with_refusal_kind(diagnostics::NativeRefusalKind::ExecutionScopeInvalid),
                ]
            })?;
        self.scope.require_source(source)?;
        NativeScopeBinding::checked(artifact, source, entry, Some(&self.scope))
    }
}
