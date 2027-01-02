#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We bind a lowered `AbstractOperationPlan` to the host-authorized `AdmittedTerminalArtifact`,
// target context, scalar applications, execution scope, provider closure, admitted callbacks,
// installed interrupts, and optional obligation evidence seals that produced it.
//
// At construction (`VerifiedPsiOptimizationInput::lowered`), we check three invariants before
// any optimization pass can rewrite or prune the plan: the plan's Psi identity matches the
// artifact, every `InvokeOwned` affine cleanup action in the plan matches the source
// `TerminalModule` (`validate_cleanup_source`), and borrowed-storage layouts extract cleanly.
// Once downstream lowering takes ownership of the plan (`into_plan_and_lowering_facts`), the
// sealed custody moves into `AdmittedLoweringFacts` so later stages can only query or borrow
// the original association rather than substituting a narrower scope or different providers.
//
// Scope boundary: this crate does not verify host producer trust or run optimization passes.
// It only preserves the checked custody of an already-authorized artifact and its lowering
// selections across the boundary into optimization and native emission.

use abstract_operations::AbstractOperationPlan;
use psi_scalar_applications::AdmittedScalarApplications;
use psi_target_layouts::TerminalTargetContext;

pub mod borrowed_storage;
pub mod emission_admission;
mod foreign_calls;
pub use emission_admission::EmissionAdmission;
pub mod publication;

mod checked_call;
mod private_entries;
pub use checked_call::checked_call;
pub mod descriptor_input;
mod inline_views;
mod native_calls;
pub mod reference_slots;
pub mod stack_abi;
pub use target_bound_program::{NativeExecutionScope, ScopedProviderSelection};

/// The selections used to construct the plan. They enter together so later
/// provider admission cannot relabel the scalar values or reach used to lower it.
pub struct NativeLoweringSelection {
    pub target: TerminalTargetContext,
    pub x86_features: target::X86FeatureSet,
    pub x86_disabled_features: target::X86FeatureSet,
    pub aarch64_features: target::Aarch64FeatureSet,
    pub aarch64_disabled_features: target::Aarch64FeatureSet,
    pub scalar_applications: Option<AdmittedScalarApplications>,
    pub scope: Option<std::sync::Arc<NativeExecutionScope>>,
    pub provider_closure: [u8; 32],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedPsiOptimizationInput {
    native_seed: Option<std::sync::Arc<optimization_unit::PsiOptimizationUnit>>,
    native_calls: native_calls::NativeCalls,
    stack_abi: Option<std::sync::Arc<stack_abi::StackAbi>>,
    boundary_calls: std::sync::Arc<target_vocabulary::foreign_calls::BoundaryCalls>,
    settled_entry: Option<std::sync::Arc<target_vocabulary::program_entry::ProgramEntryFacts>>,
    borrowed_storage: borrowed_storage::AdmittedBorrowedStorage,
    native_execution_scope: Option<std::sync::Arc<NativeExecutionScope>>, // When present, bounds the exact machine reach and must match `selected_provider_closure`.
    selected_provider_closure: Option<[u8; 32]>, // SHA-256 digest of the closed provider selection.
    scalar_applications: Option<AdmittedScalarApplications>,
    plan: AbstractOperationPlan,
    context: VerifiedPsiOptimizationContext,
    admitted_native_callbacks: provider_admission::AdmittedNativeCallbackCohort,
    interrupt_helpers:
        provider_admission::installed_interrupt_helpers::PreparedInstalledInterruptHelpers,
    admitted_installed_interrupts: provider_admission::AdmittedInstalledInterruptCohort,
    target_context: Option<TerminalTargetContext>, // Required whenever `native_execution_scope` is set.
    x86_features: target::X86FeatureSet,
    x86_disabled_features: target::X86FeatureSet,
    aarch64_features: target::Aarch64FeatureSet,
    aarch64_disabled_features: target::Aarch64FeatureSet,
    external_requirement_applications:
        Vec<build_providers::selections::SelectedExternalRequirementApplication>,
    selected_provider_requirement_identities: terminal_psi::TerminalIdentityTable,
    evidence: ObligationEvidence,
}

/// Optional seals retained beside an already host-authorized input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObligationEvidence {
    /// Checked judgments are reused under host authorization without local
    /// seals. Accepted facts retain zero seal fingerprints; that is not a
    /// missing producer-trust decision.
    NoSeals,
    /// Seals supplied for the exact authorized module. They remain separate
    /// from host trust and are not recovered from the canonical envelope.
    Retained(Vec<terminal_codec::ObligationEvidenceSeal>),
    /// Shared validated seal bundle for the exact authorized module, avoiding
    /// deep-cloning every seal when all seals fall inside the lowered scope.
    RetainedShared(std::sync::Arc<terminal_codec::EvidenceSeals>),
    /// Shared validated seal bundle for the exact authorized module together
    /// with the sorted, deduplicated machine scope lowered for this native
    /// root, avoiding deep-cloning seals when dormant machines carry seals.
    RetainedSharedScoped {
        evidence: std::sync::Arc<terminal_codec::EvidenceSeals>,
        machines: Vec<semantic_vocabulary::MachineId>,
    },
}

// Deduplicates `MachineId` values without allocating a hash table when inputs arrive in
// strictly increasing order (the common lowered-plan case). On the first out-of-order ID, we
// spill into a power-of-two linear-probing table kept at <= 50% load.
struct FlatUniqueMachines {
    entries: Vec<semantic_vocabulary::MachineId>,
    buckets: Vec<usize>, // Empty while strictly monotonic; otherwise power-of-two indices into `entries` or `Self::EMPTY`.
}

impl FlatUniqueMachines {
    const EMPTY: usize = usize::MAX;

    fn with_capacity(expected_len: usize) -> Self {
        Self {
            entries: Vec::with_capacity(expected_len),
            buckets: Vec::new(),
        }
    }

    fn hash_machine(machine: semantic_vocabulary::MachineId) -> usize {
        let mut mixed = machine.get().wrapping_mul(0x9e37_79b9_7f4a_7c15);
        mixed ^= mixed >> 30;
        mixed = mixed.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (mixed ^ (mixed >> 27)) as usize
    }

    fn rebuild_buckets(&mut self, min_buckets: usize) {
        let bucket_count = min_buckets.next_power_of_two().max(16);
        let mask = bucket_count - 1;
        self.buckets.clear();
        self.buckets.resize(bucket_count, Self::EMPTY);
        for (entry_index, &machine) in self.entries.iter().enumerate() {
            let mut slot = Self::hash_machine(machine) & mask;
            while self.buckets[slot] != Self::EMPTY {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = entry_index;
        }
    }

    fn insert(&mut self, machine: semantic_vocabulary::MachineId) -> bool {
        if self.buckets.is_empty() {
            match self.entries.last() {
                None => {
                    self.entries.push(machine);
                    return true;
                }
                Some(&last) if last < machine => {
                    self.entries.push(machine);
                    return true;
                }
                Some(&last) if last == machine => return false,
                Some(_) => {
                    let target_buckets = self
                        .entries
                        .capacity()
                        .max(self.entries.len() + 1)
                        .saturating_mul(2);
                    self.rebuild_buckets(target_buckets);
                }
            }
        } else if (self.entries.len() + 1).saturating_mul(2) > self.buckets.len() {
            self.rebuild_buckets(self.buckets.len().saturating_mul(2));
        }

        let mask = self.buckets.len() - 1;
        let mut slot = Self::hash_machine(machine) & mask;
        loop {
            let existing_index = self.buckets[slot];
            if existing_index == Self::EMPTY {
                let entry_index = self.entries.len();
                self.entries.push(machine);
                self.buckets[slot] = entry_index;
                return true;
            }
            if self.entries[existing_index] == machine {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }
}

// Authorization belongs to the original `TerminalModule`, not to a plan that merely repeats
// its fingerprint. We verify every `InvokeOwned` cleanup action and exact subject here at the
// first native boundary, before optimization passes are allowed to prune unreachable edges.
fn validate_cleanup_source<Workers: optimization_unit::function_ranges::FunctionRanges>(
    plan: &AbstractOperationPlan,
    module: &terminal_psi::TerminalModule,
) -> Result<(), &'static str> {
    use terminal_psi::TerminalAffineCleanupAction::InvokeOwned;
    if plan.functions.len() > 1 {
        let mut seen = FlatUniqueMachines::with_capacity(plan.functions.len());
        for function in &plan.functions {
            if !seen.insert(function.machine) {
                return Err("lowered cleanup custody repeats a machine");
            }
        }
    }
    let parts = optimization_unit::function_ranges::map_ranges::<Workers, _>(
        plan.functions.len(),
        |range| {
            let mut actual = Vec::new();
            let mut expected = Vec::new();
            for function in &plan.functions[range] {
                let source_slot = module
                    .machines
                    .iter()
                    .position(|candidate| candidate.id == function.machine)
                    .ok_or("lowered cleanup custody names an absent source machine")?;
                let source = &module.machines[source_slot];
                expected.clear();
                actual.clear();
                let mut push_terminator =
                    |terminator: &terminal_psi::Terminator| -> Result<(), &'static str> {
                        for (edge, actions) in terminator.cleanup_rosters() {
                            for (ordinal, action) in actions.iter().enumerate() {
                                if let InvokeOwned(cleanup) = action {
                                    let ordinal = u32::try_from(ordinal).map_err(
                                        |_| "source cleanup ordinal exceeds canonical bound",
                                    )?;
                                    expected.push(((edge, ordinal), cleanup.clone()));
                                }
                            }
                        }
                        Ok(())
                    };
                if let Some((slab, span)) = module.machine_body(source_slot) {
                    for block_row in slab.blocks(span) {
                        let terminator = slab.terminator(block_row).decode_terminator(slab);
                        push_terminator(&terminator)?;
                    }
                } else {
                    for block in &source.blocks {
                        push_terminator(&block.terminator)?;
                    }
                }
                if expected.len() > 1 && !expected.is_sorted_by_key(|(key, _)| *key) {
                    expected.sort_unstable_by_key(|(key, _)| *key);
                }
                if expected.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                    return Err("source cleanup custody repeats an action owner");
                }
                for block in &function.blocks {
                    for operation in &block.operations {
                        for (edge, actions) in operation.cleanup_rosters() {
                            for (ordinal, action) in actions.iter().enumerate() {
                                if let InvokeOwned(cleanup) = action {
                                    let ordinal = u32::try_from(ordinal).map_err(
                                        |_| "lowered cleanup ordinal exceeds canonical bound",
                                    )?;
                                    actual.push(((edge, ordinal), cleanup.clone()));
                                }
                            }
                        }
                    }
                }
                if actual.len() > 1 && !actual.is_sorted_by_key(|(key, _)| *key) {
                    actual.sort_unstable_by_key(|(key, _)| *key);
                }
                if actual.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                    return Err("lowered cleanup custody repeats an action owner");
                }
                if actual != expected {
                    return Err(
                        "lowered cleanup differs from the authorized source action, subject or requirement evidence",
                    );
                }
            }
            Ok::<_, &'static str>(())
        },
    );
    for part in parts {
        part?;
    }
    Ok(())
}

impl VerifiedPsiOptimizationInput {
    /// Retains a lowered plan beside the exact host-authorized artifact.
    pub fn lowered<Workers: optimization_unit::function_ranges::FunctionRanges>(
        plan: AbstractOperationPlan,
        artifact: psi_authorization::AdmittedTerminalArtifact,
        selection: Option<NativeLoweringSelection>,
    ) -> Result<Self, &'static str> {
        if plan.psi != artifact.artifact().view().identity() {
            return Err("lowered plan belongs to another host-authorized artifact");
        }
        validate_cleanup_source::<Workers>(&plan, artifact.artifact().semantic_module())?;
        let borrowed_storage =
            borrowed_storage::AdmittedBorrowedStorage::from_plan_in::<Workers>(&plan)?;
        let mut input = Self {
            borrowed_storage,
            native_seed: None,
            native_calls: Default::default(),
            stack_abi: None,
            native_execution_scope: None,
            selected_provider_closure: None,
            scalar_applications: None,
            boundary_calls: Default::default(),
            settled_entry: None,
            admitted_native_callbacks: provider_admission::AdmittedNativeCallbackCohort::empty(
                plan.psi,
            ),
            interrupt_helpers:provider_admission::installed_interrupt_helpers::PreparedInstalledInterruptHelpers::empty(plan.psi),
            admitted_installed_interrupts:provider_admission::AdmittedInstalledInterruptCohort::empty(plan.psi),
            plan,
            context: VerifiedPsiOptimizationContext { artifact },
            target_context: None,
            x86_features: target::X86FeatureSet::EMPTY,
            x86_disabled_features: target::X86FeatureSet::EMPTY,
            aarch64_features: target::Aarch64FeatureSet::EMPTY,
            aarch64_disabled_features: target::Aarch64FeatureSet::EMPTY,
            external_requirement_applications: Vec::new(),
            selected_provider_requirement_identities: terminal_psi::TerminalIdentityTable::default(
            ),
            evidence: ObligationEvidence::NoSeals,
        };
        if let Some(selection) = selection {
            if selection.target.terminal_psi() != input.plan.psi {
                return Err("lowering target belongs to another Psi program");
            }
            if selection
                .scalar_applications
                .as_ref()
                .is_some_and(|scalars| {
                    scalars.terminal() != input.plan.psi
                        || scalars.primary().targets() != Some(&selection.target)
                })
            {
                return Err("lowered scalar values belong to another Psi program or target");
            }
            input.x86_features = selection.x86_features;
            input.x86_disabled_features = selection.x86_disabled_features;
            input.aarch64_features = selection.aarch64_features;
            input.aarch64_disabled_features = selection.aarch64_disabled_features;
            input.target_context = Some(selection.target);
            if let Some(scope) = &selection.scope {
                input.require_native_scope(scope, selection.provider_closure)?;
            }
            input.scalar_applications = selection.scalar_applications;
            input.native_execution_scope = selection.scope;
            input.selected_provider_closure = Some(selection.provider_closure);
        }
        Ok(input)
    }

    pub fn reconstruct_unit_with_context_taking<
        Workers: optimization_unit::function_ranges::FunctionRanges,
    >(
        &mut self,
        work_schedule: semantic_vocabulary::WorkScheduleIdentity,
    ) -> Result<optimization_unit::PsiOptimizationUnit, &'static str> {
        let scalar_values = self
            .scalar_applications
            .as_ref()
            .map(AdmittedScalarApplications::native_value_identity_bytes);
        let target = self
            .target_context
            .as_ref()
            .map(TerminalTargetContext::target);
        let closure = self
            .native_execution_scope
            .as_deref()
            .map(NativeExecutionScope::selected_provider_closure);
        let source = if self.stack_abi.is_some() {
            // Stack targets (WebAssembly) lower `self.plan` directly after admission,
            // so sealing native calls must borrow rather than drain its function blocks.
            optimization_unit::OptimizationPlanSource::Borrowed(&self.plan)
        } else {
            optimization_unit::OptimizationPlanSource::Taking(&mut self.plan)
        };
        optimization_unit::reconstruct_psi_optimization_unit_in::<Workers>(
            source,
            optimization_unit::OptimizationUnitRequest {
                work_schedule,
                lowering_target: target,
                scalar_values: scalar_values.as_deref(),
                scope_provider_closure: closure,
                module_context: Some(self.context.module()),
            },
        )
        .map_err(|error| match error {
            optimization_unit::OptimizationUnitBuildError::MissingCatalogMachine(_) => {
                "missing structural catalog machine"
            }
            optimization_unit::OptimizationUnitBuildError::MissingBlocks(_)
            | optimization_unit::OptimizationUnitBuildError::UnorderedBlock(..)
            | optimization_unit::OptimizationUnitBuildError::UnorderedMachine(_)
            | optimization_unit::OptimizationUnitBuildError::NodeIndexOverflow(_)
            | optimization_unit::OptimizationUnitBuildError::ParameterIndexOverflow(_) => {
                "cannot construct admitted abstract unit"
            }
        })
    }

    pub fn reconstruct_unit(
        &self,
        work_schedule: semantic_vocabulary::WorkScheduleIdentity,
    ) -> Result<optimization_unit::PsiOptimizationUnit, optimization_unit::OptimizationUnitBuildError>
    {
        let scalar_values = self
            .scalar_applications
            .as_ref()
            .map(AdmittedScalarApplications::native_value_identity_bytes);
        optimization_unit::reconstruct_psi_optimization_unit(
            optimization_unit::OptimizationPlanSource::Borrowed(&self.plan),
            optimization_unit::OptimizationUnitRequest {
                work_schedule,
                lowering_target: self
                    .target_context
                    .as_ref()
                    .map(TerminalTargetContext::target),
                scalar_values: scalar_values.as_deref(),
                scope_provider_closure: self
                    .native_execution_scope
                    .as_deref()
                    .map(NativeExecutionScope::selected_provider_closure),
                module_context: None,
            },
        )
    }

    fn require_native_scope(
        &self,
        scope: &NativeExecutionScope,
        selected_provider_closure: [u8; 32],
    ) -> Result<(), &'static str> {
        let reach = scope.reach();
        if scope.artifact_identity() != self.context.artifact.identity()
            || reach.target_context().terminal_psi() != self.plan.psi
            || reach.entry() != self.plan.entry
            || Some(reach.target_context()) != self.target_context.as_ref()
            || scope.selected_provider_closure() != selected_provider_closure
        {
            return Err(
                "native execution scope belongs to another artifact, entry, target or provider selection",
            );
        }
        Ok(())
    }

    /// Retain exact selected external requirement applications and their identity table.
    pub fn retain_selected_providers(
        &mut self,
        external_requirement_applications: Vec<
            build_providers::selections::SelectedExternalRequirementApplication,
        >,
        identities: terminal_psi::TerminalIdentityTable,
        selected_provider_closure: [u8; 32],
    ) -> Result<(), &'static str> {
        if let Some(scope) = self.native_execution_scope.as_ref() {
            self.require_native_scope(scope, selected_provider_closure)?;
        }
        self.external_requirement_applications = external_requirement_applications;
        self.selected_provider_requirement_identities = identities;
        self.selected_provider_closure = Some(selected_provider_closure);
        Ok(())
    }

    pub fn verify_behavior_exclusions(
        &self,
        artifact: &terminal_codec::CanonicalTerminalArtifact,
        exclusions: &native_behavior_exclusions::BehaviorExclusions,
        providers: &build_providers::selections::SelectedProviderPlanFacts,
        closure_review: &native_behavior_exclusions::TerminalAuthorityClosureReviewReceipt,
        profile: target::TargetProfile,
        verified_components: &[native_behavior_exclusions::VerifiedComponentBoundaryExclusion<
            '_,
        >],
    ) -> Result<native_behavior_exclusions::BehaviorExclusionReceipt, Vec<diagnostics::Diagnostic>>
    {
        let machines =
            match self.native_execution_scope.as_deref() {
                Some(scope) => {
                    if scope.selected_provider_closure() != *providers.identity_digest().as_bytes()
                        || scope.reach().target_context().target() != profile.target_name()
                    {
                        return Err(vec![diagnostics::Diagnostic::error(
                        "behavior exclusions belong to another target or selected provider closure",
                    ).with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid)]);
                    }
                    Some(scope.reach().machines())
                }
                None => None,
            };
        let inputs = native_behavior_exclusions::BehaviorExclusionVerificationInputs {
            artifact,
            entry: self.plan.entry,
            selected_machines: machines,
            providers,
            closure_review,
            profile,
            verified_components,
            realization_identity: None,
        };
        native_behavior_exclusions::verify_behavior_exclusions(&inputs, exclusions)
    }

    pub fn retain_admitted_native_callbacks(
        &mut self,
        callbacks: provider_admission::AdmittedNativeCallbackCohort,
    ) {
        self.admitted_native_callbacks = callbacks;
    }

    pub fn retain_admitted_installed_interrupts(
        &mut self,
        entries: provider_admission::AdmittedInstalledInterruptCohort,
    ) {
        self.interrupt_helpers =
            provider_admission::installed_interrupt_helpers::PreparedInstalledInterruptHelpers::new(
                self.plan.psi,
                self.context.module(),
                &entries,
            );
        self.admitted_installed_interrupts = entries;
    }

    /// Attaches a shared seal bundle produced beside this exact in-memory
    /// module without cloning individual seals.
    pub fn retain_shared_evidence_seals(
        &mut self,
        evidence: std::sync::Arc<terminal_codec::EvidenceSeals>,
    ) {
        self.evidence = ObligationEvidence::RetainedShared(evidence);
    }

    /// Attaches a shared seal bundle produced beside this exact in-memory
    /// module together with the lowered machine scope so consumers validate
    /// unattached seals within that scope without deep-cloning retained seals.
    pub fn retain_scoped_shared_evidence_seals(
        &mut self,
        evidence: std::sync::Arc<terminal_codec::EvidenceSeals>,
        mut machines: Vec<semantic_vocabulary::MachineId>,
    ) {
        if machines.len() > 1 {
            if !machines.is_sorted() {
                machines.sort_unstable();
            }
            machines.dedup();
        }
        self.evidence = ObligationEvidence::RetainedSharedScoped { evidence, machines };
    }

    pub fn into_plan(self) -> AbstractOperationPlan {
        self.plan
    }

    pub const fn evidence(&self) -> &ObligationEvidence {
        &self.evidence
    }

    /// The optional seals Omega 01 checks before it fills accepted facts'
    /// fingerprints; host authorization does not require local seals.
    pub fn evidence_seals(&self) -> &[terminal_codec::ObligationEvidenceSeal] {
        match &self.evidence {
            ObligationEvidence::NoSeals => &[],
            ObligationEvidence::Retained(seals) => seals,
            ObligationEvidence::RetainedShared(evidence)
            | ObligationEvidence::RetainedSharedScoped { evidence, .. } => &evidence.seals,
        }
    }

    /// Sorted, deduplicated machine scope when `evidence_seals` shares the full
    /// module's validated bundle while lowering only a selected subset of machines.
    pub fn evidence_machine_scope(&self) -> Option<&[semantic_vocabulary::MachineId]> {
        match &self.evidence {
            ObligationEvidence::RetainedSharedScoped { machines, .. } => Some(machines.as_slice()),
            ObligationEvidence::NoSeals
            | ObligationEvidence::Retained(_)
            | ObligationEvidence::RetainedShared(_) => None,
        }
    }

    pub const fn scalar_applications(&self) -> Option<&AdmittedScalarApplications> {
        self.scalar_applications.as_ref()
    }

    pub fn retain_program_entry(
        &mut self,
        entry: &target_bound_program::entry_settlement::ValidatedNativeProgramEntrySettlement,
    ) -> Result<(), &'static str> {
        self.settled_entry = Some(std::sync::Arc::new(
            entry.emission_entry(self.plan.psi, self.plan.entry)?,
        ));
        Ok(())
    }

    /// Split the verified input into its abstract plan and the admitted facts
    /// that authorize lowering it.
    pub fn into_plan_and_lowering_facts(self) -> (AbstractOperationPlan, AdmittedLoweringFacts) {
        let facts = AdmittedLoweringFacts {
            interrupt_helpers: self.interrupt_helpers,
            borrowed_storage: self.borrowed_storage,
            native_calls: self.native_calls,
            terminal: self.plan.psi,
            entry: self.plan.entry,
            native_execution_scope: self.native_execution_scope,
            selected_provider_closure: self.selected_provider_closure,
            boundary_calls: self.boundary_calls,
            settled_entry: self.settled_entry,
            artifact: self.context.artifact,
            target_context: self.target_context,
            x86_features: self.x86_features,
            x86_disabled_features: self.x86_disabled_features,
            aarch64_features: self.aarch64_features,
            aarch64_disabled_features: self.aarch64_disabled_features,
            native_callbacks: self.admitted_native_callbacks,
            installed_interrupts: self.admitted_installed_interrupts,
            inlined_verbatim_machines: Vec::new(),
        };
        (self.plan, facts)
    }

    pub fn into_lowering_facts(self) -> AdmittedLoweringFacts {
        self.into_plan_and_lowering_facts().1
    }

    pub const fn plan(&self) -> &AbstractOperationPlan {
        &self.plan
    }

    /// Total abstract operations retained either in the unsealed plan or in the
    /// sealed `native_seed` (which moves `plan.functions` without deep cloning).
    pub fn abstract_operation_count(&self) -> u64 {
        match &self.native_seed {
            Some(seed) => seed
                .functions
                .iter()
                .map(|function| function.operation_count() as u64)
                .sum(),
            None => self.plan.operation_count(),
        }
    }

    pub const fn context(&self) -> &VerifiedPsiOptimizationContext {
        &self.context
    }

    pub const fn target_context(&self) -> Option<&TerminalTargetContext> {
        self.target_context.as_ref()
    }

    pub const fn selected_provider_requirement_identities(
        &self,
    ) -> &terminal_psi::TerminalIdentityTable {
        &self.selected_provider_requirement_identities
    }

    pub fn selected_calling_abi_identity(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Result<semantic_vocabulary::CallingAbiIdentity, String> {
        let declaration = boundary;
        self.context.module().calling_abi_identity(declaration)
    }

    /// Lend only the admitted facts runtime capture consumes before lowering
    /// takes ownership of the executable program.
    pub fn runtime_input(&self) -> published_runtime_input::AdmittedRuntimeInput<'_> {
        published_runtime_input::AdmittedRuntimeInput::issue(
            published_runtime_input::issuer::RUNTIME_INPUT_ISSUER,
            published_runtime_input::AdmittedRuntimeInputParts {
                artifact: &self.context.artifact,
                entry: self.plan.entry,
                boundaries: &self.plan.boundary_machines,
                borrowed_storage: self.borrowed_storage.layouts(),
                target: self.target_context.as_ref(),
                scalar_applications: self.scalar_applications.as_ref(),
                native_scope: self.native_execution_scope.as_deref(),
            },
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedPsiOptimizationContext {
    artifact: psi_authorization::AdmittedTerminalArtifact,
}

impl VerifiedPsiOptimizationContext {
    pub fn module(&self) -> &terminal_psi::TerminalModule {
        self.artifact.artifact().semantic_module()
    }

    pub fn closed_module(&self) -> &terminal_codec::ClosedTerminalModule {
        self.artifact.artifact().closed_module()
    }

    pub const fn authorization(&self) -> &psi_authorization::AdmittedTerminalArtifact {
        &self.artifact
    }
}

// Keep the selected functions with the entry, callbacks and provider choices
// that established them. Only this input owner can separate those facts from
// its verified input; later stages borrow the sealed association.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedLoweringFacts {
    interrupt_helpers:
        provider_admission::installed_interrupt_helpers::PreparedInstalledInterruptHelpers,
    native_calls: native_calls::NativeCalls,
    boundary_calls: std::sync::Arc<target_vocabulary::foreign_calls::BoundaryCalls>,
    settled_entry: Option<std::sync::Arc<target_vocabulary::program_entry::ProgramEntryFacts>>,
    borrowed_storage: borrowed_storage::AdmittedBorrowedStorage,
    terminal: terminal_psi::TerminalPsiIdentity,
    entry: semantic_vocabulary::MachineId,
    native_execution_scope: Option<std::sync::Arc<NativeExecutionScope>>,
    selected_provider_closure: Option<[u8; 32]>,
    artifact: psi_authorization::AdmittedTerminalArtifact,
    target_context: Option<TerminalTargetContext>,
    x86_features: target::X86FeatureSet,
    x86_disabled_features: target::X86FeatureSet,
    aarch64_features: target::Aarch64FeatureSet,
    aarch64_disabled_features: target::Aarch64FeatureSet,
    native_callbacks: provider_admission::AdmittedNativeCallbackCohort,
    installed_interrupts: provider_admission::AdmittedInstalledInterruptCohort,
    inlined_verbatim_machines: Vec<semantic_vocabulary::MachineId>,
}

impl AdmittedLoweringFacts {
    pub fn interrupt_helpers(
        &self,
    ) -> &provider_admission::installed_interrupt_helpers::PreparedInstalledInterruptHelpers {
        &self.interrupt_helpers
    }
    pub fn additional_exports(&self) -> &[semantic_vocabulary::MachineId] {
        self.native_execution_scope
            .as_deref()
            .map_or(&[], NativeExecutionScope::additional_exports)
    }

    pub fn permits_extended_arguments(&self, machine: semantic_vocabulary::MachineId) -> bool {
        self.native_execution_scope
            .as_ref()
            .is_some_and(|scope| scope.permits_extended_arguments(machine))
    }

    pub fn assembly_call_plan(
        &self,
        machine: semantic_vocabulary::MachineId,
    ) -> Option<&target_bound_program::AssemblyCallingPlan> {
        self.native_execution_scope
            .as_ref()?
            .assembly_call_plan(machine)
    }

    pub fn assembly_hardware_entry(
        &self,
        machine: semantic_vocabulary::MachineId,
    ) -> Option<terminal_psi::AssemblyHardwareEntry> {
        self.native_execution_scope
            .as_ref()?
            .assembly_hardware_entry(machine)
    }

    pub fn is_assembly_verbatim(&self, machine: semantic_vocabulary::MachineId) -> bool {
        let declared = match self.native_execution_scope.as_ref() {
            Some(scope) => scope.is_assembly_verbatim(machine),
            None => self
                .artifact
                .artifact()
                .semantic_module()
                .machine(machine)
                .is_some_and(|body| body.assembly_verbatim),
        };
        declared
            || self
                .inlined_verbatim_machines
                .binary_search(&machine)
                .is_ok()
    }

    pub fn mark_assembly_verbatim(&mut self, machine: semantic_vocabulary::MachineId) {
        if let Err(position) = self.inlined_verbatim_machines.binary_search(&machine) {
            self.inlined_verbatim_machines.insert(position, machine);
        }
    }

    pub fn require_lowering_context(
        &self,
        plan: &AbstractOperationPlan,
        target: target::NativeTarget,
    ) -> Result<(), &'static str> {
        if self.terminal != plan.psi
            || self.entry != plan.entry
            || self.artifact.artifact().view().identity() != self.terminal
        {
            return Err("lowering facts belong to another Terminal program or entry");
        }
        self.require_target(target)
    }

    pub fn borrowed_storage_layouts(
        &self,
        target: target::NativeTarget,
    ) -> Result<runtime_abi::NativeBorrowedStorageLayouts, &'static str> {
        self.require_target(target)?;
        Ok(self.borrowed_storage.layouts().clone())
    }

    pub fn replay_borrowed_storage_layouts(
        &self,
        target: target::NativeTarget,
    ) -> Result<runtime_abi::NativeBorrowedStorageLayouts, &'static str> {
        self.require_target(target)?;
        self.borrowed_storage.replay()
    }

    fn require_target(&self, target: target::NativeTarget) -> Result<(), &'static str> {
        if let Some(selections) = &self.target_context {
            let profile = target::TargetProfile::from_canonical_target_name(selections.target())
                .map_err(|_| "lowering facts name an unknown target")?;
            if selections.terminal_psi() != self.terminal || profile.native_target() != target {
                return Err("lowering facts belong to another target selection");
            }
        } else if self.native_execution_scope.is_some() {
            return Err("native lowering facts have no target selection custody");
        }
        Ok(())
    }

    /// Returns the functions selected for this native entry and provider choices.
    /// Absence requires full-module validation or rejection, never empty coverage.
    pub fn native_execution_scope_for(
        &self,
        terminal: terminal_psi::TerminalPsiIdentity,
        target: target::NativeTarget,
        entry: semantic_vocabulary::MachineId,
        selected_provider_closure: [u8; 32],
    ) -> Result<Option<&NativeExecutionScope>, &'static str> {
        let Some(scope) = self.native_execution_scope.as_deref() else {
            return Ok(None);
        };
        let selections = self
            .target_context
            .as_ref()
            .ok_or("native execution scope has no target selection custody")?;
        let profile = target::TargetProfile::from_canonical_target_name(selections.target())
            .map_err(|_| "native execution scope names an unknown target")?;
        if self.terminal != terminal
            || selections.terminal_psi() != terminal
            || profile.native_target() != target
            || self.entry != entry
            || self.selected_provider_closure != Some(selected_provider_closure)
        {
            return Err(
                "native execution scope belongs to another artifact, target, entry or provider selection",
            );
        }
        Ok(Some(scope))
    }

    pub fn module(&self) -> &terminal_psi::TerminalModule {
        self.artifact.artifact().semantic_module()
    }

    pub fn closed_module(&self) -> &terminal_codec::ClosedTerminalModule {
        self.artifact.artifact().closed_module()
    }

    pub const fn authorization(&self) -> &psi_authorization::AdmittedTerminalArtifact {
        &self.artifact
    }

    pub const fn target_context(&self) -> Option<&TerminalTargetContext> {
        self.target_context.as_ref()
    }

    pub const fn native_callbacks(&self) -> &provider_admission::AdmittedNativeCallbackCohort {
        &self.native_callbacks
    }

    pub const fn terminal(&self) -> terminal_psi::TerminalPsiIdentity {
        self.terminal
    }

    pub const fn entry(&self) -> semantic_vocabulary::MachineId {
        self.entry
    }

    pub const fn installed_interrupts(
        &self,
    ) -> &provider_admission::AdmittedInstalledInterruptCohort {
        &self.installed_interrupts
    }
}
