// Support module for `abstract_lowering::selected_input`: prepares target-bound native scopes, lowers them into `VerifiedNativeArtifactInput`, and attaches private entry RAM, provider coordinates, and shared evidence seals.

use super::ArtifactLoweringError;
use abstract_operations::AbstractOperationPlan;
use psi_scalar_applications::AdmittedScalarApplications;
use psi_target_layouts::TerminalTargetContext;
use std::borrow::Cow;
use terminal_semantics::entry_values::TerminalAccessViewEstablishment;
use verified_optimization_input::{VerifiedPsiOptimizationContext, VerifiedPsiOptimizationInput};

#[derive(Debug, Clone)]
pub struct VerifiedNativeArtifactInput {
    optimization_input: VerifiedPsiOptimizationInput,
    access_view_establishments: Vec<TerminalAccessViewEstablishment>, // Ordered 1:1 with the entry machine's declared `access_view_inputs`.
    private_entry_ram: Vec<psi_entry_memory::CheckedPrivateEntryRamRecipe>, // Validated against the same artifact identity and target layouts as `optimization_input`.
}

pub struct NativeExecutionSelection<'request> {
    // Target and post-terminal optimization knobs.
    pub x86_features: target::X86FeatureSet,
    pub fuse_loops: bool,
    pub hoist_loop_lengths: bool,
    // Checked scope and provider/callback bindings (`scope: None` triggers full-module layout admission).
    pub scope: Option<&'request crate::abstract_lowering::NativeExecutionScope>,
    pub scalar_applications: Option<super::NativeScalarApplications<'request>>,
    pub providers: &'request [crate::abstract_lowering::SelectedProviderAdapter],
    pub plans: &'request build_providers::selections::SelectedProviderPlanFacts,
    pub callbacks:
        &'request [provider_correspondence::callbacks::TerminalCallbackOccurrenceProposal],
    pub entry_call: Option<&'request crate::abstract_lowering::SelectedProgramEntryCall>,
}

impl<'request> NativeExecutionSelection<'request> {
    pub(crate) fn checked(
        scope: &'request crate::abstract_lowering::NativeExecutionScope,
        plans: &'request build_providers::selections::SelectedProviderPlanFacts,
        x86_features: target::X86FeatureSet,
        fuse_loops: bool,
        hoist_loop_lengths: bool,
        scalar_applications: Option<super::NativeScalarApplications<'request>>,
    ) -> Self {
        Self {
            x86_features,
            fuse_loops,
            hoist_loop_lengths,
            scope: Some(scope),
            scalar_applications,
            providers: scope.local_adapters(),
            plans,
            callbacks: scope.callbacks(),
            entry_call: scope.entry_call(),
        }
    }
}

pub(crate) struct NativeScopePreparation<'request> {
    authorization: &'request psi_authorization::AdmittedTerminalArtifact,
    selection: &'request NativeExecutionSelection<'request>,
    profile: target::TargetProfile,
    entry: semantic_vocabulary::MachineId,
    targets: TerminalTargetContext,
    layouts: Cow<'request, psi_target_layouts::AdmittedTargetLayouts>,
    scalar_demand: Cow<'request, [semantic_vocabulary::ScalarApplicationId]>,
}

impl<'request> NativeScopePreparation<'request> {
    pub(crate) fn prepare(
        authorization: &'request psi_authorization::AdmittedTerminalArtifact,
        profile: target::TargetProfile,
        root: terminal_psi::TargetMachineCallable,
        selection: &'request NativeExecutionSelection<'request>,
    ) -> Result<Self, ArtifactLoweringError> {
        let artifact = authorization.artifact();
        let module = artifact.semantic_module();
        let selections = selection.scope.map_or_else(
            || psi_target_layouts::terminal_target_context(artifact.view(), profile.target_name()),
            |scope| scope.reach().target_context().clone(),
        );
        let entry = selections
            .entry(artifact.view().identity(), module, root)
            .map_err(|error| ArtifactLoweringError::TargetContext(error.to_string()))?;
        let (layouts, scalar_demand) = if let Some(scope) = selection.scope {
            scope
                .require_source_input(
                    artifact,
                    entry,
                    profile,
                    selection.plans,
                    selection.providers,
                )
                .map_err(|reason| ArtifactLoweringError::TargetContext(reason.into()))?;
            if scope.entry_call() != selection.entry_call
                || scope.callbacks() != selection.callbacks
            {
                return Err(ArtifactLoweringError::TargetContext(
                    "native preparation changes its checked entry or callback inputs".into(),
                ));
            }
            (
                Cow::Borrowed(scope.reach().layouts()),
                Cow::Borrowed(scope.reach().scalar_application_demand()),
            )
        } else {
            profile
                .admit_address_representation()
                .map_err(ArtifactLoweringError::TargetContext)?;
            let facts = profile.layout_target_facts().ok_or_else(|| {
                ArtifactLoweringError::TargetContext(
                    "selected native target has no representation facts".into(),
                )
            })?;
            let layouts =
                psi_target_layouts::admit_target_layouts(artifact.view(), &selections, &facts)
                    .map_err(|error| ArtifactLoweringError::TargetContext(error.to_string()))?;
            let demand =
                target_bound_program::TargetBoundReach::full_module_scalar_demand(module, &layouts)
                    .map_err(ArtifactLoweringError::TargetContext)?;
            (Cow::Owned(layouts), Cow::Owned(demand))
        };
        Ok(Self {
            authorization,
            selection,
            profile,
            entry,
            targets: selections,
            layouts,
            scalar_demand,
        })
    }

    pub(crate) fn lower(
        self,
        establishments: &[TerminalAccessViewEstablishment],
        scalar_providers: &[crate::abstract_lowering::SelectedProviderAdapter],
        evidence: Option<&terminal_codec::EncodedOperationEvidence>,
    ) -> Result<VerifiedNativeArtifactInput, ArtifactLoweringError> {
        let Self {
            authorization,
            profile,
            entry,
            targets: selections,
            layouts,
            selection,
            scalar_demand,
        } = self;
        let artifact = authorization.artifact();
        let scope = selection.scope;
        let module = artifact.semantic_module();
        let full_machines;
        let machines = match scope {
            Some(scope) => scope.reach().machines(),
            None => {
                full_machines = module
                    .machines
                    .iter()
                    .map(|machine| machine.id)
                    .collect::<Vec<_>>();
                &full_machines
            }
        };
        // Validate the complete bundle (including dormant machines' seals) before
        // sharing the original Arc with the lowered machine scope, avoiding both
        // deep-cloning retained seals here and re-hashing them in Stage 04.
        let scoped_evidence = if let Some(encoded) = evidence {
            if encoded.evidence().module != artifact.view().identity() {
                return Err(ArtifactLoweringError::TargetContext(format!(
                    "native operation evidence: {}",
                    terminal_codec::EvidenceSealValidationError::ModuleIdentityMismatch
                )));
            }
            encoded.validator(module).validate_all().map_err(|error| {
                ArtifactLoweringError::TargetContext(format!("native operation evidence: {error}"))
            })?;
            for &machine in machines {
                if module.machine(machine).is_none() {
                    return Err(ArtifactLoweringError::TargetContext(format!(
                        "native operation evidence: {}",
                        terminal_codec::EvidenceSealValidationError::UnknownSelectedMachine(
                            machine
                        )
                    )));
                }
            }
            Some((
                std::sync::Arc::clone(encoded.evidence()),
                scope.map(|_| machines.to_vec()),
            ))
        } else {
            None
        };
        let scalar_applications = selection
            .scalar_applications
            .as_ref()
            .map(|inputs| {
                inputs.bind(
                    artifact,
                    profile,
                    &selections,
                    &layouts,
                    selection.plans,
                    scalar_providers,
                    &scalar_demand,
                    machines,
                )
            })
            .transpose()
            .map_err(ArtifactLoweringError::TargetContext)?;
        let mut structural_types = module.types.structural_types.clone();
        let geometry = scalar_applications.map_or_else(
            || layouts.resolved_records(),
            |closed| closed.geometry().as_ref(),
        );
        for resolved in geometry {
            // `StructuralTypeId` values are 1-based and usually dense; probe `id - 1` directly before falling back to a linear scan.
            let direct_slot = usize::try_from(resolved.id.get())
                .ok()
                .and_then(|value| value.checked_sub(1));
            let declaration = if let Some(slot) = direct_slot
                && structural_types
                    .get(slot)
                    .is_some_and(|row| row.id == resolved.id)
            {
                &mut structural_types[slot]
            } else {
                structural_types
                    .iter_mut()
                    .find(|row| row.id == resolved.id)
                    .ok_or_else(|| {
                        ArtifactLoweringError::TargetContext(
                            "selected layout lost its executable structural declaration".into(),
                        )
                    })?
            };
            *declaration = resolved.clone();
        }
        let plan = crate::abstract_lowering::operations::lower_selected_module(
            artifact.closed_module(),
            entry,
            structural_types,
            scope.map(crate::abstract_lowering::NativeExecutionScope::reach),
            scalar_applications.map(AdmittedScalarApplications::values),
            Some(&layouts),
            selection.fuse_loops,
            selection.hoist_loop_lengths,
        )
        .map_err(ArtifactLoweringError::Lowering)?;
        let optimization_input = VerifiedPsiOptimizationInput::lowered(
            plan,
            authorization.clone(),
            Some(verified_optimization_input::NativeLoweringSelection {
                target: selections,
                x86_features: selection.x86_features,
                entry_call: selection.entry_call.cloned(),
                scalar_applications: scalar_applications.cloned(),
                scope: scope.cloned().map(std::sync::Arc::new),
                provider_closure: scope.map_or_else(
                    || *selection.plans.identity_digest().as_bytes(),
                    crate::abstract_lowering::NativeExecutionScope::selected_provider_closure,
                ),
            }),
        )
        .map_err(|reason| ArtifactLoweringError::TargetContext(reason.to_owned()))?;
        let access_view_establishments = super::establishment::establish_native_access_view_inputs(
            optimization_input.context().module(),
            optimization_input.plan().entry,
            establishments,
        )?;
        let mut input = VerifiedNativeArtifactInput {
            optimization_input,
            access_view_establishments,
            private_entry_ram: Vec::new(),
        };
        if let Some((evidence, selected_machines)) = scoped_evidence {
            let attach_result = match selected_machines {
                Some(selected_machines) => {
                    input.attach_scoped_shared_evidence(evidence, selected_machines)
                }
                None => input.attach_shared_evidence(evidence),
            };
            attach_result.map_err(|error| {
                ArtifactLoweringError::TargetContext(format!("native operation evidence: {error}"))
            })?;
        }
        Ok(input)
    }
}

impl VerifiedNativeArtifactInput {
    pub fn target_context(&self) -> Option<&TerminalTargetContext> {
        self.optimization_input.target_context()
    }

    pub fn scalar_applications(&self) -> Option<&AdmittedScalarApplications> {
        self.optimization_input.scalar_applications()
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn prepare(
        artifact: &psi_authorization::AdmittedTerminalArtifact,
        profile: target::TargetProfile,
        root: terminal_psi::TargetMachineCallable,
        establishments: &[TerminalAccessViewEstablishment],
        selection: &NativeExecutionSelection<'_>,
    ) -> Result<Self, ArtifactLoweringError> {
        NativeScopePreparation::prepare(artifact, profile, root, selection)?.lower(
            establishments,
            selection.providers,
            None,
        )
    }

    pub fn private_entry_ram(&self) -> &[psi_entry_memory::CheckedPrivateEntryRamRecipe] {
        &self.private_entry_ram
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn prepare_with_private_entry_ram(
        artifact: &psi_authorization::AdmittedTerminalArtifact,
        profile: target::TargetProfile,
        root: terminal_psi::TargetMachineCallable,
        recipes: &[psi_entry_memory::CheckedPrivateEntryRamRecipe],
        selection: &NativeExecutionSelection<'_>,
    ) -> Result<Self, ArtifactLoweringError> {
        NativeScopePreparation::prepare(artifact, profile, root, selection)?
            .lower_with_private_entry_ram(recipes, selection.providers, None)
    }

    pub fn plan(&self) -> &AbstractOperationPlan {
        self.optimization_input.plan()
    }

    pub fn module(&self) -> &terminal_psi::TerminalModule {
        self.optimization_input.context().module()
    }

    pub fn admission_source(&self) -> provider_admission::AdmissionSource<'_> {
        let input = &self.optimization_input;
        provider_admission::AdmissionSource {
            plan: self.plan(),
            closed_module: input.context().closed_module(),
            target_context: input.target_context(),
            program_entry: input.selected_program_entry_call().map(|call| {
                provider_admission::AdmittedProgramEntryCall {
                    boundary: call.boundary(),
                    entry: call.entry(),
                    provider_plan: call.provider_plan(),
                }
            }),
            private_entry_ram: self.private_entry_ram(),
        }
    }
}

impl NativeScopePreparation<'_> {
    pub(crate) fn lower_with_private_entry_ram(
        self,
        recipes: &[psi_entry_memory::CheckedPrivateEntryRamRecipe],
        scalar_providers: &[crate::abstract_lowering::SelectedProviderAdapter],
        evidence: Option<&terminal_codec::EncodedOperationEvidence>,
    ) -> Result<VerifiedNativeArtifactInput, ArtifactLoweringError> {
        if recipes.is_empty() {
            return self.lower(&[], scalar_providers, evidence);
        }
        let artifact = self.authorization.artifact();
        let expected_terminal = artifact.view().identity();
        let expected_layouts = self.layouts.as_ref();
        for recipe in recipes {
            if recipe.terminal() != expected_terminal {
                return Err(ArtifactLoweringError::TargetContext(
                    "private entry RAM recipe belongs to another Terminal artifact".into(),
                ));
            }
            if recipe.layouts() != expected_layouts {
                return Err(ArtifactLoweringError::TargetContext(
                    "private entry RAM recipe belongs to another target or selected geometry"
                        .into(),
                ));
            }
        }
        // Synthesize one minted access-view establishment per RAM recipe so the standard access-view validator checks layout compatibility and non-aliasing uniformly.
        let establishments = recipes
            .iter()
            .enumerate()
            .map(|(index, recipe)| {
                let (identity, _) = psi_entry_memory::private_entry_ram_identity_pair(
                    artifact.view().module(),
                    index,
                )
                .ok_or_else(|| {
                    ArtifactLoweringError::TargetContext(
                        "private entry RAM identity namespace is exhausted".into(),
                    )
                })?;
                Ok(TerminalAccessViewEstablishment {
                    input: recipe.input().clone(),
                    referent: terminal_semantics::entry_values::TerminalStructuralValue::minted(
                        identity,
                        recipe.schema(),
                        Vec::new(),
                    ),
                })
            })
            .collect::<Result<Vec<_>, ArtifactLoweringError>>()?;
        let mut input = self.lower(&establishments, scalar_providers, evidence)?;
        input.private_entry_ram = recipes.to_vec();
        Ok(input)
    }
}

impl VerifiedNativeArtifactInput {
    pub(crate) fn bind_selected_provider_coordinates(
        mut self,
        artifact: &terminal_codec::CanonicalTerminalArtifact,
        selected: &build_providers::selections::SelectedProviderPlanFacts,
    ) -> Result<Self, String> {
        self.context()
            .authorization()
            .require_artifact(artifact)
            .map_err(|error| error.to_string())?;
        self.optimization_input
            .retain_selected_providers(
                selected.external_requirement_applications().to_vec(),
                selected.identities().clone(),
                *selected.identity_digest().as_bytes(),
            )
            .map_err(str::to_owned)?;
        Ok(self)
    }

    pub const fn context(&self) -> &VerifiedPsiOptimizationContext {
        self.optimization_input.context()
    }

    pub(crate) fn seal_native_calls(
        &mut self,
        installation: Option<&provider_admission::AdmittedProviderInstallation>,
    ) -> Result<(), String> {
        self.optimization_input.seal_native_calls(installation)
    }

    pub(crate) fn bind_stack_abi(
        &mut self,
        providers: &provider_admission::AdmittedNativeProviders<'_>,
    ) -> Result<(), &'static str> {
        self.optimization_input.bind_stack_abi(providers)
    }

    pub(crate) fn retain_admitted_native_callbacks(
        &mut self,
        callbacks: provider_admission::AdmittedNativeCallbackCohort,
    ) {
        self.optimization_input
            .retain_admitted_native_callbacks(callbacks);
    }

    pub(crate) fn retain_admitted_installed_interrupts(
        &mut self,
        entries: provider_admission::AdmittedInstalledInterruptCohort,
    ) {
        self.optimization_input
            .retain_admitted_installed_interrupts(entries);
    }

    pub(crate) fn bind_boundary_calls(
        &mut self,
        coverage: Option<&boundary_applications::TerminalBoundaryApplicationCoverage>,
        selection: &build_providers::selections::SelectedProviderPlanFacts,
        providers: &provider_admission::AdmittedNativeProviders<'_>,
    ) -> Result<(), &'static str> {
        self.optimization_input
            .bind_boundary_calls(selection, providers, coverage)
    }

    pub fn retain_program_entry(
        &mut self,
        entry: &target_bound_program::entry_settlement::ValidatedNativeProgramEntrySettlement,
    ) -> Result<(), &'static str> {
        self.optimization_input.retain_program_entry(entry)
    }

    pub const fn optimization_input(&self) -> &VerifiedPsiOptimizationInput {
        &self.optimization_input
    }

    /// Retains a shared validated seal bundle for this exact authorized module
    /// without cloning individual seals.
    pub fn attach_shared_evidence(
        &mut self,
        evidence: std::sync::Arc<terminal_codec::EvidenceSeals>,
    ) -> Result<(), &'static str> {
        if self.optimization_input.plan().psi != evidence.module {
            return Err("the evidence seals name a different module than the one lowered");
        }
        self.optimization_input
            .retain_shared_evidence_seals(evidence);
        Ok(())
    }

    pub(crate) fn attach_scoped_shared_evidence(
        &mut self,
        evidence: std::sync::Arc<terminal_codec::EvidenceSeals>,
        machines: Vec<semantic_vocabulary::MachineId>,
    ) -> Result<(), &'static str> {
        if self.optimization_input.plan().psi != evidence.module {
            return Err("the evidence seals name a different module than the one lowered");
        }
        self.optimization_input
            .retain_scoped_shared_evidence_seals(evidence, machines);
        Ok(())
    }

    pub fn access_view_establishments(&self) -> &[TerminalAccessViewEstablishment] {
        &self.access_view_establishments
    }

    pub fn into_optimization_input(self) -> VerifiedPsiOptimizationInput {
        self.optimization_input
    }
}

#[cfg(test)]
fn authorize_test_artifact(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
) -> psi_authorization::AdmittedTerminalArtifact {
    let producer = psi_authorization::HostProducerTrust::accept("controlled native fixture");
    psi_authorization::authorize_terminal_artifact(
        std::sync::Arc::new(artifact.clone()),
        Some(&producer),
    )
    .unwrap()
    .into()
}

#[cfg(test)]
mod private_entry_target_tests;

#[cfg(test)]
mod scope_tests;
