// `TerminalProgram` admission, runtime-supply selection, execution preparation, and progress verification.

use super::*;

/// External code requires host authorization; only its producer may reuse
/// locally produced code without it.
fn require_produced(
    code: terminal_codec::TerminalExecutionView<'_>,
) -> Result<(), psi_authorization::ArtifactTrustError> {
    if code.closed_module().requires_host_trust() {
        return Err(psi_authorization::ArtifactTrustError::ProducerTrustRequired);
    }
    Ok(())
}

impl<'artifact> TerminalProgram<'artifact> {
    pub fn module(&self) -> &TerminalModule {
        &self.program.catalogs
    }

    pub fn closed_module(
        &self,
    ) -> Result<&terminal_codec::ClosedTerminalModule, TerminalInterpretError> {
        self.program.catalogs.closed_module()
    }

    pub fn closed_types(
        &self,
    ) -> Result<&terminal_codec::ClosedTypeCatalog, TerminalInterpretError> {
        self.program.catalogs.closed_types()
    }

    pub fn entry(&self) -> Result<TerminalProgramEntry<'_>, TerminalInterpretError> {
        self.describe_entry(self.program.resolve_entry(None)?)
    }

    pub fn entry_installed(
        &self,
        installation: &crate::boundary::effects::TerminalRuntimeSupplies,
    ) -> Result<TerminalProgramEntry<'_>, TerminalInterpretError> {
        self.program.validate_layout_selection(Some(installation))?;
        self.describe_entry(self.program.resolve_entry(Some(installation))?)
    }

    fn describe_entry(
        &self,
        entry: MachineId,
    ) -> Result<TerminalProgramEntry<'_>, TerminalInterpretError> {
        let machine = self
            .program
            .machines()
            .get(&entry)
            .ok_or(TerminalInterpretError::VerifiedEntryMachineMissing)?;
        Ok(TerminalProgramEntry {
            machine: entry,
            scalar_parameters: &machine.parameters,
            structural_parameters: &machine.structural_parameters,
            access_view_inputs: &self.program.catalogs.access.access_view_inputs,
            result: &machine.result,
            requires: &machine.contract.requires,
            membership_requires: &machine.contract.membership_requires,
        })
    }

    pub fn structural_type(
        &self,
        identity: StructuralTypeId,
    ) -> Option<&StructuralTypeDeclaration> {
        self.program.structural_types().get(&identity)
    }

    pub fn execution_requirements(
        &self,
        installation: Option<&crate::boundary::effects::TerminalRuntimeSupplies>,
    ) -> Result<crate::engine::capabilities::TerminalExecutionRequirements, TerminalInterpretError>
    {
        self.program.validate_layout_selection(installation)?;
        crate::engine::capabilities::check(&self.program, installation)
    }

    /// Reports checked call paths to each import alongside the entry's
    /// execution requirements.
    pub fn execution_requirements_with_import_paths(
        &self,
        installation: Option<&crate::boundary::effects::TerminalRuntimeSupplies>,
    ) -> Result<
        (
            crate::engine::capabilities::TerminalExecutionRequirements,
            crate::engine::capabilities::TerminalImportPaths,
        ),
        TerminalInterpretError,
    > {
        self.program.validate_layout_selection(installation)?;
        let mut paths = crate::engine::capabilities::TerminalImportPaths::default();
        let requirements = crate::engine::capabilities::check_with_import_paths(
            &self.program,
            installation,
            &[],
            None,
            None,
            Some(&mut paths),
        )?;
        Ok((requirements, paths))
    }

    /// Builds this program's callable projection once for `providers` so
    /// multiple checks and instances can reuse it. Consumers reject a
    /// projection built for a different program or provider set.
    pub fn callable_analysis(
        &self,
        providers: Option<&psi_provider_selections::AdmittedProviderSelections>,
    ) -> crate::engine::capabilities::TerminalCallableAnalysis<'_, 'artifact> {
        let installation = providers.map(crate::boundary::effects::TerminalRuntimeSupplies::from);
        crate::engine::capabilities::TerminalCallableAnalysis::new(self, installation.as_ref())
    }

    /// Builds this program's callable projection once for an already-admitted
    /// installation so repeated checks and instantiations share one
    /// `ModuleAnalyses` projection instead of rebuilding it per call.
    pub fn callable_analysis_for_installation(
        &self,
        installation: Option<&crate::boundary::effects::TerminalRuntimeSupplies>,
    ) -> crate::engine::capabilities::TerminalCallableAnalysis<'_, 'artifact> {
        crate::engine::capabilities::TerminalCallableAnalysis::new(self, installation)
    }

    /// Reuses an existing [`terminal_semantics::ModuleAnalyses`] for this
    /// program's module while binding the installation's provider bodies.
    pub fn callable_analysis_with_shared<'program, 'm>(
        &'program self,
        analyses: &'program terminal_semantics::ModuleAnalyses<'m>,
        providers: Option<&psi_provider_selections::AdmittedProviderSelections>,
    ) -> crate::engine::capabilities::TerminalCallableAnalysis<'program, 'artifact> {
        let installation = providers.map(crate::boundary::effects::TerminalRuntimeSupplies::from);
        crate::engine::capabilities::TerminalCallableAnalysis::with_shared_analyses(
            self,
            analyses,
            installation.as_ref(),
        )
    }

    /// Returns a `TerminalProgram` bound to `installation`'s admitted target
    /// layouts and `scalars`'s geometry so repeated instantiations across
    /// entries share its lazily prepared VM bytecode, package sites,
    /// memberships, primitive stores, and claim roster.
    pub fn with_execution_context(
        &self,
        installation: Option<&crate::boundary::effects::TerminalRuntimeSupplies>,
        scalars: Option<&psi_scalar_applications::AdmittedScalarApplications>,
    ) -> Self {
        Self {
            program: self.execution_program(installation, scalars),
        }
    }

    /// Runs [`Self::execution_requirements`] using a projection from
    /// [`Self::callable_analysis`].
    pub fn execution_requirements_with_callable_analysis(
        &self,
        installation: Option<&crate::boundary::effects::TerminalRuntimeSupplies>,
        analysis: &crate::engine::capabilities::TerminalCallableAnalysis<'_, '_>,
    ) -> Result<crate::engine::capabilities::TerminalExecutionRequirements, TerminalInterpretError>
    {
        self.program.validate_layout_selection(installation)?;
        crate::engine::capabilities::check_with_private_entry_ram(
            &self.program,
            installation,
            &[],
            None,
            Some(analysis),
        )
    }

    /// Runs [`Self::execution_requirements_with_private_entry_ram`] while
    /// reusing a shared [`TerminalCallableAnalysis`] and `self`'s bound
    /// execution context when its target layouts and scalar geometry match.
    pub fn execution_requirements_with_private_entry_ram_and_callable_analysis(
        &self,
        installation: Option<&crate::boundary::effects::TerminalRuntimeSupplies>,
        recipes: &[psi_entry_memory::CheckedPrivateEntryRamRecipe],
        scalars: Option<&psi_scalar_applications::AdmittedScalarApplications>,
        analysis: &crate::engine::capabilities::TerminalCallableAnalysis<'_, '_>,
    ) -> Result<crate::engine::capabilities::TerminalExecutionRequirements, TerminalInterpretError>
    {
        self.program.validate_layout_selection(installation)?;
        crate::engine::capabilities::check_with_private_entry_ram(
            &self.execution_program(installation, scalars),
            installation,
            recipes,
            scalars.map(|admission| admission.primary()),
            Some(analysis),
        )
    }

    #[cfg(test)]
    pub fn execution_requirements_with_private_entry_ram(
        &self,
        installation: Option<&crate::boundary::effects::TerminalRuntimeSupplies>,
        recipes: &[psi_entry_memory::CheckedPrivateEntryRamRecipe],
    ) -> Result<crate::engine::capabilities::TerminalExecutionRequirements, TerminalInterpretError>
    {
        self.program.validate_layout_selection(installation)?;
        crate::engine::capabilities::check_with_private_entry_ram(
            &self.execution_program(installation, None),
            installation,
            recipes,
            None,
            None,
        )
    }

    /// Admits an artifact authorized by the host. The authorization binds host
    /// producer trust to this exact artifact; raw bytes, digests, or copied
    /// producer names cannot forge it.
    pub fn admit(artifact: &'artifact psi_authorization::AuthorizedTerminalArtifact) -> Self {
        let view = terminal_codec::TerminalExecutionView::from(artifact.artifact().view());
        Self::from_admitted(AdmittedTerminalProgram::new(
            view.custody_identity(),
            std::sync::Arc::new(ProgramStorage::Borrowed(view)),
            None,
            None,
        ))
    }

    /// Admits an artifact without producer trust for contained execution.
    /// Instances require an invocation account, accept only contained adapters,
    /// and forbid component bindings. Native lowering rejects this mode.
    pub fn admit_contained(
        artifact: &'artifact psi_authorization::ContainedTerminalArtifact,
    ) -> Self {
        let view = terminal_codec::TerminalExecutionView::from(artifact.artifact().view());
        Self::from_admitted(AdmittedTerminalProgram::new(
            view.custody_identity(),
            std::sync::Arc::new(ProgramStorage::Borrowed(view)),
            None,
            None,
        ))
    }

    /// Returns true if this program runs without producer trust.
    pub fn is_contained(&self) -> bool {
        self.closed_module()
            .is_ok_and(terminal_codec::ClosedTerminalModule::admitted_for_contained_interpretation)
    }

    /// Like [`Self::admit`], retaining the code past the borrowed authorization.
    pub fn retain_authorized(
        artifact: &psi_authorization::AuthorizedTerminalArtifact,
    ) -> TerminalProgram<'static> {
        let code = artifact.artifact().retain_code();
        TerminalProgram::from_admitted(AdmittedTerminalProgram::new(
            code.view().custody_identity(),
            std::sync::Arc::new(ProgramStorage::Retained(code)),
            None,
            None,
        ))
    }

    /// Reuses code produced in this process (e.g., from a compiler stage).
    /// Rejects code decoded from bytes; use [`Self::admit`] with host
    /// authorization instead.
    pub fn borrow(
        artifact: impl Into<terminal_codec::TerminalExecutionView<'artifact>>,
    ) -> Result<Self, psi_authorization::ArtifactTrustError> {
        let artifact = artifact.into();
        require_produced(artifact)?;
        Ok(Self::from_admitted(AdmittedTerminalProgram::new(
            artifact.custody_identity(),
            std::sync::Arc::new(ProgramStorage::Borrowed(artifact)),
            None,
            None,
        )))
    }

    /// Like [`Self::borrow`], also accepting code admitted for contained
    /// interpretation (`psi_authorization::admit_contained_interpretation`).
    /// Contained programs keep containment rules ([`Self::is_contained`]) so
    /// compile-time evaluation of their policies and scalar conditions stays
    /// contained too.
    pub fn borrow_admitted(
        artifact: impl Into<terminal_codec::TerminalExecutionView<'artifact>>,
    ) -> Result<Self, psi_authorization::ArtifactTrustError> {
        let artifact = artifact.into();
        if !artifact
            .closed_module()
            .admitted_for_contained_interpretation()
        {
            require_produced(artifact)?;
        }
        Ok(Self::from_admitted(AdmittedTerminalProgram::new(
            artifact.custody_identity(),
            std::sync::Arc::new(ProgramStorage::Borrowed(artifact)),
            None,
            None,
        )))
    }

    /// Like [`Self::borrow`], for retained code that outlives its producer's view.
    pub fn retain(
        code: terminal_codec::RetainedTerminalCode,
    ) -> Result<Self, psi_authorization::ArtifactTrustError> {
        require_produced(code.view())?;
        Ok(Self::from_admitted(AdmittedTerminalProgram::new(
            code.view().custody_identity(),
            std::sync::Arc::new(ProgramStorage::Retained(code)),
            None,
            None,
        )))
    }

    pub fn terminal_psi(&self) -> TerminalPsiIdentity {
        self.program.identity.semantic()
    }

    pub fn execution_identity(&self) -> &terminal_codec::TerminalExecutionIdentity {
        &self.program.identity
    }

    pub fn admit_runtime_supplies(
        &self,
        request: crate::boundary::effects::TerminalRuntimeSupplyRequest<'_>,
    ) -> Result<crate::boundary::effects::TerminalRuntimeSupplies, TerminalInterpretError> {
        if request
            .installation
            .is_some_and(|installation| installation.execution_identity() != &self.program.identity)
        {
            return Err(TerminalInterpretError::ProviderInstallationIdentityMismatch);
        }
        if request
            .target_machines
            .is_some_and(|selected| selected.terminal_psi() != self.program.identity.semantic())
        {
            return Err(TerminalInterpretError::TargetContextIdentityMismatch);
        }
        if request.x86_flags.is_some()
            && !request.target_machines.is_some_and(|selected| {
                terminal_psi::RegisterTargetApplicability::X86_64
                    .accepts_target_name(selected.target())
            })
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "x86 flags environment requires an admitted x86 target",
            ));
        }
        if request.memory_ordering.is_some_and(|model| {
            !request
                .target_machines
                .is_some_and(|selected| model.accepts_target(selected.target()))
        }) {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "memory-ordering environment requires its admitted matching target",
            ));
        }
        if let Some(layouts) = request.native_code_layouts {
            let Some(target) = request.target_machines else {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "native layout inspection requires its admitted target",
                ));
            };
            if !layouts.accepts(self.program.identity.clone(), target.target())
                || layouts
                    .layouts()
                    .iter()
                    .any(|layout| self.program.catalogs.machine(layout.machine).is_none())
            {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "native layout inspection names another program, target or machine",
                ));
            }
        }
        let mut installation = request
            .installation
            .map(TerminalRuntimeSupplies::from)
            .unwrap_or_else(|| TerminalRuntimeSupplies {
                provider_selections: None,
                x86_flags: None,
                memory_ordering: None,
                processor_state: None,
                require_all_exit_sites: false,
                code_identity: self.program.identity.clone(),
                entry: None,
                supplies: crate::SortedIdMap::new(),
                folded_constant_target: None,
                target_machines: None,
                target_layouts: None,
                native_code_layouts: None,
            });
        if let Some(layouts) = request.native_code_layouts {
            installation.native_code_layouts = Some(std::sync::Arc::new(layouts.clone()));
        }
        installation.memory_ordering = request.memory_ordering;
        installation.x86_flags = request.x86_flags;
        installation.target_machines = request.target_machines.cloned();
        installation.entry = request.entry;
        installation.target_layouts = request.target_layouts.cloned().map(std::sync::Arc::new);
        self.program
            .validate_layout_selection(Some(&installation))?;
        self.program.resolve_entry(Some(&installation))?;
        for &boundary in request.host_imports {
            self.select_external_supply(
                &mut installation,
                boundary,
                AdmittedBoundarySupply::HostImport,
            )?;
        }
        for &boundary in request.external_completions {
            self.select_external_supply(
                &mut installation,
                boundary,
                AdmittedBoundarySupply::ExternalCompletion,
            )?;
        }
        Ok(installation)
    }

    /// Clones an already-admitted `TerminalRuntimeSupplies` for another entry
    /// machine on the same program, preserving shared `Arc` layouts while
    /// validating that `entry` resolves on this program.
    pub fn supplies_for_entry(
        &self,
        base: &crate::boundary::effects::TerminalRuntimeSupplies,
        entry: MachineId,
    ) -> Result<crate::boundary::effects::TerminalRuntimeSupplies, TerminalInterpretError> {
        if base.code_identity != self.program.identity {
            return Err(TerminalInterpretError::ProviderInstallationIdentityMismatch);
        }
        let mut installation = base.clone();
        installation.entry = Some(terminal_psi::TargetMachineCallable::Machine(entry));
        self.program.resolve_entry(Some(&installation))?;
        Ok(installation)
    }

    pub fn defer_component(
        &self,
        mut installation: TerminalRuntimeSupplies,
        boundary: BoundaryMachineId,
    ) -> Result<TerminalRuntimeSupplies, TerminalInterpretError> {
        if installation.code_identity != self.program.identity {
            return Err(TerminalInterpretError::ProviderInstallationIdentityMismatch);
        }
        self.select_external_supply(
            &mut installation,
            boundary,
            AdmittedBoundarySupply::DeferredComponent,
        )?;
        Ok(installation)
    }

    fn select_external_supply(
        &self,
        installation: &mut TerminalRuntimeSupplies,
        boundary: BoundaryMachineId,
        supply: AdmittedBoundarySupply,
    ) -> Result<(), TerminalInterpretError> {
        let rejected =
            |reason| TerminalInterpretError::RuntimeSupplySelectionRejected { boundary, reason };
        let declaration = self
            .program
            .boundary_machines()
            .get(&boundary)
            .ok_or_else(|| rejected("external supply names no declared boundary"))?;
        if declaration.role != terminal_psi::BoundaryDeclarationRole::Callable {
            return Err(rejected(
                "external supply names contract evidence rather than a callable",
            ));
        }
        let execution = declaration
            .declaration
            .as_ref()
            .map(|callable| callable.execution);
        // Numeric primitives stay compiler-owned, though their scalar adapters
        // execute via a host-import slot. Components and providers cannot replace them.
        if execution.is_some_and(|execution| execution.compiler_owned())
            && !(execution == Some(terminal_psi::CheckedBoundaryExecution::NumericPrimitive)
                && supply == AdmittedBoundarySupply::HostImport)
        {
            return Err(rejected(
                "compiler primitive cannot be replaced by an external supply",
            ));
        }
        if supply == AdmittedBoundarySupply::ExternalCompletion {
            if !matches!(
                declaration.completion,
                terminal_psi::BoundaryCompletion::External(_)
            ) {
                return Err(rejected(
                    "selected external completion requires a declared external outcome",
                ));
            }
        } else if declaration.completion != terminal_psi::BoundaryCompletion::NormalReturn {
            return Err(rejected(
                "external completion requires separate domain admission",
            ));
        }
        if installation.supplies.contains_key(&boundary) {
            return Err(rejected(
                "external supply duplicates or competes with a selected supply",
            ));
        }
        installation.supplies.insert(boundary, supply);
        Ok(())
    }

    pub fn imports(&self) -> impl Iterator<Item = &BoundaryMachineDeclaration> {
        self.program
            .boundary_machines()
            .values()
            .filter(move |declaration| {
                declaration.role == terminal_psi::BoundaryDeclarationRole::Callable
                    && !interpreter_owns_boundary_execution(declaration)
                    && !self.program.has_provider(&declaration.id)
            })
    }

    pub fn import(&self, slot: BoundaryMachineId) -> Option<&BoundaryMachineDeclaration> {
        self.program.import_declaration(slot)
    }

    pub fn executes_boundary_internally(&self, slot: BoundaryMachineId) -> bool {
        self.program
            .boundary_machines()
            .get(&slot)
            .is_some_and(interpreter_owns_boundary_execution)
    }

    pub fn external_completion_requirement(
        &self,
        slot: BoundaryMachineId,
    ) -> Option<&BoundaryMachineDeclaration> {
        self.program
            .boundary_machines()
            .get(&slot)
            .filter(|declaration| {
                declaration.role == terminal_psi::BoundaryDeclarationRole::Callable
                    && matches!(
                        declaration.completion,
                        terminal_psi::BoundaryCompletion::External(_)
                    )
            })
    }

    pub fn instantiate<'host>(
        &self,
        request: TerminalInstantiation<'_>,
    ) -> Result<TerminalInstance<'host, 'artifact>, TerminalArtifactInterpretError> {
        let (execution, requirements) = self.prepare_execution(request, None)?;
        Ok(TerminalInstance::new(
            self.clone(),
            execution,
            requirements.imports,
        ))
    }

    /// Runs [`Self::instantiate`] using a projection from
    /// [`Self::callable_analysis`].
    pub fn instantiate_with_callable_analysis<'host>(
        &self,
        request: TerminalInstantiation<'_>,
        analysis: &crate::engine::capabilities::TerminalCallableAnalysis<'_, '_>,
    ) -> Result<TerminalInstance<'host, 'artifact>, TerminalArtifactInterpretError> {
        let (execution, requirements) = self.prepare_execution(request, Some(analysis))?;
        Ok(TerminalInstance::new(
            self.clone(),
            execution,
            requirements.imports,
        ))
    }

    /// Instantiates the compiler evaluation admitted for this artifact and target.
    pub fn instantiate_compiler_evaluation<'host>(
        &self,
        mut request: TerminalInstantiation<'_>,
        admitted: &build_model::admission::AdmittedCompilerEvaluation,
        issued_layout: Option<(&layout_plans::LayoutTargetFacts, &[usize])>,
        calls: &[crate::TerminalCallObservation],
    ) -> Result<TerminalInstance<'host, 'artifact>, TerminalArtifactInterpretError> {
        let refusal = || {
            TerminalArtifactInterpretError::Execution(
                TerminalInterpretError::UnsupportedSemanticVariant(
                    "compiler invocation requires its admitted artifact, entry, installation and target",
                ),
            )
        };
        let installation = request.installation.ok_or_else(refusal)?;
        let view = match self.program.catalogs.as_ref() {
            ProgramStorage::Borrowed(view) => *view,
            ProgramStorage::Retained(code) => code.view(),
            #[cfg(test)]
            ProgramStorage::Fixture(_) => return Err(refusal()),
        };
        installation
            .require_compiler_evaluation(view, admitted, request.scalar_admission)
            .map_err(|_| refusal())?;
        let issued = if let Some((facts, indices)) = issued_layout {
            if admitted.target() != Some(facts.profile.as_ref())
                || indices.is_empty()
                || installation
                    .target_layouts
                    .as_ref()
                    .is_some_and(|layouts| layouts.target_facts() != facts)
            {
                return Err(refusal());
            }
            let module = self.module();
            let entry = self.entry_installed(installation).map_err(|_| refusal())?;
            let mut arguments = Vec::with_capacity(indices.len());
            for &position in indices {
                let parameter = entry
                    .structural_parameters
                    .get(position)
                    .ok_or_else(refusal)?;
                let input = request
                    .structural_inputs
                    .arguments
                    .get(position)
                    .ok_or_else(refusal)?;
                let declaration = module
                    .structural_type(parameter.structural_type)
                    .ok_or_else(refusal)?;
                if parameter.access != terminal_psi::StructuralAccess::Owned
                    || declaration.shape != terminal_psi::StructuralTypeShape::Opaque
                    || module.identities.text(declaration.declaration_identity)
                        != Some("toolchain::LayoutTarget")
                    || input.structural_type != parameter.structural_type
                    || arguments.contains(input)
                {
                    return Err(refusal());
                }
                arguments.push(input.clone());
            }
            Some(Box::new(crate::layout_target::IssuedLayoutTarget {
                facts: facts.clone(),
                arguments,
            }))
        } else {
            None
        };
        request.float_evaluation = crate::float_result_policy::FloatEvaluation::CompileTime;
        let mut instance = self.instantiate(request)?;
        instance
            .install_compiler_observations(issued, calls)
            .map_err(TerminalArtifactInterpretError::Execution)?;
        Ok(instance)
    }

    pub(crate) fn from_admitted(program: AdmittedTerminalProgram<'artifact>) -> Self {
        Self {
            program: std::sync::Arc::new(program),
        }
    }

    // Compile-time review can admit a calling policy or a local Build
    // with its installed dependency waits. Neither decision transfers to
    // runtime execution or a different entry.
    pub(in crate::embedding) fn check_synchronization_rows(
        &self,
        entry: MachineId,
    ) -> Result<(), TerminalInterpretError> {
        self.check_synchronization_rows_with(
            entry,
            crate::float_result_policy::FloatEvaluation::Runtime,
            |_| false,
        )
    }

    fn check_synchronization_rows_with(
        &self,
        entry: MachineId,
        float_evaluation: crate::float_result_policy::FloatEvaluation,
        installed_wait: impl Fn(&terminal_codec::BuildTransfer) -> bool,
    ) -> Result<(), TerminalInterpretError> {
        let root = Some(terminal_psi::TargetMachineCallable::Machine(entry));
        let unreviewed = match float_evaluation {
            crate::float_result_policy::FloatEvaluation::CompileTime => {
                let closed = self.closed_module().ok();
                if closed.is_some_and(|program| {
                    program.admits_package_policy(entry)
                        || program.admits_build_waits(entry, installed_wait)
                        || program.admits_published_policy(entry)
                }) {
                    None
                } else {
                    closed
                        .map(|program| program.first_unreviewed_publication_row(root))
                        .unwrap_or_else(|| {
                            terminal_codec::first_unreviewed_publication_row(self.module(), root)
                        })
                }
            }
            crate::float_result_policy::FloatEvaluation::Runtime => {
                terminal_codec::first_unreviewed_row(self.module(), root)
            }
        };
        if unreviewed.is_some() {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "unreviewed synchronization in executable Psi",
            ));
        }
        Ok(())
    }

    pub(in crate::embedding) fn invocation_progress_failure<'a>(
        &self,
        execution: &crate::engine::execution::TerminalExecution<'_>,
        entry: semantic_vocabulary::MachineId,
        scope: psi_provider_selections::ProgressScope,
        components: impl IntoIterator<Item = &'a psi_provider_selections::AdmittedComponentProvider>,
        serves_wait: impl Fn(&terminal_codec::BuildTransfer) -> bool,
    ) -> Result<Option<psi_provider_selections::PrivateWaitFailure>, crate::TerminalInterpretError>
    {
        use crate::engine::execution::SuspendedCallResult;
        use psi_provider_selections::{PausedCall, ProgressStart};
        let mut calls = Vec::new();
        let start = if let Some(pending) = execution
            .awaiting_effect
            .as_ref()
            .filter(|p| p.park.is_some())
        {
            let site = pending.site()?;
            let unknown = || psi_provider_selections::PrivateWaitFailure {
                machine: site.machine,
                operation: site.operation,
                cause: terminal_semantics::synchronization::ProgressFailure::UnprovedContinuation,
            };
            let module = self.module();
            if site.program != *self.execution_identity()
                || site.machine != execution.current_machine
                || site.block != execution.current
                || execution.boundary_supplies.get(&site.boundary)
                    != Some(&crate::boundary::effects::AdmittedBoundarySupply::HostImport)
                || module
                    .machine(site.machine)
                    .and_then(|m| m.block(&site.block))
                    .and_then(|b| b.operations.get(execution.next_operation))
                    .map(|op| op.id)
                    != Some(site.operation)
            {
                return Ok(Some(unknown()));
            }
            let callers = execution.call_stack.callers();
            calls.reserve(callers.size_hint().0);
            for caller in callers {
                let call = caller.next_operation.checked_sub(1).and_then(|index| {
                    module
                        .machine(caller.current_machine)?
                        .block(&caller.current)?
                        .operations
                        .get(index)
                });
                let Some(call) = call else {
                    return Ok(Some(unknown()));
                };
                let matches_destination = match (&caller.result, &call.result) {
                    (SuspendedCallResult::Unit, terminal_psi::OperationResult::Unit) => true,
                    (
                        SuspendedCallResult::Scalar(id),
                        terminal_psi::OperationResult::Scalar(result),
                    ) => *id == result.id,
                    (
                        SuspendedCallResult::Structural { result, .. },
                        terminal_psi::OperationResult::Structural(expected),
                    ) => result == expected.as_ref(),
                    _ => false,
                };
                if !matches_destination {
                    return Ok(Some(unknown()));
                }
                calls.push(PausedCall {
                    machine: caller.current_machine,
                    block: caller.current,
                    operation: call.id,
                });
            }
            // Reverse because `call_stack.callers()` yields innermost-first,
            // while `ProgressStart::Readiness` expects entry-to-parked order.
            calls.reverse();
            let parked = PausedCall {
                machine: site.machine,
                block: site.block,
                operation: site.operation,
            };
            ProgressStart::Readiness {
                entry,
                callers: &calls,
                parked,
                boundary: site.boundary,
            }
        } else {
            ProgressStart::Entry(entry)
        };
        let failure = psi_provider_selections::invocation_progress_failure(
            self.program.catalogs.execution_view()?,
            start,
            scope,
            components,
            |slot| match execution.boundary_supplies.get(&slot) {
                Some(crate::boundary::effects::AdmittedBoundarySupply::CheckedProvider(
                    machine,
                )) => Some(*machine),
                _ => None,
            },
        );
        if failure.is_none() {
            self.check_synchronization_rows_with(entry, execution.float_evaluation, |site| {
                execution.boundary_supplies.get(&site.site().boundary)
                    == Some(&AdmittedBoundarySupply::HostImport)
                    && serves_wait(site)
            })?;
        }
        Ok(failure)
    }

    pub(crate) fn start_execution(
        &self,
        scalar_arguments: &[TerminalScalarValue],
        structural_inputs: TerminalStructuralInputs<'_>,
        installation: Option<&crate::boundary::effects::TerminalRuntimeSupplies>,
    ) -> Result<
        crate::engine::execution::TerminalExecution<'artifact>,
        TerminalArtifactInterpretError,
    > {
        let (execution, requirements) = self.prepare_execution(
            TerminalInstantiation {
                float_evaluation: Default::default(),
                scalar_arguments,
                structural_inputs,
                installation,
                account: None,
                entry_results: None,
                scalar_application: None,
                scalar_admission: None,
            },
            None,
        )?;
        if let Some(failure) = self
            .invocation_progress_failure(
                &execution,
                execution.current_machine,
                psi_provider_selections::ProgressScope::Executable,
                [],
                |_| false,
            )
            .map_err(TerminalArtifactInterpretError::Execution)?
        {
            return Err(TerminalArtifactInterpretError::Synchronization(failure));
        }
        // Raw resume accepts a new handler every quantum. It cannot retain
        // an admitted adapter or an isolated completion domain. Only a
        // bound instance can discharge those obligations.
        if !requirements.imports.is_empty() || !requirements.external_completions.is_empty() {
            return Err(TerminalArtifactInterpretError::Execution(
                TerminalInterpretError::UnsupportedSemanticVariant(
                    "executable Psi with external effects requires a bound instance",
                ),
            ));
        }
        Ok(execution)
    }

    // Share `self.program` (and its lazily compiled VM bytecode and OnceLock
    // caches) whenever the requested target layouts and scalar geometry match.
    pub(super) fn execution_program(
        &self,
        installation: Option<&crate::boundary::effects::TerminalRuntimeSupplies>,
        scalars: Option<&psi_scalar_applications::AdmittedScalarApplications>,
    ) -> std::sync::Arc<AdmittedTerminalProgram<'artifact>> {
        let layouts = installation.and_then(|supplies| supplies.target_layouts.as_ref());
        let geometry = scalars.map(|scalars| scalars.geometry());
        let layouts_match = match (&self.program.target_layouts, layouts) {
            (None, None) => true,
            (Some(existing), Some(requested)) => {
                std::sync::Arc::ptr_eq(existing, requested) || existing == requested
            }
            _ => false,
        };
        let geometry_match = match (&self.program.scalar_geometry, geometry) {
            (None, None) => true,
            (Some(existing), Some(requested)) => {
                std::sync::Arc::ptr_eq(existing, requested) || existing == requested
            }
            _ => false,
        };
        if layouts_match && geometry_match {
            return std::sync::Arc::clone(&self.program);
        }
        std::sync::Arc::new(self.program.with_context(
            layouts.map(std::sync::Arc::clone),
            geometry.map(std::sync::Arc::clone),
        ))
    }

    fn prepare_execution(
        &self,
        request: TerminalInstantiation<'_>,
        analysis: Option<&crate::engine::capabilities::TerminalCallableAnalysis<'_, '_>>,
    ) -> Result<
        (
            crate::engine::execution::TerminalExecution<'artifact>,
            crate::engine::capabilities::TerminalExecutionRequirements,
        ),
        TerminalArtifactInterpretError,
    > {
        let TerminalInstantiation {
            float_evaluation,
            scalar_arguments,
            structural_inputs,
            installation,
            account,
            entry_results,
            scalar_application,
            scalar_admission,
        } = request;
        if account.is_none() && self.is_contained() {
            return Err(TerminalArtifactInterpretError::Execution(
                TerminalInterpretError::UnsupportedSemanticVariant(
                    "contained execution requires an invocation account for its storage",
                ),
            ));
        }
        let scalar_values = match (scalar_application, scalar_admission) {
            (Some(_), Some(_)) => {
                return Err(TerminalArtifactInterpretError::Execution(
                    TerminalInterpretError::ScalarApplicationEvaluation(
                        "execution cannot mix provisional and completed scalar inputs".into(),
                    ),
                ));
            }
            (Some(request), None) => Some(
                self.scalar_application_inputs(request, installation)
                    .map_err(TerminalArtifactInterpretError::Execution)?,
            ),
            (None, Some(admission)) => Some(
                self.admitted_scalar_inputs(admission, installation)
                    .map_err(TerminalArtifactInterpretError::Execution)?,
            ),
            (None, None) => None,
        };
        if scalar_values.is_none()
            && !self
                .program
                .catalogs
                .scalars
                .scalar_applications
                .conditions
                .is_empty()
        {
            return Err(TerminalArtifactInterpretError::Execution(
                TerminalInterpretError::ScalarApplicationEvaluation(
                    "ordinary execution requires admission of retained scalar conditions".into(),
                ),
            ));
        }
        if let Some(account) = account
            && !matches!(
                account.measurement(),
                build_model::contracts::EvaluationMeasurementIdentity::TerminalPsi { .. }
            )
        {
            return Err(TerminalArtifactInterpretError::Execution(TerminalInterpretError::Storage(
            build_model::contracts::EvaluationAccountingError::UnsupportedMeasurementIdentity,
        )));
        }
        self.program
            .validate_layout_selection(installation)
            .map_err(TerminalArtifactInterpretError::Execution)?;
        let program = self.execution_program(installation, scalar_admission);
        let requirements = crate::engine::capabilities::check_with_private_entry_ram(
            &program,
            installation,
            structural_inputs.private_entry_ram,
            scalar_admission.map(|admission| admission.primary()),
            analysis,
        )
        .map_err(TerminalArtifactInterpretError::Execution)?;
        for application in &requirements.scalar_applications {
            if scalar_values
                .as_ref()
                .and_then(|values| values.value(*application))
                .is_none()
            {
                return Err(TerminalArtifactInterpretError::Execution(
                    TerminalInterpretError::ScalarApplicationEvaluation(
                        format!(
                            "execution requires unevaluated scalar application {}",
                            application.get(),
                        )
                        .into(),
                    ),
                ));
            }
        }
        if scalar_application.is_none() {
            for application in &requirements.scalar_entry_conditions {
                if scalar_values
                    .as_ref()
                    .and_then(|values| values.value(*application))
                    .is_none()
                {
                    return Err(TerminalArtifactInterpretError::Execution(
                        TerminalInterpretError::ScalarApplicationEvaluation(
                            format!(
                                "execution invokes unchecked scalar entry {}",
                                application.get(),
                            )
                            .into(),
                        ),
                    ));
                }
            }
        }
        if let Some(boundary) = requirements.missing_providers.first() {
            return Err(TerminalArtifactInterpretError::Execution(
                TerminalInterpretError::ProviderInstallationMissing(*boundary),
            ));
        }
        crate::boundary::structural_inputs::initialization::validate(structural_inputs)
            .map_err(TerminalArtifactInterpretError::Execution)?;
        let scalar_fields = merge_entry_scalar_fields(
            structural_inputs.scalar_fields,
            structural_inputs.boolean_fields,
        );
        let mut execution = crate::engine::execution::TerminalExecution::start_with_program(
            program,
            scalar_arguments,
            TerminalStructuralInputs {
                scalar_fields: scalar_fields.as_ref(),
                ..structural_inputs
            },
            installation,
            account.cloned(),
        )
        .map_err(|error| {
            TerminalArtifactInterpretError::Execution(classify_scalar_field_argument_error(
                error,
                structural_inputs.boolean_fields,
            ))
        })?;
        execution.float_evaluation = float_evaluation;
        if let Some(request) = scalar_application {
            execution
                .request_scalar_entry_checks(request.admission.checks(), entry_results)
                .map_err(TerminalArtifactInterpretError::Execution)?;
        } else if let Some(request) = entry_results {
            execution
                .request_entry_results(request)
                .map_err(TerminalArtifactInterpretError::Execution)?;
        }
        execution.scalar_applications = scalar_values;
        if !structural_inputs.byte_arrays.is_empty() {
            execution
                .bind_byte_arrays(structural_inputs.byte_arrays)
                .map_err(TerminalArtifactInterpretError::Execution)?;
        }
        execution
            .retain_host_structural_payloads(structural_inputs)
            .map_err(TerminalArtifactInterpretError::Execution)?;
        execution.external_demands = requirements.external_completions.clone();
        Ok((execution, requirements))
    }
}

impl TerminalProgram<'_> {
    pub(crate) fn admitted_scalar_inputs(
        &self,
        admission: &psi_scalar_applications::AdmittedScalarApplications,
        installation: Option<&TerminalRuntimeSupplies>,
    ) -> Result<psi_scalar_applications::ScalarApplicationValues, TerminalInterpretError> {
        let reject = || {
            TerminalInterpretError::ScalarApplicationEvaluation(
        "completed scalar inputs differ from the exact artifact, target or provider selections".into(),
    )
        };
        let installation = installation.ok_or_else(reject)?;
        let primary = admission.primary();
        let entry = self.program.resolve_entry(Some(installation))?;
        if self
            .module()
            .machine(entry)
            .is_some_and(|row| row.declaration.is_some())
            && !primary.admits_machine(self.module(), entry)
        {
            return Err(reject());
        }
        if self.program.identity != *admission.execution_identity()
            || installation.target_machines.as_ref() != primary.targets()
            || installation.provider_selections.as_ref() != Some(primary.providers())
            || installation.target_layouts.as_deref() != primary.layouts()
            || primary.providers().providers().any(|(boundary, machine)| {
                installation.supplies.get(&boundary)
                    != Some(&AdmittedBoundarySupply::CheckedProvider(machine))
            })
        {
            return Err(reject());
        }
        Ok(admission.values().clone())
    }

    fn scalar_application_inputs(
        &self,
        request: TerminalScalarApplicationRequest<'_>,
        installation: Option<&TerminalRuntimeSupplies>,
    ) -> Result<psi_scalar_applications::ScalarApplicationValues, TerminalInterpretError> {
        let reject = || {
            TerminalInterpretError::UnsupportedSemanticVariant(
                "scalar evaluation inputs differ from the exact artifact, entry, target or provider selections",
            )
        };
        let observations = request.admission.observations();
        let application = request.admission.application();
        let installation = installation.ok_or_else(reject)?;
        if self.program.identity != observations.artifact().custody_identity()
            || installation.target_machines.as_ref() != observations.targets()
            || installation.provider_selections.as_ref() != Some(observations.providers())
            || installation.target_layouts.as_deref() != observations.layouts()
            || !supplies_equal_checked_providers(&installation.supplies, observations.providers())
            || observations.entry(application).map_err(|reason| {
                TerminalInterpretError::ScalarApplicationEvaluation(reason.into())
            })? != self.program.resolve_entry(Some(installation))?
            || observations
                .value(application)
                .map_err(|reason| {
                    TerminalInterpretError::ScalarApplicationEvaluation(reason.into())
                })?
                .is_some()
        {
            return Err(reject());
        }
        Ok(observations.values())
    }
}

fn supplies_equal_checked_providers(
    supplies: &crate::SortedIdMap<BoundaryMachineId, AdmittedBoundarySupply>,
    providers: &psi_provider_selections::AdmittedProviderSelections,
) -> bool {
    let mut expected = providers.providers();
    for (&boundary, supply) in supplies.iter() {
        let Some((expected_boundary, expected_machine)) = expected.next() else {
            return false;
        };
        if boundary != expected_boundary
            || *supply != AdmittedBoundarySupply::CheckedProvider(expected_machine)
        {
            return false;
        }
    }
    expected.next().is_none()
}

fn merge_entry_scalar_fields<'input>(
    scalar_fields: &'input [crate::boundary::structural_inputs::scalar_fields::TerminalStructuralScalarFieldValue],
    boolean_fields: &[crate::boundary::values::TerminalStructuralBooleanFieldValue],
) -> std::borrow::Cow<
    'input,
    [crate::boundary::structural_inputs::scalar_fields::TerminalStructuralScalarFieldValue],
> {
    if boolean_fields.is_empty() {
        return std::borrow::Cow::Borrowed(scalar_fields);
    }
    let mut merged = Vec::with_capacity(scalar_fields.len() + boolean_fields.len());
    merged.extend_from_slice(scalar_fields);
    merged.extend(boolean_fields.iter().map(
        crate::boundary::structural_inputs::scalar_fields::TerminalStructuralScalarFieldValue::from,
    ));
    std::borrow::Cow::Owned(merged)
}

fn classify_scalar_field_argument_error(
    error: TerminalInterpretError,
    boolean_fields: &[crate::boundary::values::TerminalStructuralBooleanFieldValue],
) -> TerminalInterpretError {
    match error {
        TerminalInterpretError::StructuralScalarFieldArgumentInvalid {
            argument_index,
            field,
        } if boolean_fields
            .iter()
            .any(|entry| entry.argument_index == argument_index && entry.field == field) =>
        {
            TerminalInterpretError::StructuralBooleanFieldArgumentInvalid {
                argument_index,
                field,
            }
        }
        other @ TerminalInterpretError::UnsuppliedErasedEntryInputs { .. }
        | other @ TerminalInterpretError::ZeroInitializedArgumentInvalid { .. }
        | other @ TerminalInterpretError::StructuralContentsArgumentInvalid { .. }
        | other @ TerminalInterpretError::StructuralContentsResultInvalid { .. }
        | other @ TerminalInterpretError::UnboundExternalCompletions { .. }
        | other @ TerminalInterpretError::ExternalCompletion(_)
        | other @ TerminalInterpretError::ExternalCompletionProviderReturned { .. }
        | other @ TerminalInterpretError::NoNormalInvocationReturned { .. }
        | other @ TerminalInterpretError::ScalarEntryQualificationUnsupported
        | other @ TerminalInterpretError::HostAddressMixed
        | other @ TerminalInterpretError::UnsupportedCapability(_)
        | other @ TerminalInterpretError::UnsupportedSemanticVariant(_)
        | other @ TerminalInterpretError::ScalarDescriptorNotRetained { .. }
        | other @ TerminalInterpretError::ResidentStorage(_)
        | other @ TerminalInterpretError::AffineFrontierMismatch
        | other @ TerminalInterpretError::StructuralReturnAffineFrontierMismatch { .. }
        | other @ TerminalInterpretError::UnsettledReturnFrontier { .. }
        | other @ TerminalInterpretError::StructuralReturnClaimsMismatch { .. }
        | other @ TerminalInterpretError::AffineProjectionNotRepresentable { .. }
        | other @ TerminalInterpretError::AccessViewInputsRequireCustody
        | other @ TerminalInterpretError::AccessReference(_)
        | other @ TerminalInterpretError::AccessViewInputEstablishmentDuplicate { .. }
        | other @ TerminalInterpretError::AccessViewInputEstablishmentUnexpected { .. }
        | other @ TerminalInterpretError::AccessViewInputEstablishmentAliasing(_)
        | other @ TerminalInterpretError::AccessViewReferent(_)
        | other @ TerminalInterpretError::AccessViewInput(_)
        | other @ TerminalInterpretError::ArgumentCount { .. }
        | other @ TerminalInterpretError::ArgumentType { .. }
        | other @ TerminalInterpretError::ArgumentIntegerOutsideType { .. }
        | other @ TerminalInterpretError::StructuralArgumentCount { .. }
        | other @ TerminalInterpretError::StructuralArgumentType { .. }
        | other @ TerminalInterpretError::StructuralQualificationsNonCanonical
        | other @ TerminalInterpretError::StructuralCallResultContract { .. }
        | other @ TerminalInterpretError::StructuralArgumentPreparation { .. }
        | other @ TerminalInterpretError::StructuralStorePreparation { .. }
        | other @ TerminalInterpretError::ReferenceFormation { .. }
        | other @ TerminalInterpretError::StructuralQualificationMissing(_)
        | other @ TerminalInterpretError::StructuralArgumentAliasing(_)
        | other @ TerminalInterpretError::StructuralPrimitiveValueCount { .. }
        | other @ TerminalInterpretError::StructuralPrimitiveValueInvalid { .. }
        | other @ TerminalInterpretError::StructuralPrimitiveValueType { .. }
        | other @ TerminalInterpretError::StructuralPrimitiveStorageMissing(_)
        | other @ TerminalInterpretError::StructuralIdentityExhausted
        | other @ TerminalInterpretError::StructuralScalarFieldMissing { .. }
        | other @ TerminalInterpretError::StructuralScalarFieldArgumentInvalid { .. }
        | other @ TerminalInterpretError::StructuralBooleanFieldArgumentInvalid { .. }
        | other @ TerminalInterpretError::StructuralBooleanFieldMissing { .. }
        | other @ TerminalInterpretError::BoundaryQualificationMissing { .. }
        | other @ TerminalInterpretError::ClaimTransferMismatch
        | other @ TerminalInterpretError::OwnedValueCustodyMismatch { .. }
        | other @ TerminalInterpretError::ContentTransformationMismatch(_)
        | other @ TerminalInterpretError::ResourceProfile { .. }
        | other @ TerminalInterpretError::ValueImage(_)
        | other @ TerminalInterpretError::ValueImageGeometry(_)
        | other @ TerminalInterpretError::CompletionReceiptMismatch
        | other @ TerminalInterpretError::ProviderInstallationIdentityMismatch
        | other @ TerminalInterpretError::FoldedConstantClosure(_)
        | other @ TerminalInterpretError::InstallationServiceReach(_)
        | other @ TerminalInterpretError::EntryResultObservation(_)
        | other @ TerminalInterpretError::UnclosedScalarApplication(_)
        | other @ TerminalInterpretError::ScalarApplicationEvaluation(_)
        | other @ TerminalInterpretError::UnclosedArrayExtent(_)
        | other @ TerminalInterpretError::TargetContextIdentityMismatch
        | other @ TerminalInterpretError::TargetLayoutSelectionIdentityMismatch
        | other @ TerminalInterpretError::TargetLayoutSelectionMissing(_)
        | other @ TerminalInterpretError::TargetLayoutSelection(_)
        | other @ TerminalInterpretError::TerminalEntry(_)
        | other @ TerminalInterpretError::RuntimeSupplySelectionRejected { .. }
        | other @ TerminalInterpretError::ProviderInstallationMissing(_)
        | other @ TerminalInterpretError::VerifiedEntryMachineMissing
        | other @ TerminalInterpretError::VerifiedCallTargetMissing(_)
        | other @ TerminalInterpretError::VerifiedBoundaryMachineMissing(_)
        | other @ TerminalInterpretError::VerifiedBlockMissing
        | other @ TerminalInterpretError::VerifiedOperationMalformed { .. }
        | other @ TerminalInterpretError::ScalarObligationViolated { .. }
        | other @ TerminalInterpretError::VerifiedOperationContractInvalid { .. }
        | other @ TerminalInterpretError::ExecutionSite { .. }
        | other @ TerminalInterpretError::StructuralReplacement { .. }
        | other @ TerminalInterpretError::VerifiedStructuralPlaceMissing(_)
        | other @ TerminalInterpretError::VerifiedValueMissing(_)
        | other @ TerminalInterpretError::EffectRejected { .. }
        | other @ TerminalInterpretError::BoundaryCrashNotPermitted { .. }
        | other @ TerminalInterpretError::Crash(_)
        | other @ TerminalInterpretError::Work(_)
        | other @ TerminalInterpretError::Storage(_)
        | other @ TerminalInterpretError::StorageAllocationFailed { .. } => other,
    }
}

#[cfg(test)]
mod entry_field_merge_tests {
    use super::{classify_scalar_field_argument_error, merge_entry_scalar_fields};
    use crate::boundary::errors::TerminalInterpretError;
    use crate::boundary::structural_inputs::scalar_fields::TerminalStructuralScalarFieldValue;
    use crate::boundary::values::{TerminalScalarValue, TerminalStructuralBooleanFieldValue};
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, StructuralFieldId};

    #[test]
    fn merging_scalar_and_boolean_fields_retains_both_and_attributes_errors_by_source() {
        let scalar_field_id = StructuralFieldId::new(1).unwrap();
        let boolean_field_id = StructuralFieldId::new(2).unwrap();
        let scalar_fields = [TerminalStructuralScalarFieldValue {
            argument_index: 0,
            path: Vec::new(),
            field: scalar_field_id,
            value: TerminalScalarValue::Integer {
                scalar_type: IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
                value: IntegerValue::Unsigned(42),
            },
        }];
        let boolean_fields = [TerminalStructuralBooleanFieldValue {
            argument_index: 0,
            path: Vec::new(),
            field: boolean_field_id,
            value: true,
        }];

        let merged = merge_entry_scalar_fields(&scalar_fields, &boolean_fields);
        assert_eq!(merged.len(), 2);
        assert_eq!(merged[0].field, scalar_field_id);
        assert_eq!(merged[1].field, boolean_field_id);
        assert_eq!(merged[1].value, TerminalScalarValue::Boolean(true));

        assert_eq!(
            classify_scalar_field_argument_error(
                TerminalInterpretError::StructuralScalarFieldArgumentInvalid {
                    argument_index: 0,
                    field: scalar_field_id,
                },
                &boolean_fields,
            ),
            TerminalInterpretError::StructuralScalarFieldArgumentInvalid {
                argument_index: 0,
                field: scalar_field_id,
            }
        );
        assert_eq!(
            classify_scalar_field_argument_error(
                TerminalInterpretError::StructuralScalarFieldArgumentInvalid {
                    argument_index: 0,
                    field: boolean_field_id,
                },
                &boolean_fields,
            ),
            TerminalInterpretError::StructuralBooleanFieldArgumentInvalid {
                argument_index: 0,
                field: boolean_field_id,
            }
        );
    }
}
