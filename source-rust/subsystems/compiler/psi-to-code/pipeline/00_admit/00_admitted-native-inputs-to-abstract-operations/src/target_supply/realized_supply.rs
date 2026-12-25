// Support module for `target_supply` that validates and retains realized
// provider plans, direct boundary leaves, calling applications, and permissions.

use std::sync::Arc;

use build_providers::plans::ProviderPlan;
use direct_boundary_bindings::DirectBoundaryLeaf;
use native_intrinsics::CompilerIntrinsicExecutionIdentity;
use terminal_psi::TerminalModule;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct ProviderPlanRealizationInput {
    pub component: Option<target_bound_proposal::ComponentImport>,
    pub composition_mode: semantic_vocabulary::source_selections::CompositionMode,
    pub schema_declaration: terminal_psi::TerminalIdentityIndex,
    pub schema_application: terminal_psi::TerminalIdentityIndex,
    pub declaration: ProviderPlan,
    pub row_executions: Vec<Option<CompilerIntrinsicExecutionIdentity>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PlanRealization {
    component: Option<target_bound_proposal::ComponentImport>,
    composition_mode: semantic_vocabulary::source_selections::CompositionMode,
    executions: Vec<Option<CompilerIntrinsicExecutionIdentity>>,
}

/// Every reached boundary has a selected provider or an exact native leaf.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RealizedTargetSupply(SelectedProviderRealization);

/// The effect closure owns the sole retained plan roster. The small parallel
/// rows retain native execution information that is not an effect-plan field.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedProviderRealization {
    program: terminal_psi::TerminalPsiIdentity, // Identity of the accepted artifact these plans belong to.
    target: Option<Arc<str>>, // Canonical target name (`None` for unscoped no-demand realizations).
    plans: Arc<build_providers::selections::SelectedProviderPlanFacts>, // Sole retained plan roster in canonical `selection_order`.
    realizations: Vec<PlanRealization>, // Parallel to `plans.plans()`; holds component imports, modes, and intrinsic IDs.
    direct_boundary_leaves: Vec<DirectBoundaryLeaf>, // Direct compiler-primitive, external, and Build-bound leaves.
    calling_applications: Vec<calling_conventions::BoundaryCallingApplication>, // Verified calling-convention applications for this target.
    external_bindings: Vec<calling_conventions::ExternalBindingRow>, // Resolved foreign binding rows keyed by requirement identity.
    evaluated_native_bindings: Vec<build_providers::plans::EvaluatedNativeBinding>, // Normalized Build locator receipts for this target.
    evaluated_binding_identities: terminal_psi::TerminalIdentityTable, // Identity table owning producer/requirement coordinates in `evaluated_native_bindings`.
    terminal_authority_permissions:
        Vec<build_providers::acceptance::ServiceTerminalAuthorityPermission>, // Admitted terminal-authority permissions for primitives and packages.
    terminal_authority_permission_identities: terminal_psi::TerminalIdentityTable, // Identity table owning requirement coordinates in `terminal_authority_permissions`.
}

impl std::ops::Deref for RealizedTargetSupply {
    type Target = SelectedProviderRealization;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

pub(super) fn validate_direct_leaves<'a>(
    module: &TerminalModule,
    target: &str,
    input: &super::TargetSupplyExecutionInputs,
    leaves: impl Iterator<Item = &'a direct_boundary_bindings::DirectBoundaryLeaf>,
    primitive_leaves: &[direct_boundary_bindings::DirectBoundaryLeaf],
) -> Result<(), String> {
    let mut leaves = leaves.peekable();
    if leaves.peek().is_none() {
        return Ok(());
    }
    let primitive_keys = super::sorted_leaf_keys(primitive_leaves);
    // Index checked boundary declarations by the key a leaf must carry, so
    // each leaf finds its boundary by binary search.
    let mut boundary_keys = module
        .interfaces
        .boundary_machines
        .iter()
        .enumerate()
        .filter_map(|(position, boundary)| {
            let declaration = boundary.declaration.as_ref()?;
            let key = super::boundary_leaf_key(&module.identities, boundary.kind, declaration)?;
            Some((key, position))
        })
        .collect::<Vec<_>>();
    if !boundary_keys.is_sorted() {
        boundary_keys.sort_unstable();
    }
    for leaf in leaves {
        leaf.validate_calling_custody()?;
        if leaf.plan.target.as_ref() != target {
            return Err("direct boundary leaf belongs to a different target".into());
        }
        let key = super::direct_leaf_key(leaf);
        let [(_, position)] = super::entries_with_key(&boundary_keys, key) else {
            return Err("direct leaf has no unique checked boundary declaration".into());
        };
        let boundary = &module.interfaces.boundary_machines[*position];
        let declared = boundary
            .declaration
            .as_ref()
            .ok_or("direct leaf lost its checked declaration")?;
        if direct_boundary_bindings::DirectBindingSource::try_from(declared.execution)?
            == direct_boundary_bindings::DirectBindingSource::CompilerCatalog
        {
            leaf.validate_bound_calling_custody(module)?;
            if !super::entries_with_key(&primitive_keys, key)
                .iter()
                .any(|(_, position)| primitive_leaves[*position] == *leaf)
            {
                return Err(
                    "direct compiler primitive changes its canonical checked meaning".into(),
                );
            }
            continue;
        }
        if boundary.kind == semantic_vocabulary::BoundaryRequirementKind::Trait {
            leaf.validate_plain_execution(
                module,
                &input.evaluated_native_bindings,
                &input.evaluated_binding_identities,
            )?;
            let direct_boundary_bindings::DirectBoundaryExecution::Foreign(Ok(binding)) =
                &leaf.execution
            else {
                return Err("plain native requirement lost its completed execution".into());
            };
            let mut matching_rows = 0usize;
            let mut exact_match = false;
            for row in &input.external_bindings {
                if row.requirement_identity == binding.requirement_identity
                    && &*row.target_name == target
                {
                    matching_rows += 1;
                    if row == binding {
                        exact_match = true;
                    }
                }
            }
            if matching_rows != 1 || !exact_match {
                return Err("plain native leaf changes its retained external binding".into());
            }
            continue;
        }
        let mut external = module
            .interfaces
            .external_providers
            .iter()
            .filter(|source| {
                source.realization == declared.source
                    && source
                        .target
                        .as_deref()
                        .is_none_or(|declared_target| declared_target == target)
            });
        let (Some(source), None) = (external.next(), external.next()) else {
            return Err("direct leaf lost its unique admitted external conformance".into());
        };
        source.validate(&module.identities)?;
        match &leaf.execution {
            direct_boundary_bindings::DirectBoundaryExecution::Intrinsic(retained) => {
                if source.binding != semantic_vocabulary::ExternalBindingIdentity::CompilerIntrinsic
                    || provider_correspondence::external_providers::canonical_external_execution(
                        source, target,
                    )? != *retained
                {
                    return Err(
                        "direct leaf substituted its admitted native execution meaning".into(),
                    );
                }
            }
            direct_boundary_bindings::DirectBoundaryExecution::Foreign(Ok(binding)) => {
                if let calling_conventions::ExternalBindingKind::Syscall { number } =
                    &binding.binding
                {
                    let number = *number;
                    if source.binding
                        != (semantic_vocabulary::ExternalBindingIdentity::Syscall { number })
                    {
                        return Err("direct syscall changes its admitted native binding".into());
                    }
                    let receipts = input.evaluated_native_bindings.iter().filter(|binding| {
                        matches!(binding, build_providers::plans::EvaluatedNativeBinding::Syscall(syscall)
                            if syscall.number() == number && syscall.target().target_name() == target)
                            && binding.receipt().build_origin().is_some_and(|origin| {
                                input.evaluated_binding_identities.text(origin.requirement_identity)
                                    == Some(leaf.callable_identity.as_ref())
                            })
                    }).count();
                    if receipts != 1 {
                        return Err(
                            "direct syscall has no unique completed Build locator receipt".into(),
                        );
                    }
                }
            }
            direct_boundary_bindings::DirectBoundaryExecution::Foreign(Err(_)) => {}
            direct_boundary_bindings::DirectBoundaryExecution::CheckedMachine { .. } => {
                return Err("checked float machine leaf cannot supply an external provider".into());
            }
        }
    }
    Ok(())
}

impl RealizedTargetSupply {
    pub(crate) fn into_result(self) -> SelectedProviderRealization {
        self.0
    }

    /// An unscoped check cannot choose a target's provider. Its actual roots
    /// must reach no boundary before a no-demand realization can be retained.
    pub fn unscoped(
        artifact: terminal_codec::TerminalArtifactView<'_>,
        roots: &[semantic_vocabulary::MachineId],
    ) -> Result<Self, String> {
        // The scalar roots and every root's boundary reach read one set of
        // callable values instead of building them once per root.
        let analyses = terminal_semantics::synchronous_calls::call_analyses(artifact.module())?;
        let graph = analyses.calls();
        let mut demanded_roots = roots.to_vec();
        for root in graph.scalar_evaluation_roots(roots, None)? {
            match root {
                terminal_psi::TargetMachineCallable::Machine(machine) => {
                    demanded_roots.push(machine)
                }
                terminal_psi::TargetMachineCallable::Boundary(_) => {
                    return Err(
                        "boundary requirements require an explicit deployment target".into(),
                    );
                }
            }
        }
        if !demanded_roots.is_sorted() {
            demanded_roots.sort_unstable();
        }
        demanded_roots.dedup();
        for root in demanded_roots {
            let reach = analyses.boundary_call_reach(root, &[])?;
            if !reach.boundaries.is_empty() {
                return Err("boundary requirements require an explicit deployment target".into());
            }
        }
        Self::no_demand(artifact.identity(), None)
    }

    pub(super) fn no_demand(
        program: terminal_psi::TerminalPsiIdentity,
        target: Option<&str>,
    ) -> Result<Self, String> {
        if let Some(target) = target {
            target::TargetProfile::from_canonical_target_name(target)
                .map_err(|error| error.to_string())?;
        }
        Ok(Self(SelectedProviderRealization {
            program,
            target: target.map(Arc::from),
            plans: Arc::new(
                build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(
                    Vec::new(),
                )?,
            ),
            realizations: Vec::new(),
            direct_boundary_leaves: Vec::new(),
            calling_applications: Vec::new(),
            external_bindings: Vec::new(),
            evaluated_native_bindings: Vec::new(),
            evaluated_binding_identities: Default::default(),
            terminal_authority_permissions: Vec::new(),
            terminal_authority_permission_identities: Default::default(),
        }))
    }

    pub(super) fn from_complete_rows(rows: SelectedProviderRealization) -> Self {
        Self(rows)
    }
}

/// Foreign Build bindings carry their execution receipts. Other direct providers
/// keep their selected plan when passed to native admission.
pub struct ExecutionBindings<'a> {
    pub native: Vec<native_binding_admission::NativeBindingInput<'a>>,
    pub other: Vec<&'a DirectBoundaryLeaf>,
}

impl SelectedProviderRealization {
    /// `program` is the identity of `module` that `realize_target_supply`
    /// already checked against the closed logical providers.
    pub(super) fn from_checked(
        module: &TerminalModule,
        program: terminal_psi::TerminalPsiIdentity,
        profile: target::TargetProfile,
        mut selected_plans: Vec<ProviderPlanRealizationInput>,
        direct_boundary_leaves: Vec<DirectBoundaryLeaf>,
        input: super::TargetSupplyExecutionInputs,
        analyses: Option<&crate::execution::CallAnalysesAccess<'_, '_>>,
    ) -> Result<Self, String> {
        let target = profile.target_name();
        let native_target = profile.native_realization();
        for selected in &selected_plans {
            let plan = &selected.declaration;
            let schema =
                module.service_schema(selected.schema_declaration, selected.schema_application)?;
            if schema.surface.as_ref() != plan.schema.declaration.as_ref() {
                return Err(
                    "selected provider changes its canonical complete service surface".into(),
                );
            }
            let choice = module.provider_selection(
                target,
                selected.schema_declaration,
                selected.schema_application,
            )?;
            if selected.composition_mode != choice.composition_mode {
                return Err("provider realization changes its selected composition mode".into());
            }
            use semantic_vocabulary::source_selections::CompositionMode;
            match (choice.composition_mode, &selected.component) {
                (CompositionMode::Fused, None) => {}
                (CompositionMode::Independent, Some(component)) if component.matches(program, plan) => {}
                (CompositionMode::Independent, _) => return Err(
                    "reached independent provider composition needs its canonical verified component evidence".into()
                ),
                (CompositionMode::Fused, Some(_)) => return Err(
                    "a fused provider cannot import a separate component".into()
                ),
            }
            let provider_application = choice.provider_application.map(|identity| {
                module.identities.text(identity).filter(|value| !value.is_empty())
                    .ok_or("selected provider value application has an unresolved canonical identity")
            }).transpose()?;
            if module.identities.text(choice.provider_declaration)
                != plan.provider_declaration.as_deref()
                || module.identities.text(choice.provider_identity)
                    != Some(plan.provider_type.as_ref())
                || choice.provider_package != plan.provider_type_package_identity
                || provider_application != plan.application_identity()
            {
                return Err(
                    "provider realization differs from the exact normalized selected value".into(),
                );
            }
            if plan.target.as_ref() != target {
                return Err("selected provider plan belongs to a different target".into());
            }
            if plan.rows.len() != selected.row_executions.len()
                || plan.rows.len() != plan.row_numeric_realizations.len()
            {
                return Err(
                    "selected provider execution changes the complete plan row roster".into(),
                );
            }
            let reasons = plan.validate_against_schema();
            if !reasons.is_empty() {
                return Err(reasons.join("; "));
            }
            if plan.rows.iter().any(|row| {
                matches!(
                    row.binding,
                    build_providers::plans::ProviderBinding::CheckedAdapter { .. }
                )
            }) {
                plan.provider_declaration
                    .as_deref()
                    .filter(|owner| !owner.is_empty())
                    .ok_or("selected checked provider has no exact choosing declaration")?;
                let candidates =
                    target_provider_admission::selected_provider_candidate_rows(plan, module)?;
                if candidates
                    .iter()
                    .any(|row| row.candidate_positions.is_empty())
                {
                    return Err("selected checked provider has an unproved required row".into());
                }
            }
            for ((row, execution), numeric) in plan
                .rows
                .iter()
                .zip(&selected.row_executions)
                .zip(&plan.row_numeric_realizations)
            {
                if !matches!(
                    row.binding,
                    build_providers::plans::ProviderBinding::CompilerIntrinsic { .. }
                ) && (execution.is_some() || numeric.is_some())
                {
                    return Err(
                        "non-intrinsic provider row carries unrelated intrinsic execution".into(),
                    );
                }
            }
        }
        for application in &input.calling_applications {
            if Some(application.target) != native_target
                || application.recomputed_commitment()? != application.commitment
            {
                return Err(
                    "selected calling application changes its target or complete commitment".into(),
                );
            }
        }
        if input
            .external_bindings
            .iter()
            .any(|row| &*row.target_name != target)
        {
            return Err("selected foreign binding belongs to a different target".into());
        }
        let mut scratch_identities = terminal_psi::TerminalIdentityTableBuilder::default();
        for binding in &input.evaluated_native_bindings {
            if binding.target().target_name() != target {
                return Err("evaluated native binding belongs to a different target".into());
            }
            // Reinterning validates every producer coordinate against the
            // retained table; the original table remains the receipt owner.
            binding
                .reintern_producer(&input.evaluated_binding_identities, &mut scratch_identities)?;
        }
        for permission in &input.terminal_authority_permissions {
            input
                .terminal_authority_permission_identities
                .text(permission.requirement_identity())
                .filter(|identity| !identity.is_empty())
                .ok_or("terminal authority permission lost its requirement identity")?;
        }
        // Sort before splitting into `plans` and `realizations` so the parallel
        // `realizations` vector stays index-aligned with `SelectedProviderPlanFacts`.
        if !selected_plans.is_sorted_by(|left, right| {
            left.declaration.selection_order(&right.declaration).is_le()
        }) {
            selected_plans
                .sort_by(|left, right| left.declaration.selection_order(&right.declaration));
        }
        let mut plans = Vec::with_capacity(selected_plans.len());
        let mut realizations = Vec::with_capacity(selected_plans.len());
        for selected in selected_plans {
            plans.push(selected.declaration);
            realizations.push(PlanRealization {
                component: selected.component,
                composition_mode: selected.composition_mode,
                executions: selected.row_executions,
            });
        }
        let plans =
            build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(plans)?;
        let mut independent = Vec::new();
        for realization in &realizations {
            let Some(import) = realization.component.as_ref() else {
                continue;
            };
            let mut candidates = Vec::with_capacity(import.calls().len());
            for call in import.calls() {
                let boundary = module
                    .boundary_machine(call.receiving_boundary())
                    .ok_or("independent component call lost its receiving boundary declaration")?;
                let requirement = module
                    .identities
                    .text(boundary.identity)
                    .filter(|text| !text.is_empty())
                    .ok_or("independent component call lost its receiving requirement identity")?;
                candidates.push((Arc::from(requirement), call.candidate()));
            }
            let outgoing_requirements = import
                .component()
                .outgoing()
                .iter()
                .filter(|row| {
                    row.class == component_description::records::OutgoingAuthorityClass::BoundaryRequirement
                })
                .map(|row| row.identity.clone())
                .collect();
            independent.push(target_provider_admission::IndependentProviderModule {
                plan_digest: import.plan(),
                module: import.component().module(),
                candidates,
                outgoing_requirements,
            });
        }
        target_provider_admission::validate_provider_composition_with_analyses(
            module,
            &plans,
            &independent,
            analyses.and_then(|access| access.get().ok()),
        )?;
        Ok(Self {
            program,
            target: Some(Arc::from(target)),
            plans: Arc::new(plans),
            realizations,
            direct_boundary_leaves,
            calling_applications: input.calling_applications,
            external_bindings: input.external_bindings,
            evaluated_native_bindings: input.evaluated_native_bindings,
            evaluated_binding_identities: input.evaluated_binding_identities,
            terminal_authority_permissions: input.terminal_authority_permissions,
            terminal_authority_permission_identities: input
                .terminal_authority_permission_identities,
        })
    }
}

impl RealizedTargetSupply {
    /// `program` is the identity of `module`, which must be the program this
    /// supply was realized for. `analyses` are the module's call analyses or
    /// the refusal that building them produced.
    pub(crate) fn resolve_installation_reach(
        mut self,
        module: &TerminalModule,
        analyses: &crate::execution::CallAnalysesAccess<'_, '_>,
        program: terminal_psi::TerminalPsiIdentity,
        installation_requirements: &[semantic_vocabulary::BoundaryMachineId],
    ) -> Result<Self, String> {
        self.require_program(program)?;
        let plans = super::installation_reach::resolve_installation_reach(
            module,
            analyses,
            installation_requirements,
            self.plans.as_ref().clone(),
        )
        .map_err(|diagnostics| {
            diagnostics
                .into_iter()
                .map(|diagnostic| diagnostic.message)
                .collect::<Vec<_>>()
                .join("; ")
        })?;
        self.0.plans = Arc::new(plans);
        Ok(self)
    }

    pub(crate) fn close_folded_entry(
        realization: &SelectedProviderRealization,
        original: &terminal_codec::CanonicalTerminalArtifact,
        evidence: Option<&terminal_codec::EvidenceSeals>,
        reach: &crate::folded_entry::FoldedEntryReach,
    ) -> Result<
        Option<(
            SelectedProviderRealization,
            crate::folded_entry::FoldedTargetProgram,
        )>,
        String,
    > {
        realization.require_program(original.view().identity())?;
        let target = realization
            .target()
            .ok_or("folded constants require an explicit target")?;
        let closure = reach.bind(original.view(), target, realization)?;
        if closure.dependencies.is_empty() {
            return Ok(None);
        }
        let folded = crate::folded_entry::FoldedTargetProgram::close(original, evidence, closure)?;
        let derived = realization.rebind_components(folded.artifact().view())?;
        Ok(Some((derived, folded)))
    }
}

impl SelectedProviderRealization {
    // Folding a constant closure produces a new artifact identity, so any
    // independent `ComponentImport` admissions must be re-admitted against the
    // folded artifact view.
    fn rebind_components(
        &self,
        artifact: terminal_codec::TerminalArtifactView<'_>,
    ) -> Result<Self, String> {
        let mut derived = self.clone();
        for (plan, row) in self
            .provider_declarations()
            .iter()
            .zip(&mut derived.realizations)
        {
            if let Some(previous) = &row.component {
                row.component = Some(target_bound_proposal::ComponentImport::admit(
                    artifact,
                    Arc::clone(previous.component()),
                    plan,
                )?);
            }
        }
        derived.program = artifact.identity();
        Ok(derived)
    }

    pub fn program(&self) -> terminal_psi::TerminalPsiIdentity {
        self.program
    }

    pub fn require_program(
        &self,
        program: terminal_psi::TerminalPsiIdentity,
    ) -> Result<(), String> {
        if self.program != program {
            return Err("provider realization belongs to a different accepted program".into());
        }
        Ok(())
    }

    pub fn target(&self) -> Option<&str> {
        self.target.as_deref()
    }
    pub fn plans(&self) -> &build_providers::selections::SelectedProviderPlanFacts {
        &self.plans
    }
    pub fn shared_plans(&self) -> &Arc<build_providers::selections::SelectedProviderPlanFacts> {
        &self.plans
    }
    pub fn provider_declarations(&self) -> &[ProviderPlan] {
        self.plans.plans()
    }
    pub fn component_imports(
        &self,
    ) -> impl Iterator<Item = (&ProviderPlan, &target_bound_proposal::ComponentImport)> {
        self.provider_declarations()
            .iter()
            .zip(&self.realizations)
            .filter_map(|(plan, row)| row.component.as_ref().map(|component| (plan, component)))
    }
    pub fn composition_modes(
        &self,
    ) -> impl ExactSizeIterator<Item = semantic_vocabulary::source_selections::CompositionMode> + '_
    {
        self.realizations.iter().map(|row| row.composition_mode)
    }
    pub fn row_executions(
        &self,
    ) -> impl ExactSizeIterator<Item = &[Option<CompilerIntrinsicExecutionIdentity>]> {
        self.realizations
            .iter()
            .map(|row| row.executions.as_slice())
    }
    pub fn execution_bindings(
        &self,
        module: &TerminalModule,
    ) -> Result<ExecutionBindings<'_>, String> {
        let mut native_bindings = Vec::new();
        let mut direct_boundary_leaves = Vec::new();
        for leaf in self.direct_boundary_leaves() {
            let Some(boundary) = leaf.receiving_declaration(module)? else {
                continue;
            };
            if boundary.kind == semantic_vocabulary::BoundaryRequirementKind::Trait
                && matches!(
                    &leaf.execution,
                    direct_boundary_bindings::DirectBoundaryExecution::Foreign(_)
                )
            {
                native_bindings.push(leaf.validate_plain_execution(
                    module,
                    self.evaluated_native_bindings(),
                    self.evaluated_binding_identities(),
                )?);
            } else {
                direct_boundary_leaves.push(leaf);
            }
        }
        Ok(ExecutionBindings {
            native: native_bindings,
            other: direct_boundary_leaves,
        })
    }
    pub fn direct_boundary_leaves(&self) -> &[DirectBoundaryLeaf] {
        &self.direct_boundary_leaves
    }
    pub fn calling_applications(&self) -> &[calling_conventions::BoundaryCallingApplication] {
        &self.calling_applications
    }
    pub fn external_bindings(&self) -> &[calling_conventions::ExternalBindingRow] {
        &self.external_bindings
    }
    pub fn evaluated_native_bindings(&self) -> &[build_providers::plans::EvaluatedNativeBinding] {
        &self.evaluated_native_bindings
    }
    pub fn evaluated_binding_identities(&self) -> &terminal_psi::TerminalIdentityTable {
        &self.evaluated_binding_identities
    }
    pub fn terminal_authority_permissions(
        &self,
    ) -> &[build_providers::acceptance::ServiceTerminalAuthorityPermission] {
        &self.terminal_authority_permissions
    }
    pub fn terminal_authority_permission_identities(&self) -> &terminal_psi::TerminalIdentityTable {
        &self.terminal_authority_permission_identities
    }
}
