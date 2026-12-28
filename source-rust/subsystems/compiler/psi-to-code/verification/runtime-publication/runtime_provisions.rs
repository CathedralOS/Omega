// Admits and indexes host runtime provisions, foreign calling applications, and native runtime plans against an approved program.

use crate::AdmittedRuntimeInput;
use calling_conventions::BoundaryCallingApplication;
use psi_entry_memory::CheckedPrivateEntryRamRecipe;
use psi_scalar_applications::AdmittedScalarApplications;
use semantic_vocabulary::{BoundaryMachineId, MachineId, ScalarType};
use std::sync::Arc;
use target_bound_program::entry_settlement::NativeProgramEntrySettlement;
use target_provider_admission::TerminalTargetProviderProposal;
use terminal_psi::{BoundaryMachineDeclaration, BoundaryParameterKind, TerminalPsiIdentity};

/// Verified scalar parameter layout, calling plan, and locator for one foreign
/// call, used by phase 03 to build a runtime adapter after roster checks pass.
#[derive(Debug, Clone)]
pub struct AdmittedRuntimeForeignCall {
    formal_count: usize,
    scalar_formals: Vec<(usize, ScalarType)>,
    application: BoundaryCallingApplication,
    locator: target::NormalizedForeignLocator,
}

impl AdmittedRuntimeForeignCall {
    fn from_admission(
        declaration: &BoundaryMachineDeclaration,
        application: &BoundaryCallingApplication,
        locator: &target::NormalizedForeignLocator,
    ) -> Result<Self, String> {
        if !declaration.has_valid_parameter_order() {
            return Err(
                "foreign frame scalar transport has no complete semantic formal order".into(),
            );
        }
        let mut scalar_formals = Vec::with_capacity(declaration.scalar_parameters.len());
        scalar_formals.extend(
            declaration
                .parameter_positions(BoundaryParameterKind::Scalar)
                .zip(declaration.scalar_parameters.iter().copied()),
        );
        Ok(Self {
            formal_count: declaration.parameter_order.len(),
            scalar_formals,
            application: application.clone(),
            locator: locator.clone(),
        })
    }

    pub fn into_parts(
        self,
    ) -> (
        usize,
        Vec<(usize, ScalarType)>,
        BoundaryCallingApplication,
        target::NormalizedForeignLocator,
    ) {
        (
            self.formal_count,
            self.scalar_formals,
            self.application,
            self.locator,
        )
    }
}

fn capture_scalar_applications(
    input: AdmittedRuntimeInput<'_>,
    identity: TerminalPsiIdentity,
    target: target::TargetProfile,
    installation: Option<&psi_provider_selections::AdmittedProviderSelections>,
) -> Result<Option<AdmittedScalarApplications>, &'static str> {
    if input.identity() != identity
        || input.target_context().is_none_or(|selected| {
            selected.terminal_psi() != identity || selected.target() != target.target_name()
        })
    {
        return Err("runtime capture names another native artifact or target");
    }
    let Some(completed) = input.scalar_applications() else {
        return Ok(None);
    };
    if completed.terminal() != identity
        || completed
            .primary()
            .targets()
            .map(|selected| selected.target())
            != Some(target.target_name())
        || installation
            .is_some_and(|installed| !installed.is_subset_of(completed.primary().providers()))
    {
        return Err("runtime scalar capture differs from the emitted provider installation");
    }
    Ok(Some(completed.clone()))
}

#[derive(Debug, Clone)]
pub struct TerminalRuntimeHostProvision {
    pub boundary: BoundaryMachineId,
    pub realization: target_vocabulary::BoundarySettlementRealization,
}

impl TerminalRuntimeHostProvision {
    pub fn from_settlement(
        settlement: &provider_admission::AdmittedBoundarySettlement<'_>,
    ) -> Option<Self> {
        // Psi runs fixed-activation workers directly without a host import or
        // foreign calling convention.
        if let provider_admission::AdmittedBoundaryExecution::CompilerBuiltin(builtin) =
            settlement.execution
            && matches!(
                builtin.execution(),
                target_vocabulary::CompilerBuiltinExecution::FixedActivation(_)
            )
        {
            return None;
        }
        Some(Self {
            boundary: settlement.boundary,
            realization: settlement.realization.clone(),
        })
    }
}

#[derive(Debug, Clone)]
struct RuntimeHostRequirement<A> {
    boundary: BoundaryMachineId,
    boundary_identity: std::sync::Arc<str>,
    selected_requirement_identity: std::sync::Arc<str>,
    source_contract: [u8; 32],
    binding: target_vocabulary::NormalizedForeignCallBinding,
    calling_application: Option<calling_conventions::BoundaryCallingApplication>,
    native_adapter: Option<Result<A, std::sync::Arc<str>>>,
}

/// Pre-verified native binding receipts and calling plans, matched back to
/// their boundary here without inventing a provider report.
#[derive(Clone, Copy)]
pub struct NativeBindingRuntimeInputs<'a> {
    pub bindings: &'a native_binding_admission::RetainedNativeBindings,
    pub calling: &'a [BoundaryCallingApplication],
}

#[derive(Debug, Clone)]
pub struct TerminalRuntimeHostProvisions<A> {
    selection_identities: terminal_psi::TerminalIdentityTable, // Interned identities from the selected provider plans.
    installation: Option<psi_provider_selections::AdmittedProviderSelections>, // Admitted provider installation if any.
    host: Vec<TerminalRuntimeHostProvision>, // Normalized host realizations (with OS exit rewritten for Psi).
    host_requirements: Vec<RuntimeHostRequirement<A>>, // Per-boundary verified foreign/native requirement records.
    requirements_sorted_by_boundary: bool, // True when `host_requirements` is non-decreasing by `boundary` for O(log N) lookup.
    borrowed_storage_layouts: runtime_abi::NativeBorrowedStorageLayouts, // Admitted borrowed-storage geometry.
}

/// Sorted index mapping each external binding's resolved `(requirement, optional_plan_id)`
/// target to its slice position so foreign host provision matching stays `O(log E)` instead
/// of rescanning `external_bindings` for every host provision.
struct ExternalBindingIndex<'a> {
    rows: Vec<(&'a str, Option<u64>, usize)>,
}

impl<'a> ExternalBindingIndex<'a> {
    fn build(
        selected: &'a build_providers::selections::SelectedProviderPlanFacts,
        external_bindings: &'a [calling_conventions::ExternalBindingRow],
    ) -> Self {
        Self::from_targets(
            external_bindings
                .iter()
                .enumerate()
                .filter_map(|(index, row)| {
                    let (expected_requirement, expected_plan_identity) =
                        selected.selected_requirement_target(&row.requirement_identity)?;
                    Some((expected_requirement, expected_plan_identity, index))
                }),
        )
    }

    fn from_targets(targets: impl IntoIterator<Item = (&'a str, Option<u64>, usize)>) -> Self {
        let mut rows: Vec<_> = targets.into_iter().collect();
        if rows.len() > 1 && !rows.is_sorted_by_key(|row| (row.0, row.1)) {
            rows.sort_unstable_by_key(|row| (row.0, row.1));
        }
        Self { rows }
    }

    // Probe both wildcard `(requirement, None)` and plan-pinned
    // `(requirement, Some(plan_id))` ranges; more than one hit across either
    // range makes the foreign calling application ambiguous.
    fn unique_match(
        &self,
        requirement: &str,
        provider_plan_report_identity: u64,
    ) -> Result<Option<usize>, &'static str> {
        let wild_start = self
            .rows
            .partition_point(|row| (row.0, row.1) < (requirement, None));
        let mut matched: Option<usize> = None;
        for &(row_req, row_plan, index) in &self.rows[wild_start..] {
            if row_req != requirement || row_plan.is_some() {
                break;
            }
            if matched.is_some() {
                return Err("runtime foreign calling application is ambiguous");
            }
            matched = Some(index);
        }
        let plan_key = Some(provider_plan_report_identity);
        let plan_start = self
            .rows
            .partition_point(|row| (row.0, row.1) < (requirement, plan_key));
        for &(row_req, row_plan, index) in &self.rows[plan_start..] {
            if row_req != requirement || row_plan != plan_key {
                break;
            }
            if matched.is_some() {
                return Err("runtime foreign calling application is ambiguous");
            }
            matched = Some(index);
        }
        Ok(matched)
    }
}

impl TerminalRuntimeHostProvisions<AdmittedRuntimeForeignCall> {
    pub fn admit(
        installation: Option<&psi_provider_selections::AdmittedProviderSelections>,
        mut host: Vec<TerminalRuntimeHostProvision>,
        input: AdmittedRuntimeInput<'_>,
        selected: &build_providers::selections::SelectedProviderPlanFacts,
        external_bindings: &[calling_conventions::ExternalBindingRow],
        native: NativeBindingRuntimeInputs<'_>,
    ) -> Result<Self, String> {
        let module = input.module();
        let boundaries = input.boundary_machines();
        let identities = &module.identities;
        let boundary_index: Option<Vec<(BoundaryMachineId, usize)>> =
            (host.len() > 1 && boundaries.len() > 8).then(|| {
                let mut rows: Vec<_> = boundaries
                    .iter()
                    .enumerate()
                    .map(|(index, boundary)| (boundary.id, index))
                    .collect();
                if !rows.is_sorted_by_key(|row| row.0) {
                    rows.sort_unstable_by_key(|row| row.0);
                }
                rows
            });
        let native_row_index: Option<Vec<(BoundaryMachineId, usize)>> =
            (host.len() > 1 && native.bindings.rows.len() > 8).then(|| {
                let mut rows: Vec<_> = native
                    .bindings
                    .rows
                    .iter()
                    .enumerate()
                    .map(|(index, row)| (row.boundary, index))
                    .collect();
                if !rows.is_sorted_by_key(|row| row.0) {
                    rows.sort_unstable_by_key(|row| row.0);
                }
                rows
            });
        let native_calling_index: Option<Vec<(&semantic_vocabulary::CallingAbiIdentity, usize)>> =
            (host.len() > 1 && native.calling.len() > 8).then(|| {
                let mut rows: Vec<_> = native
                    .calling
                    .iter()
                    .enumerate()
                    .map(|(index, application)| (&application.abi, index))
                    .collect();
                if !rows.is_sorted_by_key(|row| row.0) {
                    rows.sort_unstable_by_key(|row| row.0);
                }
                rows
            });
        let index_external_bindings = host.len() > 1 && external_bindings.len() > 8;
        let mut external_binding_index: Option<ExternalBindingIndex<'_>> = None;
        let mut host_requirements = Vec::new();
        let mut cached_profile: Option<target::TargetProfile> = None;
        for provision in &mut host {
            let target_vocabulary::BoundarySettlementRealization::NormalizedForeignCall(binding) =
                &provision.realization
            else {
                continue;
            };
            let boundary = if let Some(indexed) = &boundary_index {
                let entry_position = indexed.partition_point(|row| row.0 < provision.boundary);
                let Some(&(_, boundary_index)) = indexed
                    .get(entry_position)
                    .filter(|row| row.0 == provision.boundary)
                else {
                    return Err("runtime host provision lost its exact boundary declaration".into());
                };
                if indexed
                    .get(entry_position + 1)
                    .is_some_and(|next| next.0 == provision.boundary)
                {
                    return Err("runtime host provision repeats its boundary declaration".into());
                }
                &boundaries[boundary_index]
            } else {
                let mut matching = boundaries
                    .iter()
                    .filter(|boundary| boundary.id == provision.boundary);
                let boundary = matching
                    .next()
                    .ok_or("runtime host provision lost its exact boundary declaration")?;
                if matching.next().is_some() {
                    return Err("runtime host provision repeats its boundary declaration".into());
                }
                boundary
            };
            if let target_vocabulary::NormalizedForeignCallMechanism::CompilerImport {
                import,
                requirement_identity,
                selected_plan,
            } = &binding.mechanism
            {
                // Psi terminates its simulated process; only native code calls the OS.
                if input.target_context().map(|context| context.target())
                    != Some(import.locator().target().target_name())
                    || selected
                        .selected_requirement_row(requirement_identity)
                        .is_none_or(|(plan, _)| plan.identity_digest().as_bytes() != selected_plan)
                    || identities.text(boundary.identity) != Some(requirement_identity.as_ref())
                    || !binding.has_valid_entry_mechanism()
                    || terminal_semantics::closed_conformances::hosted_primitive_requirement(
                        module, boundary,
                    )?
                    .is_none()
                {
                    return Err(
                        "runtime process exit does not match the checked primitive and target"
                            .into(),
                    );
                }
                provision.realization = match import {
                    target_vocabulary::CompilerImport::WindowsProcessExit
                    | target_vocabulary::CompilerImport::WindowsArm64ProcessExit => {
                        target_vocabulary::BoundarySettlementRealization::Builtin(
                            target_vocabulary::HostedExitProcessI32Realization.into(),
                        )
                    }
                };
                continue;
            }
            let abi = module.calling_abi_identity(provision.boundary)?;
            let native_row = if let Some(indexed) = &native_row_index {
                let entry_position = indexed.partition_point(|row| row.0 < boundary.id);
                if let Some(&(_, row_index)) = indexed
                    .get(entry_position)
                    .filter(|row| row.0 == boundary.id)
                {
                    if indexed
                        .get(entry_position + 1)
                        .is_some_and(|next| next.0 == boundary.id)
                    {
                        return Err("runtime host provision has competing native bindings".into());
                    }
                    Some(&native.bindings.rows[row_index])
                } else {
                    None
                }
            } else {
                let mut native_rows = native
                    .bindings
                    .rows
                    .iter()
                    .filter(|row| row.boundary == boundary.id);
                let native_row = native_rows.next();
                if native_rows.next().is_some() {
                    return Err("runtime host provision has competing native bindings".into());
                }
                native_row
            };
            let calling_application = if let Some(row) = native_row {
                let profile = match cached_profile {
                    Some(profile) => profile,
                    None => {
                        let context = input
                            .target_context()
                            .ok_or("runtime native binding has no selected target")?;
                        let parsed =
                            target::TargetProfile::from_canonical_target_name(context.target())
                                .map_err(|error| error.to_string())?;
                        cached_profile = Some(parsed);
                        parsed
                    }
                };
                let application = if let Some(indexed) = &native_calling_index {
                    let entry_position = indexed.partition_point(|row| row.0 < &abi);
                    let Some(&(_, calling_index)) =
                        indexed.get(entry_position).filter(|row| row.0 == &abi)
                    else {
                        return Err(
                            "runtime native binding lost its unique calling application".into()
                        );
                    };
                    if indexed
                        .get(entry_position + 1)
                        .is_some_and(|next| next.0 == &abi)
                    {
                        return Err(
                            "runtime native binding lost its unique calling application".into()
                        );
                    }
                    &native.calling[calling_index]
                } else {
                    let mut applications = native
                        .calling
                        .iter()
                        .filter(|application| application.abi == abi);
                    applications
                        .next()
                        .filter(|_| applications.next().is_none())
                        .ok_or("runtime native binding lost its unique calling application")?
                };
                let execution = native_binding_admission::validate_native_binding_execution(
                    row,
                    native.bindings,
                    module,
                    profile,
                    application,
                )?;
                if !binding.matches_execution(
                    target_vocabulary::ExternalExecutionBinding::NativeBinding(execution),
                ) {
                    return Err(
                        "runtime native binding changed its admitted execution receipt".into(),
                    );
                }
                Some(application.clone())
            } else {
                let requirement = binding
                    .requirement_identity(selected.identities())
                    .ok_or("runtime foreign calling application lost its selected requirement")?;
                if !selected.selected_row_matches_requirement(
                    identities.text(boundary.identity).unwrap_or_default(),
                    requirement,
                    binding.provider_plan_report_identity(),
                ) {
                    return Err(
                        "runtime host provision lost its exact selected requirement row".into(),
                    );
                }
                let row = if index_external_bindings {
                    let index = external_binding_index.get_or_insert_with(|| {
                        ExternalBindingIndex::build(selected, external_bindings)
                    });
                    index
                        .unique_match(requirement, binding.provider_plan_report_identity())?
                        .map(|row_index| &external_bindings[row_index])
                } else {
                    let mut rows = external_bindings.iter().filter(|row| {
                        selected.selected_row_matches_requirement(
                            &row.requirement_identity,
                            requirement,
                            binding.provider_plan_report_identity(),
                        )
                    });
                    let row = rows.next();
                    if rows.next().is_some() {
                        return Err("runtime foreign calling application is ambiguous".into());
                    }
                    row
                };
                row.and_then(|row| row.calling_application(&abi)).cloned()
            };
            if let Some(application) = &calling_application {
                if Some(application.target) != binding.native_target()
                    || application.plan.plan() != &binding.boundary_entry_plan
                    || application.commitment == [0; 32]
                    || application.recomputed_commitment()? != application.commitment
                {
                    return Err(
                        "runtime foreign calling application differs from its admitted row".into(),
                    );
                }
            } else if binding.foreign_import_locator().is_some() {
                return Err(
                    "runtime foreign import lost its complete admitted calling application".into(),
                );
            }
            let native_adapter = binding.foreign_import_locator().map(|locator| {
                let application = calling_application.as_ref().ok_or_else(|| {
                    Arc::<str>::from(
                        "foreign runtime adapter has no retained complete calling application",
                    )
                })?;
                AdmittedRuntimeForeignCall::from_admission(boundary, application, locator)
                    .map_err(Arc::from)
            });
            host_requirements.push(RuntimeHostRequirement {
                boundary: boundary.id,
                boundary_identity: Arc::from(
                    identities
                        .text(boundary.identity)
                        .ok_or("runtime host provision lost its canonical requirement identity")?,
                ),
                selected_requirement_identity: Arc::from(
                    module
                        .boundary_machine(boundary.id)
                        .and_then(|boundary| boundary.declaration.as_ref())
                        .and_then(|declaration| identities.text(declaration.source.callable))
                        .ok_or("runtime host provision lost its declared requirement identity")?,
                ),
                source_contract: boundary
                    .declaration
                    .as_ref()
                    .ok_or("runtime host provision lost its checked contract")?
                    .source
                    .contract,
                binding: binding.clone(),
                calling_application,
                native_adapter,
            });
        }
        let requirements_sorted_by_boundary = host_requirements
            .windows(2)
            .all(|pair| pair[0].boundary <= pair[1].boundary);
        Ok(Self {
            selection_identities: selected.identities().clone(),
            installation: installation.cloned(),
            host,
            host_requirements,
            requirements_sorted_by_boundary,
            borrowed_storage_layouts: input.borrowed_storage().clone(),
        })
    }
}

impl<A> TerminalRuntimeHostProvisions<A> {
    fn first_requirement(&self, boundary: BoundaryMachineId) -> Option<&RuntimeHostRequirement<A>> {
        if self.requirements_sorted_by_boundary {
            let entry_position = self
                .host_requirements
                .partition_point(|row| row.boundary < boundary);
            self.host_requirements
                .get(entry_position)
                .filter(|row| row.boundary == boundary)
        } else {
            self.host_requirements
                .iter()
                .find(|row| row.boundary == boundary)
        }
    }

    fn unique_requirement(
        &self,
        boundary: BoundaryMachineId,
    ) -> Option<&RuntimeHostRequirement<A>> {
        if self.requirements_sorted_by_boundary {
            let entry_position = self
                .host_requirements
                .partition_point(|row| row.boundary < boundary);
            let row = self
                .host_requirements
                .get(entry_position)
                .filter(|row| row.boundary == boundary)?;
            self.host_requirements
                .get(entry_position + 1)
                .is_none_or(|next| next.boundary != boundary)
                .then_some(row)
        } else {
            let mut matching = self
                .host_requirements
                .iter()
                .filter(|row| row.boundary == boundary);
            matching.next().filter(|_| matching.next().is_none())
        }
    }

    /// Maps adapters in place while keeping per-boundary errors attached so an
    /// unused unsupported adapter does not fail the whole program.
    pub fn map_adapters<B>(
        self,
        mut transform: impl FnMut(A) -> Result<B, String>,
    ) -> TerminalRuntimeHostProvisions<B> {
        TerminalRuntimeHostProvisions {
            selection_identities: self.selection_identities,
            installation: self.installation,
            host: self.host,
            host_requirements: self
                .host_requirements
                .into_iter()
                .map(|row| RuntimeHostRequirement {
                    boundary: row.boundary,
                    boundary_identity: row.boundary_identity,
                    selected_requirement_identity: row.selected_requirement_identity,
                    source_contract: row.source_contract,
                    binding: row.binding,
                    calling_application: row.calling_application,
                    native_adapter: row.native_adapter.map(|adapter| {
                        adapter.and_then(|value| transform(value).map_err(Arc::from))
                    }),
                })
                .collect(),
            requirements_sorted_by_boundary: self.requirements_sorted_by_boundary,
            borrowed_storage_layouts: self.borrowed_storage_layouts,
        }
    }

    pub fn matches_host_requirement(
        &self,
        declaration: &terminal_psi::BoundaryMachineDeclaration,
        binding: &target_vocabulary::NormalizedForeignCallBinding,
        identities: &terminal_psi::TerminalIdentityTable,
    ) -> bool {
        self.unique_requirement(declaration.id).is_some_and(|row| {
            identities.text(declaration.identity) == Some(row.boundary_identity.as_ref())
                && declaration
                    .declaration
                    .as_ref()
                    .and_then(|declaration| identities.text(declaration.source.callable))
                    == Some(row.selected_requirement_identity.as_ref())
                && declaration
                    .declaration
                    .as_ref()
                    .map(|declaration| declaration.source.contract)
                    == Some(row.source_contract)
                && &row.binding == binding
        })
    }

    pub fn host_calling_application(
        &self,
        boundary: BoundaryMachineId,
    ) -> Option<&calling_conventions::BoundaryCallingApplication> {
        self.first_requirement(boundary)?
            .calling_application
            .as_ref()
    }

    pub const fn installation(
        &self,
    ) -> Option<&psi_provider_selections::AdmittedProviderSelections> {
        self.installation.as_ref()
    }
    pub const fn selection_identities(&self) -> &terminal_psi::TerminalIdentityTable {
        &self.selection_identities
    }
    pub fn host(&self) -> &[TerminalRuntimeHostProvision] {
        &self.host
    }
    pub fn borrowed_storage_layouts(&self) -> &[runtime_abi::NativeBorrowedStorageLayout] {
        &self.borrowed_storage_layouts
    }

    pub fn require_borrowed_storage_layouts(
        &self,
        candidate: &runtime_abi::NativeBorrowedStorageLayouts,
    ) -> Result<(), &'static str> {
        if candidate != &self.borrowed_storage_layouts {
            return Err("borrowed storage geometry differs from the admitted runtime input");
        }
        Ok(())
    }
}

impl<T> TerminalRuntimeHostProvisions<Arc<T>> {
    pub fn retained_foreign_adapters(&self) -> impl Iterator<Item = &Arc<T>> {
        self.host_requirements
            .iter()
            .filter_map(|row| row.native_adapter.as_ref()?.as_ref().ok())
    }

    pub fn host_native_foreign_adapter(
        &self,
        boundary: BoundaryMachineId,
    ) -> Option<Result<&T, &str>> {
        self.first_requirement(boundary)?
            .native_adapter
            .as_ref()
            .map(|adapter| adapter.as_ref().map(Arc::as_ref).map_err(Arc::as_ref))
    }
}

#[derive(Debug, Clone)]
pub struct TerminalCallableRuntimeProvisions<A> {
    identity: TerminalPsiIdentity,
    manifest: [u8; 32],
    entry: MachineId,
    target: target::TargetProfile,
    host: TerminalRuntimeHostProvisions<A>,
    scalar_applications: Option<AdmittedScalarApplications>,
}

impl<A> TerminalCallableRuntimeProvisions<A> {
    pub fn map_adapters<B>(
        self,
        transform: impl FnMut(A) -> Result<B, String>,
    ) -> TerminalCallableRuntimeProvisions<B> {
        TerminalCallableRuntimeProvisions {
            identity: self.identity,
            manifest: self.manifest,
            entry: self.entry,
            target: self.target,
            host: self.host.map_adapters(transform),
            scalar_applications: self.scalar_applications,
        }
    }

    pub fn admit(
        artifact: terminal_codec::TerminalArtifactView<'_>,
        input: AdmittedRuntimeInput<'_>,
        entry: MachineId,
        target: target::TargetProfile,
        host: TerminalRuntimeHostProvisions<A>,
    ) -> Result<Self, &'static str> {
        if artifact.module().machine(entry).is_none()
            || input.entry() != entry
            || host
                .installation()
                .is_some_and(|selection| selection.terminal_psi() != artifact.identity())
        {
            return Err("callable runtime provisions name another artifact or absent entry");
        }
        let scalar_applications =
            capture_scalar_applications(input, artifact.identity(), target, host.installation())?;
        host.require_borrowed_storage_layouts(input.borrowed_storage())?;
        Ok(Self {
            identity: artifact.identity(),
            manifest: input.manifest_identity(),
            entry,
            target,
            host,
            scalar_applications,
        })
    }
    pub const fn identity(&self) -> TerminalPsiIdentity {
        self.identity
    }

    pub fn matches_artifact(&self, artifact: &terminal_codec::CanonicalTerminalArtifact) -> bool {
        self.identity == artifact.view().identity()
            && &self.manifest == artifact.manifest().identity().as_bytes()
    }

    pub const fn entry(&self) -> MachineId {
        self.entry
    }
    pub const fn target(&self) -> target::TargetProfile {
        self.target
    }
    pub const fn host_provisions(&self) -> &TerminalRuntimeHostProvisions<A> {
        &self.host
    }

    pub fn scalar_applications(&self) -> Option<&AdmittedScalarApplications> {
        self.scalar_applications.as_ref()
    }
}

#[derive(Debug, Clone)]
pub struct NativeRuntimePlan<A> {
    identity: TerminalPsiIdentity, // Semantic identity of the admitted Terminal artifact.
    manifest: [u8; 32],            // Artifact manifest digest bound at admission.
    entry: MachineId,              // Semantic Terminal entry machine.
    native_entry: MachineId,       // Physical adapter machine if present, otherwise `entry`.
    selected_providers: [u8; 32],  // Digest of the closed selected-provider set.
    source_providers: [u8; 32],    // Digest of the source provider selection before closure.
    source_native_bindings: [u8; 32], // Digest of retained native bindings from `scope`.
    source_signature_identity: [u8; 32], // Checked entry signature digest.
    target_slot: target::ProgramEntrySlotDeclaration, // Target profile and entry slot declaration.
    target_provider_proposals: Vec<TerminalTargetProviderProposal>, // Retained target provider proposals.
    host_provisions: TerminalRuntimeHostProvisions<A>, // Verified host requirements and adapters.
    private_entry_ram: Vec<CheckedPrivateEntryRamRecipe>, // Checked private-RAM recipes for entry setup.
    scalar_applications: Option<AdmittedScalarApplications>, // Admitted scalar applications matching `installation`.
}

impl<A> NativeRuntimePlan<A> {
    pub fn map_adapters<B>(
        self,
        transform: impl FnMut(A) -> Result<B, String>,
    ) -> NativeRuntimePlan<B> {
        NativeRuntimePlan {
            identity: self.identity,
            manifest: self.manifest,
            entry: self.entry,
            native_entry: self.native_entry,
            selected_providers: self.selected_providers,
            source_providers: self.source_providers,
            source_native_bindings: self.source_native_bindings,
            source_signature_identity: self.source_signature_identity,
            target_slot: self.target_slot,
            target_provider_proposals: self.target_provider_proposals,
            host_provisions: self.host_provisions.map_adapters(transform),
            private_entry_ram: self.private_entry_ram,
            scalar_applications: self.scalar_applications,
        }
    }

    pub fn scalar_applications(&self) -> Option<&AdmittedScalarApplications> {
        self.scalar_applications.as_ref()
    }

    pub fn private_entry_ram(&self) -> &[CheckedPrivateEntryRamRecipe] {
        &self.private_entry_ram
    }
    pub fn matches_program_entry(
        &self,
        entry: &target_vocabulary::program_entry::ProgramEntryFacts,
    ) -> bool {
        let expected = entry
            .hosted_receiver
            .as_ref()
            .map_or(&[][..], |receiver| receiver.private_entry_ram());
        self.identity == entry.checked_entry.terminal_psi_identity()
            && self.entry == entry.checked_entry.terminal_entry()
            && self.source_signature_identity() == entry.checked_entry.source_signature_identity()
            && self.target_slot() == entry.source.target_slot()
            && self.private_entry_ram.len() == expected.len()
            && self
                .private_entry_ram
                .iter()
                .zip(expected)
                .all(|(recipe, facts)| {
                    recipe.terminal() == facts.terminal
                        && recipe.target() == facts.target
                        && recipe.input() == &facts.input
                        && recipe.parameter() == &facts.parameter
                        && recipe.schema() == facts.schema
                        && recipe.alignment() == facts.alignment
                        && recipe.correspondence() == &facts.correspondence
                        && recipe.contents() == facts.contents
                        && recipe.observation_header_bytes().as_slice() == facts.observation_header
                })
    }

    pub fn with_private_entry_ram(mut self, recipes: Vec<CheckedPrivateEntryRamRecipe>) -> Self {
        self.private_entry_ram = recipes;
        self
    }

    pub const fn host_provisions(&self) -> &TerminalRuntimeHostProvisions<A> {
        &self.host_provisions
    }

    pub fn matches_host_requirement(
        &self,
        declaration: &terminal_psi::BoundaryMachineDeclaration,
        binding: &target_vocabulary::NormalizedForeignCallBinding,
        identities: &terminal_psi::TerminalIdentityTable,
    ) -> bool {
        self.host_provisions
            .matches_host_requirement(declaration, binding, identities)
    }

    pub fn host_calling_application(
        &self,
        boundary: BoundaryMachineId,
    ) -> Option<&calling_conventions::BoundaryCallingApplication> {
        self.host_provisions.host_calling_application(boundary)
    }

    pub const fn identity(&self) -> TerminalPsiIdentity {
        self.identity
    }

    pub fn matches_artifact(&self, artifact: &terminal_codec::CanonicalTerminalArtifact) -> bool {
        self.identity == artifact.view().identity()
            && &self.manifest == artifact.manifest().identity().as_bytes()
    }

    /// True if this plan matches `program` (a physical adapter may have a different machine ID).
    pub fn matches_retained_program(
        &self,
        program: &target_bound_proposal::RetainedTerminalArtifact,
    ) -> bool {
        let proposal = program.native_realization_proposal();
        let Some(entry) = proposal.program_entry() else {
            return false;
        };
        let checked = entry.checked_entry();
        let physical = entry
            .physical_adapter()
            .map_or(checked.terminal_entry(), |adapter| adapter.machine());
        self.matches_artifact(program.artifact())
            && self.entry == checked.terminal_entry()
            && self.native_entry == physical
            && self.source_signature_identity == checked.source_signature_identity()
            && self.target_slot == entry.source().target_slot()
            && self.target_slot.owner == proposal.target_profile()
            && &self.source_providers == proposal.providers().selection.identity_digest().as_bytes()
            && self.source_native_bindings == proposal.providers().native_bindings.identity_digest()
    }

    pub fn matches_image(
        &self,
        artifact: &terminal_codec::CanonicalTerminalArtifact,
        native_entry: MachineId,
        profile: target::TargetProfile,
        selected_providers: &[u8; 32],
    ) -> bool {
        self.matches_artifact(artifact)
            && self.native_entry == native_entry
            && self.target_slot.owner == profile
            && &self.selected_providers == selected_providers
    }

    pub fn with_target_provider_proposals(
        mut self,
        proposals: Vec<TerminalTargetProviderProposal>,
    ) -> Self {
        self.target_provider_proposals = proposals;
        self
    }

    pub fn target_provider_proposals(&self) -> &[TerminalTargetProviderProposal] {
        &self.target_provider_proposals
    }

    pub fn borrowed_storage_layouts(&self) -> &[runtime_abi::NativeBorrowedStorageLayout] {
        self.host_provisions.borrowed_storage_layouts()
    }

    pub const fn entry(&self) -> MachineId {
        self.entry
    }

    pub const fn source_signature_identity(&self) -> [u8; 32] {
        self.source_signature_identity
    }

    pub const fn target_slot(&self) -> target::ProgramEntrySlotDeclaration {
        self.target_slot
    }

    pub const fn selection_identities(&self) -> &terminal_psi::TerminalIdentityTable {
        self.host_provisions.selection_identities()
    }

    pub const fn installation(
        &self,
    ) -> Option<&psi_provider_selections::AdmittedProviderSelections> {
        self.host_provisions.installation()
    }

    pub fn host(&self) -> &[TerminalRuntimeHostProvision] {
        self.host_provisions.host()
    }
}

impl NativeRuntimePlan<AdmittedRuntimeForeignCall> {
    pub fn admit(
        program_entry: NativeProgramEntrySettlement<'_>,
        input: AdmittedRuntimeInput<'_>,
        installation: Option<&psi_provider_selections::AdmittedProviderSelections>,
        host: Vec<TerminalRuntimeHostProvision>,
        providers: &target_bound_program::ScopedProviderSelection,
        external_bindings: &[calling_conventions::ExternalBindingRow],
        native: NativeBindingRuntimeInputs<'_>,
    ) -> Result<Self, String> {
        let checked = program_entry
            .checked_entry
            .ok_or("runtime provisions have no checked semantic entry")?;
        let target_slot = program_entry.source().target_slot();
        let native_entry = program_entry
            .physical_adapter()
            .map_or(checked.terminal_entry(), |adapter| adapter.machine());
        let scope = input.require_native_providers(providers, native.bindings)?;
        let selected = providers.selection();
        if scope.checked_entry() != Some(checked)
            || scope.reach().entry() != native_entry
            || scope.reach().target_context().target() != target_slot.owner.target_name()
            || scope.reach().target_context().terminal_psi() != checked.terminal_psi_identity()
            || input.entry() != native_entry
            || checked.source_signature_identity() != program_entry.source().identity().bytes()
            || program_entry
                .physical_adapter()
                .is_some_and(|adapter| adapter.terminal() != checked.terminal_psi_identity())
        {
            return Err("runtime provisions name another admitted entry".into());
        }
        let scalar_applications = capture_scalar_applications(
            input,
            checked.terminal_psi_identity(),
            target_slot.owner,
            installation,
        )?;
        let host_provisions = TerminalRuntimeHostProvisions::admit(
            installation,
            host,
            input,
            selected,
            external_bindings,
            native,
        )?;
        Ok(Self {
            private_entry_ram: Vec::new(),
            scalar_applications,
            identity: checked.terminal_psi_identity(),
            manifest: input.manifest_identity(),
            entry: checked.terminal_entry(),
            native_entry,
            selected_providers: scope.selected_provider_closure(),
            source_providers: *scope
                .source_provider_selection()
                .identity_digest()
                .as_bytes(),
            source_native_bindings: scope.source_native_bindings(),
            source_signature_identity: checked.source_signature_identity(),
            target_slot,
            target_provider_proposals: Vec::new(),
            host_provisions,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::ExternalBindingIndex;
    use build_providers::selections::SelectedProviderPlanFacts;
    use calling_conventions::{ExternalBindingKind, ExternalBindingRow};

    fn external_row(requirement: &str) -> ExternalBindingRow {
        ExternalBindingRow {
            target_name: "macos_arm64".into(),
            trait_name: "Host".into(),
            method: requirement.into(),
            requirement_identity: requirement.into(),
            provider_type: "Provider".into(),
            calling_applications: Vec::new(),
            binding: ExternalBindingKind::Syscall { number: 1 },
        }
    }

    #[test]
    fn external_binding_index_matches_linear_target_semantics() {
        let targets: Vec<(&str, Option<u64>, usize)> = vec![
            ("req_pinned_dup", Some(10), 0),
            ("req_unique_wild", None, 1),
            ("req_unique_pinned", Some(20), 2),
            ("req_unique_pinned", Some(30), 3),
            ("req_wild_and_pinned", None, 4),
            ("req_wild_and_pinned", Some(40), 5),
            ("req_pinned_dup", Some(10), 6),
            ("req_wild_dup", None, 7),
            ("req_wild_dup", None, 8),
            ("req_extra", Some(50), 9),
        ];
        let index = ExternalBindingIndex::from_targets(targets.iter().copied());
        let linear = |requirement: &str, plan_id: u64| -> Result<Option<usize>, &'static str> {
            let mut matches = targets
                .iter()
                .filter(|&&(req, plan, _)| {
                    req == requirement && plan.is_none_or(|id| id == plan_id)
                })
                .map(|&(_, _, idx)| idx);
            let first = matches.next();
            if matches.next().is_some() {
                return Err("runtime foreign calling application is ambiguous");
            }
            Ok(first)
        };

        let queries = [
            ("req_absent", 10),
            ("req_unique_wild", 99),
            ("req_unique_pinned", 20),
            ("req_unique_pinned", 30),
            ("req_unique_pinned", 99),
            ("req_wild_and_pinned", 40),
            ("req_wild_and_pinned", 41),
            ("req_pinned_dup", 10),
            ("req_pinned_dup", 11),
            ("req_wild_dup", 10),
            ("req_extra", 50),
        ];
        for (req, plan_id) in queries {
            assert_eq!(
                index.unique_match(req, plan_id),
                linear(req, plan_id),
                "mismatch for ({req}, {plan_id})"
            );
        }
        assert_eq!(index.unique_match("req_unique_wild", 99), Ok(Some(1)));
        assert_eq!(index.unique_match("req_unique_pinned", 20), Ok(Some(2)));
        assert_eq!(index.unique_match("req_unique_pinned", 30), Ok(Some(3)));
        assert_eq!(index.unique_match("req_unique_pinned", 99), Ok(None));
        assert!(index.unique_match("req_wild_and_pinned", 40).is_err());
        assert_eq!(index.unique_match("req_wild_and_pinned", 41), Ok(Some(4)));
        assert!(index.unique_match("req_pinned_dup", 10).is_err());
        assert!(index.unique_match("req_wild_dup", 10).is_err());
    }

    #[test]
    fn external_binding_index_build_matches_selected_facts_linear_scan() {
        let selected = SelectedProviderPlanFacts::default();
        let rows: Vec<ExternalBindingRow> = (0..12)
            .map(|requirement_index| {
                let name = if requirement_index == 11 {
                    "req_03".to_owned()
                } else {
                    format!("req_{requirement_index:02}")
                };
                external_row(&name)
            })
            .collect();
        let index = ExternalBindingIndex::build(&selected, &rows);
        for query in ["req_00", "req_03", "req_07", "req_10", "req_missing"] {
            let mut linear = rows.iter().enumerate().filter(|(_, row)| {
                selected.selected_row_matches_requirement(&row.requirement_identity, query, 777)
            });
            let expected = match (linear.next(), linear.next()) {
                (None, _) => Ok(None),
                (Some((idx, _)), None) => Ok(Some(idx)),
                (Some(_), Some(_)) => Err("runtime foreign calling application is ambiguous"),
            };
            assert_eq!(index.unique_match(query, 777), expected);
        }
    }
}
