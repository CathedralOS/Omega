//! Receive source and saved Psi publications for the ordinary native driver.
// Support module for `driver::inputs`: entry points that turn source-built,
// side-table, or saved Psi publications into a `NativeProgram` and enforce
// saved-Psi policy boundaries for unsafe native borrows.

use artifacts::compile_timings::{CompileTimings, StageMeta};
use diagnostics::Diagnostic;
use provider_admission::ExecutionEngine;
use provider_realization::NativeApplicationSettings;
use std::sync::Arc;

/// A saved publication carries its declaration custody, not the source
/// Build's grants for each selected Product dependency.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ProductPolicySource {
    SourceBuild,
    SavedPsi,
}

impl ProductPolicySource {
    pub(crate) fn admit_native_emission(
        self,
        artifact: &terminal_codec::CanonicalTerminalArtifact,
        reached: &[semantic_vocabulary::MachineId],
    ) -> Result<(), Vec<Diagnostic>> {
        if self == Self::SourceBuild {
            return Ok(());
        }
        let module = artifact.semantic_module();
        for &machine in reached {
            let body = module.machine(machine).ok_or_else(|| {
                vec![
                    Diagnostic::error("native reach names a missing Psi machine")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::SavedPsiPolicyMissing),
                ]
            })?;
            for operation in body.operations() {
                let Some((name, atoms)) =
                    terminal_semantics::storage::native_borrows::required_authority(
                        module, operation,
                    )
                    .map_err(|reason| {
                        vec![Diagnostic::error(reason).with_refusal_kind(
                            diagnostics::NativeRefusalKind::SavedPsiPolicyMissing,
                        )]
                    })?
                else {
                    continue;
                };
                let reach = std::iter::once("Unsafe")
                    .chain(atoms.iter().map(|atom| atom.name()))
                    .collect::<Vec<_>>()
                    .join(" + ");
                let caller = artifact
                    .publication_metadata()
                    .map(|metadata| metadata.machine_provenance().label(machine))
                    .unwrap_or_else(|| format!("Psi machine {machine}"));
                return Err(vec![
                    Diagnostic::error(format!(
                        "saved Psi has no source Build policy for {name} ({reach}) in {caller}; build the original source Product to check its unsafe grants and dependency ceilings"
                    ))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::SavedPsiPolicyMissing),
                ]);
            }
        }
        Ok(())
    }
}

/// Target, permissions and installations explicitly supplied by the receiving host.
pub struct SavedProgramTarget<'a> {
    pub profile: target::TargetProfile,
    pub requested_boundaries: Vec<semantic_vocabulary::BoundaryMachineId>,
    pub installation: host_provider_inputs::TargetProviderInstallation,
    pub application: target::NativeApplicationMetadata,
    pub optimizations: &'a optimization_core::OptimizationSelections,
    pub behavior_exclusions: &'a [build_model::behavior_exclusions::PublishedBehaviorExclusion],
    pub x86_features: target::X86FeatureSet,
    pub x86_scalar_fma_provider: Option<target::AdmittedX86ScalarFmaProvider>,
}

pub struct SourceNativeTarget<'a> {
    pub profile: target::TargetProfile,
    pub settings: NativeApplicationSettings<'a>,
    /// Receiving execution in an isolated domain supplies only these physical classes
    /// and has no ambient foreign-call adapter.
    pub isolated_execution_grant: Option<provider_admission::IsolatedExecutionGrant>,
    pub package_permissions: Option<declaration_scope::ProductDeclarationScope>,
    pub semantic_bindings: Arc<[build_providers::acceptance::AcceptedSemanticBinding]>,
    pub installation_assumptions: Vec<installation_conditions::InstallationEnvironmentAssumption>,
}

/// Package review preserves sealed deployment choices and review obligations.
/// A source program closes its own roots under the requested engine and target.
/// Verified provider reach closure already computed for the same in-process
/// compilation and canonical artifact identity during dependency admission.
pub struct PrecomputedProgramReach {
    pub identity: terminal_psi::TerminalPsiIdentity,
    pub target: Arc<str>,
    pub demand_roots: Vec<semantic_vocabulary::MachineId>,
    pub selected_requirements: Vec<semantic_vocabulary::BoundaryMachineId>,
    pub selected_covered_by_entries: bool,
    pub numeric_support: Option<language_core::float_operations::NumericTargetCapabilities>,
    pub closed: psi_provider_selections::logical_reach::ClosedLogicalProviderReach,
    pub analyses: Option<terminal_semantics::module_analyses::ReusableModuleAnalyses>,
}

pub enum SourceProviderInput {
    Deployment(Box<provider_demand::PublishedTargetProviders>),
    Program(Vec<build_model::receipts::NativeBindingMaterialization>),
}

/// Determine the checked target supply for a package, including an entryless library.
/// Selecting providers does not require a process-entry ABI.
pub fn review_source_providers(
    authorization: psi_authorization::AuthorizedTerminalArtifact,
    supply: SourceProviderInput,
    target: SourceNativeTarget<'_>,
    components: impl IntoIterator<
        Item = (
            semantic_vocabulary::PackageKeyIdentity,
            Arc<component_description::VerifiedComponent>,
        ),
    >,
    package: semantic_vocabulary::PackageKeyIdentity,
) -> Result<
    (
        provider_realization::SelectedProviderResult,
        Option<Vec<u8>>,
    ),
    Vec<Diagnostic>,
> {
    let (issued, _) = source_demand(
        &authorization,
        target.profile,
        ExecutionEngine::Native,
        &[],
        target.package_permissions,
        target.semantic_bindings,
        supply,
    )?;
    let artifact = Arc::clone(authorization.shared_artifact());
    let selected =
        match provider_realization::bind(provider_realization::PublishedProviderSelection {
            authorization: authorization.into(),
            demand: issued,
            components: components.into_iter().collect(),
        }) {
            Ok(selection) => selection.result().clone(),
            Err(provider_realization::TargetPreparationError::IncompleteSupply(missing)) => {
                provider_realization::SelectedProviderResult::review_library(missing)?
            }
            Err(error) => return Err(error.into()),
        };
    let interfaces = &artifact.semantic_module().interfaces;
    let needs_description = !interfaces.provider_exports.is_empty()
        || interfaces
            .provider_candidates
            .iter()
            .any(|candidate| candidate.source_candidate_package_identity == Some(package));
    let description = if needs_description {
        Some(
            provider_admission::describe_portable_component(&artifact, selected.plans()).map_err(
                |error| {
                    vec![Diagnostic::error(error.to_string()).with_refusal_kind(
                        diagnostics::NativeRefusalKind::NativeInputAdmissionFailed,
                    )]
                },
            )?,
        )
    } else {
        None
    };
    Ok((selected, description))
}

/// Prepare the complete source cohort, including a program with no additional roots.
pub fn prepare_source_cohort_program_with_timings(
    authorization: psi_authorization::AuthorizedTerminalArtifact,
    exclusions: &[build_model::behavior_exclusions::PublishedBehaviorExclusion],
    native_bindings: Vec<build_model::receipts::NativeBindingMaterialization>,
    publish: impl FnMut(
        semantic_vocabulary::PackageKeyIdentity,
        target::TargetProfile,
    ) -> Result<super::components::ComponentSourcePublication, Vec<Diagnostic>>,
    target: SourceNativeTarget<'_>,
    engine: ExecutionEngine,
    test_entries: &[semantic_vocabulary::MachineId],
    timings: &mut CompileTimings,
    receive: impl FnOnce(&crate::NativeProgram) -> Result<(), Vec<Diagnostic>>,
) -> Result<crate::NativeProgram, provider_realization::TargetPreparationError> {
    prepare_source_cohort_program_with_reach_and_timings(
        authorization,
        exclusions,
        native_bindings,
        None,
        publish,
        target,
        engine,
        test_entries,
        timings,
        receive,
    )
}

/// Prepare the complete source cohort, reusing a verified [`PrecomputedProgramReach`]
/// when its canonical identity, target, roots, numeric capabilities, and boundary
/// coverage match exactly.
#[allow(clippy::too_many_arguments)]
pub fn prepare_source_cohort_program_with_reach_and_timings(
    authorization: psi_authorization::AuthorizedTerminalArtifact,
    exclusions: &[build_model::behavior_exclusions::PublishedBehaviorExclusion],
    native_bindings: Vec<build_model::receipts::NativeBindingMaterialization>,
    precomputed_reach: Option<PrecomputedProgramReach>,
    publish: impl FnMut(
        semantic_vocabulary::PackageKeyIdentity,
        target::TargetProfile,
    ) -> Result<super::components::ComponentSourcePublication, Vec<Diagnostic>>,
    target: SourceNativeTarget<'_>,
    engine: ExecutionEngine,
    test_entries: &[semantic_vocabulary::MachineId],
    timings: &mut CompileTimings,
    receive: impl FnOnce(&crate::NativeProgram) -> Result<(), Vec<Diagnostic>>,
) -> Result<crate::NativeProgram, provider_realization::TargetPreparationError> {
    let (issued, packages) = timings.record_result(
        StageMeta::new("Native 00 demand", "PublishedPsi", "IssuedDemand"),
        || {
            source_demand_with_reach(
                &authorization,
                target.profile,
                engine,
                test_entries,
                target.package_permissions,
                target.semantic_bindings,
                SourceProviderInput::Program(native_bindings),
                precomputed_reach,
            )
        },
    )?;
    let supplied = super::components::verify(packages, target.profile, publish)?;
    let program = prepare_issued_program(
        authorization.into(),
        ProductPolicySource::SourceBuild,
        issued,
        supplied,
        target.settings,
        exclusions,
        test_entries.get(1..).unwrap_or_default(),
        target.installation_assumptions,
        target.isolated_execution_grant,
        timings,
    )?;
    receive(&program)?;
    Ok(program)
}

fn source_demand(
    authorization: &psi_authorization::AuthorizedTerminalArtifact,
    profile: target::TargetProfile,
    engine: ExecutionEngine,
    test_entries: &[semantic_vocabulary::MachineId],
    permissions: Option<declaration_scope::ProductDeclarationScope>,
    bindings: Arc<[build_providers::acceptance::AcceptedSemanticBinding]>,
    supply: SourceProviderInput,
) -> Result<
    (
        provider_demand::IssuedProviderDemand<terminal_codec::TerminalArtifactIdentity>,
        Vec<semantic_vocabulary::PackageKeyIdentity>,
    ),
    Vec<Diagnostic>,
> {
    source_demand_with_reach(
        authorization,
        profile,
        engine,
        test_entries,
        permissions,
        bindings,
        supply,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn source_demand_with_reach(
    authorization: &psi_authorization::AuthorizedTerminalArtifact,
    profile: target::TargetProfile,
    engine: ExecutionEngine,
    test_entries: &[semantic_vocabulary::MachineId],
    permissions: Option<declaration_scope::ProductDeclarationScope>,
    bindings: Arc<[build_providers::acceptance::AcceptedSemanticBinding]>,
    supply: SourceProviderInput,
    precomputed_reach: Option<PrecomputedProgramReach>,
) -> Result<
    (
        provider_demand::IssuedProviderDemand<terminal_codec::TerminalArtifactIdentity>,
        Vec<semantic_vocabulary::PackageKeyIdentity>,
    ),
    Vec<Diagnostic>,
> {
    let artifact = authorization.shared_artifact();
    let (demand, reusable_analyses) = match supply {
        SourceProviderInput::Deployment(publication) => {
            (publication.receive(artifact, profile.target_name())?, None)
        }
        SourceProviderInput::Program(native_bindings) => close_program_demand(
            artifact,
            profile,
            engine,
            test_entries,
            native_bindings,
            precomputed_reach,
        )?,
    };
    let packages = demand.independent_packages().map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::ComponentSupplyInvalid),
        ]
    })?;
    let issued = provider_demand::IssuedProviderDemand::from_publication(
        artifact.manifest().identity(),
        Arc::clone(artifact),
        Some(profile),
        demand,
        permissions,
        bindings,
    )?
    .with_shared_analyses(reusable_analyses);
    Ok((issued, packages))
}

fn close_program_demand(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    profile: target::TargetProfile,
    engine: ExecutionEngine,
    test_entries: &[semantic_vocabulary::MachineId],
    native_bindings: Vec<build_model::receipts::NativeBindingMaterialization>,
    precomputed_reach: Option<PrecomputedProgramReach>,
) -> Result<
    (
        provider_demand::SourceProviderDemand,
        Option<terminal_semantics::module_analyses::ReusableModuleAnalyses>,
    ),
    Vec<Diagnostic>,
> {
    let module = artifact.semantic_module();
    let target_name = profile.target_name();
    let mut roots = OrderedUniqueMachines::with_capacity(1);
    if let Ok(contract) = module.program_entry_contract(target_name) {
        roots.insert(contract.entry);
    } else if let Some(semantic_vocabulary::TargetMachineCallable::Machine(entry)) = module.entry {
        roots.insert(entry);
    }
    if let Some(metadata) = artifact.publication_metadata() {
        for export in metadata.exported_machines() {
            if export.target.as_ref() == target_name {
                roots.insert(export.machine);
            }
        }
        for data in metadata.exported_data() {
            if data.target.as_ref() == target_name {
                for relocation in &data.relocations {
                    roots.insert(relocation.target_machine);
                }
            }
        }
    }
    // Test admission also supplies process exits for the retained Psi image.
    // A single test still has this obligation even though it adds no extra root.
    for &entry in test_entries {
        roots.insert(entry);
    }
    let roots = roots.into_vec();
    let mut requested_boundaries = if engine == ExecutionEngine::Psi || !test_entries.is_empty() {
        target_bound_program::NativeScopeSource::provider_exit_boundaries(module)
    } else {
        Vec::new()
    };
    if let Ok(contract) = module.program_entry_contract(target_name)
        && let Ok(schema) =
            module.service_schema(contract.schema_declaration, contract.schema_application)
    {
        let bound_slot = profile
            .entry_slot_for_boundary_schema(schema.surface.identity_text(schema.surface.trait_name))
            .unwrap_or_else(|| profile.program_entry_slot());
        if bound_slot.schema != target::ProgramEntrySchema::UefiPhysicalImage
            && let Some(arrival) = bound_slot.physical_arrival_requirement
            && let Ok(method) = schema.surface.entry_requirement(arrival)
        {
            let requirement = schema.surface.identity_text(method.requirement_identity);
            let target_prefix = format!("targets::{target_name}::");
            let matches_req = |candidate_req: &str| {
                candidate_req == requirement
                    || requirement
                        .strip_prefix(target_prefix.as_str())
                        .is_some_and(|local| candidate_req == local)
            };
            let candidates = &module.interfaces.provider_candidates;
            for choice in module
                .interfaces
                .provider_selections
                .iter()
                .filter(|choice| choice.target.as_ref() == target_name)
            {
                if let Ok(chosen_schema) =
                    module.service_schema(choice.schema_declaration, choice.schema_application)
                {
                    let chosen = &chosen_schema.surface;
                    if !candidates.is_empty()
                        && chosen.methods.iter().any(|method| {
                            matches_req(chosen.identity_text(method.requirement_identity))
                        })
                    {
                        requested_boundaries.extend(candidates.iter().filter_map(|candidate| {
                            (candidate.provider_identity == choice.provider_identity
                                && candidate.provider_declaration.identity()
                                    == choice.provider_declaration
                                && module
                                    .identities
                                    .text(candidate.source_requirement_identity)
                                    .is_some_and(matches_req))
                            .then_some(candidate.boundary)
                        }));
                    }
                }
            }
        }
    }
    if requested_boundaries.len() > 1 {
        requested_boundaries.sort_unstable();
        requested_boundaries.dedup();
    }
    let numeric_support = profile.numeric_source_capabilities();
    let identity = artifact.view().identity();
    let mut normalized_roots = roots.clone();
    if normalized_roots.len() > 1 {
        if !normalized_roots.is_sorted() {
            normalized_roots.sort_unstable();
        }
        normalized_roots.dedup();
    }
    let mut carried_analyses = None;
    let reused = precomputed_reach.and_then(|precomputed| {
        if precomputed.identity != identity {
            return None;
        }
        let boundaries_match = precomputed.selected_requirements == requested_boundaries
            || (precomputed.selected_covered_by_entries
                && requested_boundaries.iter().all(|boundary| {
                    precomputed
                        .closed
                        .requirements()
                        .binary_search(boundary)
                        .is_ok()
                }));
        if precomputed.target.as_ref() == target_name
            && precomputed.demand_roots == normalized_roots
            && precomputed.numeric_support.as_ref() == Some(&numeric_support)
            && boundaries_match
        {
            Some((precomputed.closed, precomputed.analyses))
        } else {
            carried_analyses = precomputed.analyses;
            None
        }
    });
    let (closed, reusable_analyses) = match reused {
        Some(pair) => pair,
        None => {
            let provider_reach =
                psi_provider_selections::logical_reach::ProviderReach::with_identity_and_analyses(
                    module,
                    identity,
                    carried_analyses,
                );
            let closed = provider_reach
                .close(
                    psi_provider_selections::logical_reach::ProviderClosureRequest {
                        target: target_name,
                        entry_roots: &roots,
                        selected_requirements: &requested_boundaries,
                        numeric_support: Some(&numeric_support),
                        analyses: None,
                    },
                )?
                .closed;
            let reusable_analyses = provider_reach.into_reusable_analyses();
            (closed, reusable_analyses)
        }
    };
    let requirements = closed.requirements();
    let mut labels = Vec::with_capacity(requirements.len());
    for id in requirements {
        if let Some(boundary) = module.boundary_machine(*id)
            && let Some(text) = module.identities.text(boundary.identity)
        {
            labels.push((*id, Arc::from(text)));
        }
    }
    Ok((
        provider_demand::SourceProviderDemand::Target {
            closed,
            labels,
            bindings: native_bindings.into_iter().map(Ok).collect(),
            review: None,
        },
        reusable_analyses,
    ))
}

pub fn prepare_saved_program(
    authorization: psi_authorization::AuthorizedTerminalArtifact,
    target: SavedProgramTarget<'_>,
) -> Result<crate::NativeProgram, Vec<Diagnostic>> {
    prepare_saved_program_with_timings(
        authorization,
        target,
        ExecutionEngine::Native,
        &[],
        &mut Default::default(),
    )
}

pub fn prepare_saved_program_with_timings(
    authorization: psi_authorization::AuthorizedTerminalArtifact,
    target: SavedProgramTarget<'_>,
    engine: ExecutionEngine,
    test_entries: &[semantic_vocabulary::MachineId],
    timings: &mut CompileTimings,
) -> Result<crate::NativeProgram, Vec<Diagnostic>> {
    prepare_admitted_saved_program(authorization.into(), target, engine, test_entries, timings)
}

/// Prepare saved Psi the host admitted only for contained interpretation.
/// The result supports runtime admission alone: optimization, image emission,
/// component emission and foreign-adapter compilation refuse it.
pub fn prepare_contained_saved_program(
    contained: psi_authorization::ContainedTerminalArtifact,
    target: SavedProgramTarget<'_>,
) -> Result<crate::NativeProgram, Vec<Diagnostic>> {
    prepare_admitted_saved_program(
        contained.into(),
        target,
        ExecutionEngine::Psi,
        &[],
        &mut Default::default(),
    )
}

fn prepare_admitted_saved_program(
    authorization: psi_authorization::AdmittedTerminalArtifact,
    target: SavedProgramTarget<'_>,
    engine: ExecutionEngine,
    test_entries: &[semantic_vocabulary::MachineId],
    timings: &mut CompileTimings,
) -> Result<crate::NativeProgram, Vec<Diagnostic>> {
    let extra_roots = test_entries.get(1..).unwrap_or_default();
    let issued = if let Some(shared) = target.application.foreign_shared_library.as_ref() {
        let roots = resolve_saved_shared_library_roots(
            authorization.shared_artifact(),
            target.profile,
            shared,
        )?;
        provider_demand::IssuedProviderDemand::from_saved_shared_library(
            authorization.shared_artifact(),
            target.profile,
            &roots,
            target.requested_boundaries,
            target.installation,
        )?
    } else {
        let mut requested = target.requested_boundaries;
        if engine == ExecutionEngine::Psi || !test_entries.is_empty() {
            requested.extend(
                target_bound_program::NativeScopeSource::provider_exit_boundaries(
                    authorization.artifact().semantic_module(),
                ),
            );
        }
        provider_demand::IssuedProviderDemand::from_saved_program(
            authorization.shared_artifact(),
            target.profile,
            extra_roots,
            requested,
            target.installation,
        )?
    };
    prepare_issued_program(
        authorization,
        ProductPolicySource::SavedPsi,
        issued,
        Default::default(),
        NativeApplicationSettings {
            application: target.application,
            optimizations: target.optimizations,
            x86_features: target.x86_features,
            x86_scalar_fma_provider: target.x86_scalar_fma_provider,
        },
        target.behavior_exclusions,
        extra_roots,
        Vec::new(),
        None,
        timings,
    )
    .map_err(Into::into)
}

fn resolve_saved_shared_library_roots(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    profile: target::TargetProfile,
    shared: &target::ForeignSharedLibraryRequest,
) -> Result<Vec<semantic_vocabulary::MachineId>, Vec<Diagnostic>> {
    let refuse = |reason: String| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
        ]
    };
    let publication = artifact.publication_metadata().ok_or_else(|| {
        refuse("saved Psi lacks entry declaration owners; recompile it to publish them".into())
    })?;
    let module = artifact.semantic_module();
    let provenance = publication.machine_provenance();
    let target_name = profile.target_name();
    let mut roots = OrderedUniqueMachines::with_capacity(shared.exports.len());
    for export in &shared.exports {
        let path = export.declaration_path.as_str();
        let matching_data = publication.exported_object(target_name, path);
        let explicit = match &export.target {
            target::ForeignSharedLibraryExportTarget::Function { machine_id } => Some(*machine_id),
            target::ForeignSharedLibraryExportTarget::Unresolved
            | target::ForeignSharedLibraryExportTarget::Data { .. } => None,
        };
        let matching_machine = publication
            .selected_export_machine(target_name, path, explicit)
            .filter(|&machine| module.machine(machine).is_some());
        match (matching_data, matching_machine) {
            (Some(data), None) => {
                for reloc in &data.relocations {
                    roots.insert(reloc.target_machine);
                }
            }
            (None, Some(machine_id)) => {
                roots.insert(machine_id);
            }
            (Some(_), Some(_)) => {
                return Err(refuse(format!(
                    "shared library export `{path}` matches both a lowered machine and a data object for target `{target_name}`"
                )));
            }
            _ => {
                return Err(refuse(format!(
                    "shared library export `{path}` did not resolve to one lowered machine or data object for target `{target_name}`"
                )));
            }
        }
    }
    let mut roots = roots.into_vec();
    // A data-only shared library has no exported function roots, so we fall
    // back to the synthetic data anchor (or a Unit/first machine) to keep the
    // module's execution scope nonempty.
    if roots.is_empty() && !shared.exports.is_empty() {
        let anchor = module
            .machines
            .iter()
            .find(|machine| {
                provenance
                    .exact_name(machine.id)
                    .is_some_and(|name| name == "@foreign-shared-library-data-anchor")
            })
            .or_else(|| {
                module.machines.iter().find(|machine| {
                    machine.parameters.is_empty()
                        && machine.structural_parameters.is_empty()
                        && machine.result == terminal_psi::TerminalMachineResult::Unit
                })
            })
            .or_else(|| module.machines.first());
        if let Some(machine) = anchor {
            roots.push(machine.id);
        }
    }
    Ok(roots)
}

const ORDERED_UNIQUE_INLINE_LIMIT: usize = 16;

fn mix_machine_id(raw: u64) -> usize {
    let mut mixed = raw.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    (mixed ^ (mixed >> 31)) as usize
}

// Preserves first-seen order while avoiding heap hash-table allocation for
// <=16 unique machine IDs; spills to a power-of-two linear-probing table past
// `ORDERED_UNIQUE_INLINE_LIMIT`.
struct OrderedUniqueMachines {
    ordered: Vec<semantic_vocabulary::MachineId>,
    table: Vec<Option<u64>>, // Empty while inline; power-of-two length >= 64 once spilled.
}

impl OrderedUniqueMachines {
    fn with_capacity(capacity: usize) -> Self {
        Self {
            ordered: Vec::with_capacity(capacity),
            table: Vec::new(),
        }
    }

    fn insert_slot(slots: &mut [Option<u64>], raw: u64) -> bool {
        let mask = slots.len() - 1;
        let mut slot_index = mix_machine_id(raw) & mask;
        loop {
            match slots[slot_index] {
                Some(existing) if existing == raw => return false,
                Some(_) => slot_index = (slot_index + 1) & mask,
                None => {
                    slots[slot_index] = Some(raw);
                    return true;
                }
            }
        }
    }

    fn insert(&mut self, id: semantic_vocabulary::MachineId) {
        let raw = id.get();
        if self.table.is_empty() {
            if self.ordered.contains(&id) {
                return;
            }
            if self.ordered.len() < ORDERED_UNIQUE_INLINE_LIMIT {
                self.ordered.push(id);
                return;
            }
            let mut slots = vec![None; 64];
            for &existing in &self.ordered {
                let _ = Self::insert_slot(&mut slots, existing.get());
            }
            self.table = slots;
        }
        if (self.ordered.len() + 1) * 4 >= self.table.len() * 3 {
            let mut grown = vec![None; self.table.len() * 2];
            for existing in self.table.iter().flatten().copied() {
                let _ = Self::insert_slot(&mut grown, existing);
            }
            self.table = grown;
        }
        if Self::insert_slot(&mut self.table, raw) {
            self.ordered.push(id);
        }
    }

    fn into_vec(self) -> Vec<semantic_vocabulary::MachineId> {
        self.ordered
    }
}

/// Admit an issued target demand against its authorized Psi, then use its selected
/// providers and application settings to prepare one native invocation.
fn prepare_issued_program<Publisher>(
    authorization: psi_authorization::AdmittedTerminalArtifact,
    policy_source: ProductPolicySource,
    issued: provider_demand::IssuedProviderDemand<Publisher>,
    components: super::components::VerifiedSuppliers,
    settings: NativeApplicationSettings<'_>,
    behavior_exclusions: &[build_model::behavior_exclusions::PublishedBehaviorExclusion],
    cohort_extra_roots: &[semantic_vocabulary::MachineId],
    installation_assumptions: Vec<installation_conditions::InstallationEnvironmentAssumption>,
    isolated_execution_grant: Option<provider_admission::IsolatedExecutionGrant>,
    timings: &mut CompileTimings,
) -> Result<crate::NativeProgram, provider_realization::TargetPreparationError> {
    let psi_bytes = timings
        .is_enabled()
        .then(|| authorization.artifact().semantic_bytes().len() as u64);
    let psi_ops = timings
        .is_enabled()
        .then(|| authorization.artifact().semantic_module().operation_count());
    let descriptions = components
        .iter()
        .map(|(package, supplier)| (*package, Arc::clone(&supplier.component)))
        .collect();
    let (terminal, permissions) = timings.record_result_counted(
        StageMeta::new("Native 01 binding", "IssuedDemand", "BoundProgram"),
        || {
            provider_realization::bind(provider_realization::PublishedApplicationBinding {
                cohort_extra_roots,
                authorization,
                demand: issued,
                settings,
                components: descriptions,
                behavior_exclusions,
            })
        },
        |result| {
            let input = psi_bytes.unwrap_or(0);
            match result {
                Ok(_) => artifacts::compile_timings::BoundaryCounts::new(
                    input,
                    "psi_bytes",
                    psi_ops.unwrap_or(0),
                    "psi_ops",
                ),
                Err(_) => artifacts::compile_timings::BoundaryCounts::input(input, "psi_bytes"),
            }
        },
    )?;
    Ok(crate::NativeProgram {
        terminal,
        policy_source,
        suppliers: components,
        permissions,
        terminal_authority_policy: None,
        terminal_authority_permission_policy: None,
        isolated_execution_grant,
        installation_assumptions,
    })
}

#[cfg(test)]
mod tests {
    use super::OrderedUniqueMachines;
    use semantic_vocabulary::MachineId;

    #[test]
    fn ordered_unique_machines_preserves_order_inline_and_spilled() {
        let mut set = OrderedUniqueMachines::with_capacity(4);
        let mut expected = Vec::new();
        for raw in (1u64..=64u64).rev() {
            let id = MachineId::new(raw).expect("non-zero machine id");
            set.insert(id);
            set.insert(id);
            expected.push(id);
        }
        // Re-inserting earlier entries must not duplicate or reorder.
        set.insert(MachineId::new(64).expect("non-zero machine id"));
        set.insert(MachineId::new(1).expect("non-zero machine id"));
        assert_eq!(set.into_vec(), expected);
    }
}
