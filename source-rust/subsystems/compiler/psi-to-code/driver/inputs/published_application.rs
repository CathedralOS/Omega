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
    let (issued, _) = source_demand(SourceDemandRequest {
        authorization: &authorization,
        profile: target.profile,
        engine: ExecutionEngine::Native,
        test_entries: &[],
        permissions: target.package_permissions,
        bindings: target.semantic_bindings,
        supply,
        precomputed_reach: None,
    })?;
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

/// Inputs for preparing a complete source cohort program, optionally reusing a
/// verified [`PrecomputedProgramReach`] when its canonical identity, target,
/// roots, numeric capabilities, and boundary coverage match exactly.
pub struct SourceCohortProgramRequest<'a> {
    pub authorization: psi_authorization::AuthorizedTerminalArtifact,
    pub exclusions: &'a [build_model::behavior_exclusions::PublishedBehaviorExclusion],
    pub native_bindings: Vec<build_model::receipts::NativeBindingMaterialization>,
    pub precomputed_reach: Option<PrecomputedProgramReach>,
    pub target: SourceNativeTarget<'a>,
    pub engine: ExecutionEngine,
    pub test_entries: &'a [semantic_vocabulary::MachineId],
}

/// Prepare the complete source cohort, including a program with no additional roots.
pub fn prepare_source_cohort_program(
    request: SourceCohortProgramRequest<'_>,
    publish: impl FnMut(
        semantic_vocabulary::PackageKeyIdentity,
        target::TargetProfile,
    ) -> Result<super::components::ComponentSourcePublication, Vec<Diagnostic>>,
    timings: &mut CompileTimings,
    receive: impl FnOnce(&crate::NativeProgram) -> Result<Vec<usize>, Vec<Diagnostic>>,
) -> Result<crate::NativeProgram, provider_realization::TargetPreparationError> {
    let SourceCohortProgramRequest {
        authorization,
        exclusions,
        native_bindings,
        precomputed_reach,
        target,
        engine,
        test_entries,
    } = request;
    let (issued, packages) = timings.record_result(
        StageMeta::new("Native 00 demand", "PublishedPsi", "IssuedDemand"),
        || {
            source_demand(SourceDemandRequest {
                authorization: &authorization,
                profile: target.profile,
                engine,
                test_entries,
                permissions: target.package_permissions,
                bindings: target.semantic_bindings,
                supply: SourceProviderInput::Program(native_bindings),
                precomputed_reach,
            })
        },
    )?;
    let supplied = super::components::verify(packages, target.profile, publish)?;
    let mut program = prepare_issued_program(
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
    let grants = receive(&program)?;
    if !program
        .semantic_module()
        .interfaces
        .installed_interrupt_registrations
        .is_empty()
    {
        let proposal = program.native_realization_proposal();
        let conditions = provider_admission::installation_conditions_for_source(
            program.terminal.artifact().view(),
            proposal.target_profile(),
            proposal.scope_source().root().semantic_entry(),
            &proposal.providers().selection,
            &grants,
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]
        })?;
        program.installation_assumptions.extend(conditions);
    }
    Ok(program)
}

struct SourceDemandRequest<'a> {
    authorization: &'a psi_authorization::AuthorizedTerminalArtifact,
    profile: target::TargetProfile,
    engine: ExecutionEngine,
    test_entries: &'a [semantic_vocabulary::MachineId],
    permissions: Option<declaration_scope::ProductDeclarationScope>,
    bindings: Arc<[build_providers::acceptance::AcceptedSemanticBinding]>,
    supply: SourceProviderInput,
    precomputed_reach: Option<PrecomputedProgramReach>,
}

fn source_demand(
    request: SourceDemandRequest<'_>,
) -> Result<
    (
        provider_demand::IssuedProviderDemand<terminal_codec::TerminalArtifactIdentity>,
        Vec<semantic_vocabulary::PackageKeyIdentity>,
    ),
    Vec<Diagnostic>,
> {
    let SourceDemandRequest {
        authorization,
        profile,
        engine,
        test_entries,
        permissions,
        bindings,
        supply,
        precomputed_reach,
    } = request;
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
    if profile.is_wasm() {
        for export in &module.interfaces.provider_exports {
            for member in &export.members {
                roots.insert(member.machine);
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
        reuse_precomputed_reach(
            precomputed,
            identity,
            target_name,
            &normalized_roots,
            &numeric_support,
            &requested_boundaries,
            &mut carried_analyses,
        )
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
    let saved_cpu = authorization
        .artifact()
        .publication_metadata()
        .and_then(|meta| meta.target_cpu_features(target.profile.target_name()));
    let (x86_features, x86_disabled_features, aarch64_features, aarch64_disabled_features) =
        match saved_cpu {
            Some(row) if row.arch_tag == 1 => (
                target
                    .x86_features
                    .union(target::X86FeatureSet::from_raw_bits(row.guaranteed_bits)),
                target::X86FeatureSet::from_raw_bits(row.disabled_bits),
                target::Aarch64FeatureSet::EMPTY,
                target::Aarch64FeatureSet::EMPTY,
            ),
            Some(row) if row.arch_tag == 2 => (
                target.x86_features,
                target::X86FeatureSet::EMPTY,
                target::Aarch64FeatureSet::from_raw_bits(row.guaranteed_bits),
                target::Aarch64FeatureSet::from_raw_bits(row.disabled_bits),
            ),
            _ => (
                target.x86_features,
                target::X86FeatureSet::EMPTY,
                target::Aarch64FeatureSet::EMPTY,
                target::Aarch64FeatureSet::EMPTY,
            ),
        };
    prepare_issued_program(
        authorization,
        ProductPolicySource::SavedPsi,
        issued,
        Default::default(),
        NativeApplicationSettings {
            application: target.application,
            optimizations: target.optimizations,
            x86_features,
            x86_disabled_features,
            aarch64_features,
            aarch64_disabled_features,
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
            .exported_machine(target_name, path)
            .filter(|&machine| {
                !explicit.is_some_and(|expected| machine.get() != expected)
                    && module.machine(machine).is_some()
            });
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
    for export in &module.interfaces.provider_exports {
        export.check_members(module).map_err(|reason| {
            refuse(format!(
                "shared library provider export is invalid for target `{target_name}`: {reason}"
            ))
        })?;
        for member in &export.members {
            roots.insert(member.machine);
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

fn reuse_precomputed_reach(
    precomputed: PrecomputedProgramReach,
    identity: terminal_psi::TerminalPsiIdentity,
    target_name: &str,
    normalized_roots: &[semantic_vocabulary::MachineId],
    numeric_support: &language_core::float_operations::NumericTargetCapabilities,
    requested_boundaries: &[semantic_vocabulary::BoundaryMachineId],
    carried_analyses: &mut Option<terminal_semantics::module_analyses::ReusableModuleAnalyses>,
) -> Option<(
    psi_provider_selections::logical_reach::ClosedLogicalProviderReach,
    Option<terminal_semantics::module_analyses::ReusableModuleAnalyses>,
)> {
    if precomputed.identity != identity {
        return None;
    }
    let target_and_roots_match = precomputed.target.as_ref() == target_name
        && precomputed.demand_roots.as_slice() == normalized_roots
        && precomputed.numeric_support.as_ref() == Some(numeric_support);
    if target_and_roots_match {
        let full_boundaries_match = precomputed.selected_requirements.as_slice()
            == requested_boundaries
            || (precomputed.selected_covered_by_entries
                && requested_boundaries.iter().all(|boundary| {
                    precomputed
                        .closed
                        .requirements()
                        .binary_search(boundary)
                        .is_ok()
                }));
        if full_boundaries_match {
            return Some((precomputed.closed, precomputed.analyses));
        }
        if precomputed.closed.entry_only().is_some_and(|entry_only| {
            requested_boundaries
                .iter()
                .all(|boundary| entry_only.requirements().binary_search(boundary).is_ok())
        }) && let Some(entry_only) = precomputed.closed.into_entry_only()
        {
            return Some((entry_only, precomputed.analyses));
        }
    }
    *carried_analyses = precomputed.analyses;
    None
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
        retain_object_readback: false,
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

    #[test]
    fn precomputed_reach_reuses_entry_only_on_empty_request_and_refuses_unreached_delta() {
        use super::{PrecomputedProgramReach, reuse_precomputed_reach};
        use psi_provider_selections::logical_reach::{ProviderClosureRequest, ProviderReach};
        use semantic_vocabulary::{BlockId, BoundaryMachineId, ContractId, EdgeId, OperationId};
        use std::sync::Arc;
        use terminal_psi::{
            Block, BoundaryCompletion, BoundaryDeclarationRole, BoundaryMachineDeclaration,
            BoundaryMachineResult, BoundaryRequirementKind, MachineContract,
            NominalDeclarationIdentity, Operation, OperationKind, OperationResult,
            RegisterTargetApplicability, TerminalIdentityTableBuilder, TerminalMachine,
            TerminalModule, Terminator,
        };

        let mut identities = TerminalIdentityTableBuilder::default();
        let owner_name = identities.intern("Demo");
        let reached_name = identities.intern("Demo::reached");
        let selected_name = identities.intern("Demo::selected_extra");
        let third_name = identities.intern("Demo::unreached_third");
        let entry = MachineId::new(1).unwrap();
        let reached_boundary = BoundaryMachineId::new(1).unwrap();
        let selected_boundary = BoundaryMachineId::new(2).unwrap();
        let third_boundary = BoundaryMachineId::new(3).unwrap();
        let block = BlockId::new(1).unwrap();
        let mut entry_block = Block::plain(
            block,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        );
        entry_block.operations = vec![Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: reached_boundary,
                arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                completion_receipts: Vec::new().into(),
            },
        )]
        .into();
        let nominal_owner = NominalDeclarationIdentity::new(owner_name);
        let make_boundary = |id, identity| BoundaryMachineDeclaration {
            id,
            identity,
            owner: nominal_owner.clone(),
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Trait,
            declaration: None,
            numeric_intrinsic: None,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: true,
            attachment: None,
            scalar_parameters: Vec::new(),
            scalar_secret_parameters: Vec::new(),
            structural_parameters: Vec::new(),
            parameter_order: Vec::new(),
            crash_routes: Vec::new(),
            result: BoundaryMachineResult::Unit,
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        };
        let mut module = TerminalModule::for_entry(entry);
        module.identities = identities.build();
        module.machines = vec![TerminalMachine {
            id: entry,
            entry: block,
            contract: MachineContract::empty(ContractId::new(1).unwrap()),
            blocks: vec![entry_block].into(),
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            call_formations: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
        }];
        module.interfaces.boundary_machines = vec![
            make_boundary(reached_boundary, reached_name),
            make_boundary(selected_boundary, selected_name),
            make_boundary(third_boundary, third_name),
        ];

        let identity = terminal_codec::terminal_psi_identity(&module).unwrap();
        let target_profile = target::TargetProfile::LinuxX64;
        let numeric_support = target_profile.numeric_source_capabilities();
        let reach = ProviderReach::with_identity(&module, identity);
        let outcome = reach
            .close(ProviderClosureRequest {
                target: target_profile.target_name(),
                entry_roots: &[entry],
                selected_requirements: &[selected_boundary],
                numeric_support: Some(&numeric_support),
                analyses: None,
            })
            .expect("precomputed close succeeds");
        assert!(!outcome.selected_covered_by_entries);
        let analyses = terminal_semantics::synchronous_calls::call_analyses(&module)
            .unwrap()
            .into_reusable();
        let build_precomputed = |closed, reusable| PrecomputedProgramReach {
            identity,
            target: Arc::from(target_profile.target_name()),
            demand_roots: vec![entry],
            selected_requirements: vec![selected_boundary],
            selected_covered_by_entries: false,
            numeric_support: Some(target_profile.numeric_source_capabilities()),
            closed,
            analyses: Some(reusable),
        };

        // Positive twin: empty requested_boundaries hits O(1) via `entry_only()`
        // and forwards `precomputed.analyses`.
        let mut carried = None;
        let hit = reuse_precomputed_reach(
            build_precomputed(outcome.closed.clone(), analyses),
            identity,
            target_profile.target_name(),
            &[entry],
            &numeric_support,
            &[],
            &mut carried,
        );
        let (reused_closed, reused_analyses) = hit.expect("entry-only O(1) hit");
        assert_eq!(reused_closed.requirements(), &[reached_boundary]);
        assert!(reused_analyses.is_some());
        assert!(carried.is_none());

        // Negative twin: requesting an extra unreached boundary NOT covered by
        // `entry_only()` or `selected_requirements` misses safely while STILL
        // forwarding `carried_analyses` for the exact reach computation.
        let mut carried_on_miss = None;
        let miss = reuse_precomputed_reach(
            build_precomputed(outcome.closed, reused_analyses.unwrap()),
            identity,
            target_profile.target_name(),
            &[entry],
            &numeric_support,
            &[third_boundary],
            &mut carried_on_miss,
        );
        assert!(miss.is_none());
        assert!(carried_on_miss.is_some());
    }
}
