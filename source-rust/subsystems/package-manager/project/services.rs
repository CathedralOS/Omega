// Satisfies suspended Build planning queries and builds/batches dependency Build handoffs for Product opening.
//! Acquires the dependency occurrences requested by a suspended Build.
use super::{PreparedRequest, SettledRegistration, SettledSource, SourceHost};
use crate::PackageCommandError;
use crate::resolution::source::{AcquiredBuildSource, AcquiredSourceSelection};
use diagnostics::Diagnostic;
use package_compilation::build_declarations::{BuildRequest, DependencyPurpose};
use package_compilation::source_imports::ProductQueryDependency;
use package_compilation::{PackageBuildHandoff, PackageCompilationInputs};
use project_build::PlanningServices;
use project_build::build_execution::host::bindings::BuildProductQuery;
use project_build::build_execution::host::requests::{
    BuildDependencyPreparation, BuildValidationRequest, IssuedBuildRequest,
};
use project_build::build_execution::{CompileFailure, TerminalBuildActivation};
use std::sync::Arc;

pub(super) struct SourceServices<'a, 's, 'p> {
    pub host: &'a mut SourceHost<'s, 'p>,
    pub acquired: &'a AcquiredBuildSource,
    pub requests: &'a mut Vec<((DependencyPurpose, usize), PreparedRequest)>, // Kept sorted by `(purpose, ordinal)` for binary-search reuse.
}

/// A private catalogue and its original acquisition suffice for reflection
/// when the published entry has no request operations. Never acquire a child
/// or consult the mutable project host from the worker.
pub(super) struct CapturedQueries(pub(super) AcquiredBuildSource);

impl PlanningServices for CapturedQueries {
    fn query_dependencies(
        &mut self,
        activation: &TerminalBuildActivation,
        _query: &BuildProductQuery,
    ) -> Result<Vec<ProductQueryDependency>, CompileFailure> {
        if !activation.requests().is_empty() {
            return Err(refused(
                "isolated Build query has outstanding registrations",
            ));
        }
        Ok(Vec::new())
    }

    fn declared_source(
        &mut self,
        activation: &TerminalBuildActivation,
    ) -> Result<Option<PackageCompilationInputs>, CompileFailure> {
        self.0
            .declared_source_inputs(activation)
            .map(Some)
            .map_err(refused)
    }
}

fn refused(reason: impl Into<String>) -> CompileFailure {
    vec![
        Diagnostic::error(reason)
            .with_refusal_kind(diagnostics::PackageRefusalKind::ProjectConfigurationInvalid),
    ]
    .into()
}

fn failure(error: PackageCommandError) -> CompileFailure {
    error.compilation_failure().cloned().unwrap_or_else(|| {
        refused(error.to_string())
            .with_source_completion_accounting(error.source_completion_accounting().clone())
    })
}

fn registered_uses(
    activation: &TerminalBuildActivation,
    purpose: DependencyPurpose,
) -> impl Iterator<
    Item = (
        Option<&str>,
        &semantic_vocabulary::dependency_reach::DependencyReach,
    ),
> {
    activation.requests().iter().filter_map(move |issued| {
        if let BuildRequest::Dependency {
            purpose: registered,
            alias,
            max_reach,
            ..
        } = issued.request()
            && *registered == purpose
        {
            Some((alias.as_ref().map(|alias| alias.as_str()), max_reach))
        } else {
            None
        }
    })
}

impl SourceServices<'_, '_, '_> {
    /// Runs the selected Build once so its resolved source and deferred Product
    /// are available to both this suspension and the final graph join.
    pub(super) fn dependency(
        &mut self,
        issued: &[IssuedBuildRequest],
        purpose: DependencyPurpose,
        ordinal: usize,
    ) -> Result<usize, CompileFailure> {
        let key = (purpose, ordinal);
        let request_insertion_index =
            match super::search_sorted_by(self.requests, |(entry, _)| entry.cmp(&key)) {
                Ok(prepared_request_index) => {
                    return Ok(self.requests[prepared_request_index].1.settled);
                }
                Err(insertion_index) => insertion_index,
            };
        let (backing, alias) = issued
            .iter()
            .filter_map(|issued| {
                if let BuildRequest::Dependency {
                    purpose: registered,
                    alias,
                    ..
                } = issued.request()
                    && *registered == purpose
                {
                    Some((
                        issued.dependency_backing(),
                        alias.as_ref().map(|name| name.as_str()),
                    ))
                } else {
                    None
                }
            })
            .nth(ordinal)
            .ok_or_else(|| refused("Build dependency has no issued registration"))?;
        let frozen = backing
            .frozen
            .as_ref()
            .map(|binding| {
                self.host
                    .frozen_library(binding.library())
                    .map(|settled_source_index| {
                        self.host.settled[settled_source_index].source.clone()
                    })
            })
            .transpose()?;
        let selected = self
            .host
            .acquisitions
            .acquire_requests_or_reuse(
                self.acquired,
                issued.iter().map(IssuedBuildRequest::request),
                purpose,
                ordinal,
                frozen,
            )
            .map_err(refused)?;
        let child = match selected {
            AcquiredSourceSelection::Source(child) => child,
            AcquiredSourceSelection::Workspace(workspace) => {
                self.host.select_workspace(workspace).map_err(failure)?
            }
        };
        let settled_source_index = self
            .host
            .settle_dependency(&child, purpose, backing, alias)?;
        let prepared = PreparedRequest {
            settled: settled_source_index,
            acquisition: child,
        };
        self.requests.push((key, prepared));
        if request_insertion_index + 1 < self.requests.len() {
            self.requests[request_insertion_index..].rotate_right(1);
        }
        Ok(settled_source_index)
    }
}

impl SourceHost<'_, '_> {
    pub(super) fn frozen_library(
        &self,
        library: &package_compilation::source_imports::SuppliedBuildLibrary,
    ) -> Result<usize, CompileFailure> {
        self.settled.iter().position(|settled|
            settled.build.evaluated().base_source_consumption_commitment == library.dependency().child_build_source
            && library.matches_settled_source(settled.build.inputs())
        ).ok_or_else(|| refused("incoming package binding has no matching settled Build and frozen dependency closure"))
    }

    pub(super) fn toolchain_identity(
        &mut self,
    ) -> Result<(String, std::path::PathBuf), PackageCommandError> {
        if let Some((identity, root)) = &self.toolchain_identity_slot {
            return Ok((identity.clone(), root.clone()));
        }
        // Keep the store key tied to the same frozen library as the child.
        // Reopening the live tree here could observe a different revision.
        let identity = match self.acquisitions.bundled_library_identity() {
            Some(captured) => captured.to_owned(),
            None => package_compilation::toolchain_library::identity()?,
        };
        let root = package_compilation::toolchain_library::root()?;
        self.toolchain_identity_slot = Some((identity.clone(), root.clone()));
        Ok((identity, root))
    }

    pub(super) fn ensure_live_settled(&mut self, index: usize) -> Result<(), PackageCommandError> {
        if self.settled[index].build.has_live_source() {
            return Ok(());
        }
        self.materialize_settled(index)
    }

    pub(super) fn ensure_live_settled_with_graph(
        &mut self,
        index: usize,
    ) -> Result<(), PackageCommandError> {
        if self.settled[index].build.has_live_source() && self.settled[index].graph.is_some() {
            return Ok(());
        }
        self.materialize_settled(index)
    }

    fn materialize_settled(&mut self, index: usize) -> Result<(), PackageCommandError> {
        let child = self.settled[index].source.clone();
        let purpose = self.settled[index].build.inputs().compilation_purpose();
        let executed = self.member_or_execute(&child, purpose, &Default::default(), None)?;
        let child = &executed.receiving;
        let stage = executed.stage;
        let declared = child.declare_build(stage.returned())?;
        declared.require_dependency()?;
        let resolved = self.join(child.clone(), stage, false)?;
        let settled = resolved.root.settle_dependency(resolved.inputs)?;
        self.settled[index].build = settled;
        self.settled[index].graph = Some(resolved.sources);
        Ok(())
    }

    pub(super) fn ensure_live_before_lock(
        &mut self,
        root: &project_build::ReturnedPlanningStage,
        profiles: &[target::TargetProfile],
        has_accepted_lock: bool,
    ) -> Result<(), PackageCommandError> {
        let needs_all_live = has_accepted_lock
            || root.has_dependency_validation()
            || root.has_independent_composition()
            || self.settled.iter().any(|settled| {
                settled
                    .build
                    .evaluated()
                    .configuration
                    .product_selection_requests
                    .iter()
                    .any(|request| {
                        request.composition
                            == Some(semantic_vocabulary::source_selections::CompositionMode::Independent)
                    })
            });
        if needs_all_live {
            for index in 0..self.settled.len() {
                self.ensure_live_settled(index)?;
            }
            return Ok(());
        }
        for index in 0..self.settled.len() {
            if self.settled[index].build.has_live_source() {
                continue;
            }
            let has_missing_product_target = profiles.iter().any(|target| {
                !self.settled[index].stored_handoffs.iter().any(
                    |((purpose, stored_target, _), _)| {
                        *purpose == DependencyPurpose::Product && stored_target == target
                    },
                )
            });
            if has_missing_product_target {
                self.ensure_live_settled(index)?;
            }
        }
        Ok(())
    }

    pub(super) fn library_input(
        &mut self,
        index: usize,
        purpose: DependencyPurpose,
        alias: String,
        max_reach: semantic_vocabulary::dependency_reach::DependencyReach,
    ) -> Result<ProductQueryDependency, CompileFailure> {
        let child_build_source = self.settled[index]
            .build
            .evaluated()
            .base_source_consumption_commitment;
        if purpose == DependencyPurpose::Product {
            // Build has returned; the Product's consumer chooses its deployment.
            return Ok(ProductQueryDependency {
                max_reach,
                alias: alias.into_boxed_str(),
                child_build_source,
                inputs: self.settled[index].build.inputs().clone(),
                generated: None,
            });
        }
        let (inputs, handoff) =
            self.with_live_handoffs(|sources| sources.library_handoff(index, purpose))?;
        Ok(ProductQueryDependency {
            max_reach,
            alias: alias.into_boxed_str(),
            child_build_source,
            inputs,
            generated: Some(handoff),
        })
    }

    pub(super) fn supplied_libraries(
        &mut self,
        receiver: &AcquiredBuildSource,
        libraries: &[super::BuildLibraryRequest],
    ) -> Result<Vec<package_compilation::source_imports::SuppliedBuildLibrary>, PackageCommandError>
    {
        use package_compilation::source_imports::SuppliedBuildLibrary;
        if libraries.is_empty() {
            return Ok(Vec::new());
        }
        validate_unique_supplied_aliases(libraries, |library| library.alias.as_str())?;
        let requests: Vec<_> = libraries
            .iter()
            .map(|library| BuildRequest::Dependency {
                max_reach: library.max_reach.clone(),
                purpose: DependencyPurpose::Build,
                alias: Some(library.alias.clone()),
                source: library.source.clone(),
            })
            .collect();
        let mut supplied = Vec::with_capacity(libraries.len());
        for (ordinal, library) in libraries.iter().enumerate() {
            let chosen = self.acquisitions.acquire_requests(
                receiver,
                requests.iter(),
                DependencyPurpose::Build,
                ordinal,
            )?;
            let child = match chosen {
                AcquiredSourceSelection::Source(child) => child,
                AcquiredSourceSelection::Workspace(workspace) => {
                    self.select_workspace(workspace)?
                }
            };
            let index = self.settle_dependency(
                &child,
                DependencyPurpose::Build,
                &Default::default(),
                Some(library.alias.as_str()),
            )?;
            let input = self.library_input(
                index,
                DependencyPurpose::Build,
                library.alias.as_str().to_owned(),
                library.max_reach.clone(),
            )?;
            supplied.push(SuppliedBuildLibrary::new(library.source.clone(), input)?);
        }
        Ok(supplied)
    }

    pub(super) fn settle_dependency(
        &mut self,
        child: &AcquiredBuildSource,
        purpose: DependencyPurpose,
        backing: &project_build::build_execution::DependencyBacking,
        alias: Option<&str>,
    ) -> Result<usize, CompileFailure> {
        self.settle_dependency_command(child, purpose, backing, alias)
            .map_err(failure)
    }

    pub(super) fn settle_dependency_command(
        &mut self,
        child: &AcquiredBuildSource,
        purpose: DependencyPurpose,
        backing: &project_build::build_execution::DependencyBacking,
        alias: Option<&str>,
    ) -> Result<usize, PackageCommandError> {
        match self.settle_dependency_command_inner(child, purpose, backing, alias, false)? {
            super::dependency_executions::SettledRef::Settled(index) => Ok(index),
            super::dependency_executions::SettledRef::Deferred(deferred_index) => {
                self.promote_deferred(deferred_index)
            }
        }
    }

    pub(super) fn settle_dependency_command_for_join(
        &mut self,
        child: &AcquiredBuildSource,
        purpose: DependencyPurpose,
        backing: &project_build::build_execution::DependencyBacking,
        alias: Option<&str>,
    ) -> Result<super::dependency_executions::SettledRef, PackageCommandError> {
        let allow_defer = self.in_defer_scope;
        self.settle_dependency_command_inner(child, purpose, backing, alias, allow_defer)
    }

    pub(super) fn promote_deferred(
        &mut self,
        deferred_index: usize,
    ) -> Result<usize, PackageCommandError> {
        if let Some(settled_index) = self.deferred.entries[deferred_index].promoted {
            return Ok(settled_index);
        }
        let source = self.deferred.entries[deferred_index].source.clone();
        let declared = self.deferred.entries[deferred_index].declaration.clone();
        let registrations =
            std::mem::take(&mut self.deferred.entries[deferred_index].registrations);
        let allow_pre_execute = self.deferred.entries[deferred_index].allow_pre_execute;
        let Some(stage) = self.deferred.entries[deferred_index].stage.take() else {
            return Err("deferred dependency Build lost its execution stage"
                .to_owned()
                .into());
        };
        let previous_defer = self.in_defer_scope;
        self.in_defer_scope = false;
        let result = (|| -> Result<usize, PackageCommandError> {
            let resolved = self.join(source.clone(), stage, allow_pre_execute)?;
            let settled = resolved.root.settle_dependency(resolved.inputs)?;
            self.session
                .record_source_completion(settled.evaluated().source_completion_accounting.clone());
            Ok(self.remember_settled(SettledSource {
                source,
                declaration: declared,
                registrations,
                build: settled,
                graph: Some(resolved.sources),
                stored_handoffs: Arc::from([]),
                bundled_store_key: None,
                transitive_bundled_children: Arc::from([]),
            })?)
        })();
        self.in_defer_scope = previous_defer;
        let settled_index = result?;
        self.deferred.entries[deferred_index].promoted = Some(settled_index);
        Ok(settled_index)
    }

    pub(super) fn promote_all_deferred_live(&mut self) -> Result<(), PackageCommandError> {
        for deferred_index in 0..self.deferred.entries.len() {
            if self.deferred.entries[deferred_index].promoted.is_none() {
                self.promote_deferred(deferred_index)?;
            }
        }
        Ok(())
    }

    fn settle_dependency_command_inner(
        &mut self,
        child: &AcquiredBuildSource,
        purpose: DependencyPurpose,
        backing: &project_build::build_execution::DependencyBacking,
        alias: Option<&str>,
        allow_defer: bool,
    ) -> Result<super::dependency_executions::SettledRef, PackageCommandError> {
        self.acquisitions.admit_build_descent(&self.active, child)?;
        if let Some(settled_source_index) = self.find_settled_by_source(child) {
            child.verify_reused_capture(&self.settled[settled_source_index].source)?;
            if let Some(registration) = self.settled[settled_source_index]
                .registrations
                .iter()
                .find(|registration| registration.matches(backing))
            {
                super::require_programs(&registration.required_programs, &backing.programs)?;
                if let Some(key) = self.settled[settled_source_index].bundled_store_key
                    && self.active_bundled_children.has_active_frame()
                {
                    let settled = &self.settled[settled_source_index];
                    self.active_bundled_children.merge_into_top_frame(
                        &settled.transitive_bundled_children,
                        super::bundled_store::StoredBundledChild {
                            package_name: settled.declaration.package_name().to_owned(),
                            purpose,
                            store_key: key,
                        },
                    );
                }
                return Ok(super::dependency_executions::SettledRef::Settled(
                    settled_source_index,
                ));
            }
            // An incoming library already holds the resolved Product and its
            // frozen dependency closure, so forwarding it skips running its Build.
            if let Some(binding) = &backing.frozen {
                let index = self.frozen_library(binding.library())?;
                for registration in &self.settled[index].registrations {
                    super::require_programs(&registration.required_programs, &backing.programs)?;
                }
                return Ok(super::dependency_executions::SettledRef::Settled(index));
            }
        }
        if let Some(deferred_index) = self.deferred.find_by_source(child) {
            if let Some(settled_index) = self.deferred.entries[deferred_index].promoted {
                child.verify_reused_capture(&self.settled[settled_index].source)?;
                if let Some(registration) = self.settled[settled_index]
                    .registrations
                    .iter()
                    .find(|entry| entry.matches(backing))
                {
                    super::require_programs(&registration.required_programs, &backing.programs)?;
                    return Ok(super::dependency_executions::SettledRef::Settled(
                        settled_index,
                    ));
                }
            } else {
                child.verify_reused_capture(&self.deferred.entries[deferred_index].source)?;
                if let Some(registration) = self.deferred.entries[deferred_index]
                    .registrations
                    .iter()
                    .find(|entry| entry.matches(backing))
                {
                    super::require_programs(&registration.required_programs, &backing.programs)?;
                    if allow_defer {
                        return Ok(super::dependency_executions::SettledRef::Deferred(
                            deferred_index,
                        ));
                    }
                    let settled_index = self.promote_deferred(deferred_index)?;
                    return Ok(super::dependency_executions::SettledRef::Settled(
                        settled_index,
                    ));
                }
                if backing.frozen.is_none() {
                    let _ = self.promote_deferred(deferred_index)?;
                }
            }
        }
        let maybe_store_key = if super::bundled_store::is_eligible_bundled_child(child, backing) {
            let (toolchain_identity, toolchain_root) = self.toolchain_identity()?;
            let candidate = super::bundled_store::compute_bundled_store_key(
                child,
                purpose,
                self.profile,
                self.profile,
                &self.target_profiles,
                self.staged,
                &toolchain_identity,
                &toolchain_root,
                backing,
            );
            if let Some(key) = candidate
                && let Some(index) = super::bundled_store::restore_bundled_into_host(
                    self,
                    child,
                    purpose,
                    key,
                    backing,
                    &toolchain_identity,
                    &toolchain_root,
                )?
            {
                self.session.record_source_completion(
                    self.settled[index]
                        .build
                        .evaluated()
                        .source_completion_accounting
                        .clone(),
                );
                return Ok(super::dependency_executions::SettledRef::Settled(index));
            }
            candidate
        } else {
            None
        };
        // Only eligible bundled children participate in `bundled_store` transitive
        // child tracking. Pushing a frame for `ExternalLocal` packages is dead work
        // and disables the settled-edge fast path in recursive `join_sources`.
        let track_bundled_children = maybe_store_key.is_some();
        if track_bundled_children {
            self.active_bundled_children.push_frame();
        }
        let backing_empty = backing.programs.is_empty()
            && backing.directories.is_empty()
            && backing.delegated_filesystem.is_none()
            && backing.network.is_none()
            && backing.frozen.is_none();
        let can_defer_here = allow_defer
            && !track_bundled_children
            && backing_empty
            && !self.acquisitions.is_locked()
            && self.acquisitions.local_members.is_none()
            && !self.active_bundled_children.has_active_frame();
        if can_defer_here {
            let executed = self.member_or_execute(child, purpose, backing, alias)?;
            let allow_pre_execute = true;
            let wave_expanded = executed.wave_expanded;
            let child = executed.receiving;
            let stage = executed.stage;
            let required_programs = stage.used_programs();
            let declared = child.declare_build(stage.returned())?;
            declared.require_dependency()?;
            if required_programs.is_empty()
                && declared.backings_are_empty()
                && !stage.has_dependency_validation()
                && self.find_settled_by_source(&child).is_none()
                && self.deferred.find_by_source(&child).is_none()
            {
                if !wave_expanded {
                    self.prepare_local_wave(&child, &declared, &stage);
                }
                let registration = SettledRegistration {
                    network: backing.network.clone(),
                    granted_programs: backing.programs.clone(),
                    directories: backing.directories.clone(),
                    delegated_filesystem: backing.delegated_filesystem.clone(),
                    required_programs,
                };
                let deferred_index =
                    self.deferred
                        .push(super::dependency_executions::DeferredSettlement {
                            source: child,
                            declaration: declared,
                            registrations: vec![registration],
                            stage: Some(stage),
                            allow_pre_execute,
                            promoted: None,
                        });
                return Ok(super::dependency_executions::SettledRef::Deferred(
                    deferred_index,
                ));
            }
            let previous_defer = self.in_defer_scope;
            self.in_defer_scope = false;
            let join_res =
                self.join(child.clone(), stage, allow_pre_execute)
                    .and_then(|resolved| {
                        let settled = resolved.root.settle_dependency(resolved.inputs)?;
                        Ok((resolved.sources, settled))
                    });
            self.in_defer_scope = previous_defer;
            let (graph, settled) = join_res?;
            self.session
                .record_source_completion(settled.evaluated().source_completion_accounting.clone());
            return Ok(super::dependency_executions::SettledRef::Settled(
                self.remember_settled(SettledSource {
                    source: child,
                    declaration: declared,
                    registrations: vec![SettledRegistration {
                        network: backing.network.clone(),
                        granted_programs: backing.programs.clone(),
                        directories: backing.directories.clone(),
                        delegated_filesystem: backing.delegated_filesystem.clone(),
                        required_programs,
                    }],
                    build: settled,
                    graph: Some(graph),
                    stored_handoffs: Arc::from([]),
                    bundled_store_key: None,
                    transitive_bundled_children: Arc::from([]),
                })?,
            ));
        }
        let previous_defer = self.in_defer_scope;
        self.in_defer_scope = false;
        let live_result = (|| -> Result<_, PackageCommandError> {
            let executed = self.member_or_execute(child, purpose, backing, alias)?;
            let allow_pre_execute = true;
            let child = executed.receiving;
            let stage = executed.stage;
            let required_programs = stage.used_programs();
            let source_requests: Vec<_> = stage.returned().source_requests().cloned().collect();
            let declared = child.declare_build(stage.returned())?;
            declared.require_dependency()?;
            let resolved = self.join(child.clone(), stage, allow_pre_execute)?;
            let settled = resolved.root.settle_dependency(resolved.inputs)?;
            Ok((
                child,
                declared,
                resolved.sources,
                settled,
                required_programs,
                source_requests,
            ))
        })();
        self.in_defer_scope = previous_defer;
        let transitive_children = if track_bundled_children {
            self.active_bundled_children.pop_frame()
        } else {
            Vec::new()
        };
        let (child, declared, graph, mut settled, required_programs, source_requests) =
            live_result?;
        self.session
            .record_source_completion(settled.evaluated().source_completion_accounting.clone());

        let mut stored_handoffs = Vec::new();
        let all_deps_bundled = settled
            .inputs()
            .required_dependency_source_instances()
            .into_iter()
            .all(|(dep_id, _)| {
                super::search_sorted_by(&self.settled_by_identity, |(id, _)| id.cmp(&dep_id))
                    .ok()
                    .is_some_and(|slot| {
                        self.settled[self.settled_by_identity[slot].1]
                            .bundled_store_key
                            .is_some()
                    })
            });
        if let Some(key) = maybe_store_key
            && declared.backings_are_empty()
            && required_programs.is_empty()
            && all_deps_bundled
            && let Some(declaration) = settled
                .evaluated()
                .configuration
                .project_declaration
                .clone()
        {
            let handoff_targets: Vec<(DependencyPurpose, target::TargetProfile)> = match purpose {
                DependencyPurpose::Build => vec![(DependencyPurpose::Build, self.profile)],
                // Review can reuse the settled Build. Live Products form their
                // handoffs once, with the final joined inputs, in handoff_waves.
                DependencyPurpose::Product if self.keep_live_bundled_builds => Vec::new(),
                DependencyPurpose::Product => {
                    if self.target_profiles.is_empty() {
                        vec![(DependencyPurpose::Product, self.profile)]
                    } else {
                        self.target_profiles
                            .iter()
                            .copied()
                            .map(|target| (DependencyPurpose::Product, target))
                            .collect()
                    }
                }
            };
            let mut precompute_ok = true;
            for (handoff_purpose, handoff_target) in handoff_targets {
                let mut products = DependencyProducts::default();
                let Ok((product, handoff)) = self.handoffs().dependency_handoff(
                    &settled,
                    handoff_purpose,
                    handoff_target,
                    &mut products,
                ) else {
                    precompute_ok = false;
                    break;
                };
                if self.timings {
                    if !self.bundled_timings.is_enabled() {
                        self.bundled_timings = super::planning_timings(true);
                    }
                    self.bundled_timings.extend(product.timings());
                    self.bundled_timings.extend(&products.take_timings());
                    self.bundled_timings
                        .extend(&products.take_handoff_timings());
                }
                let Some(child_inputs) = product.package_inputs() else {
                    precompute_ok = false;
                    break;
                };
                let compute_sibling_build = !self.keep_live_bundled_builds
                    && handoff_purpose == DependencyPurpose::Product
                    && handoff_target == self.profile
                    && settled
                        .inputs()
                        .required_dependency_source_instances()
                        .is_empty();
                let digest = child_inputs.structural_content_digest();
                let sibling_build = if compute_sibling_build {
                    self.handoffs()
                        .select_dependency_inputs(&settled, DependencyPurpose::Build, self.profile)
                        .ok()
                        .and_then(|build_inputs| {
                            let build_digest = build_inputs.structural_content_digest();
                            let build_handoff = product
                                .build_handoff_for_sibling_purpose(
                                    self.profile,
                                    &build_inputs,
                                    &handoff,
                                )
                                .ok()?;
                            Some((build_digest, build_handoff))
                        })
                } else {
                    None
                };
                if let Some((build_digest, build_handoff)) = sibling_build {
                    stored_handoffs.push((
                        (DependencyPurpose::Build, self.profile, build_digest),
                        build_handoff,
                    ));
                }
                stored_handoffs.push(((handoff_purpose, handoff_target, digest), handoff));
            }
            let stored_handoffs: Arc<[_]> = stored_handoffs.into();
            let transitive_children: Arc<[_]> = transitive_children.into();
            if precompute_ok {
                let record = super::bundled_store::BundledStoreRecord {
                    declaration,
                    build_entries: declared.build_entries().clone(),
                    source_requests,
                    evaluated: settled.evaluated().clone(),
                    inputs: settled.inputs().clone(),
                    stored_handoffs: Arc::clone(&stored_handoffs),
                    transitive_children: Arc::clone(&transitive_children),
                };
                self.session.bundled.retain_build(key, record);
                if !self.keep_live_bundled_builds {
                    settled = settled.into_restored_bundled();
                }
                if self.active_bundled_children.has_active_frame() {
                    let child_name =
                        if let crate::resolution::graph::PackageRootSourceRequest::Bundled {
                            name,
                        } = child.root_request()
                        {
                            name.as_str().to_owned()
                        } else {
                            declared.package_name().to_owned()
                        };
                    self.active_bundled_children.merge_into_top_frame(
                        &transitive_children,
                        super::bundled_store::StoredBundledChild {
                            package_name: child_name,
                            purpose,
                            store_key: key,
                        },
                    );
                }
            }
            return Ok(super::dependency_executions::SettledRef::Settled(
                self.remember_settled(SettledSource {
                    source: child,
                    registrations: vec![SettledRegistration {
                        network: backing.network.clone(),
                        granted_programs: backing.programs.clone(),
                        directories: backing.directories.clone(),
                        delegated_filesystem: backing.delegated_filesystem.clone(),
                        required_programs,
                    }],
                    declaration: declared,
                    build: settled,
                    graph: Some(graph),
                    stored_handoffs,
                    bundled_store_key: maybe_store_key,
                    transitive_bundled_children: transitive_children,
                })?,
            ));
        }

        Ok(super::dependency_executions::SettledRef::Settled(
            self.remember_settled(SettledSource {
                source: child,
                registrations: vec![SettledRegistration {
                    network: backing.network.clone(),
                    granted_programs: backing.programs.clone(),
                    directories: backing.directories.clone(),
                    delegated_filesystem: backing.delegated_filesystem.clone(),
                    required_programs,
                }],
                declaration: declared,
                build: settled,
                graph: Some(graph),
                stored_handoffs: stored_handoffs.into(),
                bundled_store_key: maybe_store_key,
                transitive_bundled_children: transitive_children.into(),
            })?,
        ))
    }
}

impl PlanningServices for SourceServices<'_, '_, '_> {
    fn declared_source(
        &mut self,
        activation: &TerminalBuildActivation,
    ) -> Result<Option<PackageCompilationInputs>, CompileFailure> {
        self.acquired
            .declared_source_inputs(activation)
            .map(Some)
            .map_err(refused)
    }

    fn validation_subject(
        &mut self,
        issued: &[IssuedBuildRequest],
        request: &BuildValidationRequest,
    ) -> Result<project_build::build_execution::DependencyValidationSubject, CompileFailure> {
        let index = match request {
            BuildValidationRequest::Registered { purpose, ordinal } => {
                self.dependency(issued, *purpose, *ordinal)?
            }
            BuildValidationRequest::Incoming(binding) => {
                self.host.frozen_library(binding.library())?
            }
        };
        self.host.ensure_live_settled(index).map_err(failure)?;
        let build = &self.host.settled[index].build;
        Ok(
            project_build::build_execution::DependencyValidationSubject {
                purpose: request.purpose(),
                inputs: build.inputs().clone(),
                configuration: std::sync::Arc::clone(&build.evaluated().configuration),
            },
        )
    }

    fn prepare_dependency(
        &mut self,
        activation: &TerminalBuildActivation,
        request: &BuildDependencyPreparation,
    ) -> Result<ProductQueryDependency, CompileFailure> {
        let settled_source_index = self.dependency(
            activation.requests(),
            request.purpose,
            request.request_ordinal,
        )?;
        let settled = &self.host.settled[settled_source_index];
        let (alias, max_reach) = registered_uses(activation, request.purpose)
            .nth(request.request_ordinal)
            .ok_or_else(|| refused("Build preparation names no issued dependency"))?;
        let alias = alias
            .unwrap_or_else(|| settled.declaration.package_name())
            .to_owned();
        self.host.library_input(
            settled_source_index,
            request.purpose,
            alias,
            max_reach.clone(),
        )
    }

    fn query_dependencies(
        &mut self,
        activation: &TerminalBuildActivation,
        _query: &BuildProductQuery,
    ) -> Result<Vec<ProductQueryDependency>, CompileFailure> {
        let purpose = DependencyPurpose::Product;
        registered_uses(activation, purpose)
            .enumerate()
            .map(|(ordinal, (alias, max_reach))| {
                let settled_source_index =
                    self.dependency(activation.requests(), purpose, ordinal)?;
                let settled = &self.host.settled[settled_source_index];
                Ok(ProductQueryDependency {
                    max_reach: max_reach.clone(),
                    alias: Box::from(alias.unwrap_or_else(|| settled.declaration.package_name())),
                    inputs: settled.build.inputs().clone(),
                    child_build_source: settled
                        .build
                        .evaluated()
                        .base_source_consumption_commitment,
                    generated: None,
                })
            })
            .collect()
    }

    fn provider_product(
        &mut self,
        handoff: &PackageBuildHandoff,
    ) -> Result<project_build::PlannedProduct, CompileFailure> {
        let initial_settled_count = self.host.settled.len();
        for settled_index in 0..initial_settled_count {
            if self.host.settled[settled_index].declaration.identity() == handoff.package() {
                self.host
                    .ensure_live_settled(settled_index)
                    .map_err(failure)?;
            }
        }
        self.host.with_live_handoffs(|sources| {
            for settled in sources
                .settled
                .iter()
                .filter(|settled| settled.declaration.identity() == handoff.package())
            {
                // A backing may live in an unimported module, so the provider's
                // Product covers the whole package. The Build handoff commits to
                // the sources read before that seeding, matching the library handoff.
                let (product, formed) = sources.handoff_product(
                    &settled.build,
                    handoff.purpose(),
                    handoff.target(),
                    &mut DependencyProducts::default(),
                    HandoffSubject::WholePackage,
                )?;
                if formed == *handoff {
                    return Ok(product);
                }
            }
            Err(refused(
                "Build provider source has no settled Product matching its library handoff",
            )
            .into())
        })
    }
}

/// Which files of a dependency its handoff Product includes.
#[derive(Clone, Copy)]
enum HandoffSubject {
    /// Entry, operands, and their transitive imports.
    ImportedClosure,
    /// Every module owned by the package, imported or not.
    WholePackage,
}

pub(super) struct HandoffSources<'a> {
    pub accepted: Option<crate::operations::AcceptedDeployment<'a>>, // Present when opening under an accepted lockfile deployment policy.
    pub profile: target::TargetProfile, // Host profile executing Build-purpose dependencies.
    pub settled: &'a [super::SettledSource],
    pub settled_by_identity: &'a [(semantic_vocabulary::PackageKeyIdentity, usize)],
    pub timings: bool,
}

impl HandoffSources<'_> {
    fn find_settled_by_identity(
        &self,
        package: semantic_vocabulary::PackageKeyIdentity,
    ) -> Option<usize> {
        super::search_sorted_by(self.settled_by_identity, |(existing, _)| {
            existing.cmp(&package)
        })
        .ok()
        .map(|slot| self.settled_by_identity[slot].1)
    }
}

pub(super) enum HandoffFailure {
    Compile(CompileFailure),
    NeedsLiveBuild(usize),
}

impl From<CompileFailure> for HandoffFailure {
    fn from(failure: CompileFailure) -> Self {
        Self::Compile(failure)
    }
}

impl From<Vec<Diagnostic>> for HandoffFailure {
    fn from(diagnostics: Vec<Diagnostic>) -> Self {
        Self::Compile(diagnostics.into())
    }
}

impl SourceHost<'_, '_> {
    fn handoffs(&self) -> HandoffSources<'_> {
        HandoffSources {
            accepted: None,
            profile: self.profile,
            settled: &self.settled,
            settled_by_identity: &self.settled_by_identity,
            timings: self.timings,
        }
    }

    // Cache eligibility is only known after forming the transitive inputs for
    // this purpose and target. Reopen the missing Build outside the borrowed
    // handoff walk, then use the same checks as a cold resolution.
    fn with_live_handoffs<T>(
        &mut self,
        mut walk: impl FnMut(HandoffSources<'_>) -> Result<T, HandoffFailure>,
    ) -> Result<T, CompileFailure> {
        loop {
            let result = walk(self.handoffs());
            match result {
                Err(HandoffFailure::NeedsLiveBuild(index)) => {
                    self.ensure_live_settled(index).map_err(failure)?;
                }
                Err(HandoffFailure::Compile(failure)) => return Err(failure),
                Ok(product) => return Ok(product),
            }
        }
    }
}

const EMPTY_DEMAND_SLOT: u32 = u32::MAX;
const TOMBSTONE_DEMAND_SLOT: u32 = u32::MAX - 1;
const DEMAND_INDEX_INLINE_LIMIT: usize = 16;

fn demand_hash(demand: Demand) -> usize {
    let digest = demand.0.digest();
    let mut prefix = [0u8; 8];
    prefix.copy_from_slice(&digest[..8]);
    let mut hash = u64::from_le_bytes(prefix);
    let purpose_mix = match demand.1 {
        DependencyPurpose::Product => 0x9e37_79b9_7f4a_7c15u64,
        DependencyPurpose::Build => 0xbf58_476d_1ce4_e5b9u64,
    };
    hash ^= purpose_mix;
    for &byte in demand.2.target_name().as_bytes() {
        hash = hash
            .wrapping_mul(0x1000_0000_01b3)
            .wrapping_add(u64::from(byte));
    }
    hash ^= hash >> 33;
    hash = hash.wrapping_mul(0xff51_afd7_ed55_8ccd);
    hash ^= hash >> 33;
    hash as usize
}

/// Completed Build handoffs for one dependency walk. Each supplier Product
/// stays tied to the occurrence that produced its handoff.
#[derive(Default)]
pub(super) struct DependencyProducts {
    completed: Vec<CompletedDependency>, // Append-only completed handoffs in commit order.
    completed_slots: Option<Box<[u32]>>, // O(1) open-addressed lookup table into `completed`.
    independent_target: Option<target::TargetProfile>, // Target for which Product dependencies must retain live supplier Products.
    /// Measured Build timings for every dependency Product opened in this walk.
    timings: Option<artifacts::compile_timings::CompileTimings>,
    /// Measured timings for dependency Build handoff declaration resolution/capture.
    handoff_timings: Option<artifacts::compile_timings::CompileTimings>,
    /// Outstanding checks and component suppliers in opening order.
    pending: Vec<PendingDependency>,
}

struct CompletedDependency {
    demand: Demand,
    handoff: PackageBuildHandoff,
    supplier: Option<Box<project_build::PlannedProduct>>,
}

enum PendingDependency {
    Recheck(project_build::OwedBuildRecheck),
    Supplier {
        product: Box<project_build::PendingProduct>,
        row: usize,
    },
}

/// A dependency Product whose inputs and imported handoffs have already been
/// admitted. Non-supplier handoffs fork the admitted source coordinate prefix
/// so both Product opening and declaration capture overlap across workers while
/// commits stay in walk order.
struct OpenHandoff<'batch> {
    package: semantic_vocabulary::PackageKeyIdentity,
    purpose: DependencyPurpose,
    deployment: target::TargetProfile,
    settled: &'batch project_build::SettledDependency,
    inputs: Option<PackageCompilationInputs>,
    product: Option<Box<project_build::PendingProduct>>,
    keep_supplier: bool,
    timings: artifacts::compile_timings::CompileTimings,
}

impl OpenHandoff<'_> {
    fn open_and_form(&mut self) -> Result<PackageBuildHandoff, CompileFailure> {
        let inputs = self
            .inputs
            .take()
            .ok_or_else(|| refused("dependency handoff lost its compilation inputs"))?;
        let product = self.timings.record_result(
            artifacts::compile_timings::StageMeta::new(
                "dependency handoff / open Product",
                "SettledDependency",
                "PendingProduct",
            ),
            || {
                if self.keep_supplier {
                    self.settled
                        .open_pending(inputs, project_build::DependencyCheck::DemandedClosure)
                } else {
                    self.settled.open_pending_for_handoff_isolated(inputs)
                }
            },
        )?;
        self.product = Some(Box::new(product));
        let product = self
            .product
            .as_ref()
            .expect("opened dependency product retained for handoff");
        self.timings.record_scope(
            artifacts::compile_timings::StageMeta::new(
                "dependency handoff / form",
                "PendingProduct",
                "PackageBuildHandoff",
            ),
            |timings| product.build_handoff_with_timings(self.deployment, timings),
        )
    }

    fn commit(
        self,
        formed: Result<PackageBuildHandoff, CompileFailure>,
        products: &mut DependencyProducts,
    ) -> Result<(), CompileFailure> {
        products.extend_handoff_timings(&self.timings);
        let Some(product) = self.product else {
            return Err(formed.expect_err("missing opened product implies opening failed"));
        };
        // Queue the check even on handoff failure so its refusal still wins.
        if !self.keep_supplier || formed.is_err() {
            let (opened, recheck) = product.release_for_check();
            products.record_timings(&opened);
            products
                .pending
                .extend(recheck.map(PendingDependency::Recheck));
            let handoff = formed?;
            products.record_completed(self.package, self.purpose, self.deployment, handoff);
            return Ok(());
        }
        let handoff = formed?;
        let row = products.record_completed(self.package, self.purpose, self.deployment, handoff);
        products
            .pending
            .push(PendingDependency::Supplier { product, row });
        Ok(())
    }
}

type FormedHandoff<'a> = (
    Option<OpenHandoff<'a>>,
    Result<PackageBuildHandoff, CompileFailure>,
);

type Demand = (
    semantic_vocabulary::PackageKeyIdentity,
    DependencyPurpose,
    target::TargetProfile,
);

struct HandoffRow<T> {
    demand: Demand,
    level: usize,
    payload: Option<T>,
}

/// Open-addressed demand index over append-only `HandoffRow` tables.
#[derive(Default)]
struct HandoffRowIndex {
    slots: Option<Box<[u32]>>,
}

impl HandoffRowIndex {
    fn find<T>(&self, rows: &[HandoffRow<T>], demand: Demand) -> Option<usize> {
        if let Some(slots) = self.slots.as_deref() {
            let mask = slots.len() - 1;
            let mut slot_position = demand_hash(demand) & mask;
            loop {
                let row_slot = slots[slot_position];
                if row_slot == EMPTY_DEMAND_SLOT {
                    return None;
                }
                let row_index = row_slot as usize;
                if rows[row_index].demand == demand {
                    return Some(row_index);
                }
                slot_position = (slot_position + 1) & mask;
            }
        }
        rows.iter().position(|row| row.demand == demand)
    }

    fn rebuild<T>(&mut self, rows: &[HandoffRow<T>], slot_count: usize) {
        let mut slots = vec![EMPTY_DEMAND_SLOT; slot_count].into_boxed_slice();
        let mask = slot_count - 1;
        for (row_index, row) in rows.iter().enumerate() {
            let row_slot = u32::try_from(row_index).expect("handoff row index fits u32");
            assert!(
                row_slot < TOMBSTONE_DEMAND_SLOT,
                "handoff row index collides with sentinel"
            );
            let mut slot_position = demand_hash(row.demand) & mask;
            while slots[slot_position] != EMPTY_DEMAND_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = row_slot;
        }
        self.slots = Some(slots);
    }

    fn insert<T>(&mut self, rows: &[HandoffRow<T>], row_index: usize) {
        if let Some(slots) = self.slots.as_deref_mut() {
            if rows.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(64);
                self.rebuild(rows, next_slot_count);
            } else {
                let row_slot = u32::try_from(row_index).expect("handoff row index fits u32");
                assert!(
                    row_slot < TOMBSTONE_DEMAND_SLOT,
                    "handoff row index collides with sentinel"
                );
                let mask = slots.len() - 1;
                let mut slot_position = demand_hash(rows[row_index].demand) & mask;
                while slots[slot_position] != EMPTY_DEMAND_SLOT {
                    slot_position = (slot_position + 1) & mask;
                }
                slots[slot_position] = row_slot;
            }
        } else if rows.len() > DEMAND_INDEX_INLINE_LIMIT {
            self.rebuild(rows, 64);
        }
    }
}

/// Active DFS stack with an O(1) open-addressed membership table for cycle detection.
#[derive(Default)]
struct ActiveDemandStack {
    entries: Vec<Demand>,
    slots: Option<Box<[u32]>>,
    occupied_slots: usize,
}

impl ActiveDemandStack {
    fn contains(&self, demand: Demand) -> bool {
        if self.entries.is_empty() {
            return false;
        }
        if let Some(slots) = self.slots.as_deref() {
            let mask = slots.len() - 1;
            let mut slot_position = demand_hash(demand) & mask;
            loop {
                let entry_slot = slots[slot_position];
                if entry_slot == EMPTY_DEMAND_SLOT {
                    return false;
                }
                if entry_slot != TOMBSTONE_DEMAND_SLOT
                    && self.entries[entry_slot as usize] == demand
                {
                    return true;
                }
                slot_position = (slot_position + 1) & mask;
            }
        }
        self.entries.contains(&demand)
    }

    fn rebuild(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_DEMAND_SLOT; slot_count].into_boxed_slice();
        let mask = slot_count - 1;
        for (entry_index, &demand) in self.entries.iter().enumerate() {
            let entry_slot = u32::try_from(entry_index).expect("active demand depth fits u32");
            assert!(
                entry_slot < TOMBSTONE_DEMAND_SLOT,
                "active demand depth collides with sentinel"
            );
            let mut slot_position = demand_hash(demand) & mask;
            while slots[slot_position] != EMPTY_DEMAND_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = entry_slot;
        }
        self.occupied_slots = self.entries.len();
        self.slots = Some(slots);
    }

    fn push(&mut self, demand: Demand) {
        let entry_index = self.entries.len();
        self.entries.push(demand);
        if let Some(slots) = self.slots.as_deref_mut() {
            if (self.occupied_slots + 1) * 2 >= slots.len() {
                let next_slot_count = (self.entries.len() * 2).next_power_of_two().max(64);
                self.rebuild(next_slot_count);
            } else {
                let entry_slot = u32::try_from(entry_index).expect("active demand depth fits u32");
                assert!(
                    entry_slot < TOMBSTONE_DEMAND_SLOT,
                    "active demand depth collides with sentinel"
                );
                let mask = slots.len() - 1;
                let mut slot_position = demand_hash(demand) & mask;
                let mut first_tombstone = None;
                loop {
                    let current = slots[slot_position];
                    if current == EMPTY_DEMAND_SLOT {
                        let target = first_tombstone.unwrap_or(slot_position);
                        if first_tombstone.is_none() {
                            self.occupied_slots += 1;
                        }
                        slots[target] = entry_slot;
                        break;
                    }
                    if current == TOMBSTONE_DEMAND_SLOT && first_tombstone.is_none() {
                        first_tombstone = Some(slot_position);
                    }
                    slot_position = (slot_position + 1) & mask;
                }
            }
        } else if self.entries.len() > DEMAND_INDEX_INLINE_LIMIT {
            self.rebuild(64);
        }
    }

    fn pop(&mut self) {
        let Some(demand) = self.entries.pop() else {
            return;
        };
        let popped_slot = u32::try_from(self.entries.len()).expect("active demand depth fits u32");
        if let Some(slots) = self.slots.as_deref_mut() {
            let mask = slots.len() - 1;
            let mut slot_position = demand_hash(demand) & mask;
            loop {
                let entry_slot = slots[slot_position];
                if entry_slot == EMPTY_DEMAND_SLOT {
                    break;
                }
                if entry_slot == popped_slot {
                    slots[slot_position] = TOMBSTONE_DEMAND_SLOT;
                    break;
                }
                slot_position = (slot_position + 1) & mask;
            }
        }
    }
}

// Keep postorder as the commit order, independently of the level at which
// each handoff can be formed. Leave the completed prefix intact on failure.
fn plan_handoffs_indexed<T>(
    demands: &[Demand],
    active: &mut ActiveDemandStack,
    rows: &mut Vec<HandoffRow<T>>,
    row_index: &mut HandoffRowIndex,
    select: &impl Fn(Demand) -> Result<(T, Vec<Demand>), HandoffFailure>,
) -> Result<usize, HandoffFailure> {
    let mut level = 0;
    for &demand in demands {
        let child_level = if let Some(existing_index) = row_index.find(rows, demand) {
            rows[existing_index].level
        } else {
            if active.contains(demand) {
                return Err(refused("dependency graph contains a cycle").into());
            }
            let (payload, children) = select(demand)?;
            active.push(demand);
            let child_level = plan_handoffs_indexed(&children, active, rows, row_index, select)?;
            active.pop();
            let inserted_index = rows.len();
            rows.push(HandoffRow {
                demand,
                level: child_level,
                payload: Some(payload),
            });
            row_index.insert(rows, inserted_index);
            child_level
        };
        level = level.max(child_level + 1);
    }
    Ok(level)
}

#[cfg(test)]
fn plan_handoffs<T>(
    demands: &[Demand],
    rows: &mut Vec<HandoffRow<T>>,
    select: &impl Fn(Demand) -> Result<(T, Vec<Demand>), HandoffFailure>,
) -> Result<usize, HandoffFailure> {
    let mut active = ActiveDemandStack::default();
    let mut row_index = HandoffRowIndex::default();
    plan_handoffs_indexed(demands, &mut active, rows, &mut row_index, select)
}

fn handoff_waves<T>(
    rows: &[HandoffRow<T>],
    independent: Option<target::TargetProfile>,
) -> Vec<Vec<usize>> {
    let mut waves = Vec::new();
    let mut floor = 0;
    for (index, row) in rows.iter().enumerate() {
        // Suppliers extend the shared source catalogue in walk order. Keep
        // them between isolated waves so every fork sees the same prefix.
        let supplier =
            row.demand.1 == DependencyPurpose::Product && independent == Some(row.demand.2);
        let level = if supplier {
            waves.len()
        } else {
            row.level + floor
        };
        while waves.len() <= level {
            waves.push(Vec::new());
        }
        waves[level].push(index);
        if supplier {
            floor = level + 1;
        }
    }
    waves.retain(|wave| !wave.is_empty());
    waves
}

/// In-flight Build rechecks for a Product and its dependency Products.
/// Call [`Self::settle`] to wait for them before reporting anything about the Product.
#[derive(Default)]
#[must_use = "a Build recheck refuses the Product that it or its consumer opened"]
pub struct DependencyRechecks {
    /// In opening order (dependencies first, then the Product) so the first
    /// refusal matches a sequential walk. None of these supplies a component.
    pending: Vec<project_build::OwedBuildRecheck>,
}

impl DependencyRechecks {
    /// Wraps the single recheck owed by a root Product with no dependencies.
    pub(super) fn own(recheck: Option<project_build::OwedBuildRecheck>) -> Self {
        Self {
            pending: recheck.into_iter().collect(),
        }
    }

    /// Waits for all rechecks in opening order and returns their combined Build
    /// timings or the first refusal.
    pub fn settle(self) -> Result<artifacts::compile_timings::CompileTimings, CompileFailure> {
        project_build::with_build_rechecks(|| {
            let mut timings = artifacts::compile_timings::CompileTimings::default();
            for pending in self.pending {
                let measured = pending.settle()?;
                if measured.is_enabled() {
                    if !timings.is_enabled() {
                        timings = artifacts::compile_timings::CompileTimings::enabled();
                    }
                    timings.extend(&measured);
                }
            }
            Ok(timings)
        })
    }
}

impl DependencyProducts {
    fn find_completed(
        &self,
        package: semantic_vocabulary::PackageKeyIdentity,
        purpose: DependencyPurpose,
        deployment: target::TargetProfile,
    ) -> Option<&CompletedDependency> {
        let demand = (package, purpose, deployment);
        if let Some(slots) = self.completed_slots.as_deref() {
            let mask = slots.len() - 1;
            let mut slot_position = demand_hash(demand) & mask;
            loop {
                let entry_slot = slots[slot_position];
                if entry_slot == EMPTY_DEMAND_SLOT {
                    return None;
                }
                let entry = &self.completed[entry_slot as usize];
                if entry.demand == demand {
                    return Some(entry);
                }
                slot_position = (slot_position + 1) & mask;
            }
        }
        self.completed
            .iter()
            .rev()
            .find(|entry| entry.demand == demand)
    }

    fn rebuild_completed_slots(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_DEMAND_SLOT; slot_count].into_boxed_slice();
        let mask = slot_count - 1;
        for (entry_index, entry) in self.completed.iter().enumerate() {
            let entry_slot = u32::try_from(entry_index).expect("completed dependency fits u32");
            assert!(
                entry_slot < TOMBSTONE_DEMAND_SLOT,
                "completed dependency index collides with sentinel"
            );
            let mut slot_position = demand_hash(entry.demand) & mask;
            loop {
                let existing = slots[slot_position];
                if existing == EMPTY_DEMAND_SLOT
                    || self.completed[existing as usize].demand == entry.demand
                {
                    slots[slot_position] = entry_slot;
                    break;
                }
                slot_position = (slot_position + 1) & mask;
            }
        }
        self.completed_slots = Some(slots);
    }

    fn record_completed(
        &mut self,
        package: semantic_vocabulary::PackageKeyIdentity,
        purpose: DependencyPurpose,
        deployment: target::TargetProfile,
        handoff: PackageBuildHandoff,
    ) -> usize {
        let demand = (package, purpose, deployment);
        let completed_dependency_index = self.completed.len();
        self.completed.push(CompletedDependency {
            demand,
            handoff,
            supplier: None,
        });
        if let Some(slots) = self.completed_slots.as_deref_mut() {
            if self.completed.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(64);
                self.rebuild_completed_slots(next_slot_count);
            } else {
                let entry_slot = u32::try_from(completed_dependency_index)
                    .expect("completed dependency fits u32");
                assert!(
                    entry_slot < TOMBSTONE_DEMAND_SLOT,
                    "completed dependency index collides with sentinel"
                );
                let mask = slots.len() - 1;
                let mut slot_position = demand_hash(demand) & mask;
                loop {
                    let existing = slots[slot_position];
                    if existing == EMPTY_DEMAND_SLOT
                        || self.completed[existing as usize].demand == demand
                    {
                        slots[slot_position] = entry_slot;
                        break;
                    }
                    slot_position = (slot_position + 1) & mask;
                }
            }
        } else if self.completed.len() > DEMAND_INDEX_INLINE_LIMIT {
            self.rebuild_completed_slots(64);
        }
        completed_dependency_index
    }

    /// Waits for outstanding checks in opening order so the first refusal
    /// matches a sequential walk.
    fn settle(&mut self) -> Result<(), CompileFailure> {
        for pending in std::mem::take(&mut self.pending) {
            match pending {
                PendingDependency::Recheck(recheck) => self.extend_timings(&recheck.settle()?),
                PendingDependency::Supplier { product, row } => {
                    let product = product.settle()?;
                    self.record_timings(&product);
                    self.completed[row].supplier = Some(Box::new(product));
                }
            }
        }
        Ok(())
    }

    fn record_timings(&mut self, product: &project_build::PlannedProduct) {
        if product.timings().is_enabled() {
            self.timings
                .get_or_insert_with(artifacts::compile_timings::CompileTimings::enabled)
                .extend(product.timings());
        }
    }

    pub(super) fn extend_timings(&mut self, measured: &artifacts::compile_timings::CompileTimings) {
        if measured.is_enabled() {
            self.timings
                .get_or_insert_with(artifacts::compile_timings::CompileTimings::enabled)
                .extend(measured);
        }
    }

    pub(super) fn extend_handoff_timings(
        &mut self,
        measured: &artifacts::compile_timings::CompileTimings,
    ) {
        if measured.is_enabled() {
            self.handoff_timings
                .get_or_insert_with(artifacts::compile_timings::CompileTimings::enabled)
                .extend(measured);
        }
    }

    pub(super) fn take_timings(&mut self) -> artifacts::compile_timings::CompileTimings {
        self.timings.take().unwrap_or_default()
    }

    pub(super) fn take_handoff_timings(&mut self) -> artifacts::compile_timings::CompileTimings {
        self.handoff_timings.take().unwrap_or_default()
    }

    pub(super) fn into_suppliers(
        self,
    ) -> Vec<(
        semantic_vocabulary::PackageKeyIdentity,
        project_build::PlannedProduct,
    )> {
        self.completed
            .into_iter()
            .filter_map(|row| {
                row.supplier
                    .map(|product| (row.handoff.package(), *product))
            })
            .collect()
    }
}

impl HandoffSources<'_> {
    /// Any dependency Build fused into this Product can trigger a provider cut,
    /// but only Product occurrences request retaining native suppliers.
    pub(super) fn deployment_products(
        &self,
        root: &project_build::SettledDependency,
        target: target::TargetProfile,
    ) -> DependencyProducts {
        use semantic_vocabulary::source_selections::CompositionMode;
        let requests_independent = |build: &project_build::SettledDependency| {
            build
                .evaluated()
                .configuration
                .product_selection_requests
                .iter()
                .any(|request| {
                    request.composition == Some(CompositionMode::Independent)
                        && !matches!(request.target, Some(selected) if selected.canonical_name() != target.target_name())
                })
        };
        let independent = requests_independent(root) || {
            let occurrences = root.inputs().required_dependency_source_instances();
            occurrences.iter().any(|&(package, purpose)| {
                purpose == DependencyPurpose::Product
                    && self
                        .find_settled_by_identity(package)
                        .is_some_and(|index| requests_independent(&self.settled[index].build))
            })
        };
        DependencyProducts {
            independent_target: independent.then_some(target),
            ..Default::default()
        }
    }

    /// Opens `settled`'s Product after forming its dependency handoffs.
    /// Dependency Build rechecks run concurrently while this Product opens.
    ///
    /// When `alongside` is true, non-supplier dependency rechecks and this
    /// Product's recheck may remain in flight; the caller checks the Product
    /// concurrently and calls `settle` before reporting. Otherwise, or on open
    /// failure, all rechecks finish first. Dependency refusals always report first.
    pub(super) fn dependency_product(
        &self,
        settled: &project_build::SettledDependency,
        purpose: DependencyPurpose,
        target: target::TargetProfile,
        products: &mut DependencyProducts,
        scope: project_build::DependencyCheck,
        alongside: bool,
    ) -> Result<(project_build::PlannedProduct, DependencyRechecks), HandoffFailure> {
        let alongside = alongside && project_build::rechecks_outlive_caller();
        project_build::with_build_rechecks(|| {
            let opened = self
                .dependency_inputs(settled, purpose, target, products)
                .and_then(|inputs| settled.open_pending(inputs, scope).map_err(Into::into));
            if alongside
                && opened.is_ok()
                && products
                    .pending
                    .iter()
                    .all(|pending| matches!(pending, PendingDependency::Recheck(_)))
            {
                // Wait for rechecks in opening order: dependencies first, then this Product.
                let mut pending = Vec::with_capacity(products.pending.len() + 1);
                for dependency in std::mem::take(&mut products.pending) {
                    let PendingDependency::Recheck(recheck) = dependency else {
                        return Err(refused("a component supplier cannot defer settlement").into());
                    };
                    pending.push(recheck);
                }
                let (product, own) = opened?.release_for_check();
                pending.extend(own);
                return Ok((product, DependencyRechecks { pending }));
            }
            products.settle()?;
            Ok((opened?.settle()?, DependencyRechecks::default()))
        })
    }

    /// Opens `settled`'s Product and builds its handoff for `target` while the
    /// dependency's Build recheck runs concurrently (neither reads the other).
    fn dependency_handoff(
        &self,
        settled: &project_build::SettledDependency,
        purpose: DependencyPurpose,
        target: target::TargetProfile,
        products: &mut DependencyProducts,
    ) -> Result<(project_build::PlannedProduct, PackageBuildHandoff), HandoffFailure> {
        self.handoff_product(
            settled,
            purpose,
            target,
            products,
            HandoffSubject::ImportedClosure,
        )
    }

    fn handoff_product(
        &self,
        settled: &project_build::SettledDependency,
        purpose: DependencyPurpose,
        target: target::TargetProfile,
        products: &mut DependencyProducts,
        subject: HandoffSubject,
    ) -> Result<(project_build::PlannedProduct, PackageBuildHandoff), HandoffFailure> {
        project_build::with_build_rechecks(|| {
            let opened = self
                .dependency_inputs(settled, purpose, target, products)
                .and_then(|inputs| {
                    let pending = match subject {
                        HandoffSubject::ImportedClosure => {
                            settled.open_pending_for_handoff(inputs)?
                        }
                        HandoffSubject::WholePackage => settled.open_pending(
                            inputs,
                            project_build::DependencyCheck::DemandedClosure,
                        )?,
                    };
                    let mut handoff_timings = super::planning_timings(self.timings);
                    let handoff = pending.build_handoff_with_timings(target, &mut handoff_timings);
                    products.extend_handoff_timings(&handoff_timings);
                    Ok((pending, handoff))
                });
            products.settle()?;
            let (pending, handoff) = opened?;
            // Report a failed recheck before a failed handoff.
            let product = pending.settle()?;
            Ok((product, handoff?))
        })
    }

    fn library_handoff(
        &self,
        index: usize,
        purpose: DependencyPurpose,
    ) -> Result<(PackageCompilationInputs, PackageBuildHandoff), HandoffFailure> {
        let child = &self.settled[index];
        let target = self.profile;
        project_build::with_build_rechecks(|| {
            let mut products = DependencyProducts::default();
            if let Some(first_slot_index) = first_stored_handoff_slot(child, purpose, target) {
                let inputs = self.dependency_inputs(&child.build, purpose, target, &mut products);
                products.settle()?;
                let inputs = inputs?;
                if let Some(handoff) =
                    stored_handoff_from(child, first_slot_index, purpose, target, &inputs)
                {
                    return Ok((inputs, handoff.clone()));
                }
                if !child.build.has_live_source() {
                    return Err(HandoffFailure::NeedsLiveBuild(index));
                }
                // Reuse the already-computed `inputs` rather than re-walking dependencies.
                let pending = child.build.open_pending_for_handoff(inputs)?;
                let mut handoff_timings = super::planning_timings(self.timings);
                let handoff = pending.build_handoff_with_timings(target, &mut handoff_timings);
                let product = pending.settle()?;
                let handoff = handoff?;
                let inputs = product
                    .package_inputs()
                    .ok_or_else(|| refused("prepared dependency lost its package source"))?;
                return Ok((inputs.clone(), handoff));
            }
            if !child.build.has_live_source() {
                return Err(HandoffFailure::NeedsLiveBuild(index));
            }
            let (product, handoff) =
                self.dependency_handoff(&child.build, purpose, target, &mut products)?;
            let inputs = product
                .package_inputs()
                .ok_or_else(|| refused("prepared dependency lost its package source"))?;
            Ok((inputs.clone(), handoff))
        })
    }

    /// Recursively builds each package/purpose/target handoff once from the
    /// dependency's Build result and its own dependency handoffs.
    pub(super) fn dependency_inputs(
        &self,
        settled: &project_build::SettledDependency,
        purpose: DependencyPurpose,
        target: target::TargetProfile,
        products: &mut DependencyProducts,
    ) -> Result<PackageCompilationInputs, HandoffFailure> {
        let inputs = self.select_dependency_inputs(settled, purpose, target)?;
        let demands = |inputs: &PackageCompilationInputs, target| {
            inputs
                .required_dependency_source_instances()
                .into_iter()
                .filter_map(|(package, purpose)| {
                    let deployment = self.deployment(purpose, target);
                    products
                        .find_completed(package, purpose, deployment)
                        .is_none()
                        .then_some((package, purpose, deployment))
                })
                .collect::<Vec<_>>()
        };
        let mut rows = Vec::new();
        let mut active = ActiveDemandStack::default();
        let mut row_index = HandoffRowIndex::default();
        let walk = plan_handoffs_indexed(
            &demands(&inputs, target),
            &mut active,
            &mut rows,
            &mut row_index,
            &|(package, purpose, deployment)| {
                let index = self.find_settled_by_identity(package).ok_or_else(|| {
                    refused("dependency graph has no corresponding settled Build")
                })?;
                let selected =
                    self.select_dependency_inputs(&self.settled[index].build, purpose, deployment)?;
                let children = demands(&selected, deployment);
                Ok(((index, selected), children))
            },
        );
        let mut formed: Vec<Option<FormedHandoff<'_>>> = Vec::with_capacity(rows.len());
        formed.resize_with(rows.len(), || None);
        let mut limit = rows.len();
        let mut failure = walk.err();
        for wave in handoff_waves(&rows, products.independent_target) {
            let mut ready = Vec::new();
            for index in wave {
                if index >= limit {
                    break;
                }
                let (package, purpose, deployment) = rows[index].demand;
                let (child_index, selected) =
                    rows[index].payload.take().expect("one wave per demand");
                let child = &self.settled[child_index];
                let keep_supplier = purpose == DependencyPurpose::Product
                    && products.independent_target == Some(deployment);
                let prepared = (|| -> Result<_, HandoffFailure> {
                    let joined =
                        self.join_dependency_inputs(selected, deployment, products, &|demand| {
                            let slot = row_index.find(&rows, demand)?;
                            let (_, result) = formed[slot].as_ref()?;
                            result.as_ref().ok().cloned()
                        })?;
                    if !keep_supplier
                        && let Some(bundle) = stored_handoff(child, purpose, deployment, &joined)
                    {
                        formed[index] = Some((None, Ok(bundle.clone())));
                        return Ok(());
                    }
                    if !child.build.has_live_source() {
                        return Err(HandoffFailure::NeedsLiveBuild(child_index));
                    }
                    ready.push((
                        index,
                        OpenHandoff {
                            package,
                            purpose,
                            deployment,
                            settled: &child.build,
                            inputs: Some(joined),
                            product: None,
                            keep_supplier,
                            timings: super::planning_timings(self.timings),
                        },
                    ));
                    Ok(())
                })();
                if let Err(error) = prepared {
                    limit = index;
                    failure = Some(error);
                    break;
                }
            }
            for (index, job, result) in
                project_build::map_dependency_wave(ready, |(index, mut job)| {
                    let result = job.open_and_form();
                    (index, job, result)
                })
            {
                if result.is_err() {
                    limit = limit.min(index + 1);
                }
                formed[index] = Some((Some(job), result));
            }
        }
        for (row, outcome) in rows.into_iter().zip(formed).take(limit) {
            let (job, result) = outcome.ok_or_else(|| {
                refused("dependency Product did not produce its requested handoff")
            })?;
            if let Some(job) = job {
                job.commit(result, products)?;
            } else {
                let (package, purpose, deployment) = row.demand;
                products.record_completed(package, purpose, deployment, result?);
            }
        }
        if let Some(error) = failure {
            return Err(error);
        }
        self.join_dependency_inputs(inputs, target, products, &|_| None)
    }

    fn deployment(
        &self,
        purpose: DependencyPurpose,
        target: target::TargetProfile,
    ) -> target::TargetProfile {
        match purpose {
            DependencyPurpose::Product => target,
            DependencyPurpose::Build => self.profile,
        }
    }

    fn select_dependency_inputs(
        &self,
        settled: &project_build::SettledDependency,
        purpose: DependencyPurpose,
        target: target::TargetProfile,
    ) -> Result<PackageCompilationInputs, HandoffFailure> {
        let inputs = settled
            .inputs()
            .clone()
            .with_compilation_purpose(purpose)
            .map_err(|errors| {
                refused(format!(
                    "cannot select dependency compilation purpose: {errors:?}"
                ))
            })?;
        let inputs = match self.accepted {
            Some(policy) => policy
                .bind_compilation_inputs(inputs, target, self.profile)
                .map_err(refused)?,
            None => inputs,
        };
        Ok(inputs)
    }

    fn join_dependency_inputs(
        &self,
        inputs: PackageCompilationInputs,
        target: target::TargetProfile,
        products: &DependencyProducts,
        staged: &impl Fn(Demand) -> Option<PackageBuildHandoff>,
    ) -> Result<PackageCompilationInputs, HandoffFailure> {
        let required_instances = inputs.required_dependency_source_instances();
        let mut bundles = Vec::with_capacity(required_instances.len());
        for (package, purpose) in required_instances {
            let deployment = self.deployment(purpose, target);
            let bundle = products
                .find_completed(package, purpose, deployment)
                .map(|row| row.handoff.clone())
                .or_else(|| staged((package, purpose, deployment)))
                .ok_or_else(|| {
                    refused("dependency Product did not produce its requested handoff")
                })?;
            bundles.push(bundle);
        }
        let inputs = inputs
            .with_complete_dependency_build_handoffs(bundles)
            .map_err(|errors| {
                refused(format!(
                    "cannot admit dependency Build handoffs: {errors:?}"
                ))
            })?;
        inputs
            .validate_execution_context(Some(target), Some(self.profile))
            .map_err(CompileFailure::from)?;
        Ok(inputs)
    }
}

fn validate_unique_supplied_aliases<T>(
    items: &[T],
    alias_of: impl Fn(&T) -> &str,
) -> Result<(), PackageCommandError> {
    if items.len() <= 1 {
        return Ok(());
    }
    let mut seen_aliases: Option<Vec<&str>> = None;
    let mut previous_alias: Option<&str> = None;
    for (item_index, item) in items.iter().enumerate() {
        let alias = alias_of(item);
        if let Some(seen) = &mut seen_aliases {
            match super::search_sorted_by(seen, |existing| existing.cmp(&alias)) {
                Ok(_) => {
                    return Err(format!("duplicate supplied Build library alias `{alias}`").into());
                }
                Err(slot) => seen.insert(slot, alias),
            }
        } else if let Some(previous) = previous_alias {
            match previous.cmp(alias) {
                std::cmp::Ordering::Less => previous_alias = Some(alias),
                std::cmp::Ordering::Equal => {
                    return Err(format!("duplicate supplied Build library alias `{alias}`").into());
                }
                std::cmp::Ordering::Greater => {
                    // `items[..item_index]` is already strictly ascending.
                    let mut seen: Vec<&str> = Vec::with_capacity(items.len());
                    seen.extend(items[..item_index].iter().map(&alias_of));
                    match super::search_sorted_by(&seen, |existing| existing.cmp(&alias)) {
                        Ok(_) => {
                            return Err(format!(
                                "duplicate supplied Build library alias `{alias}`"
                            )
                            .into());
                        }
                        Err(slot) => seen.insert(slot, alias),
                    }
                    seen_aliases = Some(seen);
                }
            }
        } else {
            previous_alias = Some(alias);
        }
    }
    Ok(())
}

fn first_stored_handoff_slot(
    child: &SettledSource,
    purpose: DependencyPurpose,
    target: target::TargetProfile,
) -> Option<usize> {
    child
        .stored_handoffs
        .iter()
        .position(|((stored_purpose, stored_target, _), _)| {
            *stored_purpose == purpose && *stored_target == target
        })
}

fn stored_handoff_from<'a>(
    child: &'a SettledSource,
    first_slot_index: usize,
    purpose: DependencyPurpose,
    target: target::TargetProfile,
    inputs: &PackageCompilationInputs,
) -> Option<&'a PackageBuildHandoff> {
    let digest = inputs.structural_content_digest();
    child.stored_handoffs[first_slot_index..]
        .iter()
        .find(|((stored_purpose, stored_target, stored_digest), _)| {
            *stored_purpose == purpose && *stored_target == target && *stored_digest == digest
        })
        .map(|(_, handoff)| handoff)
}

fn stored_handoff<'a>(
    child: &'a SettledSource,
    purpose: DependencyPurpose,
    target: target::TargetProfile,
    inputs: &PackageCompilationInputs,
) -> Option<&'a PackageBuildHandoff> {
    let first_slot_index = first_stored_handoff_slot(child, purpose, target)?;
    stored_handoff_from(child, first_slot_index, purpose, target, inputs)
}

#[cfg(test)]
mod tests {
    use super::validate_unique_supplied_aliases;
    use crate::project::bundled_store::{BundledChildStack, StoredBundledChild};
    use package_compilation::build_declarations::DependencyPurpose;

    fn demand(tag: u8) -> super::Demand {
        (
            semantic_vocabulary::PackageKeyIdentity::from_digest([tag; 32]).unwrap(),
            DependencyPurpose::Product,
            target::TargetProfile::LinuxX64,
        )
    }

    #[test]
    fn handoffs_dispatch_maximal_levels_but_commit_in_walk_order() {
        let mut rows = Vec::new();
        let result = super::plan_handoffs(&[demand(5), demand(6)], &mut rows, &|(package, ..)| {
            let tag = package.digest()[0];
            let children = match tag {
                1 | 2 => vec![],
                3 => vec![demand(1)],
                4 => vec![demand(1), demand(2)],
                5 => vec![demand(3), demand(4)],
                6 => vec![demand(4)],
                other => panic!("unexpected demand {other}"),
            };
            Ok((tag, children))
        });
        assert!(matches!(result, Ok(3)));
        assert_eq!(
            rows.iter()
                .map(|row| row.payload.unwrap())
                .collect::<Vec<_>>(),
            [1, 3, 2, 4, 5, 6]
        );
        assert_eq!(
            super::handoff_waves(&rows, None),
            [vec![0, 2], vec![1, 3], vec![4, 5]]
        );
        assert_eq!(
            super::handoff_waves(&rows, Some(target::TargetProfile::LinuxX64)),
            (0..6).map(|index| vec![index]).collect::<Vec<_>>()
        );
    }

    #[test]
    fn handoff_cycle_refuses_before_opening_the_cycle() {
        let mut rows = Vec::new();
        let result = super::plan_handoffs(&[demand(1)], &mut rows, &|(package, ..)| {
            Ok(((), vec![demand(3 - package.digest()[0])]))
        });
        let Err(super::HandoffFailure::Compile(error)) = result else {
            panic!("cycle was not refused")
        };
        assert_eq!(
            error.into_diagnostics()[0].message,
            "dependency graph contains a cycle"
        );
        assert!(rows.is_empty());
    }

    fn stored_child(tag: u8) -> StoredBundledChild {
        let mut store_key = [0u8; 32];
        store_key[0] = tag;
        StoredBundledChild {
            package_name: format!("pkg_{tag}"),
            purpose: DependencyPurpose::Product,
            store_key,
        }
    }

    #[test]
    fn supplied_alias_validation_handles_sorted_unsorted_and_duplicates() {
        assert!(validate_unique_supplied_aliases::<&str>(&[], |alias| alias).is_ok());
        assert!(validate_unique_supplied_aliases(&["alpha"], |alias| alias).is_ok());
        assert!(
            validate_unique_supplied_aliases(&["alpha", "beta", "gamma"], |alias| alias).is_ok()
        );
        assert!(
            validate_unique_supplied_aliases(&["gamma", "alpha", "beta", "delta"], |alias| alias)
                .is_ok()
        );

        let adjacent_dup =
            validate_unique_supplied_aliases(&["alpha", "beta", "beta"], |alias| alias)
                .expect_err("adjacent duplicate alias should fail");
        assert!(adjacent_dup.to_string().contains("`beta`"));

        let out_of_order_dup =
            validate_unique_supplied_aliases(&["alpha", "gamma", "beta", "alpha"], |alias| alias)
                .expect_err("out-of-order duplicate alias should fail");
        assert!(out_of_order_dup.to_string().contains("`alpha`"));

        let immediate_drop_dup =
            validate_unique_supplied_aliases(&["alpha", "gamma", "alpha"], |alias| alias)
                .expect_err("duplicate on first unsorted element should fail");
        assert!(immediate_drop_dup.to_string().contains("`alpha`"));
    }

    #[test]
    fn merge_bundled_children_preserves_order_and_deduplicates_across_large_frame() {
        let mut stack = BundledChildStack::default();
        stack.push_frame();
        stack.merge_into_top_frame(
            &[
                stored_child(9),
                stored_child(3),
                stored_child(7),
                stored_child(1),
            ],
            stored_child(5),
        );
        let transitive = vec![
            stored_child(7),
            stored_child(2),
            stored_child(9),
            stored_child(8),
            stored_child(2),
            stored_child(4),
        ];
        stack.merge_into_top_frame(&transitive, stored_child(6));
        stack.merge_into_top_frame(&[stored_child(4)], stored_child(3));
        let frame = stack.pop_frame();
        let tags: Vec<u8> = frame.iter().map(|child| child.store_key[0]).collect();
        assert_eq!(tags, vec![9, 3, 7, 1, 5, 2, 8, 4, 6]);
    }

    #[test]
    fn handoff_planning_index_scales_past_inline_limit_and_detects_deep_cycle() {
        let mut rows = Vec::new();
        let roots: Vec<_> = (20u8..=40).map(demand).collect();
        let result = super::plan_handoffs(&roots, &mut rows, &|(package, ..)| {
            let tag = package.digest()[0];
            let children = if tag <= 2 {
                vec![]
            } else if tag <= 19 {
                vec![demand(tag - 1), demand(tag - 2)]
            } else {
                vec![demand(tag - 1), demand((tag % 18) + 1)]
            };
            Ok((tag, children))
        });
        assert!(result.is_ok());
        assert_eq!(rows.len(), 40);
        // Every node must appear after all of its children in postorder.
        let mut positions = [usize::MAX; 41];
        for (position, row) in rows.iter().enumerate() {
            let tag = row.payload.unwrap() as usize;
            positions[tag] = position;
        }
        for tag in 3usize..=40 {
            assert!(positions[tag] > positions[tag - 1]);
        }

        // A 24-node deep cycle exercises ActiveDemandStack past its inline limit.
        let mut cycle_rows = Vec::new();
        let cycle = super::plan_handoffs(&[demand(1)], &mut cycle_rows, &|(package, ..)| {
            let tag = package.digest()[0];
            let next = if tag == 24 { 1 } else { tag + 1 };
            Ok((tag, vec![demand(next)]))
        });
        let Err(super::HandoffFailure::Compile(error)) = cycle else {
            panic!("deep cycle was not refused");
        };
        assert_eq!(
            error.into_diagnostics()[0].message,
            "dependency graph contains a cycle"
        );
        assert!(cycle_rows.is_empty());
    }
}
