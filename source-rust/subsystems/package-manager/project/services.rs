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

pub(super) struct SourceServices<'a, 's, 'p> {
    pub host: &'a mut SourceHost<'s, 'p>,
    pub acquired: &'a AcquiredBuildSource,
    pub requests: &'a mut Vec<((DependencyPurpose, usize), PreparedRequest)>, // Kept sorted by `(purpose, ordinal)` for binary-search reuse.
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
        if request_insertion_index == self.requests.len() {
            self.requests.push((key, prepared));
        } else {
            self.requests
                .insert(request_insertion_index, (key, prepared));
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
        if self.settled[index].build.has_live_source() && self.settled[index].graph.is_some() {
            return Ok(());
        }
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
                alias,
                child_build_source,
                inputs: self.settled[index].build.inputs().clone(),
                generated: None,
            });
        }
        let (inputs, handoff) =
            self.with_live_handoffs(|sources| sources.library_handoff(index, purpose))?;
        Ok(ProductQueryDependency {
            max_reach,
            alias,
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
                stored_handoffs: Vec::new(),
                bundled_store_key: None,
                transitive_bundled_children: Vec::new(),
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
                .find(|r| r.matches(backing))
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
            super::bundled_store::compute_bundled_store_key(
                child,
                purpose,
                self.profile,
                self.profile,
                &self.target_profiles,
                self.staged,
                &toolchain_identity,
                &toolchain_root,
                backing,
            )
        } else {
            None
        };
        if super::bundled_store::has_retained_records()
            && let Some(key) = maybe_store_key
            && let Some(index) =
                super::bundled_store::restore_bundled_into_host(self, child, purpose, key, backing)?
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
            let allow_pre_execute = !executed.pre_executed;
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
                    stored_handoffs: Vec::new(),
                    bundled_store_key: None,
                    transitive_bundled_children: Vec::new(),
                })?,
            ));
        }
        let previous_defer = self.in_defer_scope;
        self.in_defer_scope = false;
        let live_result = (|| -> Result<_, PackageCommandError> {
            let executed = self.member_or_execute(child, purpose, backing, alias)?;
            let allow_pre_execute = !executed.pre_executed;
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
                let Some(child_inputs) = product.package_inputs() else {
                    precompute_ok = false;
                    break;
                };
                let compute_sibling_build = handoff_purpose == DependencyPurpose::Product
                    && handoff_target == self.profile
                    && settled
                        .inputs()
                        .required_dependency_source_instances()
                        .is_empty();
                let (digest_result, sibling_build) = if compute_sibling_build
                    && worker_budget::current_workers() > 1
                {
                    let handoffs = self.handoffs();
                    worker_budget::join(
                        || super::bundled_store::compilation_inputs_digest(child_inputs),
                        || {
                            let build_inputs = handoffs
                                .select_dependency_inputs(
                                    &settled,
                                    DependencyPurpose::Build,
                                    self.profile,
                                )
                                .ok()?;
                            let build_digest =
                                super::bundled_store::compilation_inputs_digest(&build_inputs)
                                    .ok()?;
                            let build_handoff = product
                                .build_handoff_for_sibling_purpose(
                                    self.profile,
                                    &build_inputs,
                                    &handoff,
                                )
                                .ok()?;
                            Some((build_digest, build_handoff))
                        },
                    )
                } else {
                    let digest_result =
                        super::bundled_store::compilation_inputs_digest(child_inputs);
                    let sibling_build = if compute_sibling_build {
                        self.handoffs()
                            .select_dependency_inputs(
                                &settled,
                                DependencyPurpose::Build,
                                self.profile,
                            )
                            .ok()
                            .and_then(|build_inputs| {
                                let build_digest =
                                    super::bundled_store::compilation_inputs_digest(&build_inputs)
                                        .ok()?;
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
                    (digest_result, sibling_build)
                };
                let Ok(digest) = digest_result else {
                    precompute_ok = false;
                    break;
                };
                if let Some((build_digest, build_handoff)) = sibling_build {
                    stored_handoffs.push((
                        (DependencyPurpose::Build, self.profile, build_digest),
                        build_handoff,
                    ));
                }
                stored_handoffs.push(((handoff_purpose, handoff_target, digest), handoff));
            }
            if precompute_ok {
                let record = std::sync::Arc::new(super::bundled_store::BundledStoreRecord {
                    declaration,
                    build_entries: declared.build_entries().clone(),
                    source_requests,
                    evaluated: settled.evaluated().clone(),
                    inputs: settled.inputs().clone(),
                    stored_handoffs: stored_handoffs.clone(),
                    transitive_children: transitive_children.clone(),
                });
                super::bundled_store::store_record(key, record);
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
                stored_handoffs,
                bundled_store_key: maybe_store_key,
                transitive_bundled_children: transitive_children,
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
                    alias: alias
                        .unwrap_or_else(|| settled.declaration.package_name())
                        .to_owned(),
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

type CompletedDependencyKey = (
    semantic_vocabulary::PackageKeyIdentity,
    DependencyPurpose,
    &'static str,
);

/// Completed Build handoffs for one dependency walk. Each supplier Product
/// stays tied to the occurrence that produced its handoff.
#[derive(Default)]
pub(super) struct DependencyProducts {
    pub(super) check_handoffs: Option<super::check_handoffs::Handoffs>,
    completed: Vec<CompletedDependency>, // Append-only completed handoffs in commit order.
    completed_index: Vec<(CompletedDependencyKey, usize)>, // Sorted lookup index into `completed`.
    independent_target: Option<target::TargetProfile>, // Target for which Product dependencies must retain live supplier Products.
    /// Measured Build timings for every dependency Product opened in this walk.
    timings: Option<artifacts::compile_timings::CompileTimings>,
    /// Measured timings for dependency Build handoff declaration resolution/capture.
    handoff_timings: Option<artifacts::compile_timings::CompileTimings>,
    /// Outstanding checks and component suppliers in opening order.
    pending: Vec<PendingDependency>,
}

struct CompletedDependency {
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
    reuse: Option<super::check_handoffs::Request<'batch>>,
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
        if let Some(handoff) = self.reuse.as_ref().and_then(|request| request.lookup()) {
            self.reuse = None;
            return Ok(handoff);
        }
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
            if let Some(request) = self.reuse {
                request.stage(&handoff);
            }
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

/// Only products whose input handoffs have committed can enter this batch.
/// An unrelated sibling may wait here while the walker descends into another
/// branch. The bound covers the whole walk, including nested calls.
struct CaptureBatch<'a> {
    ready: Vec<OpenHandoff<'a>>, // Independent jobs whose dependency handoffs are already committed.
    width: usize, // Flush threshold; forced to 1 for offline check reuse or independent suppliers.
    check_handoffs: Option<&'a super::check_handoffs::Handoffs>,
}

impl CaptureBatch<'_> {
    fn finish(&mut self, products: &mut DependencyProducts) -> Result<(), CompileFailure> {
        let ready = &mut self.ready;
        use worker_budget::prelude::*;
        if ready.len() <= 1 {
            if let Some(mut job) = ready.pop() {
                let formed = job.open_and_form();
                job.commit(formed, products)?;
            }
            return Ok(());
        }
        // Indexed collection preserves the ordering of diagnostics, rechecks,
        // staged reuse writes, and supplier indices regardless of worker order.
        let formed = ready
            .par_iter_mut()
            .map(OpenHandoff::open_and_form)
            .collect_vec();
        for (job, result) in ready.drain(..).zip(formed) {
            job.commit(result, products)?;
        }
        Ok(())
    }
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
        let key = (package, purpose, deployment.target_name());
        super::search_sorted_by(&self.completed_index, |(existing_key, _)| {
            existing_key.cmp(&key)
        })
        .ok()
        .map(|entry_index| &self.completed[self.completed_index[entry_index].1])
    }

    fn record_completed(
        &mut self,
        package: semantic_vocabulary::PackageKeyIdentity,
        purpose: DependencyPurpose,
        deployment: target::TargetProfile,
        handoff: PackageBuildHandoff,
    ) -> usize {
        let completed_dependency_index = self.completed.len();
        self.completed.push(CompletedDependency {
            handoff,
            supplier: None,
        });
        let key = (package, purpose, deployment.target_name());
        if self
            .completed_index
            .last()
            .is_none_or(|(last_key, _)| *last_key < key)
        {
            self.completed_index.push((key, completed_dependency_index));
        } else {
            match super::search_sorted_by(&self.completed_index, |(existing_key, _)| {
                existing_key.cmp(&key)
            }) {
                Ok(existing_index) => {
                    self.completed_index[existing_index].1 = completed_dependency_index;
                }
                Err(insert_index) => {
                    self.completed_index
                        .insert(insert_index, (key, completed_dependency_index));
                }
            }
        }
        completed_dependency_index
    }

    fn record_completed_unsorted(
        &mut self,
        package: semantic_vocabulary::PackageKeyIdentity,
        purpose: DependencyPurpose,
        deployment: target::TargetProfile,
        handoff: PackageBuildHandoff,
    ) -> usize {
        let completed_dependency_index = self.completed.len();
        self.completed.push(CompletedDependency {
            handoff,
            supplier: None,
        });
        let key = (package, purpose, deployment.target_name());
        self.completed_index.push((key, completed_dependency_index));
        completed_dependency_index
    }

    fn sort_completed_index(&mut self) {
        if self.completed_index.len() <= 1 {
            return;
        }
        if self
            .completed_index
            .windows(2)
            .all(|pair| pair[0].0 < pair[1].0)
        {
            return;
        }
        self.completed_index
            .sort_by(|left, right| left.0.cmp(&right.0));
        let mut write_index = 0usize;
        for read_index in 0..self.completed_index.len() {
            if write_index > 0
                && self.completed_index[write_index - 1].0 == self.completed_index[read_index].0
            {
                self.completed_index[write_index - 1] = self.completed_index[read_index];
            } else {
                self.completed_index[write_index] = self.completed_index[read_index];
                write_index += 1;
            }
        }
        self.completed_index.truncate(write_index);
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
                        && request.target.is_none_or(|selected| {
                            selected.canonical_name() == target.target_name()
                        })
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
            let base_inputs = if worker_budget::current_workers() > 1 {
                self.select_dependency_inputs(settled, purpose, target).ok()
            } else {
                None
            };
            let opened = if let Some(base_inputs) = base_inputs.as_ref()
                && worker_budget::current_workers() > 1
            {
                let (dep_result, (speculative, prepared_syntax)) = worker_budget::join(
                    || self.dependency_inputs(settled, purpose, target, products),
                    || {
                        let speculative =
                            settled.start_speculative_build_recheck(base_inputs, scope);
                        let prepared_syntax =
                            (base_inputs.required_dependency_source_instances().len() >= 4)
                                .then(|| settled.prepare_product_syntax_closure(base_inputs))
                                .flatten();
                        (speculative, prepared_syntax)
                    },
                );
                dep_result.and_then(|inputs| {
                    settled
                        .open_pending_with_speculative_recheck(
                            inputs,
                            scope,
                            speculative,
                            prepared_syntax,
                        )
                        .map_err(Into::into)
                })
            } else {
                self.dependency_inputs(settled, purpose, target, products)
                    .and_then(|inputs| {
                        settled
                            .open_pending_with_speculative_recheck(inputs, scope, None, None)
                            .map_err(Into::into)
                    })
            };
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
                    stored_handoff_from(child, first_slot_index, purpose, target, &inputs)?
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
    fn dependency_inputs(
        &self,
        settled: &project_build::SettledDependency,
        purpose: DependencyPurpose,
        target: target::TargetProfile,
        products: &mut DependencyProducts,
    ) -> Result<PackageCompilationInputs, HandoffFailure> {
        let inputs = self.select_dependency_inputs(settled, purpose, target)?;
        // Offline check cache eviction depends on commit order. Also avoid
        // batching whole component suppliers, whose Products remain live.
        let check_handoffs = products.check_handoffs.clone();
        if check_handoffs.is_none()
            && products.independent_target.is_none()
            && worker_budget::current_workers() > 1
        {
            return self.join_dependency_inputs_parallel_waves(inputs, target, products);
        }
        let mut batch = CaptureBatch {
            ready: Vec::new(),
            width: 1,
            check_handoffs: check_handoffs.as_ref(),
        };
        let result = self.join_dependency_inputs(inputs, target, products, &mut batch);
        // A pending earlier declaration failure takes precedence over a later
        // opening failure. A successful walk already drained all its demands.
        batch.finish(products)?;
        result
    }

    /// Executes independent dependency handoff openings in topological waves
    /// while committing completed handoffs, Build rechecks, timings, and any
    /// first refusal in exact depth-first post-order.
    fn join_dependency_inputs_parallel_waves(
        &self,
        inputs: PackageCompilationInputs,
        target: target::TargetProfile,
        products: &mut DependencyProducts,
    ) -> Result<PackageCompilationInputs, HandoffFailure> {
        struct HandoffNode {
            package: semantic_vocabulary::PackageKeyIdentity,
            purpose: DependencyPurpose,
            deployment: target::TargetProfile,
            child_index: usize,
            selected: PackageCompilationInputs,
            required_instances: Vec<(semantic_vocabulary::PackageKeyIdentity, DependencyPurpose)>,
            uncompleted_dependencies: Vec<usize>,
        }

        enum WaveOutcome {
            Stored {
                package: semantic_vocabulary::PackageKeyIdentity,
                purpose: DependencyPurpose,
                deployment: target::TargetProfile,
                handoff: PackageBuildHandoff,
            },
            Completed {
                package: semantic_vocabulary::PackageKeyIdentity,
                purpose: DependencyPurpose,
                deployment: target::TargetProfile,
                handoff_timings: artifacts::compile_timings::CompileTimings,
                product_timings: Option<artifacts::compile_timings::CompileTimings>,
                recheck: Option<project_build::OwedBuildRecheck>,
                result: Result<PackageBuildHandoff, CompileFailure>,
            },
            Failure(HandoffFailure),
        }

        let mut nodes: Vec<HandoffNode> = Vec::new();
        let mut node_index_by_key: Vec<(CompletedDependencyKey, usize)> = Vec::new();

        fn lookup_node_index(
            index_table: &[(CompletedDependencyKey, usize)],
            key: &CompletedDependencyKey,
        ) -> Result<usize, usize> {
            super::search_sorted_by(index_table, |(existing_key, _)| existing_key.cmp(key))
        }

        fn collect_nodes(
            sources: &HandoffSources<'_>,
            required_instances: &[(semantic_vocabulary::PackageKeyIdentity, DependencyPurpose)],
            target: target::TargetProfile,
            products: &DependencyProducts,
            nodes: &mut Vec<HandoffNode>,
            node_index_by_key: &mut Vec<(CompletedDependencyKey, usize)>,
        ) -> Result<Vec<usize>, HandoffFailure> {
            let mut uncompleted_dependencies = Vec::new();
            for &(package, purpose) in required_instances {
                let deployment = match purpose {
                    DependencyPurpose::Product => target,
                    DependencyPurpose::Build => sources.profile,
                };
                if products
                    .find_completed(package, purpose, deployment)
                    .is_some()
                {
                    continue;
                }
                let key = (package, purpose, deployment.target_name());
                if let Ok(found_slot) = lookup_node_index(node_index_by_key, &key) {
                    uncompleted_dependencies.push(node_index_by_key[found_slot].1);
                    continue;
                }
                let child_index = sources.find_settled_by_identity(package).ok_or_else(|| {
                    refused("dependency graph has no corresponding settled Build")
                })?;
                let child = &sources.settled[child_index];
                let selected =
                    sources.select_dependency_inputs(&child.build, purpose, deployment)?;
                let child_required = selected.required_dependency_source_instances();
                let child_deps = collect_nodes(
                    sources,
                    &child_required,
                    deployment,
                    products,
                    nodes,
                    node_index_by_key,
                )?;
                let node_index = nodes.len();
                nodes.push(HandoffNode {
                    package,
                    purpose,
                    deployment,
                    child_index,
                    selected,
                    required_instances: child_required,
                    uncompleted_dependencies: child_deps,
                });
                match lookup_node_index(node_index_by_key, &key) {
                    Ok(existing_slot) => node_index_by_key[existing_slot].1 = node_index,
                    Err(insert_slot) => {
                        node_index_by_key.push((key, node_index));
                        if insert_slot + 1 < node_index_by_key.len() {
                            node_index_by_key[insert_slot..].rotate_right(1);
                        }
                    }
                }
                uncompleted_dependencies.push(node_index);
            }
            Ok(uncompleted_dependencies)
        }

        let root_required = inputs.required_dependency_source_instances();
        collect_nodes(
            self,
            &root_required,
            target,
            products,
            &mut nodes,
            &mut node_index_by_key,
        )?;

        if !nodes.is_empty() {
            let node_count = nodes.len();
            let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); node_count];
            let mut remaining_deps: Vec<usize> = vec![0; node_count];
            let mut initial_ready: Vec<usize> = Vec::new();
            for (node_index, node) in nodes.iter().enumerate() {
                let mut unique_deps = node.uncompleted_dependencies.clone();
                if unique_deps.len() > 1 {
                    unique_deps.sort_unstable();
                    unique_deps.dedup();
                }
                remaining_deps[node_index] = unique_deps.len();
                if unique_deps.is_empty() {
                    initial_ready.push(node_index);
                } else {
                    for dep_index in unique_deps {
                        dependents[dep_index].push(node_index);
                    }
                }
            }

            // `nodes` is in topological post-order (every dependency has a smaller
            // index than its dependents), so a single reverse pass computes exact
            // byte-weighted critical-path work and depth for priority scheduling.
            let mut critical_work = vec![0u64; node_count];
            let mut critical_depth = vec![1u32; node_count];
            for node_index in (0..node_count).rev() {
                let child_settled = &self.settled[nodes[node_index].child_index];
                let configuration = &child_settled.build.evaluated().configuration;
                let exports_product_declarations = !configuration.native_formations.is_empty()
                    || !configuration.native_binding_requests.is_empty()
                    || !configuration.native_export_requests.is_empty()
                    || !configuration.behavior_exclusion_requests.is_empty()
                    || configuration
                        .declared_product_selections
                        .iter()
                        .any(|request| !request.operation.uses_tests_facet())
                    || configuration
                        .product_selection_requests
                        .iter()
                        .any(|event| {
                            !event.request.operation.uses_tests_facet()
                                || event.test_group.is_none()
                        });
                let self_bytes = child_settled
                    .source
                    .source_capture()
                    .normalized()
                    .byte_count
                    .max(1)
                    .saturating_add(if exports_product_declarations {
                        64 * 1024 * 1024
                    } else {
                        0
                    });
                let mut deepest_work = 0u64;
                let mut deepest_dependent = 0u32;
                for &dependent in &dependents[node_index] {
                    deepest_work = deepest_work.max(critical_work[dependent]);
                    deepest_dependent = deepest_dependent.max(critical_depth[dependent]);
                }
                critical_work[node_index] = self_bytes.saturating_add(deepest_work);
                critical_depth[node_index] = deepest_dependent.saturating_add(1);
            }

            #[derive(Clone, Copy)]
            enum ResolvedBundleSource {
                Produced(usize),
                Completed(usize),
                Missing,
            }

            #[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
            struct ReadyNode {
                critical_work: u64,
                critical_depth: u32,
                dependents_len: usize,
                node_index: usize,
            }

            let resolved_bundles: Vec<Vec<ResolvedBundleSource>> = nodes
                .iter()
                .map(|node| {
                    node.required_instances
                        .iter()
                        .map(|&(dep_package, dep_purpose)| {
                            let dep_deployment = match dep_purpose {
                                DependencyPurpose::Product => node.deployment,
                                DependencyPurpose::Build => self.profile,
                            };
                            let dep_key = (dep_package, dep_purpose, dep_deployment.target_name());
                            if let Ok(slot) = lookup_node_index(&node_index_by_key, &dep_key) {
                                ResolvedBundleSource::Produced(node_index_by_key[slot].1)
                            } else if let Ok(slot) =
                                super::search_sorted_by(&products.completed_index, |(k, _)| {
                                    k.cmp(&dep_key)
                                })
                            {
                                ResolvedBundleSource::Completed(products.completed_index[slot].1)
                            } else {
                                ResolvedBundleSource::Missing
                            }
                        })
                        .collect()
                })
                .collect();

            let initial_heap: std::collections::BinaryHeap<ReadyNode> = initial_ready
                .into_iter()
                .map(|node_index| ReadyNode {
                    critical_work: critical_work[node_index],
                    critical_depth: critical_depth[node_index],
                    dependents_len: dependents[node_index].len(),
                    node_index,
                })
                .collect();

            enum DependencyBundleRef<'a> {
                Produced(std::sync::Arc<PackageBuildHandoff>),
                Completed(&'a PackageBuildHandoff),
            }

            struct DagState {
                ready: std::collections::BinaryHeap<ReadyNode>,
                active: usize,
                remaining_deps: Vec<usize>,
                handoffs: Vec<Option<std::sync::Arc<PackageBuildHandoff>>>,
                outcomes: Vec<Option<WaveOutcome>>,
            }

            struct DagContext<'a, 'batch> {
                sources: &'a HandoffSources<'batch>,
                products: &'a DependencyProducts,
                nodes: &'a [HandoffNode],
                resolved_bundles: &'a [Vec<ResolvedBundleSource>],
                dependents: &'a [Vec<usize>],
                critical_work: &'a [u64],
                critical_depth: &'a [u32],
                max_concurrency: usize,
                state: std::sync::Mutex<DagState>,
            }

            fn pop_next_ready<'a, 'batch>(
                context: &'a DagContext<'a, 'batch>,
                guard: &mut DagState,
            ) -> Option<(usize, Option<Vec<DependencyBundleRef<'a>>>)> {
                if guard.active >= context.max_concurrency {
                    return None;
                }
                let node_index = guard.ready.pop()?.node_index;
                guard.active += 1;
                let sources = &context.resolved_bundles[node_index];
                let mut bundle_refs = Vec::with_capacity(sources.len());
                let mut missing_bundle = false;
                for &source in sources {
                    match source {
                        ResolvedBundleSource::Produced(dep_node_index) => {
                            if let Some(bundle) = &guard.handoffs[dep_node_index] {
                                bundle_refs.push(DependencyBundleRef::Produced(
                                    std::sync::Arc::clone(bundle),
                                ));
                            } else {
                                missing_bundle = true;
                                break;
                            }
                        }
                        ResolvedBundleSource::Completed(completed_index) => {
                            bundle_refs.push(DependencyBundleRef::Completed(
                                &context.products.completed[completed_index].handoff,
                            ));
                        }
                        ResolvedBundleSource::Missing => {
                            missing_bundle = true;
                            break;
                        }
                    }
                }
                Some((node_index, (!missing_bundle).then_some(bundle_refs)))
            }

            fn execute_node<'a, 'batch>(
                context: &'a DagContext<'a, 'batch>,
                node_index: usize,
                bundle_refs: Option<Vec<DependencyBundleRef<'a>>>,
            ) -> (Option<std::sync::Arc<PackageBuildHandoff>>, WaveOutcome) {
                let node = &context.nodes[node_index];
                let Some(bundle_refs) = bundle_refs else {
                    return (
                        None,
                        WaveOutcome::Failure(
                            refused("dependency Product did not produce its requested handoff")
                                .into(),
                        ),
                    );
                };
                let bundles: Vec<PackageBuildHandoff> = bundle_refs
                    .into_iter()
                    .map(|bundle_ref| match bundle_ref {
                        DependencyBundleRef::Produced(bundle) => (*bundle).clone(),
                        DependencyBundleRef::Completed(bundle) => bundle.clone(),
                    })
                    .collect();
                let assembled = node
                    .selected
                    .clone()
                    .with_complete_dependency_build_handoffs(bundles)
                    .map_err(|errors| {
                        HandoffFailure::from(refused(format!(
                            "cannot admit dependency Build handoffs: {errors:?}"
                        )))
                    })
                    .and_then(|joined| {
                        joined
                            .validate_execution_context(
                                Some(node.deployment),
                                Some(context.sources.profile),
                            )
                            .map_err(CompileFailure::from)
                            .map_err(HandoffFailure::from)?;
                        Ok(joined)
                    });
                match assembled {
                    Err(failure) => (None, WaveOutcome::Failure(failure)),
                    Ok(child_inputs) => {
                        let child = &context.sources.settled[node.child_index];
                        match stored_handoff(child, node.purpose, node.deployment, &child_inputs) {
                            Ok(Some(bundle)) => {
                                let bundle = bundle.clone();
                                (
                                    Some(std::sync::Arc::new(bundle.clone())),
                                    WaveOutcome::Stored {
                                        package: node.package,
                                        purpose: node.purpose,
                                        deployment: node.deployment,
                                        handoff: bundle,
                                    },
                                )
                            }
                            Err(failure) => (None, WaveOutcome::Failure(failure.into())),
                            Ok(None) if !child.build.has_live_source() => (
                                None,
                                WaveOutcome::Failure(HandoffFailure::NeedsLiveBuild(
                                    node.child_index,
                                )),
                            ),
                            Ok(None) => {
                                let mut job = OpenHandoff {
                                    package: node.package,
                                    purpose: node.purpose,
                                    deployment: node.deployment,
                                    settled: &child.build,
                                    inputs: Some(child_inputs),
                                    product: None,
                                    keep_supplier: false,
                                    reuse: None,
                                    timings: super::planning_timings(context.sources.timings),
                                };
                                let result = job.open_and_form();
                                let ok_bundle = result
                                    .as_ref()
                                    .ok()
                                    .map(|handoff| std::sync::Arc::new(handoff.clone()));
                                // Release and drop non-supplier `PlannedProduct` on the worker
                                // thread so teardown scales across workers instead of blocking
                                // serial post-order commit.
                                let (product_timings, recheck) = match job.product.take() {
                                    Some(product) => {
                                        let (mut opened, recheck) = product.release_for_check();
                                        let measured = opened.take_timings();
                                        drop(opened);
                                        (Some(measured), recheck)
                                    }
                                    None => (None, None),
                                };
                                (
                                    ok_bundle,
                                    WaveOutcome::Completed {
                                        package: job.package,
                                        purpose: job.purpose,
                                        deployment: job.deployment,
                                        handoff_timings: job.timings,
                                        product_timings,
                                        recheck,
                                        result,
                                    },
                                )
                            }
                        }
                    }
                }
            }

            fn finish_node<'a, 'batch>(
                context: &'a DagContext<'a, 'batch>,
                node_index: usize,
                produced_handoff: Option<std::sync::Arc<PackageBuildHandoff>>,
                outcome: WaveOutcome,
            ) -> Vec<(usize, Option<Vec<DependencyBundleRef<'a>>>)> {
                let mut guard = context.state.lock().expect("handoff DAG lock poisoned");
                guard.active -= 1;
                let succeeded = produced_handoff.is_some();
                if let Some(bundle) = produced_handoff {
                    guard.handoffs[node_index] = Some(bundle);
                }
                guard.outcomes[node_index] = Some(outcome);
                if succeeded {
                    for &dependent in &context.dependents[node_index] {
                        guard.remaining_deps[dependent] -= 1;
                        if guard.remaining_deps[dependent] == 0 {
                            guard.ready.push(ReadyNode {
                                critical_work: context.critical_work[dependent],
                                critical_depth: context.critical_depth[dependent],
                                dependents_len: context.dependents[dependent].len(),
                                node_index: dependent,
                            });
                        }
                    }
                }
                let mut next_batch = Vec::new();
                while let Some(next_item) = pop_next_ready(context, &mut guard) {
                    next_batch.push(next_item);
                }
                next_batch
            }

            fn spawn_batch<'scope, 'batch>(
                scope: &worker_budget::Scope<'scope>,
                context: &'scope DagContext<'scope, 'batch>,
                batch: Vec<(usize, Option<Vec<DependencyBundleRef<'scope>>>)>,
            ) {
                for (node_index, bundle_refs) in batch {
                    scope.spawn(move |inner_scope| {
                        let mut current = (node_index, bundle_refs);
                        loop {
                            let (produced_handoff, outcome) =
                                execute_node(context, current.0, current.1);
                            let mut next_batch =
                                finish_node(context, current.0, produced_handoff, outcome);
                            if next_batch.is_empty() {
                                break;
                            }
                            let head = next_batch.remove(0);
                            if !next_batch.is_empty() {
                                spawn_batch(inner_scope, context, next_batch);
                            }
                            current = head;
                        }
                    });
                }
            }

            let worker_count = worker_budget::current_workers().min(node_count).max(1);
            let context = DagContext {
                sources: self,
                products,
                nodes: &nodes,
                resolved_bundles: &resolved_bundles,
                dependents: &dependents,
                critical_work: &critical_work,
                critical_depth: &critical_depth,
                max_concurrency: worker_count,
                state: std::sync::Mutex::new(DagState {
                    ready: initial_heap,
                    active: 0,
                    remaining_deps,
                    handoffs: vec![None; node_count],
                    outcomes: (0..node_count).map(|_| None).collect(),
                }),
            };

            if worker_count <= 1 {
                loop {
                    let next = {
                        let mut guard = context.state.lock().expect("handoff DAG lock poisoned");
                        pop_next_ready(&context, &mut guard)
                    };
                    let Some((node_index, bundle_refs)) = next else {
                        break;
                    };
                    let (produced_handoff, outcome) =
                        execute_node(&context, node_index, bundle_refs);
                    let mut guard = context.state.lock().expect("handoff DAG lock poisoned");
                    guard.active -= 1;
                    let succeeded = produced_handoff.is_some();
                    if let Some(bundle) = produced_handoff {
                        guard.handoffs[node_index] = Some(bundle);
                    }
                    guard.outcomes[node_index] = Some(outcome);
                    if succeeded {
                        for &dependent in &context.dependents[node_index] {
                            guard.remaining_deps[dependent] -= 1;
                            if guard.remaining_deps[dependent] == 0 {
                                guard.ready.push(ReadyNode {
                                    critical_work: context.critical_work[dependent],
                                    critical_depth: context.critical_depth[dependent],
                                    dependents_len: context.dependents[dependent].len(),
                                    node_index: dependent,
                                });
                            }
                        }
                    }
                }
            } else {
                // Spawn only ready DAG nodes onto `worker_budget::scope` with zero
                // `Condvar`-blocked worker threads, so remaining workers stay free
                // to run background Build rechecks and internal parallel work during
                // narrow critical-path tails.
                worker_budget::scope(|scope| {
                    let initial_batch = {
                        let mut guard = context.state.lock().expect("handoff DAG lock poisoned");
                        let mut batch = Vec::new();
                        while let Some(item) = pop_next_ready(&context, &mut guard) {
                            batch.push(item);
                        }
                        batch
                    };
                    spawn_batch(scope, &context, initial_batch);
                });
            }
            let outcomes = context
                .state
                .into_inner()
                .expect("handoff DAG lock poisoned")
                .outcomes;
            for outcome in outcomes {
                let Some(outcome) = outcome else {
                    return Err(refused("dependency handoff DAG did not complete a node").into());
                };
                match outcome {
                    WaveOutcome::Stored {
                        package,
                        purpose,
                        deployment,
                        handoff,
                    } => {
                        products.record_completed_unsorted(package, purpose, deployment, handoff);
                    }
                    WaveOutcome::Completed {
                        package,
                        purpose,
                        deployment,
                        handoff_timings,
                        product_timings,
                        recheck,
                        result,
                    } => {
                        products.extend_handoff_timings(&handoff_timings);
                        let Some(product_timings) = product_timings else {
                            return Err(result
                                .expect_err("missing opened product implies opening failed")
                                .into());
                        };
                        if product_timings.is_enabled() {
                            products
                                .timings
                                .get_or_insert_with(
                                    artifacts::compile_timings::CompileTimings::enabled,
                                )
                                .extend(&product_timings);
                        }
                        products
                            .pending
                            .extend(recheck.map(PendingDependency::Recheck));
                        let handoff = result?;
                        products.record_completed_unsorted(package, purpose, deployment, handoff);
                    }
                    WaveOutcome::Failure(failure) => return Err(failure),
                }
            }
            products.sort_completed_index();
        }

        let mut bundles = Vec::with_capacity(root_required.len());
        for (package, purpose) in root_required {
            let deployment = match purpose {
                DependencyPurpose::Product => target,
                DependencyPurpose::Build => self.profile,
            };
            let row = products
                .find_completed(package, purpose, deployment)
                .ok_or_else(|| {
                    refused("dependency Product did not produce its requested handoff")
                })?;
            bundles.push(row.handoff.clone());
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

    fn join_dependency_inputs<'batch>(
        &'batch self,
        inputs: PackageCompilationInputs,
        target: target::TargetProfile,
        products: &mut DependencyProducts,
        batch: &mut CaptureBatch<'batch>,
    ) -> Result<PackageCompilationInputs, HandoffFailure> {
        let required_instances = inputs.required_dependency_source_instances();
        let profile = |purpose| match purpose {
            DependencyPurpose::Product => target,
            DependencyPurpose::Build => self.profile,
        };
        for &(package, purpose) in &required_instances {
            let deployment = profile(purpose);
            if products
                .find_completed(package, purpose, deployment)
                .is_some()
                || batch.ready.iter().any(|job| {
                    job.package == package && job.purpose == purpose && job.deployment == deployment
                })
            {
                continue;
            }
            let child_index = self
                .find_settled_by_identity(package)
                .ok_or_else(|| refused("dependency graph has no corresponding settled Build"))?;
            let child = &self.settled[child_index];
            let selected = self.select_dependency_inputs(&child.build, purpose, deployment)?;
            let child_inputs =
                self.join_dependency_inputs(selected, deployment, products, batch)?;
            let keep_supplier = purpose == DependencyPurpose::Product
                && products.independent_target == Some(deployment);
            if !keep_supplier
                && let Some(bundle) = stored_handoff(child, purpose, deployment, &child_inputs)?
            {
                batch.finish(products)?;
                products.record_completed(package, purpose, deployment, bundle.clone());
                continue;
            }
            if !child.build.has_live_source() {
                return Err(HandoffFailure::NeedsLiveBuild(child_index));
            }
            let reuse = batch
                .check_handoffs
                .filter(|_| !keep_supplier && purpose.is_product())
                .and_then(|batch| batch.request(child, &child_inputs, self.profile, deployment));
            let handoff_timings = super::planning_timings(self.timings);
            batch.ready.push(OpenHandoff {
                package,
                purpose,
                deployment,
                settled: &child.build,
                inputs: Some(child_inputs),
                product: None,
                keep_supplier,
                reuse,
                timings: handoff_timings,
            });
            if batch.ready.len() >= batch.width {
                batch.finish(products)?;
            }
        }
        // Consume the completed rows in the exact instance order, independent of
        // where in the depth-first walk each declaration was first requested.
        let mut bundles = Vec::with_capacity(required_instances.len());
        for (package, purpose) in required_instances {
            let deployment = profile(purpose);
            if products
                .find_completed(package, purpose, deployment)
                .is_none()
            {
                batch.finish(products)?;
            }
            let row = products
                .find_completed(package, purpose, deployment)
                .ok_or_else(|| {
                    refused("dependency Product did not produce its requested handoff")
                })?;
            bundles.push(row.handoff.clone());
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
) -> Result<Option<&'a PackageBuildHandoff>, CompileFailure> {
    let digest = super::bundled_store::compilation_inputs_digest(inputs).map_err(refused)?;
    Ok(child.stored_handoffs[first_slot_index..]
        .iter()
        .find(|((stored_purpose, stored_target, stored_digest), _)| {
            *stored_purpose == purpose && *stored_target == target && *stored_digest == digest
        })
        .map(|(_, handoff)| handoff))
}

fn stored_handoff<'a>(
    child: &'a SettledSource,
    purpose: DependencyPurpose,
    target: target::TargetProfile,
    inputs: &PackageCompilationInputs,
) -> Result<Option<&'a PackageBuildHandoff>, CompileFailure> {
    let Some(first_slot_index) = first_stored_handoff_slot(child, purpose, target) else {
        return Ok(None);
    };
    stored_handoff_from(child, first_slot_index, purpose, target, inputs)
}

#[cfg(test)]
mod tests {
    use super::validate_unique_supplied_aliases;
    use crate::project::bundled_store::{BundledChildStack, StoredBundledChild};
    use package_compilation::build_declarations::DependencyPurpose;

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
}
