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
use std::collections::BTreeMap;

pub(super) struct SourceServices<'a, 's, 'p> {
    pub host: &'a mut SourceHost<'s, 'p>,
    pub acquired: &'a AcquiredBuildSource,
    pub requests: &'a mut BTreeMap<(DependencyPurpose, usize), PreparedRequest>,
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
    activation
        .requests()
        .iter()
        .filter_map(move |issued| match issued.request() {
            BuildRequest::Dependency {
                purpose: registered,
                alias,
                max_reach,
                ..
            } if *registered == purpose => {
                Some((alias.as_ref().map(|alias| alias.as_str()), max_reach))
            }
            _ => None,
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
        if let Some(request) = self.requests.get(&(purpose, ordinal)) {
            return Ok(request.settled);
        }
        let (backing, alias) = issued
            .iter()
            .filter_map(|issued| match issued.request() {
                BuildRequest::Dependency {
                    purpose: registered,
                    alias,
                    ..
                } if *registered == purpose => Some((
                    issued.dependency_backing(),
                    alias.as_ref().map(|name| name.as_str()),
                )),
                _ => None,
            })
            .nth(ordinal)
            .ok_or_else(|| refused("Build dependency has no issued registration"))?;
        let frozen = backing
            .frozen
            .as_ref()
            .map(|binding| {
                self.host
                    .frozen_library(binding.library())
                    .map(|index| self.host.settled[index].source.clone())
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
        let index = self
            .host
            .settle_dependency(&child, purpose, backing, alias)?;
        self.requests.insert(
            (purpose, ordinal),
            PreparedRequest {
                settled: index,
                acquisition: child,
            },
        );
        Ok(index)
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

    pub(super) fn library_input(
        &self,
        settled: &SettledSource,
        purpose: DependencyPurpose,
        alias: String,
        max_reach: semantic_vocabulary::dependency_reach::DependencyReach,
    ) -> Result<ProductQueryDependency, CompileFailure> {
        let child_build_source = settled.build.evaluated().base_source_consumption_commitment;
        if purpose == DependencyPurpose::Product {
            // Build has returned; the Product's consumer chooses its deployment.
            return Ok(ProductQueryDependency {
                max_reach,
                alias,
                child_build_source,
                inputs: settled.build.inputs().clone(),
                generated: None,
            });
        }
        let (product, handoff) = self.handoffs().dependency_handoff(
            &settled.build,
            purpose,
            self.profile,
            &mut DependencyProducts::default(),
        )?;
        Ok(ProductQueryDependency {
            max_reach,
            alias,
            child_build_source,
            inputs: product
                .package_inputs()
                .ok_or_else(|| refused("prepared dependency lost its package source"))?
                .clone(),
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
        let mut aliases = std::collections::BTreeSet::new();
        for library in libraries {
            if !aliases.insert(&library.alias) {
                return Err(format!(
                    "duplicate supplied Build library alias `{}`",
                    library.alias.as_str()
                )
                .into());
            }
        }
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
                &self.settled[index],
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
        self.acquisitions.admit_build_descent(&self.active, child)?;
        if let Some(i) = self
            .settled
            .iter()
            .position(|settled| settled.source.same_source(child))
        {
            child.verify_reused_capture(&self.settled[i].source)?;
            if let Some(registration) = self.settled[i]
                .registrations
                .iter()
                .find(|r| r.matches(backing))
            {
                super::require_programs(&registration.required_programs, &backing.programs)?;
                return Ok(i);
            }
            // An incoming library already holds the resolved Product and its
            // frozen dependency closure, so forwarding it skips running its Build.
            if let Some(binding) = &backing.frozen {
                let index = self.frozen_library(binding.library())?;
                for registration in &self.settled[index].registrations {
                    super::require_programs(&registration.required_programs, &backing.programs)?;
                }
                return Ok(index);
            }
        }
        let executed = self.member_or_execute(child, purpose, backing, alias)?;
        let child = &executed.receiving;
        let stage = executed.stage;
        let required_programs = stage.used_programs();
        let declared = child.declare_build(stage.returned())?;
        declared.require_dependency()?;
        let resolved = self.join(child.clone(), stage)?;
        let settled = resolved.root.settle_dependency(resolved.inputs)?;
        self.session
            .record_source_completion(settled.evaluated().source_completion_accounting.clone());
        Ok(self.remember_settled(SettledSource {
            source: child.clone(),
            registrations: vec![SettledRegistration {
                network: backing.network.clone(),
                granted_programs: backing.programs.clone(),
                directories: backing.directories.clone(),
                delegated_filesystem: backing.delegated_filesystem.clone(),
                required_programs,
            }],
            declaration: declared,
            build: settled,
            graph: resolved.sources,
        })?)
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
        let i = self.dependency(
            activation.requests(),
            request.purpose,
            request.request_ordinal,
        )?;
        let settled = &self.host.settled[i];
        let (alias, max_reach) = registered_uses(activation, request.purpose)
            .nth(request.request_ordinal)
            .ok_or_else(|| refused("Build preparation names no issued dependency"))?;
        let alias = alias
            .unwrap_or_else(|| settled.declaration.package_name())
            .to_owned();
        self.host
            .library_input(settled, request.purpose, alias, max_reach.clone())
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
                let i = self.dependency(activation.requests(), purpose, ordinal)?;
                let settled = &self.host.settled[i];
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
        let products = self.host.handoffs();
        for settled in self
            .host
            .settled
            .iter()
            .filter(|settled| settled.declaration.identity() == handoff.package())
        {
            // A backing may live in an unimported module, so the provider's
            // Product covers the whole package. The Build handoff commits to
            // the sources read before that seeding, matching the library handoff.
            let (product, formed) = products.handoff_product(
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
        ))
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
    pub accepted: Option<crate::operations::AcceptedDeployment<'a>>,
    pub profile: target::TargetProfile,
    pub settled: &'a [super::SettledSource],
    pub timings: bool,
}

impl SourceHost<'_, '_> {
    fn handoffs(&self) -> HandoffSources<'_> {
        HandoffSources {
            accepted: None,
            profile: self.profile,
            settled: &self.settled,
            timings: self.timings,
        }
    }
}

/// Completed Build handoffs for one dependency walk. Each supplier Product
/// stays tied to the occurrence that produced its handoff.
#[derive(Default)]
pub(super) struct DependencyProducts {
    by_package: BTreeMap<semantic_vocabulary::PackageKeyIdentity, Vec<CompletedDependency>>,
    independent_target: Option<target::TargetProfile>,
    /// Measured Build timings for every dependency Product opened in this walk.
    timings: Option<artifacts::compile_timings::CompileTimings>,
    /// Measured timings for dependency Build handoff declaration resolution/capture.
    handoff_timings: Option<artifacts::compile_timings::CompileTimings>,
    /// Products opened in this walk, in opening order, with in-flight Build rechecks.
    pending: Vec<PendingDependency>,
}

struct CompletedDependency {
    handoff: PackageBuildHandoff,
    supplier: Option<project_build::PlannedProduct>,
}

struct PendingDependency {
    product: project_build::PendingProduct,
    /// Entry that stores this Product as a supplier once its handoff forms.
    supplier: Option<(semantic_vocabulary::PackageKeyIdentity, usize)>,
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
    /// Waits for every opened Product in opening order so the first refusal
    /// matches a sequential walk.
    fn settle(&mut self) -> Result<(), CompileFailure> {
        for pending in std::mem::take(&mut self.pending) {
            let product = pending.product.settle()?;
            self.record_timings(&product);
            if let Some((package, row)) = pending.supplier
                && let Some(row) = self
                    .by_package
                    .get_mut(&package)
                    .and_then(|rows| rows.get_mut(row))
            {
                row.supplier = Some(product);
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
    ) -> BTreeMap<semantic_vocabulary::PackageKeyIdentity, project_build::PlannedProduct> {
        self.by_package
            .into_values()
            .flatten()
            .filter_map(|row| row.supplier.map(|product| (row.handoff.package(), product)))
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
        let occurrences = root.inputs().required_dependency_source_instances();
        let mut builds = std::iter::once(root).chain(self.settled.iter().filter_map(|source| {
            occurrences
                .contains(&(source.declaration.identity(), DependencyPurpose::Product))
                .then_some(&source.build)
        }));
        let independent = builds.any(|build| {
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
        });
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
    ) -> Result<(project_build::PlannedProduct, DependencyRechecks), CompileFailure> {
        let alongside = alongside && project_build::rechecks_outlive_caller();
        project_build::with_build_rechecks(|| {
            let opened = self
                .dependency_inputs(settled, purpose, target, products)
                .and_then(|inputs| settled.open_pending(inputs, scope));
            if alongside
                && opened.is_ok()
                && products
                    .pending
                    .iter()
                    .all(|pending| pending.supplier.is_none())
            {
                // Wait for rechecks in opening order: dependencies first, then this Product.
                let mut pending = Vec::with_capacity(products.pending.len() + 1);
                for dependency in std::mem::take(&mut products.pending) {
                    let (product, recheck) = dependency.product.release_for_check();
                    products.record_timings(&product);
                    pending.extend(recheck);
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
    pub(super) fn dependency_handoff(
        &self,
        settled: &project_build::SettledDependency,
        purpose: DependencyPurpose,
        target: target::TargetProfile,
        products: &mut DependencyProducts,
    ) -> Result<(project_build::PlannedProduct, PackageBuildHandoff), CompileFailure> {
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
    ) -> Result<(project_build::PlannedProduct, PackageBuildHandoff), CompileFailure> {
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

    /// Recursively builds each package/purpose/target handoff once from the
    /// dependency's Build result and its own dependency handoffs.
    fn dependency_inputs(
        &self,
        settled: &project_build::SettledDependency,
        purpose: DependencyPurpose,
        target: target::TargetProfile,
        products: &mut DependencyProducts,
    ) -> Result<PackageCompilationInputs, CompileFailure> {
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
        let mut bundles = Vec::new();
        for (package, purpose) in inputs.required_dependency_source_instances() {
            let deployment = match purpose {
                DependencyPurpose::Product => target,
                DependencyPurpose::Build => self.profile,
            };
            if let Some(row) = products.by_package.get(&package).and_then(|rows| {
                rows.iter().find(|row| {
                    row.handoff.purpose() == purpose && row.handoff.target() == deployment
                })
            }) {
                bundles.push(row.handoff.clone());
                continue;
            }
            let child = self
                .settled
                .iter()
                .find(|child| child.declaration.identity() == package)
                .ok_or_else(|| refused("dependency graph has no corresponding settled Build"))?;
            let child_inputs =
                self.dependency_inputs(&child.build, purpose, deployment, products)?;
            let keep_supplier = purpose == DependencyPurpose::Product
                && products.independent_target == Some(deployment);
            let product = if keep_supplier {
                child.build.open_pending(
                    child_inputs,
                    project_build::DependencyCheck::DemandedClosure,
                )?
            } else {
                child.build.open_pending_for_handoff(child_inputs)?
            };
            let mut handoff_timings = super::planning_timings(self.timings);
            let bundle = product.build_handoff_with_timings(deployment, &mut handoff_timings);
            products.extend_handoff_timings(&handoff_timings);
            // Track the Product before checking `bundle` so its recheck still
            // completes and reports first on failure.
            let index = products.pending.len();
            products.pending.push(PendingDependency {
                product,
                supplier: None,
            });
            let bundle = bundle?;
            let rows = products.by_package.entry(package).or_default();
            if keep_supplier {
                products.pending[index].supplier = Some((package, rows.len()));
            }
            rows.push(CompletedDependency {
                handoff: bundle.clone(),
                supplier: None,
            });
            bundles.push(bundle);
        }
        let inputs = inputs
            .with_complete_dependency_build_handoffs(bundles)
            .map_err(|errors| {
                refused(format!(
                    "cannot admit dependency Build handoffs: {errors:?}"
                ))
            })?;
        inputs.validate_execution_context(Some(target), Some(self.profile))?;
        Ok(inputs)
    }
}
