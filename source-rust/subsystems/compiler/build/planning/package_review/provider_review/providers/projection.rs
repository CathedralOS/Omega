//! Project accepted boundary declarations and prepared provider choices into
//! reviewed package policy records.

use super::crash_and_callables::{BoundaryCallable, boundary_callable};
use super::{AcceptedDeclarations, ReviewedProviders, symbol_key};
use crate::planning::package_review::declarations::unavailable;
use crate::planning::package_review::input::PolicySource;
use crate::planning::package_review::numeric;
use crate::planning::package_review::provider_rows::ProviderChoice;
use crate::planning::package_review::services::{ReviewedService, reviewed_services};
use build_providers::plans::{ProviderBinding, ProviderPlan, ProviderPlanRow};
use diagnostics::Diagnostic;
use review_evidence::record::{
    PackagePolicyCallable, PackagePolicyProviderBinding, PackagePolicyProviderPlan,
    PackagePolicyProviderRow, PackagePolicyServiceMethod, PackageReviewNominalIdentity,
    PackageReviewSelectedInstallationReach, PackageReviewServiceIdentity,
};
use semantic_vocabulary::{PackageKeyIdentity, ServiceId};
use target::TargetProfile;

struct PreparedProviders<'a> {
    review: ReviewedProviders,
    choices: Vec<PreparedProvider>,
    numeric: Option<numeric::PreparedNumeric>,
    services: &'a [ReviewedService],
    service_ids: Vec<(String, ServiceId)>,
}

pub(super) struct PreparedProvider {
    pub(super) schema: PackageReviewServiceIdentity,
    pub(super) provider: PackageReviewNominalIdentity,
    pub(super) provider_application: Option<review_evidence::record::PackageReviewTypeIdentity>,
    pub(super) methods: Vec<PackagePolicyServiceMethod>,
    pub(super) rows: Vec<PreparedRow>,
}

#[derive(PartialEq)]
pub(super) struct PreparedRow {
    pub(super) canonical: String,
    pub(super) requirement: PackageReviewNominalIdentity,
    pub(super) realization: PackageReviewNominalIdentity,
    pub(super) installation_bound: bool,
    pub(super) upper_bound: Vec<ServiceId>,
}

impl PreparedProviders<'_> {
    fn finish(
        self,
        checked: &compiler::SelectedProviderResult,
        target: TargetProfile,
        module: &terminal_psi::TerminalModule,
        authored_grants: &[symbols::root_grants::AuthoredRootGrant],
    ) -> Result<ReviewedProviders, Vec<Diagnostic>> {
        let selected = checked.plans();
        let plans = selected.plans();
        if plans.len() != self.choices.len() {
            return Err(unavailable("the complete prepared provider roster"));
        }
        let mut review = self.review;
        let grants = crate::planning::package_review::provider_grants::by_plan(
            checked,
            target,
            module,
            authored_grants,
        )?;
        // Both rosters retain the order of the same checked target's plans.
        let reach_resolutions = selected.installation_reach_resolutions();
        let reach_index = build_installation_reach_index(selected, reach_resolutions);
        for ((plan, captured), grants) in plans.iter().zip(self.choices).zip(grants) {
            let plan_fingerprint = plan.report_fingerprint();
            let mut captured_rows = captured.rows;
            if captured_rows.len() > 1 {
                captured_rows.sort_unstable_by(|left, right| left.canonical.cmp(&right.canonical));
            }
            let mut rows = Vec::with_capacity(plan.rows.len());
            for row in &plan.rows {
                let canonical = plan.identity_text(row.declared_requirement_identity);
                let row_index = lookup_sorted_by(&captured_rows, |prepared_row| {
                    prepared_row.canonical.as_str().cmp(canonical)
                })
                .map_err(|_| unavailable("one selected row for the exact service method"))?;
                rows.push(captured_rows[row_index].finish(
                    plan,
                    plan_fingerprint,
                    row,
                    reach_resolutions,
                    &reach_index,
                    &self.service_ids,
                    self.services,
                )?);
            }
            if rows.len() > 1 {
                rows.sort_by(|left, right| left.requirement.cmp(&right.requirement));
            }
            review.plans.push(PackagePolicyProviderPlan {
                plan_name: plan.name.clone(),
                realizing_package: plan.origin_package_identity,
                schema_declaration: captured.schema.declaration,
                schema_application: captured.schema.application,
                provider_type: captured.provider.path().to_owned(),
                provider_type_declaration: Some(captured.provider),
                provider_application: captured.provider_application,
                target: plan.target.clone(),
                methods: captured.methods,
                rows,
                grants,
            });
        }
        let mut applications = Vec::new();
        if let Some(numeric) = &self.numeric {
            for projected in numeric.finish(checked, target)? {
                review.semantic_dependencies.push(projected.dependency);
                if let Some((plan, application)) = projected.realization {
                    review.plans.push(plan);
                    applications.push(application);
                }
            }
        }
        if review.semantic_dependencies.len() > 1 {
            review.semantic_dependencies.sort_unstable();
            review.semantic_dependencies.dedup();
        }
        if review.plans.len() > 1 {
            review
                .plans
                .sort_by(PackagePolicyProviderPlan::compare_canonical);
        }
        review.applications = applications
            .into_iter()
            .map(|application| application.finish(&review.plans))
            .collect::<Result<_, _>>()?;
        if review.applications.len() > 1 {
            review
                .applications
                .sort_by(|left, right| left.application_key().cmp(&right.application_key()));
        }
        Ok(review)
    }
}

impl PreparedRow {
    #[allow(clippy::too_many_arguments)]
    fn finish(
        &self,
        plan: &ProviderPlan,
        plan_fingerprint: u64,
        row: &ProviderPlanRow,
        reach_resolutions: &[build_providers::selections::InstallationReachResolution],
        reach_index: &[(u64, &str, usize)],
        service_ids: &[(String, ServiceId)],
        services: &[ReviewedService],
    ) -> Result<PackagePolicyProviderRow, Vec<Diagnostic>> {
        let ProviderBinding::CheckedAdapter {
            machine_identity,
            machine_package_identity,
        } = row.binding
        else {
            return Err(unavailable("the selected provider's checked realization"));
        };
        if row.calling_signature.is_some() {
            return Err(unavailable(
                "the selected provider's complete effect or calling policy",
            ));
        }
        let installation_reach = self.installation_reach(
            plan,
            plan_fingerprint,
            row,
            reach_resolutions,
            reach_index,
            service_ids,
            services,
        )?;
        Ok(PackagePolicyProviderRow {
            method: row.method.clone(),
            requirement: self.requirement.clone(),
            requirement_application: (row.requirement_identity
                != row.declared_requirement_identity)
                .then(|| plan.identity_text(row.requirement_identity).to_owned()),
            realization: Some(self.realization.clone()),
            native_build: None,
            requirement_lifetime_partition: row.requirement_lifetime_partition.clone(),
            admitted_same_stack_bytes: row.admitted_same_stack_bytes,
            binding: PackagePolicyProviderBinding::CheckedAdapter {
                machine_identity: plan.identity_text(machine_identity).to_owned(),
                machine_package_identity,
            },
            compiler_intrinsic_execution: None,
            installation_reach,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn installation_reach(
        &self,
        plan: &ProviderPlan,
        plan_fingerprint: u64,
        row: &ProviderPlanRow,
        reach_resolutions: &[build_providers::selections::InstallationReachResolution],
        reach_index: &[(u64, &str, usize)],
        service_ids: &[(String, ServiceId)],
        services: &[ReviewedService],
    ) -> Result<Option<PackageReviewSelectedInstallationReach>, Vec<Diagnostic>> {
        let Some(resolution_index) = resolve_indexed_installation_reach(
            self.installation_bound,
            plan_fingerprint,
            plan.identity_text(row.requirement_identity),
            reach_index,
        )?
        else {
            return Ok(None);
        };
        let reach = &reach_resolutions[resolution_index];
        let project = |names: &[String]| -> Result<_, Vec<Diagnostic>> {
            let mut ids = Vec::with_capacity(names.len());
            for name in names {
                let first = first_sorted_index_by(service_ids, |(canonical, _)| canonical < name);
                let Some((_, id)) = service_ids
                    .get(first)
                    .filter(|(canonical, _)| canonical == name)
                else {
                    return Err(unavailable(
                        "the selected reach's exact service declaration",
                    ));
                };
                if service_ids
                    .get(first + 1)
                    .is_some_and(|(canonical, _)| canonical == name)
                {
                    return Err(unavailable(
                        "the selected reach's exact service declaration",
                    ));
                }
                ids.push(*id);
            }
            reviewed_services(services, &ids)
        };
        let upper_bound = project(&reach.upper_bound)?;
        if upper_bound != reviewed_services(services, &self.upper_bound)? {
            return Err(unavailable("the selected reach's exported upper bound"));
        }
        Ok(Some(PackageReviewSelectedInstallationReach {
            upper_bound,
            resolved: project(&reach.resolved_row)?,
        }))
    }
}

fn build_installation_reach_index<'a>(
    selected: &'a build_providers::selections::SelectedProviderPlanFacts,
    reach_resolutions: &[build_providers::selections::InstallationReachResolution],
) -> Vec<(u64, &'a str, usize)> {
    if reach_resolutions.is_empty() {
        return Vec::new();
    }
    let mut reach_index = Vec::with_capacity(reach_resolutions.len());
    for (resolution_index, reach) in reach_resolutions.iter().enumerate() {
        reach_index.push((
            reach.provider_plan_report_identity,
            selected.identity_text(reach.requirement_identity),
            resolution_index,
        ));
    }
    if reach_index.len() > 1 {
        reach_index.sort_unstable_by(|left, right| (left.0, left.1).cmp(&(right.0, right.1)));
    }
    reach_index
}

fn resolve_indexed_installation_reach(
    installation_bound: bool,
    plan_fingerprint: u64,
    requirement_identity: &str,
    reach_index: &[(u64, &str, usize)],
) -> Result<Option<usize>, Vec<Diagnostic>> {
    let key = (plan_fingerprint, requirement_identity);
    let first_match = first_sorted_index_by(reach_index, |entry| (entry.0, entry.1) < key);
    let Some(&(_, _, resolution_index)) = reach_index
        .get(first_match)
        .filter(|entry| (entry.0, entry.1) == key)
    else {
        return if installation_bound {
            Err(unavailable("the exact selected installation reach row"))
        } else {
            Ok(None)
        };
    };
    if !installation_bound
        || reach_index
            .get(first_match + 1)
            .is_some_and(|entry| (entry.0, entry.1) == key)
    {
        return Err(unavailable("the exact selected installation reach row"));
    }
    Ok(Some(resolution_index))
}

impl PolicySource<'_> {
    pub(in crate::planning::package_review) fn providers(
        &self,
        checked: &compiler::SelectedProviderResult,
        package: PackageKeyIdentity,
        target: TargetProfile,
        declarations: &AcceptedDeclarations<'_>,
        native_bindings: &[PackagePolicyServiceMethod],
        choices: Vec<ProviderChoice>,
    ) -> Result<ReviewedProviders, Vec<Diagnostic>> {
        let accepted = declarations.accepted;
        let module = accepted.module();
        let mut review = ReviewedProviders {
            slots: Vec::new(),
            bodies: Vec::new(),
            callables: Vec::new(),
            plans: Vec::new(),
            public_traits: Vec::new(),
            applications: Vec::new(),
            semantic_dependencies: Vec::new(),
            boundaries: Vec::new(),
            services: Vec::new(),
        };
        if module.interfaces.services.is_empty()
            && module.interfaces.boundary_machines.is_empty()
            && module.interfaces.provider_candidates.is_empty()
            && choices.is_empty()
            && self.declarations.explicit_providers().is_empty()
            && self.declarations.root_grants().is_empty()
        {
            self.project_declared_services(package, &mut review)?;
            return Ok(review);
        }
        if accepted.closure().elaboration().boundaries.len() != declarations.boundaries.len() {
            return Err(unavailable(
                "the source declaration for every boundary in the accepted module",
            ));
        }
        let (authored, mut supplied_slots) = self.authored_providers(target)?;
        let mut providers = Vec::with_capacity(choices.len());
        let mut provider_bodies = Vec::new();
        let mut installed_pairs = Vec::with_capacity(choices.len());
        for selected in choices {
            if selected.target != target.target_name() {
                return Err(unavailable(
                    "the selected provider's exact package and deployment",
                ));
            }
            let key = selected.key();
            let first = first_sorted_index_by(&authored, |choice| choice.key() < key);
            let Some(choice) = authored.get(first).filter(|choice| choice.key() == key) else {
                return Err(unavailable(
                    "the plan's exact provider and service selection",
                ));
            };
            if authored
                .get(first + 1)
                .is_some_and(|choice| choice.key() == key)
            {
                return Err(unavailable(
                    "the plan's exact provider and service selection",
                ));
            }
            provider_bodies.extend(
                selected
                    .rows
                    .iter()
                    .flat_map(|row| row.candidates.iter().map(|&(_, body)| body)),
            );
            providers.push(self.prepare_provider(declarations, selected, choice, &mut review)?);
            review.slots.push(choice.subject);
            installed_pairs.push((choice.subject, choice.provider));
        }
        if review.boundaries.len() > 1 {
            review.boundaries.sort_unstable();
        }
        if review.slots.len() > 1 {
            review
                .slots
                .sort_unstable_by_key(|symbol| symbol_key(*symbol));
        }
        if supplied_slots.len() > 1 {
            supplied_slots.sort_unstable_by_key(|symbol| symbol_key(*symbol));
            supplied_slots.dedup();
        }
        if installed_pairs.len() > 1 {
            installed_pairs
                .sort_unstable_by_key(|&(slot, provider)| (symbol_key(slot), symbol_key(provider)));
        }
        // A declared service can be reviewed without an installation. It
        // cannot account for a provider choice made by the actual Build unless
        // an inherited ancestor boundary slot installed that exact provider.
        let source = self.typed();
        let has_calling_applications = !checked.realization().calling_applications().is_empty();
        if supplied_slots.iter().any(|slot| {
            if lookup_sorted_by_key(&review.slots, &symbol_key(*slot), |symbol| {
                symbol_key(*symbol)
            })
            .is_ok()
            {
                return false;
            }
            let Some(definition) = source
                .trait_definition_by_symbol(*slot)
                .filter(|trait_def| trait_def.is_boundary)
            else {
                return true;
            };
            let Ok(ancestors) =
                source_compiler::representations::source_state::service_declarations::projection::inherited_scopes(
                    source,
                    source_compiler::representations::source_state::trait_definition::AppliedTraitScope::abstract_scope(definition),
                )
            else {
                return true;
            };
            let mut has_slot_provider = false;
            for entry in &authored {
                if entry.subject != *slot {
                    continue;
                }
                has_slot_provider = true;
                let provider_key = symbol_key(entry.provider);
                let covered = ancestors.iter().any(|ancestor| {
                    if !ancestor.declaration.is_boundary {
                        return false;
                    }
                    let pair_key = (symbol_key(ancestor.declaration.symbol), provider_key);
                    if lookup_sorted_by_key(
                        &installed_pairs,
                        &pair_key,
                        |&(installed_slot, installed_provider)| {
                            (symbol_key(installed_slot), symbol_key(installed_provider))
                        },
                    )
                    .is_ok()
                    {
                        return true;
                    }
                    ancestor.declaration.symbol != *slot
                        && has_calling_applications
                        && self.effect_identity(ancestor).is_ok_and(|expected| {
                            declarations
                                .services
                                .iter()
                                .any(|service| service.identity == expected)
                        })
                });
                if !covered {
                    return true;
                }
            }
            !has_slot_provider
        }) {
            return Err(unavailable("the exact Build provider selection custody"));
        }
        if let Some(reviewed) = checked.package_review()
            && let Ok(leaves) = reviewed.numeric.as_deref()
        {
            for binding in leaves {
                if let Some(target::CanonicalFloatRealization::CheckedMachine { machine, .. }) =
                    binding.leaf().target_realization
                {
                    let (_, candidate) =
                        terminal_semantics::numeric_primitives::checked_float_machine_candidate(
                            module,
                            binding.boundary(),
                            machine,
                        )
                        .map_err(unavailable)?;
                    provider_bodies.push(candidate.candidate);
                }
            }
        }
        review.bodies.clone_from(&provider_bodies);
        if review.bodies.len() > 1 {
            review.bodies.sort_unstable();
            review.bodies.dedup();
        }
        // Canonical numeric declarations obtain execution from the target,
        // independently of the Build's authored provider selections.
        let numeric =
            crate::planning::package_review::numeric::prepare(self, target, provider_bodies)?;
        review.boundaries.extend(numeric.boundaries());
        if review.boundaries.len() > 1 {
            review.boundaries.sort_unstable();
        }
        self.project_remaining_requirements(declarations, native_bindings, &mut review)?;
        self.project_declared_services(package, &mut review)?;
        if review.boundaries.len() > 1 {
            review.boundaries.sort_unstable();
        }
        // Source publication has already judged each parent application. The
        // public trait carries its authored parents, and normalized callable
        // ceilings name the concrete inherited authorities.
        review.services.extend(
            module
                .interfaces
                .services
                .iter()
                .flat_map(|service| service.parents.iter().copied()),
        );
        if review.services.len() > 1 {
            review.services.sort_unstable();
            review.services.dedup();
        }
        // Unrelated declarations and unreviewed authority still refuse. A
        // Product can keep alternate checked bodies for other deployments;
        // their exact Build selections travel in the handoff separately.
        if !review
            .boundaries
            .iter()
            .copied()
            .eq(declarations.boundaries.iter().map(|boundary| boundary.id))
            || review.boundaries.windows(2).any(|pair| pair[0] == pair[1])
        {
            return Err(unavailable(
                "a reviewed source or authenticated primitive for every accepted boundary",
            ));
        }
        let mut service_ids = Vec::new();
        if providers
            .iter()
            .any(|provider| provider.rows.iter().any(|row| row.installation_bound))
        {
            service_ids.extend(module.interfaces.services.iter().filter_map(|service| {
                module
                    .identities
                    .text(service.identity)
                    .map(|name| (name.to_owned(), service.id))
            }));
            if service_ids.len() > 1 {
                service_ids.sort_unstable();
            }
        }
        PreparedProviders {
            service_ids,
            review,
            choices: providers,
            numeric: Some(numeric),
            services: declarations.services,
        }
        .finish(checked, target, module, self.declarations.root_grants())
    }

    fn project_remaining_requirements(
        &self,
        declarations: &AcceptedDeclarations<'_>,
        native_bindings: &[PackagePolicyServiceMethod],
        review: &mut ReviewedProviders,
    ) -> Result<(), Vec<Diagnostic>> {
        let typed = self.typed();
        let module = declarations.accepted.module();
        let mut access_view_boundaries = Vec::new();
        if !module.access.access_view_plans.is_empty() {
            terminal_semantics::validate_access_view_plans(module)
                .map_err(|_| unavailable("the accepted module's validated access view plans"))?;
            for plan in &module.access.access_view_plans {
                for field in &plan.fields {
                    for operation in &field.operations {
                        access_view_boundaries.push(operation.boundary);
                    }
                }
            }
            if access_view_boundaries.len() > 1 {
                access_view_boundaries.sort_unstable();
                access_view_boundaries.dedup();
            }
        }
        let originals = &declarations.accepted.closure().elaboration().boundaries;
        let mut reviewed = Vec::new();
        let mut primitives = Vec::new();
        for &boundary in &declarations.boundaries {
            if contains_sorted(&review.boundaries, &boundary.id) {
                continue;
            }
            // A compiler-generated field accessor belongs to an already-validated
            // access view plan and carries no independent service or crash authority.
            // Sealed core access lifecycle/view and run-partition primitives
            // likewise carry no independent service or crash authority.
            if boundary.owning_service.is_none()
                && boundary.published_service_ceiling.is_empty()
                && boundary.published_synchronous_entries.is_empty()
                && boundary.crash_routes.is_empty()
                && (boundary.declaration.as_ref().is_some_and(|declaration| {
                    matches!(
                        declaration.execution,
                        terminal_psi::CheckedBoundaryExecution::AccessInitialize
                            | terminal_psi::CheckedBoundaryExecution::AccessMoveOut
                            | terminal_psi::CheckedBoundaryExecution::AccessRelocate
                            | terminal_psi::CheckedBoundaryExecution::AccessView
                            | terminal_psi::CheckedBoundaryExecution::EmptyRunRelease
                            | terminal_psi::CheckedBoundaryExecution::RunPartition(_)
                            | terminal_psi::CheckedBoundaryExecution::RunSlice(_)
                            | terminal_psi::CheckedBoundaryExecution::ByteRun(_)
                            | terminal_psi::CheckedBoundaryExecution::ZeroedRun { .. }
                    )
                }) || contains_sorted(&access_view_boundaries, &boundary.id))
            {
                reviewed.push(boundary.id);
                continue;
            }
            // Sealed core owned-activation primitives (`{omega}/language/core/concurrency/activation.omg`)
            // are compiler-owned operations carrying no independent service reach.
            if boundary.owning_service.is_none()
                && boundary.published_service_ceiling.is_empty()
                && boundary.declaration.as_ref().is_some_and(|declaration| {
                    matches!(
                        declaration.execution,
                        terminal_psi::CheckedBoundaryExecution::OwnedActivation(_)
                    )
                })
            {
                reviewed.push(boundary.id);
                continue;
            }
            // A hosted primitive executes a distinct, authenticated declaration
            // of an ordinary service requirement. The public requirement and
            // the receiver's terminal permission retain their own identities.
            if let Some(requirement) =
                terminal_semantics::closed_conformances::hosted_primitive_requirement(
                    module, boundary,
                )
                .map_err(unavailable)?
            {
                primitives.push((boundary.id, requirement));
                continue;
            }
            let Some(service) = boundary.owning_service else {
                continue;
            };
            let owner = declarations.service(service)?.owner;
            let original = *originals
                .get(boundary.id)
                .ok_or_else(|| unavailable("the declaration of an active boundary"))?;
            let template = typed
                .closed_requirement_application(original)
                .map_or(original, |closed| closed.template);
            let (_, applied_signature) = typed
                .trait_machine_signature(original)
                .filter(|(slot, _)| slot.symbol == owner)
                .ok_or_else(|| unavailable("the applied signature of an active boundary"))?;
            let (_, signature) = typed
                .trait_machine_signature(template)
                .filter(|(slot, _)| slot.symbol == owner)
                .ok_or_else(|| unavailable("the original signature of an active boundary"))?;
            let identity = self.nominal(template)?;
            if lookup_sorted_by(native_bindings, |method| method.requirement.cmp(&identity))
                .is_err()
            {
                self.checked_requirement(
                    signature,
                    applied_signature,
                    boundary,
                    identity,
                    declarations,
                )?;
            }
            reviewed.push(boundary.id);
            review.services.push(service);
            review.services.extend(&boundary.published_service_ceiling);
            review
                .services
                .extend(&boundary.published_synchronous_entries);
        }
        review.boundaries.extend(reviewed);
        if review.boundaries.len() > 1 {
            review.boundaries.sort_unstable();
        }
        if primitives
            .iter()
            .any(|(_, requirement)| !contains_sorted(&review.boundaries, requirement))
        {
            return Err(unavailable(
                "the public requirement implemented by a checked hosted primitive",
            ));
        }
        review
            .boundaries
            .extend(primitives.into_iter().map(|(primitive, _)| primitive));
        Ok(())
    }

    fn project_declared_services(
        &self,
        package: PackageKeyIdentity,
        review: &mut ReviewedProviders,
    ) -> Result<(), Vec<Diagnostic>> {
        let typed = self.typed();
        for declaration in typed.traits() {
            if !declaration.is_boundary || !self.owns(declaration.symbol, package)? {
                continue;
            }
            let signatures = typed.trait_machine_signatures(declaration);
            let mut requirements = Vec::with_capacity(signatures.len());
            let mut owner_generics = None;
            for signature in signatures {
                let requirement = self.requirement(declaration, signature)?;
                review.callables.push(self.declared_boundary(
                    declaration,
                    &requirement,
                    &mut owner_generics,
                )?);
                requirements.push(requirement);
            }
            if requirements.len() > 1 {
                requirements.sort_by(|left, right| left.identity.cmp(&right.identity));
            }
            review.slots.push(declaration.symbol);
            if declaration.is_public {
                review
                    .public_traits
                    .push(self.trait_shape(declaration, requirements)?);
            }
        }
        if review.slots.len() > 1 {
            review
                .slots
                .sort_unstable_by_key(|symbol| symbol_key(*symbol));
            review.slots.dedup();
        }
        if review.public_traits.len() > 1 {
            review
                .public_traits
                .sort_by(|left, right| left.identity.cmp(&right.identity));
        }
        Ok(())
    }

    /// A boundary requirement's declaration is reviewable even when no body calls it.
    fn declared_boundary(
        &self,
        owner: &source_compiler::representations::source_state::trait_definition::TraitDefinition,
        requirement: &review_evidence::record::PackagePolicyTraitRequirement,
        owner_generics: &mut Option<(
            Vec<review_evidence::record::PackagePolicyTypeParameter>,
            Vec<review_evidence::record::PackageReviewConformanceBound>,
        )>,
    ) -> Result<PackagePolicyCallable, Vec<Diagnostic>> {
        let reach = requirement
            .service_reach
            .clone()
            .ok_or_else(|| unavailable("a boundary requirement's explicit service limit"))?;
        let crashes = requirement
            .published_crash
            .clone()
            .ok_or_else(|| unavailable("a boundary requirement's explicit crash limit"))?;
        let installation = requirement.service_reach_is_installation_bound;
        // The callable is also published outside its trait. Its contract keeps
        // the same binder ordinals it had inside the trait and method scopes.
        let (owner_type_parameters, owner_conformance_bounds) = match owner_generics {
            Some(existing) => existing,
            None => {
                let type_parameters = self.type_parameters(owner.symbol)?;
                let conformance_bounds = self.conformance_bounds(
                    owner.symbol,
                    &owner.lifetime_parameters,
                    &owner.conformance_bounds,
                )?;
                owner_generics.insert((type_parameters, conformance_bounds))
            }
        };
        let mut type_parameters =
            Vec::with_capacity(owner_type_parameters.len() + requirement.type_parameters.len());
        type_parameters.extend_from_slice(owner_type_parameters);
        type_parameters.extend_from_slice(&requirement.type_parameters);
        let mut conformance_bounds = Vec::with_capacity(
            owner_conformance_bounds.len() + requirement.conformance_bounds.len(),
        );
        conformance_bounds.extend_from_slice(owner_conformance_bounds);
        let parent_bounds = u32::try_from(conformance_bounds.len())
            .map_err(|_| unavailable("a boundary callable's conformance binder count"))?;
        for bound in &requirement.conformance_bounds {
            let mut bound = bound.clone();
            bound.binder_ordinal = parent_bounds
                .checked_add(bound.binder_ordinal)
                .ok_or_else(|| unavailable("a boundary callable's conformance binder ordinal"))?;
            conformance_bounds.push(bound);
        }
        let lifetime_parameter_count = owner
            .lifetime_parameters
            .len()
            .checked_add(requirement.lifetime_parameter_count)
            .ok_or_else(|| unavailable("a boundary callable's lifetime binder count"))?;
        Ok(boundary_callable(BoundaryCallable {
            identity: requirement.identity.clone(),
            spelling: requirement.spelling,
            lifetime_parameter_count,
            type_parameters,
            conformance_bounds,
            parameters: requirement.parameters.clone(),
            native_callback_parameters: requirement.native_callback_parameters.clone(),
            return_type: requirement.return_type.clone(),
            contracts: requirement.contracts.clone(),
            reach,
            installation,
            synchronous_invocations: requirement.synchronous_invocations.clone(),
            may_suspend: requirement.suspends,
            may_block: requirement.blocks,
            termination: requirement.termination.clone(),
            published_crash: crashes,
        }))
    }
}

fn first_sorted_index_by<T>(slice: &[T], mut is_less: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = slice.first() else {
        return 0;
    };
    if !is_less(first) {
        return 0;
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if is_less(&slice[last_index]) {
        return slice.len();
    }
    if last_index == 1 || is_less(&slice[last_index - 1]) {
        return last_index;
    }
    1 + slice[1..last_index].partition_point(is_less)
}

fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match compare(first) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by(compare) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

fn lookup_sorted_by_key<T, K: Ord>(
    slice: &[T],
    target: &K,
    mut key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    lookup_sorted_by(slice, |entry| key(entry).cmp(target))
}

fn contains_sorted<T: Ord>(slice: &[T], target: &T) -> bool {
    lookup_sorted_by(slice, |entry| entry.cmp(target)).is_ok()
}

#[cfg(test)]
mod tests {
    use super::resolve_indexed_installation_reach;

    #[test]
    fn indexed_installation_reach_enforces_exact_single_match_only_when_bound() {
        let reach_index = vec![
            (10_u64, "Service::alpha", 0_usize),
            (10_u64, "Service::dup", 1_usize),
            (10_u64, "Service::dup", 2_usize),
            (20_u64, "Service::beta", 3_usize),
        ];
        assert_eq!(
            resolve_indexed_installation_reach(false, 10, "Service::missing", &reach_index)
                .unwrap(),
            None
        );
        assert_eq!(
            resolve_indexed_installation_reach(true, 10, "Service::alpha", &reach_index).unwrap(),
            Some(0)
        );
        assert_eq!(
            resolve_indexed_installation_reach(true, 20, "Service::beta", &reach_index).unwrap(),
            Some(3)
        );
        assert!(
            resolve_indexed_installation_reach(false, 10, "Service::alpha", &reach_index).is_err()
        );
        assert!(
            resolve_indexed_installation_reach(true, 10, "Service::missing", &reach_index).is_err()
        );
        assert!(
            resolve_indexed_installation_reach(true, 10, "Service::dup", &reach_index).is_err()
        );
    }
}
