//! Project the accepted boundary declarations and checked provider selections.
//! A package may disclose its public requirement without installing a
//! realization.

#[cfg(feature = "legacy-typed-trees")]
mod crash_and_callables;
#[cfg(feature = "legacy-typed-trees")]
mod preparation;
#[cfg(feature = "legacy-typed-trees")]
mod projection;
#[cfg(feature = "legacy-typed-trees")]
mod reference_outputs;
#[cfg(feature = "legacy-typed-trees")]
mod requirements;
mod structural_data;

#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) use crash_and_callables::service_method_policy;

use super::super::services::ReviewedService;
#[cfg(feature = "legacy-typed-trees")]
use super::super::{declarations::unavailable, provider_rows::ChoiceKey};
#[cfg(feature = "legacy-typed-trees")]
use diagnostics::Diagnostic;
#[cfg(feature = "legacy-typed-trees")]
use review_evidence::record::{
    PackagePolicyCallable, PackagePolicyCallableRole, PackagePolicyProviderPlan,
    PackagePolicyTraitShape, PackageReviewNominalIdentity, PackageReviewSynchronousInvocation,
};
#[cfg(feature = "legacy-typed-trees")]
use semantic_vocabulary::{BoundaryMachineId, PackageKeyIdentity, ServiceId};
#[cfg(feature = "legacy-typed-trees")]
use source_compiler::representations::source_state::signature::StateSignature;
#[cfg(feature = "legacy-typed-trees")]
use symbols::SymbolHandle;
#[cfg(feature = "legacy-typed-trees")]
use terminal_psi::{BoundaryMachineDeclaration, TerminalMachine, UnoptimizedMachineBehavior};

#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) struct ReviewedProviders {
    pub slots: Vec<SymbolHandle>,
    pub bodies: Vec<semantic_vocabulary::MachineId>,
    pub callables: Vec<PackagePolicyCallable>,
    pub plans: Vec<PackagePolicyProviderPlan>,
    pub public_traits: Vec<PackagePolicyTraitShape>,
    pub applications: Vec<review_evidence::record::PackagePolicyBoundaryApplicationRealization>,
    pub semantic_dependencies: Vec<review_evidence::record::PackagePolicySemanticDependency>,
    boundaries: Vec<BoundaryMachineId>,
    services: Vec<ServiceId>,
}

#[cfg(feature = "legacy-typed-trees")]
impl ReviewedProviders {
    /// A package may publish a foreign service ceiling without installing a
    /// provider for it. Account for that declaration only when the completed
    /// Product findings name its one exact checked application.
    pub(in crate::planning::package_review) fn validate_service_inventory(
        &self,
        declarations: &AcceptedDeclarations<'_>,
        callables: &[PackagePolicyCallable],
        traits: &[PackagePolicyTraitShape],
        unsafe_services: &[ServiceId],
    ) -> Result<(), Vec<Diagnostic>> {
        let signatures = traits
            .iter()
            .chain(&self.public_traits)
            .flat_map(|declaration| &declaration.requirements);
        let mut referenced: Vec<_> = callables
            .iter()
            .chain(&self.callables)
            .filter(|callable| callable.role != PackagePolicyCallableRole::Build)
            .flat_map(super::super::callables::referenced_services)
            .collect();
        for signature in signatures {
            referenced.extend(signature.service_reach.iter().flatten());
            referenced.extend(
                signature
                    .synchronous_invocations
                    .iter()
                    .filter_map(PackageReviewSynchronousInvocation::service),
            );
        }
        if referenced.len() > 1 {
            referenced.sort_unstable();
            referenced.dedup();
        }
        let mut applications: Vec<(
            &review_evidence::record::PackageReviewServiceIdentity,
            ServiceId,
        )> = Vec::new();
        for ReviewedService { id, identity, .. } in declarations.services {
            if contains_sorted(&referenced, &identity) {
                applications.push((identity, *id));
            }
        }
        if applications.len() > 1 {
            applications.sort_unstable_by(|left, right| left.0.cmp(right.0));
        }
        let module = declarations.accepted.module();
        let mut cited: Vec<ServiceId> =
            Vec::with_capacity(applications.len() + unsafe_services.len());
        let mut application_index = 0usize;
        while application_index < applications.len() {
            let mut group_end = application_index + 1;
            while group_end < applications.len()
                && applications[group_end].0 == applications[application_index].0
            {
                group_end += 1;
            }
            if group_end == application_index + 1 {
                cited.push(applications[application_index].1);
            }
            application_index = group_end;
        }
        cited.extend(unsafe_services.iter().copied());
        if !module.interfaces.program_entry_contracts.is_empty() {
            cited.extend(
                module
                    .interfaces
                    .services
                    .iter()
                    .filter(|service| {
                        module
                            .interfaces
                            .program_entry_contracts
                            .iter()
                            .any(|contract| contract.schema_application == service.identity)
                    })
                    .map(|service| service.id),
            );
        }
        if cited.len() > 1 {
            cited.sort_unstable();
            cited.dedup();
        }
        for ReviewedService {
            id: service,
            owner,
            identity,
        } in declarations.services
        {
            let declared_slot = identity.application.is_none()
                && lookup_sorted_by_key(&self.slots, &symbol_key(*owner), |slot| symbol_key(*slot))
                    .is_ok();
            if !contains_sorted(&self.services, service)
                && !declared_slot
                && !contains_sorted(&cited, service)
            {
                return Err(unavailable(format!(
                    "the checked service inventory for {}",
                    declarations
                        .accepted
                        .source()
                        .symbols
                        .display_path(*owner, "::")
                )));
            }
        }
        Ok(())
    }
}

#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) fn symbol_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

/// A pair from the complete publication roster; this includes default supplies
/// that the checked target selected from a dependency's Build.
#[derive(Clone)]
#[cfg(feature = "legacy-typed-trees")]
struct AuthoredProvider {
    subject: SymbolHandle,
    provider: SymbolHandle,
    subject_owner: Option<PackageKeyIdentity>,
    provider_owner: Option<PackageKeyIdentity>,
    subject_path: String,
    subject_application: Option<String>,
    provider_identity: String,
    provider_application: Option<String>,
    provider_application_handle: Option<
        arena::Handle<
            source_compiler::representations::source_state::product_operand::ProductOperandApplication,
        >,
    >,
}

#[cfg(feature = "legacy-typed-trees")]
impl AuthoredProvider {
    fn key(&self) -> ChoiceKey<'_> {
        ChoiceKey {
            provider_package: self.provider_owner,
            provider_identity: &self.provider_identity,
            service_package: self.subject_owner,
            service_declaration: &self.subject_path,
            service_application: self.subject_application.as_deref(),
        }
    }
}

#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) struct AcceptedDeclarations<'module> {
    pub(in crate::planning::package_review) accepted:
        &'module source_compiler::publication::AcceptedTerminalSource,
    boundaries: Vec<&'module BoundaryMachineDeclaration>,
    bodies: Vec<&'module TerminalMachine>,
    behaviors: Vec<&'module UnoptimizedMachineBehavior>,
    authored_reach_owners: Vec<SymbolHandle>,
    services: &'module [ReviewedService],
}

#[cfg(feature = "legacy-typed-trees")]
impl<'module> AcceptedDeclarations<'module> {
    pub(in crate::planning::package_review) fn new(
        accepted: &'module source_compiler::publication::AcceptedTerminalSource,
        services: &'module [ReviewedService],
        has_providers: bool,
    ) -> Self {
        let module = accepted.module();
        let mut boundaries = module
            .interfaces
            .boundary_machines
            .iter()
            .collect::<Vec<_>>();
        if boundaries.len() > 1 {
            boundaries.sort_unstable_by_key(|boundary| boundary.id);
        }
        let (bodies, behaviors) = if !has_providers {
            (Vec::new(), Vec::new())
        } else {
            let mut bodies = module.machines.iter().collect::<Vec<_>>();
            if bodies.len() > 1 {
                bodies.sort_unstable_by_key(|body| body.id);
            }
            let mut behaviors = module
                .execution
                .unoptimized_behavior
                .iter()
                .collect::<Vec<_>>();
            if behaviors.len() > 1 {
                behaviors.sort_unstable_by_key(|body| body.machine);
            }
            (bodies, behaviors)
        };
        let mut authored_reach_owners = Vec::new();
        if !boundaries.is_empty() {
            authored_reach_owners.extend(
                accepted
                    .source()
                    .authored_service_reach_rows
                    .iter()
                    .map(|row| row.owner),
            );
            if authored_reach_owners.len() > 1 {
                authored_reach_owners.sort_unstable_by_key(|symbol| symbol_key(*symbol));
                authored_reach_owners.dedup();
            }
        }
        Self {
            accepted,
            boundaries,
            bodies,
            behaviors,
            authored_reach_owners,
            services,
        }
    }

    fn validate_parameter_domains(
        &self,
        signature: &StateSignature,
        requirement: &PackageReviewNominalIdentity,
        boundary: &BoundaryMachineDeclaration,
        contracts: &[review_evidence::record::PackageReviewCallableContract],
        private_owner: Option<semantic_vocabulary::PackageKeyIdentity>,
    ) -> Result<(), Vec<Diagnostic>> {
        use terminal_psi::{BoundaryParameterKind, StructuralDomainRequirement};
        use terminal_semantics::scalar_qualifications::{
            matches_arithmetic_policy, primitive_qualifications, qualification_domains,
            scalar_domain,
        };
        let mismatch = || {
            unavailable(format!(
                "the parameter domain applications of boundary requirement `{}`",
                requirement.path()
            ))
        };
        if !boundary.has_valid_parameter_order()
            || !StructuralDomainRequirement::declared_roots(&boundary.structural_parameters)
                .eq(boundary.requires.iter().cloned())
        {
            return Err(mismatch());
        }
        let module = self.accepted.module();
        let origins = &self.accepted.closure().elaboration().domain_sources;
        let scalar_positions: Vec<_> = boundary
            .parameter_positions(BoundaryParameterKind::Scalar)
            .collect();
        let structural_positions: Vec<_> = boundary
            .parameter_positions(BoundaryParameterKind::Structural)
            .collect();
        let mut actual = Vec::new();
        let mut scalar_requirements = Vec::new();
        for row in &boundary.scalar_domain_requirements {
            let position = *scalar_positions
                .get(row.argument_index as usize)
                .ok_or_else(mismatch)?;
            scalar_requirements.push((position, row.domain));
        }
        for formal in &boundary.structural_parameters {
            let position = *structural_positions
                .get(formal.position as usize)
                .ok_or_else(mismatch)?;
            let parameter = self
                .accepted
                .source()
                .state_signature_parameters(signature)
                .get(position)
                .ok_or_else(mismatch)?;
            if !structural_data::field_domains_retained(
                self.accepted,
                formal.structural_type,
                &formal.projected_qualifications,
                parameter.type_reference,
                private_owner,
            ) {
                return Err(mismatch());
            }
            for &id in &formal.qualifications {
                let domain = module
                    .structural_domain(id)
                    .and_then(|d| origins.get(d.semantic_domain))
                    .ok_or_else(mismatch)?;
                actual.push((position, domain.application));
            }
            // A borrowed scalar carries its domains on the referent's primitive storage.
            let home = primitive_qualifications(module, formal.structural_type);
            for &id in qualification_domains(module, home).ok_or_else(mismatch)? {
                scalar_requirements.push((position, id));
            }
        }
        // Core arithmetic policies have no source domain declaration. The checked
        // formal carries the policy itself and its carrier.
        let mut policies = Vec::new();
        for (position, id) in scalar_requirements {
            let domain = scalar_domain(module, id).ok_or_else(mismatch)?;
            if let Some(source) = origins.get(domain.semantic_domain) {
                actual.push((position, source.application));
            } else {
                policies.push((position, domain));
            }
        }
        use review_evidence::record::{
            PackageReviewContractExpression, PackageReviewContractFact, PackageReviewContractKind,
        };
        let declared_membership = contracts.iter().any(|clause| {
            clause.kind == PackageReviewContractKind::Requires
                && matches!(
                    &clause.fact,
                    PackageReviewContractFact::Membership {
                        value: PackageReviewContractExpression::Parameter(_),
                        ..
                    }
                )
        });
        // Typing records each domain-qualified formal as a required membership.
        // If both sides have empty roots, unrelated unavailable metadata (for
        // example a generic result) is outside this comparison.
        let source = match self.accepted.requirement_review(signature.symbol) {
            Ok(metadata) => metadata,
            Err(_) if actual.is_empty() && policies.is_empty() && !declared_membership => {
                return Ok(());
            }
            Err(reason) => return Err(unavailable(reason)),
        };
        if actual.len() > 1 {
            actual.sort_unstable_by_key(|(position, domain)| (*position, domain.coordinates()));
        }
        if policies.len() > 1 {
            policies.sort_unstable_by_key(|(position, _)| *position);
        }
        if boundary.parameter_order.len() != source.parameter_types.len()
            || policies.len() != source.parameter_policies.len()
            || !policies.iter().zip(&source.parameter_policies).all(
                |(&(actual_position, domain), &(position, carrier, policy))| {
                    actual_position == position as usize
                        && matches_arithmetic_policy(module, domain, carrier, policy)
                },
            )
            || !structural_positions.iter().copied().eq(source
                .structural_parameter_positions
                .iter()
                .map(|&position| position as usize))
            || !actual.into_iter().eq(source
                .parameter_qualifications
                .iter()
                .map(|&(position, application)| (position as usize, application)))
        {
            return Err(mismatch());
        }
        Ok(())
    }

    fn validate_boundary_predicates(
        &self,
        signature: &StateSignature,
        requirement: &PackageReviewNominalIdentity,
        boundary: &BoundaryMachineDeclaration,
    ) -> Result<(), Vec<Diagnostic>> {
        self.accepted
            .boundary_predicate_signature(boundary.id, signature.symbol)
            .and_then(|source| source.validate_boundary_predicates(boundary))
            .map_err(|part| {
                unavailable(format!(
                    "{part} of boundary requirement `{}`",
                    requirement.path()
                ))
            })
    }

    fn has_authored_reach(&self, owner: SymbolHandle) -> bool {
        lookup_sorted_by_key(&self.authored_reach_owners, &symbol_key(owner), |symbol| {
            symbol_key(*symbol)
        })
        .is_ok()
    }

    fn service(&self, id: ServiceId) -> Result<&ReviewedService, Vec<Diagnostic>> {
        lookup_sorted_by_key(self.services, &id, |row| row.id)
            .map(|index| &self.services[index])
            .map_err(|_| unavailable("the checked source and application of an exported service"))
    }

    fn surface_service_name(&self, id: ServiceId) -> Result<String, Vec<Diagnostic>> {
        let service = self.service(id)?;
        if let Some(application) = &service.identity.application {
            return Ok(application.canonical.clone());
        }
        let source = self.accepted.source();
        let declaration = source
            .trait_definition_by_symbol(service.owner)
            .ok_or_else(|| unavailable("the service's declared definition"))?;
        Ok(source.trait_declaration_path(declaration))
    }
}

/// Resolve the reviewed surface name of a published service directly from
/// [`ReviewedService`] metadata without reading `TypedTrees`.
#[allow(dead_code)]
pub(in crate::planning::package_review) fn surface_service_name_from_reviewed(
    service: &ReviewedService,
) -> &str {
    service
        .identity
        .application
        .as_ref()
        .map_or(service.identity.declaration.path.as_str(), |application| {
            application.canonical.as_str()
        })
}

#[cfg(feature = "legacy-typed-trees")]
fn lookup_sorted_by_key<T, K: Ord>(
    slice: &[T],
    target: &K,
    mut key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match key(first).cmp(target) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match key(&slice[last_index]).cmp(target) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by_key(target, key) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

#[cfg(feature = "legacy-typed-trees")]
fn contains_sorted<T: Ord>(slice: &[T], target: &T) -> bool {
    let Some(first) = slice.first() else {
        return false;
    };
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return false;
    }
    match slice[last_index].cmp(target) {
        std::cmp::Ordering::Equal => true,
        std::cmp::Ordering::Less => false,
        std::cmp::Ordering::Greater => {
            last_index > 1 && slice[1..last_index].binary_search(target).is_ok()
        }
    }
}
