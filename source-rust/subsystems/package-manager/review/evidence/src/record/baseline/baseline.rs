// Inert package policy baseline (`PackagePolicyBaseline`), component
// assumptions, and native binding inventory for one reviewed package in one
// exact target activation.
//
// `PackagePolicyBaseline` composes the public API, callable facts, selected
// providers, terminal permissions, opaque representations, native bindings,
// external supplies, dangerous-capability findings, semantic dependencies,
// boundary applications, and component assumptions into one canonical record.
// `apply_service_audit_policy` and `apply_service_classes` derive
// `dangerous_capabilities` and `slack_uses` from the stored callable reach
// facts; when there are more than 2 queries and more than 4 callables, we build
// a sorted `ServiceAuditIndex` once instead of linearly scanning every callable
// per service.

// Scope boundary: `PackagePolicyBaseline` is an inert comparison record, never
// an acceptance decision or compiler proof. Cross-component structural
// validation lives in `validation.rs` and `external.rs`, cross-package boundary
// owner joins live in `boundary_owners.rs`, and read-only projections live in
// `getters.rs`.

use crate::record::accessors::field_projection_accessors;
use crate::record::{
    PackagePolicyBoundaryApplications, PackagePolicyCallables,
    PackagePolicyExternalExecutableSupply, PackagePolicyProviderBinding, PackagePolicyPublicApi,
    PackagePolicyRepresentation, PackagePolicyRestrictedBuildRequest,
    PackagePolicySelectedProviders, PackagePolicySemanticDependency, PackagePolicyServiceMethod,
    PackagePolicyTerminalPermissions, PackageReviewDangerousAuthority,
    PackageReviewDangerousAuthoritySlack, PackageReviewNominalOwner, PackageReviewServiceIdentity,
};
use semantic_vocabulary::PackageKeyIdentity;
use target::TargetProfile;

mod boundary_owners;
mod external;
mod getters;
mod validation;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyBaseline {
    pub schema_version: u16, // Must match `PACKAGE_POLICY_BASELINE_VERSION`.
    pub package: PackageKeyIdentity, // Exact package activation; sub-components must agree.
    pub target: TargetProfile, // Exact target activation; sub-components must agree.
    pub public_api: PackagePolicyPublicApi,
    pub callables: PackagePolicyCallables,
    pub selected_providers: PackagePolicySelectedProviders,
    pub terminal_permissions: PackagePolicyTerminalPermissions,
    pub representation: PackagePolicyRepresentation,
    pub native_bindings: Vec<PackagePolicyNativeBinding>,
    pub external_supplies: Vec<PackagePolicyExternalExecutableSupply>,
    pub dangerous_capabilities: Vec<PackageReviewDangerousAuthority>,
    pub slack_uses: Vec<PackageReviewDangerousAuthoritySlack>,
    pub semantic_dependencies: Vec<PackagePolicySemanticDependency>,
    pub boundary_applications: PackagePolicyBoundaryApplications,
    pub service_audits: Vec<PackageReviewServiceIdentity>,
    pub restricted_build_requests: Vec<PackagePolicyRestrictedBuildRequest>,
    pub component_assumptions: Vec<PackagePolicyComponentAssumption>,
}

impl PackagePolicyBaseline {
    field_projection_accessors!(sliced service_audits: &[PackageReviewServiceIdentity]);

    pub fn apply_service_audit_policy(&mut self, services: &[PackageReviewServiceIdentity]) {
        use crate::record::PackageReviewDangerousAuthorityClass;
        self.service_audits.clear();
        self.service_audits.extend_from_slice(services);
        sort_and_dedup(&mut self.service_audits);
        self.dangerous_capabilities.retain(|authority| {
            authority.class != PackageReviewDangerousAuthorityClass::ConsumerAudit
        });
        self.slack_uses
            .retain(|slack| slack.class != PackageReviewDangerousAuthorityClass::ConsumerAudit);
        if !self.service_audits.is_empty() && !self.callables.callables.is_empty() {
            let service_index =
                ServiceAuditIndex::build(&self.callables.callables, self.service_audits.len());
            // All prior `ConsumerAudit` rows were removed above and `self.service_audits`
            // is strictly deduplicated, so no `(ConsumerAudit, service)` can already exist.
            for service in &self.service_audits {
                record_service_class_rows(
                    &self.callables.callables,
                    service_index.as_ref(),
                    &mut self.dangerous_capabilities,
                    &mut self.slack_uses,
                    service,
                    PackageReviewDangerousAuthorityClass::ConsumerAudit,
                );
            }
        }
        sort_and_dedup(&mut self.dangerous_capabilities);
        sort_and_dedup(&mut self.slack_uses);
    }

    /// Derive findings and ceiling slack from the stored callable facts and exact classified identities.
    pub fn apply_service_classes(
        &mut self,
        classes: &[(
            PackageReviewServiceIdentity,
            crate::record::PackageReviewDangerousAuthorityClass,
        )],
    ) {
        if !classes.is_empty() && !self.callables.callables.is_empty() {
            let service_index = ServiceAuditIndex::build(&self.callables.callables, classes.len());
            let sorted_prefix = if self
                .dangerous_capabilities
                .windows(2)
                .all(|pair| pair[0] <= pair[1])
            {
                self.dangerous_capabilities.len()
            } else {
                0
            };
            for (service, class) in classes {
                if has_dangerous_capability(
                    &self.dangerous_capabilities,
                    sorted_prefix,
                    *class,
                    service,
                ) {
                    continue;
                }
                record_service_class_rows(
                    &self.callables.callables,
                    service_index.as_ref(),
                    &mut self.dangerous_capabilities,
                    &mut self.slack_uses,
                    service,
                    *class,
                );
            }
        }
        sort_and_dedup(&mut self.dangerous_capabilities);
        sort_and_dedup(&mut self.slack_uses);
    }
}

fn sort_and_dedup<T: Ord>(values: &mut Vec<T>) {
    if values.len() <= 1 || values.windows(2).all(|pair| pair[0] < pair[1]) {
        return;
    }
    values.sort_unstable();
    values.dedup();
}

struct ServiceAuditIndex<'a> {
    exposed_services: Vec<&'a PackageReviewServiceIdentity>,
    slack_callables: Vec<&'a crate::record::PackagePolicyCallable>,
}

impl<'a> ServiceAuditIndex<'a> {
    fn build(
        callables: &'a [crate::record::PackagePolicyCallable],
        query_count: usize,
    ) -> Option<Self> {
        if query_count <= 2 || callables.len() <= 4 {
            return None;
        }
        let mut exposed_services: Vec<&PackageReviewServiceIdentity> = callables
            .iter()
            .flat_map(crate::record::PackagePolicyCallable::exposed_services)
            .collect();
        sort_and_dedup(&mut exposed_services);
        let slack_callables = callables
            .iter()
            .filter(|callable| {
                callable.declared_service_reach().is_some()
                    && callable.checked_service_reach().realized().is_some()
            })
            .collect();
        Some(Self {
            exposed_services,
            slack_callables,
        })
    }

    fn exposes(&self, service: &PackageReviewServiceIdentity) -> bool {
        lookup_sorted(&self.exposed_services, &service).is_some()
    }
}

fn has_dangerous_capability(
    dangerous_capabilities: &[PackageReviewDangerousAuthority],
    sorted_prefix: usize,
    class: crate::record::PackageReviewDangerousAuthorityClass,
    service: &PackageReviewServiceIdentity,
) -> bool {
    let in_prefix = lookup_sorted_by(&dangerous_capabilities[..sorted_prefix], |authority| {
        authority
            .class
            .cmp(&class)
            .then_with(|| authority.service.cmp(service))
    })
    .is_some();
    in_prefix
        || dangerous_capabilities[sorted_prefix..]
            .iter()
            .any(|authority| authority.class == class && authority.service == *service)
}

fn record_service_class_rows(
    callables: &[crate::record::PackagePolicyCallable],
    service_index: Option<&ServiceAuditIndex<'_>>,
    dangerous_capabilities: &mut Vec<PackageReviewDangerousAuthority>,
    slack_uses: &mut Vec<PackageReviewDangerousAuthoritySlack>,
    service: &PackageReviewServiceIdentity,
    class: crate::record::PackageReviewDangerousAuthorityClass,
) {
    let is_exposed = match service_index {
        Some(index) => index.exposes(service),
        None => callables
            .iter()
            .any(|callable| validation::exposes(callable, service)),
    };
    if !is_exposed {
        return;
    }
    dangerous_capabilities.push(PackageReviewDangerousAuthority {
        class,
        service: service.clone(),
    });
    match service_index {
        Some(index) => {
            for &callable in &index.slack_callables {
                push_slack_if_unused(callable, slack_uses, service, class);
            }
        }
        None => {
            for callable in callables {
                push_slack_if_unused(callable, slack_uses, service, class);
            }
        }
    }
}

fn push_slack_if_unused(
    callable: &crate::record::PackagePolicyCallable,
    slack_uses: &mut Vec<PackageReviewDangerousAuthoritySlack>,
    service: &PackageReviewServiceIdentity,
    class: crate::record::PackageReviewDangerousAuthorityClass,
) {
    if callable
        .declared_service_reach()
        .is_some_and(|ceiling| lookup_sorted(ceiling, service).is_some())
        && callable
            .checked_service_reach()
            .realized()
            .is_some_and(|realized| lookup_sorted(realized, service).is_none())
    {
        slack_uses.push(PackageReviewDangerousAuthoritySlack {
            class,
            callable: callable.identity().clone(),
            service: service.clone(),
        });
    }
}

// Checks first and last elements before binary-searching the interior so boundary hits and out-of-range targets exit in O(1).
fn lookup_sorted<T: Ord>(slice: &[T], target: &T) -> Option<usize> {
    let first = slice.first()?;
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match slice[last_index].cmp(target) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search(target)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = slice.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search_by(compare)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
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

// Environmental premises of the independent components this root deploys
// (`PackagePolicyComponentAssumption`).
//
// Each row is one assumption from a verified component's roster, together with
// the component's package and the exact description rows bound by it. The
// consuming project's lock retains the reviewed row; root Product admission
// rejects a fresh row the lock does not hold
// (wiki/spec/build/component_publication.md#consumer-acceptance-and-build-attenuation).

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyComponentAssumption {
    pub component: PackageKeyIdentity, // Verified donor component package owning this environmental premise.
    pub assumption: [u8; 32], // Content digest of the assumption row in the component roster.
    pub bound_rows: Vec<String>, // Non-empty, strictly sorted description rows bound by this assumption.
}

impl PackagePolicyComponentAssumption {
    pub fn validate(&self) -> Result<(), &'static str> {
        if self.bound_rows.is_empty() {
            return Err("component assumption binds no description row");
        }
        if self.bound_rows.windows(2).any(|pair| pair[0] >= pair[1]) {
            return Err("component assumption repeats or reorders its bound rows");
        }
        Ok(())
    }
}

// Completed native `Build` choices (`PackagePolicyNativeBinding`), including
// private and unused supplies.

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyNativeBinding {
    pub application: PackagePolicyNativeApplication,
    pub method: PackagePolicyServiceMethod,
    pub binding: PackagePolicyProviderBinding,
}
/// A concrete native call has an ABI plan, including a monomorphic declaration
/// with no caller. An unused generic import keeps its binders and authored policy.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicyNativeApplication {
    Concrete(Option<String>),
    UnusedGeneric {
        declaration: String,
        unbound_parameters: Vec<String>,
        custom_calling_policy: Option<crate::record::PackageReviewNominalIdentity>,
        source_occurrence: [u8; 32],
        evaluation: [u8; 32],
    },
}
impl PackagePolicyNativeBinding {
    /// The complete closed callable selected by Build, when the binding has
    /// static arguments. Its original method remains in the calling ABI key.
    pub fn application(&self) -> Option<&str> {
        match &self.application {
            PackagePolicyNativeApplication::Concrete(application) => application.as_deref(),
            PackagePolicyNativeApplication::UnusedGeneric { .. } => None,
        }
    }

    pub fn method(&self) -> &PackagePolicyServiceMethod {
        &self.method
    }

    pub fn locator(&self) -> Option<&crate::record::PackageReviewForeignLocator> {
        match &self.binding {
            PackagePolicyProviderBinding::Import { locator, .. } => Some(locator),
            PackagePolicyProviderBinding::FunctionField { .. }
            | PackagePolicyProviderBinding::Syscall { .. }
            | PackagePolicyProviderBinding::CompilerIntrinsic { .. }
            | PackagePolicyProviderBinding::CheckedAdapter { .. } => None,
        }
    }

    pub fn key(
        &self,
    ) -> (
        &crate::record::PackageReviewNominalIdentity,
        &PackagePolicyNativeApplication,
        &str,
    ) {
        (
            &self.method.requirement,
            &self.application,
            self.producer()
                .map_or("", |producer| producer.callable_identity.as_str()),
        )
    }
    pub fn producer(&self) -> Option<&crate::record::PackagePolicyEvaluatedBindingProducer> {
        match &self.binding {
            PackagePolicyProviderBinding::Import { producer, .. }
            | PackagePolicyProviderBinding::FunctionField { producer, .. } => Some(producer),
            PackagePolicyProviderBinding::Syscall {
                evaluated: Some(evaluated),
                ..
            } => Some(&evaluated.producer),
            PackagePolicyProviderBinding::Syscall {
                evaluated: None, ..
            }
            | PackagePolicyProviderBinding::CompilerIntrinsic { .. }
            | PackagePolicyProviderBinding::CheckedAdapter { .. } => None,
        }
    }
    pub(crate) fn validate(
        &self,
        package: semantic_vocabulary::PackageKeyIdentity,
        target: target::TargetProfile,
    ) -> Result<(), &'static str> {
        let producer = self
            .producer()
            .ok_or("native inventory has no evaluated Build producer")?;
        if producer.package != Some(package)
            || producer.declaration.owner() != PackageReviewNominalOwner::Package(package)
        {
            return Err("native inventory substituted its supplying package");
        }
        crate::record::package::validate_native_service_method(&self.method, target)?;
        self.binding.validate_native(target)?;
        let application = match &self.application {
            PackagePolicyNativeApplication::Concrete(application) => application,
            PackagePolicyNativeApplication::UnusedGeneric {
                declaration,
                unbound_parameters,
                custom_calling_policy,
                source_occurrence,
                evaluation,
            } => {
                let invalid_unbound_parameters = if unbound_parameters.len() <= 8 {
                    unbound_parameters.iter().enumerate().any(|(index, name)| {
                        name.is_empty() || unbound_parameters[..index].contains(name)
                    })
                } else if unbound_parameters.iter().any(String::is_empty) {
                    true
                } else if unbound_parameters.windows(2).all(|pair| pair[0] < pair[1]) {
                    false
                } else {
                    let mut names: Vec<&str> =
                        unbound_parameters.iter().map(String::as_str).collect();
                    names.sort_unstable();
                    names.windows(2).any(|pair| pair[0] == pair[1])
                };
                if !matches!(
                    self.binding,
                    PackagePolicyProviderBinding::Import { .. }
                        | PackagePolicyProviderBinding::Syscall {
                            evaluated: Some(_),
                            ..
                        }
                        | PackagePolicyProviderBinding::FunctionField { .. }
                ) || !self.method.calling.is_empty()
                    || !self
                        .method
                        .requirement
                        .matches_callable_declaration(declaration)
                    || unbound_parameters.len() != self.method.signature.static_parameters.len()
                    || invalid_unbound_parameters
                    || *source_occurrence == [0; 32]
                    || *evaluation == [0; 32]
                {
                    return Err(
                        "internal compiler error: unused generic import is missing its declaration or Build origin",
                    );
                }
                if let Some(policy) = custom_calling_policy {
                    policy.validate_resolved()?;
                }
                return Ok(());
            }
        };
        let [calling] = self.method.calling.as_slice() else {
            return Err("native inventory has no unique pinned calling application");
        };
        match application {
            Some(application) => {
                let matches = if calling.callbacks.binders.is_empty() {
                    self.method.requirement.matches_closed_calling_application(
                        application,
                        &calling.abi,
                        &[],
                    )?
                } else if calling.callbacks.binders.len() <= 16 {
                    // Use a fixed stack buffer for up to 16 callback binders to avoid a per-binding heap allocation.
                    let mut omitted_callbacks = [0usize; 16];
                    for (slot, binder) in
                        omitted_callbacks.iter_mut().zip(&calling.callbacks.binders)
                    {
                        *slot = binder.static_parameter_ordinal as usize;
                    }
                    self.method.requirement.matches_closed_calling_application(
                        application,
                        &calling.abi,
                        &omitted_callbacks[..calling.callbacks.binders.len()],
                    )?
                } else {
                    let omitted_callbacks: Vec<usize> = calling
                        .callbacks
                        .binders
                        .iter()
                        .map(|binder| binder.static_parameter_ordinal as usize)
                        .collect();
                    self.method.requirement.matches_closed_calling_application(
                        application,
                        &calling.abi,
                        &omitted_callbacks,
                    )?
                };
                if !matches {
                    return Err(
                        "native inventory application differs from its complete calling identity",
                    );
                }
            }
            None if !calling.abi.operands.is_empty() => {
                return Err("native inventory lost its closed calling application");
            }
            _ => {}
        }
        if calling.abi.requirement_identity.as_ref() == calling.requirement.path {
            return Err("native inventory has no complete declaration ABI key");
        }
        if let PackagePolicyProviderBinding::FunctionField { selector, .. } = &self.binding {
            let expected = application
                .as_deref()
                .unwrap_or(&calling.abi.requirement_identity);
            if selector.table.requirement_application != expected.as_bytes()
                || selector.table.declaration_position >= self.method.parameter_count as u64
                || calling
                    .dispatch_only_formal
                    .is_some_and(|formal| u64::from(formal) != selector.table.declaration_position)
            {
                return Err("function table selects a formal outside its reviewed requirement");
            }
        } else if calling.dispatch_only_formal.is_some() {
            return Err("native argument is only omitted for table dispatch");
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::record::*;

    fn test_package() -> PackageKeyIdentity {
        PackageKeyIdentity::from_digest([0x33; 32]).expect("non-zero package digest")
    }

    fn test_identity(path: &str) -> PackageReviewNominalIdentity {
        PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(test_package()),
            path: path.into(),
        }
    }

    fn test_service(path: &str) -> PackageReviewServiceIdentity {
        PackageReviewServiceIdentity {
            declaration: test_identity(path),
            application: None,
        }
    }

    fn test_callable(
        path: &str,
        mut declared: Vec<PackageReviewServiceIdentity>,
        mut realized: Vec<PackageReviewServiceIdentity>,
    ) -> PackagePolicyCallable {
        declared.sort();
        declared.dedup();
        realized.sort();
        realized.dedup();
        PackagePolicyCallable {
            target_context: PackagePolicyTargetContext::TargetIndependent,
            role: PackagePolicyCallableRole::Public,
            identity: test_identity(path),
            supply: PackageReviewCallableSupply::CheckedBody,
            spelling: None,
            lifetime_parameter_count: 0,
            type_parameters: vec![],
            conformance_bounds: vec![],
            parameters: vec![],
            native_callback_parameters: vec![],
            return_type: None,
            conformances: vec![],
            operator_realizations: vec![],
            requirement_realizations: vec![],
            contracts: vec![],
            declared_service_reach: crate::record::PackagePolicyServiceReach::Declared(
                declared.clone(),
            ),
            service_reach_dependency: PackagePolicyServiceReachDependency {
                concrete: declared,
                parameters: vec![],
                members: vec![],
            },
            checked_service_reach: PackageReviewCheckedServiceReach::CheckedBody {
                realized: realized.clone(),
                concrete: realized,
            },
            unresolved_installation_reaches: vec![],
            declared_synchronous_invocations: Some(vec![]),
            realized_synchronous_invocations: vec![],
            capability_flows: vec![],
            reachable_capability_flows: vec![],
            checked_may_suspend: false,
            checked_may_block: false,
            declared_may_suspend: Some(false),
            declared_may_block: Some(false),
            declared_termination: Some(PackagePolicyTermination::NoGuarantee),
            checked_termination: PackagePolicyTermination::NoGuarantee,
            checked_crash: PackagePolicyCrash {
                interface: PackageReviewCrashInterface::PublishedCeiling,
                published: vec![],
                structural_runtime_requirements: None,
                inferred: PackagePolicyInferredCrash::Complete { causes: vec![] },
            },
            mutation: PackagePolicyMutation {
                completeness: PackageReviewWriteFrameCompleteness::Complete,
                paths: vec![],
            },
        }
    }

    fn empty_baseline(callables: Vec<PackagePolicyCallable>) -> PackagePolicyBaseline {
        let package = test_package();
        let target = TargetProfile::LinuxX64;
        PackagePolicyBaseline {
            schema_version: crate::encoding::PACKAGE_POLICY_BASELINE_VERSION,
            package,
            target,
            public_api: PackagePolicyPublicApi {
                traits: vec![],
                conformances: vec![],
                propositions: vec![],
                consts: vec![],
                data: vec![],
                type_aliases: vec![],
                mathematical_definitions: vec![],
                domains: vec![],
                operators: vec![],
            },
            callables: PackagePolicyCallables {
                package,
                target,
                callables,
            },
            selected_providers: PackagePolicySelectedProviders {
                boundary_grants: Vec::new(),
                exports: Vec::new(),
                package,
                target,
                plans: vec![],
                families: vec![],
            },
            terminal_permissions: PackagePolicyTerminalPermissions {
                package,
                target,
                services: vec![],
            },
            representation: PackagePolicyRepresentation {
                package,
                target: PackageReviewRepresentationTarget {
                    profile: PackageReviewRepresentationTargetProfile::LinuxX64,
                    architecture: PackageReviewRepresentationArchitecture::X86_64,
                    object_format: PackageReviewRepresentationObjectFormat::Elf,
                    pointer_size: 8,
                    pointer_alignment: 8,
                },
                declarations: vec![],
                producer_availability: vec![],
                selected_availability: vec![],
                demands: vec![],
            },
            native_bindings: vec![],
            external_supplies: vec![],
            dangerous_capabilities: vec![],
            slack_uses: vec![],
            semantic_dependencies: vec![],
            boundary_applications: PackagePolicyBoundaryApplications {
                demands: vec![],
                realizations: vec![],
            },
            service_audits: vec![],
            restricted_build_requests: vec![],
            component_assumptions: vec![],
        }
    }

    #[test]
    fn service_audit_policy_and_classes_index_fast_path_matches_semantics() {
        let svc_a = test_service("sys::A");
        let svc_b = test_service("sys::B");
        let svc_c = test_service("sys::C");
        let svc_unused = test_service("sys::Unused");

        // 5 callables (> 4) and 4 services (> 2) exercise `ServiceAuditIndex`.
        let mut baseline = empty_baseline(vec![
            test_callable("m::c0", vec![svc_a.clone()], vec![svc_a.clone()]),
            test_callable("m::c1", vec![svc_b.clone()], vec![]), // slack on svc_b
            test_callable("m::c2", vec![svc_c.clone()], vec![svc_c.clone()]),
            test_callable("m::c3", vec![], vec![]),
            test_callable(
                "m::c4",
                vec![svc_a.clone(), svc_b.clone()],
                vec![svc_a.clone()],
            ), // slack on svc_b
        ]);

        // Pre-populate a non-ConsumerAudit capability that must survive audit policy updates.
        baseline.apply_service_classes(&[
            (
                svc_c.clone(),
                PackageReviewDangerousAuthorityClass::NativeImageLoad,
            ),
            (
                svc_c.clone(),
                PackageReviewDangerousAuthorityClass::NativeImageLoad,
            ),
            (
                svc_b.clone(),
                PackageReviewDangerousAuthorityClass::ForeignCodeExecution,
            ),
            (
                svc_unused.clone(),
                PackageReviewDangerousAuthorityClass::NativeImageLoad,
            ),
        ]);
        assert_eq!(baseline.dangerous_capabilities.len(), 2);
        assert_eq!(baseline.slack_uses.len(), 2);

        // Unsorted + duplicate audit services including one unexposed service.
        baseline.apply_service_audit_policy(&[
            svc_c.clone(),
            svc_unused.clone(),
            svc_a.clone(),
            svc_b.clone(),
            svc_a.clone(),
        ]);
        assert_eq!(
            baseline.service_audits,
            vec![
                svc_a.clone(),
                svc_b.clone(),
                svc_c.clone(),
                svc_unused.clone()
            ]
        );
        // 2 prior classes + 3 exposed ConsumerAudit findings (svc_unused excluded).
        assert_eq!(baseline.dangerous_capabilities.len(), 5);
        // 2 ForeignCodeExecution slack rows + 2 ConsumerAudit slack rows on svc_b.
        assert_eq!(baseline.slack_uses.len(), 4);
        assert!(
            baseline
                .dangerous_capabilities
                .windows(2)
                .all(|pair| pair[0] < pair[1])
        );
        assert!(baseline.slack_uses.windows(2).all(|pair| pair[0] < pair[1]));

        // Replacing audit policy with a smaller list drops old ConsumerAudit findings & slack.
        baseline.apply_service_audit_policy(std::slice::from_ref(&svc_a));
        assert_eq!(baseline.service_audits, vec![svc_a]);
        assert_eq!(baseline.dangerous_capabilities.len(), 3);
        assert_eq!(baseline.slack_uses.len(), 2);
    }
}
