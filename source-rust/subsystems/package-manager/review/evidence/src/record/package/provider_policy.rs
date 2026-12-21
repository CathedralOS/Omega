// Receipt-free selected provider meaning for package review: service-method
// operational authority, provider family coordinates, plan realization rows,
// leaf binding mechanisms, typed service signatures, and shared service-schema
// validation (`validate_service_methods`).
//
// Each selected provider plan pairs a complete service schema (`methods`) with
// one realization row per requirement (`rows`), preserving evaluated binding
// producers (`FunctionField`, `Import`, `Syscall`, `CompilerIntrinsic`,
// `CheckedAdapter`) without retaining evaluator receipts. Submodules own the
// plan/method data containers (`plans`, `methods`) and canonical structural
// checks (`validation`, `binding_validation`).

// These records are inert review policy; they carry no package acceptance or
// execution authority and are validated structurally without compiler replay.

mod binding_validation;
mod methods;
mod plans;
mod validation;

use crate::record::accessors::field_projection_accessors;
use crate::record::package::callable_policy::validation::service_set;
use crate::record::package::callable_policy::validation::signature::{Scope, owned_pair};
use crate::record::public_policy::validation::scope;
use crate::record::public_policy::validation::signatures::parameters;
use crate::record::validation::ordered;
use crate::record::{
    PackagePolicyEvaluatedBindingProducer, PackagePolicyTypeParameter,
    PackageReviewCompilerIntrinsicExecution, PackageReviewForeignLocator,
    PackageReviewNominalIdentity, PackageReviewProviderFamilyCoverage,
    PackageReviewProviderSelectionAuthority, PackageReviewSelectedInstallationReach,
    PackageReviewServiceIdentity, PackageReviewSignatureParameter,
    PackageReviewSynchronousInvocation, PackageReviewTypeIdentity,
};
pub use methods::PackagePolicyServiceMethod;
pub use plans::{
    PackagePolicyBoundaryGrant, PackagePolicyBoundaryGrantKind, PackagePolicyProviderExport,
    PackagePolicyProviderPlan, PackagePolicySelectedProviders,
};
use semantic_vocabulary::PackageKeyIdentity;
use service_surface::{
    ServiceProgressEstablishmentRouteKind, ServiceProgressSubject, ServiceSynchronousInvocation,
};
use std::slice::from_ref;
use target::TargetProfile;

pub(crate) fn validate_native_service_method(
    method: &PackagePolicyServiceMethod,
    target: target::TargetProfile,
) -> Result<(), &'static str> {
    validate_service_methods(from_ref(method), &method.requirement_owner, target).map(|_| ())
}

// Source-qualified operational authority records for service methods, kept
// separate from the readable schema strings on `PackagePolicyServiceMethod`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyServiceAuthority {
    pub service_reach: Vec<PackageReviewServiceIdentity>, // Strictly sorted resolved services.
    pub synchronous_invocations: Vec<PackageReviewSynchronousInvocation>, // Strictly sorted; parameter paths must match `synchronous_invocations`.
    pub progress_premises: Vec<PackagePolicyServiceProgressPremise>, // Strictly sorted; same count as `termination_premises`.
}

impl PackagePolicyServiceAuthority {
    field_projection_accessors!(sliced service_reach: &[PackageReviewServiceIdentity]);
    field_projection_accessors!(sliced synchronous_invocations: &[PackageReviewSynchronousInvocation]);
    field_projection_accessors!(sliced progress_premises: &[PackagePolicyServiceProgressPremise]);
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyServiceProgressPremise {
    pub(crate) profile: PackageReviewNominalIdentity,
    pub(crate) subject: ServiceProgressSubject,
    pub(crate) subject_projections: Vec<PackageReviewNominalIdentity>,
    pub(crate) establishment_routes: Vec<PackagePolicyServiceProgressRoute>,
}

impl PackagePolicyServiceProgressPremise {
    field_projection_accessors!(borrowed profile: &PackageReviewNominalIdentity);
    field_projection_accessors!(copied subject: ServiceProgressSubject);
    field_projection_accessors!(sliced subject_projections: &[PackageReviewNominalIdentity]);
    field_projection_accessors!(sliced establishment_routes: &[PackagePolicyServiceProgressRoute]);
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyServiceProgressRoute {
    pub(crate) kind: ServiceProgressEstablishmentRouteKind,
    pub(crate) requirement_owner: PackageReviewNominalIdentity,
    pub(crate) requirement: PackageReviewNominalIdentity,
}

impl PackagePolicyServiceProgressRoute {}

impl self::PackagePolicyServiceMethod {
    pub(super) fn validate_authority(&self) -> Result<(), &'static str> {
        let authority = &self.authority;
        service_set(&authority.service_reach)?;
        ordered(&authority.synchronous_invocations)?;
        ordered(&authority.progress_premises)?;
        ServiceSynchronousInvocation::validate_entries(
            &self.synchronous_invocations,
            self.parameter_count,
        )?;
        let declared_parameters = self
            .synchronous_invocations
            .iter()
            .filter_map(ServiceSynchronousInvocation::parameter_path);
        let authority_parameters = authority
            .synchronous_invocations
            .iter()
            .filter_map(PackageReviewSynchronousInvocation::parameter_path);
        if !declared_parameters.eq(authority_parameters) {
            return Err("provider authority differs from its declared invocation parameters");
        }
        if (!self.terminates_guarantee && !authority.progress_premises.is_empty())
            || authority.progress_premises.len() != self.termination_premises.len()
        {
            return Err("provider authority detaches its progress premises");
        }
        for invocation in &authority.synchronous_invocations {
            invocation.validate_parameter(self.parameter_count)?;
            if let Some(service) = invocation.service() {
                service.validate_resolved()?;
            }
        }
        for premise in &authority.progress_premises {
            premise.profile.validate_resolved()?;
            if matches!(premise.subject, ServiceProgressSubject::Parameter(ordinal) if ordinal >= self.parameter_count)
            {
                return Err("provider progress premise has an invalid subject");
            }
            ordered(&premise.establishment_routes)?;
            for projection in &premise.subject_projections {
                projection.validate_resolved()?;
            }
            for route in &premise.establishment_routes {
                owned_pair(&route.requirement_owner, &route.requirement)?;
            }
        }
        Ok(())
    }
}

// Provider family records and coordinate projections for selected package providers.

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyProviderFamily {
    pub(crate) family_identity: PackageReviewNominalIdentity,
    pub(crate) provider_type_declaration: PackageReviewNominalIdentity,
    pub(crate) target: TargetProfile,
    pub(crate) authority: PackageReviewProviderSelectionAuthority,
    pub(crate) coverage: PackageReviewProviderFamilyCoverage,
    pub(crate) coordinates: Vec<PackagePolicyProviderFamilyCoordinate>,
}

impl PackagePolicyProviderFamily {
    field_projection_accessors!(borrowed family_identity: &PackageReviewNominalIdentity);
    field_projection_accessors!(borrowed provider_type_declaration: &PackageReviewNominalIdentity);

    field_projection_accessors!(copied target: TargetProfile);
    field_projection_accessors!(copied authority: PackageReviewProviderSelectionAuthority);
    field_projection_accessors!(copied coverage: PackageReviewProviderFamilyCoverage);
    field_projection_accessors!(sliced coordinates: &[PackagePolicyProviderFamilyCoordinate]);
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyProviderFamilyCoordinate {
    pub(crate) requirement_identity: String,
    pub(crate) operator_declaration: PackageReviewNominalIdentity,
    pub(crate) plan_index: u32,
}

impl PackagePolicyProviderFamilyCoordinate {
    pub fn requirement_identity(&self) -> &str {
        &self.requirement_identity
    }

    field_projection_accessors!(borrowed operator_declaration: &PackageReviewNominalIdentity);

    field_projection_accessors!(copied plan_index: u32);
}

// Provider plan realization rows and leaf binding mechanisms (preserving evaluated producers without evaluator receipts).

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyProviderRow {
    pub method: String,
    pub requirement: PackageReviewNominalIdentity,
    pub requirement_application: Option<String>,
    pub realization: Option<PackageReviewNominalIdentity>, // Authored realization machine (`None` for toolchain-settled rows).
    pub native_build: Option<PackagePolicyEvaluatedBindingProducer>, // Actual Build producer when native supply has no realization body.
    pub requirement_lifetime_partition: Vec<u32>,
    pub admitted_same_stack_bytes: u64, // Authored same-stack demand in bytes (`0` when no `stack N bytes` clause was written).
    pub binding: PackagePolicyProviderBinding,
    pub compiler_intrinsic_execution: Option<PackageReviewCompilerIntrinsicExecution>,
    pub installation_reach: Option<PackageReviewSelectedInstallationReach>,
}

impl PackagePolicyProviderRow {
    field_projection_accessors!(borrowed requirement: &PackageReviewNominalIdentity);
    pub fn method(&self) -> &str {
        &self.method
    }

    pub fn realization(&self) -> Option<&PackageReviewNominalIdentity> {
        self.realization.as_ref()
    }

    field_projection_accessors!(sliced requirement_lifetime_partition: &[u32]);
    field_projection_accessors!(copied admitted_same_stack_bytes: u64);

    field_projection_accessors!(borrowed binding: &PackagePolicyProviderBinding);

    pub(crate) fn compiler_intrinsic_execution(
        &self,
    ) -> Option<PackageReviewCompilerIntrinsicExecution> {
        self.compiler_intrinsic_execution
    }

    pub fn installation_reach(&self) -> Option<&PackageReviewSelectedInstallationReach> {
        self.installation_reach.as_ref()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyProviderEvaluatedSyscall {
    pub target: String,
    pub producer: PackagePolicyEvaluatedBindingProducer,
}

impl PackagePolicyProviderEvaluatedSyscall {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackagePolicyProviderBinding {
    FunctionField {
        target: String,
        selector: Box<semantic_vocabulary::FunctionFieldBinding>,
        producer: PackagePolicyEvaluatedBindingProducer,
    },
    Import {
        target: String,
        locator: PackageReviewForeignLocator,
        producer: PackagePolicyEvaluatedBindingProducer,
    },
    Syscall {
        number: i64,
        evaluated: Option<PackagePolicyProviderEvaluatedSyscall>,
    },
    CompilerIntrinsic {
        machine: String,
    },
    CheckedAdapter {
        machine_identity: String,
        machine_package_identity: Option<PackageKeyIdentity>,
    },
}

// Shared complete service-schema validation for inert provider policy components.

impl PackagePolicyServiceMethod {
    pub(crate) fn validate_service_structure(
        &self,
        schema: &PackageReviewNominalIdentity,
        target: TargetProfile,
    ) -> Result<(), &'static str> {
        self.validate_signature()?;
        self.validate_authority()?;
        service_surface::ServiceDomainMembership::validate_entries(
            &self.domain_memberships,
            self.parameter_count,
            self.has_result,
        )?;
        owned_pair(&self.requirement_owner, &self.requirement)?;
        if self.name.is_empty()
            || self.parameter_count != self.parameter_type_identities.len()
            || self.parameter_type_identities.iter().any(String::is_empty)
            || self.has_result != self.result_type_identity.is_some()
            || self
                .result_type_identity
                .as_ref()
                .is_some_and(String::is_empty)
            || (!self.has_result && !self.result_claims.is_empty())
            || self.entry_claims.iter().any(|claim| {
                claim.parameter_index >= self.parameter_count
                    || !claim.carrier_identity.is_valid()
                    || claim.domain.is_empty()
            })
        {
            return Err("provider method has inconsistent identity, signature, or claims");
        }
        let mut calling_strictly_ascending = true;
        let mut seen_calling_abis = None;
        for (position, calling) in self.calling.iter().enumerate() {
            check_unique_key(
                &self.calling,
                position,
                |entry| &entry.abi,
                &mut calling_strictly_ascending,
                &mut seen_calling_abis,
                "provider method repeats an exact declaration ABI application",
            )?;
            calling.validate_for_service(self)?;
            if calling.target.profile.backend_profile() != target
                || calling.boundary_trait != *schema
                || calling.requirement != self.requirement
                || calling.requirement_trait != self.requirement_owner
                || calling.semantic_parameters.len() != self.parameter_count
            {
                return Err(
                    "provider method calling policy is detached from its schema or requirement",
                );
            }
        }
        for premise in &self.termination_premises {
            if premise.profile.is_empty()
                || matches!(premise.subject, service_surface::ServiceProgressSubject::Parameter(ordinal) if ordinal >= self.parameter_count)
                || premise
                    .establishment_routes
                    .iter()
                    .any(|route| self.identities.text(route.requirement_identity).is_empty())
            {
                return Err("provider progress premise has an invalid subject or route");
            }
        }
        Ok(())
    }
}

pub(crate) fn validate_service_methods(
    methods: &[PackagePolicyServiceMethod],
    schema: &PackageReviewNominalIdentity,
    target: TargetProfile,
) -> Result<bool, &'static str> {
    schema.validate_resolved()?;
    if methods.is_empty() {
        return Err("service schema has no declared methods");
    }
    let mut requirements_strictly_ascending = true;
    let mut seen_requirements = None;
    for (method_index, method) in methods.iter().enumerate() {
        method.validate_service_structure(schema, target)?;
        check_unique_key(
            methods,
            method_index,
            |entry| &entry.requirement,
            &mut requirements_strictly_ascending,
            &mut seen_requirements,
            "service schema repeats an exact requirement",
        )?;
    }
    Ok(requirements_strictly_ascending)
}

struct FnvHasher(u64);

impl std::hash::Hasher for FnvHasher {
    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 33)
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 ^= u64::from(byte);
            self.0 = self.0.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
}

trait UniqueKeyHash: Ord {
    fn hash_key(&self) -> usize;
}

impl UniqueKeyHash for semantic_vocabulary::CallingAbiIdentity {
    fn hash_key(&self) -> usize {
        use std::hash::{Hash, Hasher};
        let mut hasher = FnvHasher(0xcbf2_9ce4_8422_2325);
        self.hash(&mut hasher);
        hasher.finish() as usize
    }
}

impl UniqueKeyHash for PackageReviewNominalIdentity {
    fn hash_key(&self) -> usize {
        use std::hash::Hasher;
        let mut hasher = FnvHasher(0xcbf2_9ce4_8422_2325);
        hasher.write(self.path.as_bytes());
        hasher.finish() as usize
    }
}

#[cfg(test)]
impl UniqueKeyHash for u32 {
    fn hash_key(&self) -> usize {
        let mut mixed = u64::from(*self).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        mixed ^= mixed >> 30;
        mixed = mixed.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (mixed ^ (mixed >> 27)) as usize
    }
}

struct FlatUniqueRefSet<'a, K> {
    entries: Vec<&'a K>,
    buckets: Vec<usize>,
}

impl<'a, K: UniqueKeyHash> FlatUniqueRefSet<'a, K> {
    const EMPTY: usize = usize::MAX;

    fn from_prefix<T>(prefix: &'a [T], key: impl Fn(&'a T) -> &'a K, total_len: usize) -> Self {
        let mut set = Self {
            entries: Vec::with_capacity(total_len),
            buckets: Vec::new(),
        };
        set.rebuild_buckets(total_len.saturating_mul(2));
        for item in prefix {
            let _ = set.insert(key(item));
        }
        set
    }

    fn rebuild_buckets(&mut self, min_buckets: usize) {
        let bucket_count = min_buckets.next_power_of_two().max(16);
        let mask = bucket_count - 1;
        self.buckets.clear();
        self.buckets.resize(bucket_count, Self::EMPTY);
        for (entry_index, &entry) in self.entries.iter().enumerate() {
            let mut slot = entry.hash_key() & mask;
            while self.buckets[slot] != Self::EMPTY {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = entry_index;
        }
    }

    fn insert(&mut self, value: &'a K) -> bool {
        if (self.entries.len() + 1).saturating_mul(2) > self.buckets.len() {
            self.rebuild_buckets(self.buckets.len().saturating_mul(2));
        }
        let mask = self.buckets.len() - 1;
        let mut slot = value.hash_key() & mask;
        loop {
            let existing_index = self.buckets[slot];
            if existing_index == Self::EMPTY {
                let entry_index = self.entries.len();
                self.entries.push(value);
                self.buckets[slot] = entry_index;
                return true;
            }
            if self.entries[existing_index] == value {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }
}

// Validates uniqueness of keys across `items[..=position]` in O(1) while keys
// remain strictly ascending. Once order breaks, slices of <=16 items scan the
// prefix linearly; larger slices lazily build `FlatUniqueRefSet` to prevent
// quadratic validation on unsorted method or calling-ABI lists.
fn check_unique_key<'a, T, K: UniqueKeyHash>(
    items: &'a [T],
    position: usize,
    key: impl Fn(&'a T) -> &'a K,
    strictly_ascending: &mut bool,
    seen: &mut Option<FlatUniqueRefSet<'a, K>>,
    duplicate_error: &'static str,
) -> Result<(), &'static str> {
    if position == 0 {
        return Ok(());
    }
    let previous = key(&items[position - 1]);
    let current = key(&items[position]);
    if *strictly_ascending && previous < current {
        return Ok(());
    }
    if previous == current {
        return Err(duplicate_error);
    }
    *strictly_ascending = false;
    if items.len() > 16 {
        let key_set = seen.get_or_insert_with(|| {
            FlatUniqueRefSet::from_prefix(&items[..position], &key, items.len())
        });
        if !key_set.insert(current) {
            return Err(duplicate_error);
        }
    } else if items[..position].iter().any(|prior| key(prior) == current) {
        return Err(duplicate_error);
    }
    Ok(())
}

// Target-independent source signature of a selected service application.

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyServiceSignature {
    pub schema_arguments: Vec<PackageReviewTypeIdentity>,
    pub schema_lifetime_parameter_count: u32,
    pub schema_lifetime_arguments: Vec<u32>, // Must have length `schema_lifetime_parameter_count`; ordinals < `application_scope`.
    pub application_lifetime_parameter_count: u32,
    pub requirement_arguments: Vec<PackageReviewTypeIdentity>,
    pub requirement_lifetime_arguments: Vec<u32>, // Ordinals < `schema_lifetime_parameter_count + application_lifetime_parameter_count`.
    pub requirement_lifetime_parameter_count: u32,
    pub static_parameters: Vec<PackagePolicyTypeParameter>,
    pub parameters: Vec<PackageReviewSignatureParameter>,
    pub result: Option<PackageReviewTypeIdentity>,
}

impl PackagePolicyServiceSignature {
    field_projection_accessors!(sliced static_parameters: &[PackagePolicyTypeParameter]);
    field_projection_accessors!(sliced parameters: &[PackageReviewSignatureParameter]);
    pub fn result(&self) -> Option<&PackageReviewTypeIdentity> {
        self.result.as_ref()
    }
}

impl self::PackagePolicyServiceMethod {
    /// External completion retains its source return type without a calling result.
    pub fn calling_result_type(&self) -> Option<&PackageReviewTypeIdentity> {
        match self.completion {
            semantic_vocabulary::BoundaryCompletion::NormalReturn => self.signature.result(),
            semantic_vocabulary::BoundaryCompletion::External(_) => None,
        }
    }

    pub(super) fn validate_signature(&self) -> Result<(), &'static str> {
        let signature = &self.signature;
        let application_scope = signature
            .schema_lifetime_parameter_count
            .checked_add(signature.application_lifetime_parameter_count)
            .ok_or("provider signature lifetime telescope overflows")?;
        let lifetime_count = application_scope
            .checked_add(signature.requirement_lifetime_parameter_count)
            .ok_or("provider signature lifetime telescope overflows")?;
        if signature.parameters.len() != self.parameter_count
            || signature.result.is_some() != self.has_result
            || signature.schema_lifetime_arguments.len()
                != signature.schema_lifetime_parameter_count as usize
            || signature
                .schema_lifetime_arguments
                .iter()
                .any(|ordinal| *ordinal >= application_scope)
            || signature
                .requirement_lifetime_arguments
                .iter()
                .any(|ordinal| *ordinal >= application_scope)
            || signature.parameters.iter().any(|parameter| {
                parameter.name.is_empty() || parameter.type_identity.canonical.is_empty()
            })
            || signature
                .result
                .as_ref()
                .is_some_and(|result| result.canonical.is_empty())
        {
            return Err(
                "provider typed service signature has inconsistent parameters or lifetimes",
            );
        }
        let scope = Scope {
            parameters: signature.parameters.len(),
            result: signature.result.is_some(),
            ..scope(&signature.static_parameters, lifetime_count as usize)
        };
        parameters(&scope, 0)?;
        for calling in &self.calling {
            if signature.schema_arguments != calling.boundary_arguments
                || signature.schema_lifetime_parameter_count
                    != calling.boundary_lifetime_parameter_count
                || signature.schema_lifetime_arguments != calling.boundary_lifetime_arguments
                || signature.application_lifetime_parameter_count
                    != calling.application_lifetime_parameter_count
                || signature.requirement_arguments != calling.requirement_arguments
                || signature.requirement_lifetime_arguments
                    != calling.requirement_lifetime_arguments
                || signature.requirement_lifetime_parameter_count
                    != calling.requirement_lifetime_parameter_count
                || signature.static_parameters != calling.static_parameters
                || self.calling_result_type() != calling.semantic_result.as_ref()
                || signature.parameters.len() != calling.semantic_parameters.len()
                || signature
                    .parameters
                    .iter()
                    .zip(&calling.semantic_parameters)
                    .any(|(source, physical)| {
                        source.name != physical.name
                            || source.type_identity != physical.value_type
                            || source.is_const != physical.is_const
                            || source.is_mutable != physical.is_mutable
                    })
            {
                return Err(
                    "provider service signature is detached from its complete calling application",
                );
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::check_unique_key;

    fn run_unique(keys: &[u32]) -> Result<bool, &'static str> {
        let mut strictly_ascending = true;
        let mut seen = None;
        for position in 0..keys.len() {
            check_unique_key(
                keys,
                position,
                |value| value,
                &mut strictly_ascending,
                &mut seen,
                "duplicate",
            )?;
        }
        Ok(strictly_ascending)
    }

    #[test]
    fn unique_key_check_handles_sorted_and_large_unsorted_slices() {
        let ascending: Vec<u32> = (0..24).collect();
        assert_eq!(run_unique(&ascending), Ok(true));

        let mut unsorted_unique: Vec<u32> = (0..24).collect();
        unsorted_unique.swap(2, 19);
        assert_eq!(run_unique(&unsorted_unique), Ok(false));

        let mut unsorted_duplicate: Vec<u32> = (0..24).collect();
        unsorted_duplicate[22] = unsorted_duplicate[3];
        assert_eq!(run_unique(&unsorted_duplicate), Err("duplicate"));

        let small_duplicate = [5, 1, 9, 1];
        assert_eq!(run_unique(&small_duplicate), Err("duplicate"));
    }
}
