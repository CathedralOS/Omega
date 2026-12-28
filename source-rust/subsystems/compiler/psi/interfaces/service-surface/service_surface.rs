#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We define operational service surfaces (`ServiceSurface`), receiver applications,
// method contracts (`ServiceMethod`, claims, domain memberships, progress premises),
// and the module-local interned string table (`identities::ProviderIdentityTable`)
// that stores their canonical identity strings.
//
// `ProviderIdentityId` reserves `0` as the absent/invalid sentinel and stores 1-based
// slots into `ProviderIdentityTable::texts`, indexed by an open-addressed FNV-1a
// bucket table. Because two independently constructed `ServiceSurface` values may
// intern identical strings in different orders, `PartialEq` compares surfaces by
// resolved identity text via `eq_in` rather than raw `ProviderIdentityId` indices.
// Canonical v9 byte serialization and BLAKE3 declaration commitments live in
// `commitment.rs`, and historical ordering/hashing regression tests live in
// `segment_tests.rs`.
//
// We intentionally keep `ServiceSurface` target-neutral and free of calling-plan or
// ABI details. Callers that need target-specific calling-application suffixes append
// them at each method boundary through `ServiceSurface::encode_contract`'s
// `method_suffix` callback rather than widening this representation.

pub mod identities {
    #[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct ProviderIdentityId(u32); // 0 = invalid/absent; non-zero = 1-based slot in `ProviderIdentityTable::texts`.

    impl ProviderIdentityId {
        pub const fn from_index(index: u32) -> Self {
            Self(index)
        }

        pub const fn index(self) -> u32 {
            self.0
        }

        pub fn is_valid(self) -> bool {
            self.0 != 0
        }

        fn slot(self) -> Option<usize> {
            (self.0 != 0).then(|| self.0 as usize - 1)
        }

        fn from_slot(slot: usize) -> Self {
            Self(slot as u32 + 1)
        }
    }

    const fn hash_identity_text(text: &str) -> u64 {
        let bytes = text.as_bytes();
        let mut hash: u64 = 0xcbf29ce484222325;
        let mut byte_index = 0;
        while byte_index < bytes.len() {
            hash ^= bytes[byte_index] as u64;
            hash = hash.wrapping_mul(0x100000001b3);
            byte_index += 1;
        }
        hash
    }

    #[derive(Debug, Clone, Default, Eq)]
    pub struct ProviderIdentityTable {
        texts: Vec<std::sync::Arc<str>>,
        // Open-addressed FNV-1a index over `texts`: 0 = empty, non-zero = 1-based `ProviderIdentityId`.
        buckets: Vec<u32>,
    }

    impl PartialEq for ProviderIdentityTable {
        fn eq(&self, other: &Self) -> bool {
            self.texts == other.texts
        }
    }

    impl ProviderIdentityTable {
        fn probe_bucket_with_hash(&self, text: &str, hash: u64) -> Option<ProviderIdentityId> {
            let mask = self.buckets.len().checked_sub(1)?;
            let mut slot = (hash as usize) & mask;
            loop {
                let raw = self.buckets[slot];
                if raw == 0 {
                    return None;
                }
                if self.texts[raw as usize - 1].as_ref() == text {
                    return Some(ProviderIdentityId::from_index(raw));
                }
                slot = (slot + 1) & mask;
            }
        }

        fn insert_bucket_with_hash(buckets: &mut [u32], hash: u64, raw: u32) {
            let mask = buckets.len() - 1;
            let mut slot = (hash as usize) & mask;
            while buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            buckets[slot] = raw;
        }

        fn ensure_bucket_capacity(&mut self, next_len: usize) {
            // Keep load factor <= 70% using integer multiplication instead of division.
            if self.buckets.len() * 7 >= next_len * 10 {
                return;
            }
            let capacity = (next_len * 2).next_power_of_two().max(16);
            let mut buckets = vec![0u32; capacity];
            for (text_index, existing) in self.texts.iter().enumerate() {
                Self::insert_bucket_with_hash(
                    &mut buckets,
                    hash_identity_text(existing),
                    text_index as u32 + 1,
                );
            }
            self.buckets = buckets;
        }

        pub fn intern(&mut self, text: &str) -> ProviderIdentityId {
            let hash = hash_identity_text(text);
            if let Some(identity) = self.probe_bucket_with_hash(text, hash) {
                return identity;
            }
            let identity = ProviderIdentityId::from_slot(self.texts.len());
            self.texts.push(std::sync::Arc::from(text));
            let previous_capacity = self.buckets.len();
            self.ensure_bucket_capacity(self.texts.len());
            if self.buckets.len() == previous_capacity {
                Self::insert_bucket_with_hash(&mut self.buckets, hash, identity.index());
            }
            identity
        }

        pub fn id_at(&self, text: &str) -> Option<ProviderIdentityId> {
            self.probe_bucket_with_hash(text, hash_identity_text(text))
        }

        pub fn text(&self, identity: ProviderIdentityId) -> &str {
            identity
                .slot()
                .and_then(|slot| self.texts.get(slot))
                .map(AsRef::as_ref)
                .unwrap_or_default()
        }

        pub fn texts(&self) -> impl Iterator<Item = &str> {
            self.texts.iter().map(AsRef::as_ref)
        }
    }
}
use identities::{ProviderIdentityId, ProviderIdentityTable};

#[derive(Debug, Clone, Default)]
pub struct ServiceSurface {
    pub trait_name: ProviderIdentityId,
    pub identities: ProviderIdentityTable, // Owns all `ProviderIdentityId` strings referenced by this surface.
    pub trait_package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub receiver_applications: Vec<ServiceReceiverApplication>, // Index 0, when present, is the root schema application.
    pub methods: Vec<ServiceMethod>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ServiceReceiverApplication {
    pub application: ProviderIdentityId,
    pub trait_name: ProviderIdentityId,
    pub trait_package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub argument_identities: Vec<ProviderIdentityId>,
    pub lifetime_argument_identities: Vec<ProviderIdentityId>,
    pub requirement_identities: Vec<ProviderIdentityId>,
}

impl ServiceReceiverApplication {
    pub fn eq_in(
        &self,
        left: &ProviderIdentityTable,
        other: &Self,
        right: &ProviderIdentityTable,
    ) -> bool {
        left.text(self.application) == right.text(other.application)
            && self.trait_package_identity == other.trait_package_identity
            && left.text(self.trait_name) == right.text(other.trait_name)
            && identity_sequence_eq(
                &self.argument_identities,
                left,
                &other.argument_identities,
                right,
            )
            && identity_sequence_eq(
                &self.lifetime_argument_identities,
                left,
                &other.lifetime_argument_identities,
                right,
            )
            && identity_sequence_eq(
                &self.requirement_identities,
                left,
                &other.requirement_identities,
                right,
            )
    }
}

fn identity_sequence_eq(
    left: &[ProviderIdentityId],
    left_table: &ProviderIdentityTable,
    right: &[ProviderIdentityId],
    right_table: &ProviderIdentityTable,
) -> bool {
    left.len() == right.len()
        && left
            .iter()
            .zip(right)
            .all(|(left, right)| left_table.text(*left) == right_table.text(*right))
}

pub type ServiceSynchronousInvocation = semantic_vocabulary::SynchronousInvocation<Box<str>>;

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ServiceMethod {
    pub completion: semantic_vocabulary::BoundaryCompletion,
    pub name: Box<str>,
    pub requirement_owner: Box<str>,
    pub requirement_owner_package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub requirement_identity: ProviderIdentityId,
    pub parameter_count: usize,
    pub parameter_type_identities: Vec<ProviderIdentityId>,
    /// Exact declared types retained separately from ordinary surface type
    /// names, which deliberately erase portable builtin qualification.
    pub declared_type_signature: [u8; 32],
    pub entry_claims: Vec<ServiceEntryClaim>,
    pub has_result: bool,
    pub result_type_identity: ProviderIdentityId,
    pub result_claims: Vec<ServiceResultClaim>,
    pub domain_memberships: Vec<ServiceDomainMembership>,
    pub service_reach: Vec<Box<str>>,
    pub synchronous_invocations: Vec<ServiceSynchronousInvocation>,
    pub may_suspend: bool,
    pub may_block: bool,
    /// Authored positive bound for an opaque foreign callee on this requirement; zero supplies no bound.
    pub admitted_same_stack_bytes: u64,
    pub terminates_guarantee: bool,
    pub termination_premises: Vec<ServiceProgressPremise>,
}

impl ServiceMethod {
    pub fn eq_in(
        &self,
        left_table: &ProviderIdentityTable,
        other: &Self,
        right_table: &ProviderIdentityTable,
    ) -> bool {
        self.completion == other.completion
            && self.name == other.name
            && self.requirement_owner == other.requirement_owner
            && self.requirement_owner_package_identity == other.requirement_owner_package_identity
            && left_table.text(self.requirement_identity)
                == right_table.text(other.requirement_identity)
            && self.parameter_count == other.parameter_count
            && self.declared_type_signature == other.declared_type_signature
            && identity_sequence_eq(
                &self.parameter_type_identities,
                left_table,
                &other.parameter_type_identities,
                right_table,
            )
            && self.entry_claims.len() == other.entry_claims.len()
            && self
                .entry_claims
                .iter()
                .zip(&other.entry_claims)
                .all(|(left, right)| {
                    left.parameter_index == right.parameter_index
                        && left_table.text(left.carrier_identity)
                            == right_table.text(right.carrier_identity)
                        && left.domain == right.domain
                        && left.predicate_presence == right.predicate_presence
                        && left.effective_carry == right.effective_carry
                        && left.authority_flow == right.authority_flow
                })
            && self.has_result == other.has_result
            && left_table.text(self.result_type_identity)
                == right_table.text(other.result_type_identity)
            && self.result_claims == other.result_claims
            && self.domain_memberships == other.domain_memberships
            && self.service_reach == other.service_reach
            && self.synchronous_invocations == other.synchronous_invocations
            && self.may_suspend == other.may_suspend
            && self.may_block == other.may_block
            && self.admitted_same_stack_bytes == other.admitted_same_stack_bytes
            && self.terminates_guarantee == other.terminates_guarantee
            && self.termination_premises.len() == other.termination_premises.len()
            && self
                .termination_premises
                .iter()
                .zip(&other.termination_premises)
                .all(|(left, right)| left.eq_in(left_table, right, right_table))
    }
}

impl ServiceProgressPremise {
    pub fn eq_in(
        &self,
        left_table: &ProviderIdentityTable,
        other: &Self,
        right_table: &ProviderIdentityTable,
    ) -> bool {
        self.profile == other.profile
            && self.subject == other.subject
            && self.subject_projections == other.subject_projections
            && self.establishment_routes.len() == other.establishment_routes.len()
            && self
                .establishment_routes
                .iter()
                .zip(&other.establishment_routes)
                .all(|(left, right)| {
                    left.kind == right.kind
                        && left_table.text(left.requirement_identity)
                            == right_table.text(right.requirement_identity)
                })
    }
}

impl PartialEq for ServiceSurface {
    fn eq(&self, other: &Self) -> bool {
        self.trait_package_identity == other.trait_package_identity
            && self.receiver_applications.len() == other.receiver_applications.len()
            && self
                .receiver_applications
                .iter()
                .zip(&other.receiver_applications)
                .all(|(left, right)| left.eq_in(&self.identities, right, &other.identities))
            && self.methods.len() == other.methods.len()
            && self.identity_text(self.trait_name) == other.identity_text(other.trait_name)
            && self
                .methods
                .iter()
                .zip(&other.methods)
                .all(|(left, right)| left.eq_in(&self.identities, right, &other.identities))
    }
}

impl Eq for ServiceSurface {}

impl ServiceSurface {
    /// Resolve a role designated by the target within this exact inherited service surface.
    pub fn entry_requirement(&self, nominated: &str) -> Result<&ServiceMethod, String> {
        let semantic_vocabulary::RequirementName {
            owner,
            method: name,
        } = semantic_vocabulary::RequirementName::parse(nominated).ok_or_else(|| {
            format!("installed entry requirement `{nominated}` has no declaring owner")
        })?;
        let mut methods = self
            .methods
            .iter()
            .filter(|method| &*method.requirement_owner == owner && &*method.name == name);
        let (Some(method), None) = (methods.next(), methods.next()) else {
            return Err(format!(
                "selected entry schema does not declare exactly one `{nominated}` arrival"
            ));
        };
        Ok(method)
    }

    /// The exact declaring receivers of this method in the selected surface.
    pub fn declaring_receivers<'a>(
        &'a self,
        method: &'a ServiceMethod,
    ) -> impl Iterator<Item = &'a ServiceReceiverApplication> {
        let requirement = self.identity_text(method.requirement_identity);
        self.receiver_applications
            .iter()
            .filter(move |application| {
                self.identity_text(application.trait_name) == &*method.requirement_owner
                    && application.trait_package_identity
                        == method.requirement_owner_package_identity
                    && application
                        .requirement_identities
                        .iter()
                        .any(|identity| self.identity_text(*identity) == requirement)
            })
    }

    pub fn matches_receiving_application(
        &self,
        requirement: &str,
        receiving: Option<&str>,
    ) -> bool {
        if matches!(receiving, Some("")) {
            return false;
        }
        let Some(method) = self
            .methods
            .iter()
            .find(|method| self.identity_text(method.requirement_identity) == requirement)
        else {
            return false;
        };
        let mut views = self.declaring_receivers(method);
        match receiving {
            None => {
                let mut saw_any = false;
                for application in views {
                    saw_any = true;
                    if !application.argument_identities.is_empty()
                        || !application.lifetime_argument_identities.is_empty()
                    {
                        return false;
                    }
                }
                self.receiver_applications.is_empty() || saw_any
            }
            Some(receiving) => {
                views.any(|application| self.identity_text(application.application) == receiving)
            }
        }
    }

    pub fn selection_slot_identity(
        &self,
    ) -> (
        Option<semantic_vocabulary::PackageKeyIdentity>,
        &str,
        Option<&str>,
    ) {
        (
            self.trait_package_identity,
            self.identity_text(self.trait_name),
            self.root_application_identity(),
        )
    }

    pub fn root_application_identity(&self) -> Option<&str> {
        let root = self.receiver_applications.first()?;
        let identity = self.identity_text(root.application);
        (!identity.is_empty()).then_some(identity)
    }

    pub fn validate_receiver_applications(&self) -> Result<(), &'static str> {
        let Some(root) = self.receiver_applications.first() else {
            return Ok(());
        };
        if root.trait_package_identity != self.trait_package_identity
            || self.identity_text(root.trait_name) != self.identity_text(self.trait_name)
        {
            return Err("receiver roster root differs from its whole schema owner");
        }
        if root.requirement_identities.len() != self.methods.len() {
            return Err("receiver roster root omits or adds an original schema requirement");
        }
        // Above 8 methods or 8 receiver applications we switch from linear scans to
        // sorted/binary-search indices. For duplicates we record the earliest duplicate
        // index so the main validation loop preserves exact error precedence when a
        // later application also has an absent identity.
        let use_method_index = self.methods.len() > 8;
        if use_method_index {
            let root_requirements: std::borrow::Cow<'_, [ProviderIdentityId]> =
                if root.requirement_identities.is_sorted() {
                    std::borrow::Cow::Borrowed(root.requirement_identities.as_slice())
                } else {
                    let mut sorted = root.requirement_identities.clone();
                    sorted.sort_unstable();
                    std::borrow::Cow::Owned(sorted)
                };
            if self.methods.iter().any(|method| {
                root_requirements
                    .binary_search(&method.requirement_identity)
                    .is_err()
            }) {
                return Err("receiver roster root omits or adds an original schema requirement");
            }
        } else if self.methods.iter().any(|method| {
            !root
                .requirement_identities
                .contains(&method.requirement_identity)
        }) {
            return Err("receiver roster root omits or adds an original schema requirement");
        }
        let sorted_method_requirements = use_method_index.then(|| {
            let mut requirements: Vec<_> = self
                .methods
                .iter()
                .map(|method| method.requirement_identity)
                .collect();
            if !requirements.is_sorted() {
                requirements.sort_unstable();
            }
            requirements
        });
        let earliest_duplicate_application = if self.receiver_applications.len() > 8 {
            fn receiver_key(
                app: &ServiceReceiverApplication,
            ) -> (
                Option<semantic_vocabulary::PackageKeyIdentity>,
                ProviderIdentityId,
                &[ProviderIdentityId],
                &[ProviderIdentityId],
            ) {
                (
                    app.trait_package_identity,
                    app.trait_name,
                    app.argument_identities.as_slice(),
                    app.lifetime_argument_identities.as_slice(),
                )
            }
            if self
                .receiver_applications
                .windows(2)
                .all(|pair| receiver_key(&pair[0]) < receiver_key(&pair[1]))
            {
                Some(None)
            } else {
                let mut ordered: Vec<usize> = (0..self.receiver_applications.len()).collect();
                ordered.sort_unstable_by(|&left, &right| {
                    receiver_key(&self.receiver_applications[left])
                        .cmp(&receiver_key(&self.receiver_applications[right]))
                        .then_with(|| left.cmp(&right))
                });
                let mut earliest: Option<usize> = None;
                for pair in ordered.windows(2) {
                    if receiver_key(&self.receiver_applications[pair[0]])
                        == receiver_key(&self.receiver_applications[pair[1]])
                    {
                        let duplicate = pair[1];
                        earliest = Some(earliest.map_or(duplicate, |prev| prev.min(duplicate)));
                    }
                }
                Some(earliest)
            }
        } else {
            None
        };
        for (application_index, application) in self.receiver_applications.iter().enumerate() {
            if self.identity_text(application.trait_name).is_empty()
                || application
                    .argument_identities
                    .iter()
                    .chain(&application.lifetime_argument_identities)
                    .any(|identity| self.identity_text(*identity).is_empty())
            {
                return Err("receiver application has an absent or foreign identity");
            }
            if application.requirement_identities.iter().any(|identity| {
                self.identity_text(*identity).is_empty()
                    || match &sorted_method_requirements {
                        Some(requirements) => requirements.binary_search(identity).is_err(),
                        None => !self
                            .methods
                            .iter()
                            .any(|method| method.requirement_identity == *identity),
                    }
            }) {
                return Err("receiver application names a requirement outside its whole schema");
            }
            if application
                .requirement_identities
                .windows(2)
                .any(|pair| self.identity_text(pair[0]) >= self.identity_text(pair[1]))
            {
                return Err("receiver requirement roster is duplicated or not canonical");
            }
            let repeated = match earliest_duplicate_application {
                Some(earliest) => earliest == Some(application_index),
                None => self.receiver_applications[..application_index]
                    .iter()
                    .any(|previous| {
                        previous.trait_package_identity == application.trait_package_identity
                            && previous.trait_name == application.trait_name
                            && previous.argument_identities == application.argument_identities
                            && previous.lifetime_argument_identities
                                == application.lifetime_argument_identities
                    }),
            };
            if repeated {
                return Err("receiver application is repeated within one whole schema");
            }
        }
        Ok(())
    }

    pub fn identity_text(&self, identity: ProviderIdentityId) -> &str {
        self.identities.text(identity)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ServiceProgressPremise {
    pub profile: Box<str>,
    pub subject: ServiceProgressSubject,
    pub subject_projections: Vec<Box<str>>,
    pub establishment_routes: Vec<ServiceProgressEstablishmentRoute>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ServiceProgressEstablishmentRoute {
    pub kind: ServiceProgressEstablishmentRouteKind,
    pub requirement_identity: ProviderIdentityId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ServiceProgressEstablishmentRouteKind {
    CheckedRequirement,
    BoundaryRequirement,
}

impl ServiceProgressEstablishmentRouteKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CheckedRequirement => "checked_requirement",
            Self::BoundaryRequirement => "boundary_requirement",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ServiceProgressSubject {
    Parameter(usize),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ServiceEntryAuthorityFlow {
    Accepts,
}

impl ServiceEntryAuthorityFlow {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Accepts => "accepts",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ServiceEntryClaim {
    pub parameter_index: usize,
    pub carrier_identity: ProviderIdentityId,
    pub domain: Box<str>,
    pub predicate_presence: language_core::DomainPredicatePresence,
    pub effective_carry: language_core::CarryPolicy,
    pub authority_flow: ServiceEntryAuthorityFlow,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ServiceResultClaim {
    pub domain: Box<str>,
    pub effective_carry: language_core::CarryPolicy,
}

/// A semantic result selector, relative to the method's exact declared result
/// application. Field and case identities use the declaration's named or
/// numbered member identity. Implicit reference traversal adds no selector.
/// Rust's variant imports require an enum declaration. Import this concrete
/// type and qualify its variants, for example `ServiceMembershipProjection::Field`.
pub type ServiceMembershipProjection = semantic_vocabulary::StructuralPlaceSegment<true>;

/// The service contract writes fields, cases and fixed indices in this order.
fn service_member_tag(member: &ServiceMembershipProjection) -> u8 {
    match member {
        ServiceMembershipProjection::Field(_) => 1,
        ServiceMembershipProjection::Case(_) => 2,
        ServiceMembershipProjection::FixedIndex(_) => 3,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ServiceMembershipSubject {
    /// Zero-based position among runtime formals, before scalar/structural lane separation.
    Input(u32),
    NormalResult,
    /// Membership of this same formal after the call returns normally.
    NormalInput(u32),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ServiceDomainMembership {
    pub subject: ServiceMembershipSubject,
    pub path: Vec<ServiceMembershipProjection>,
    /// Complete canonical declaration/application identity, including indices.
    pub domain: Box<str>,
}

impl std::hash::Hash for ServiceDomainMembership {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        // The original result encoding starts with the Vec's path length.
        // No allocated non-zero-sized path can have usize::MAX entries.
        match self.subject {
            ServiceMembershipSubject::Input(parameter_index) => {
                state.write_usize(usize::MAX);
                state.write_u32(parameter_index);
            }
            ServiceMembershipSubject::NormalInput(parameter_index) => {
                state.write_usize(usize::MAX - 1);
                state.write_u32(parameter_index);
            }
            ServiceMembershipSubject::NormalResult => {}
        }
        std::hash::Hash::hash(&self.path, state);
        std::hash::Hash::hash(&self.domain, state);
    }
}

impl ServiceDomainMembership {
    /// Every service consumer checks the same public argument numbers and result presence.
    pub fn validate_entries(
        entries: &[Self],
        parameter_count: usize,
        has_result: bool,
    ) -> Result<(), &'static str> {
        let mut identity_or_order_invalid = false;
        let mut previous: Option<&Self> = None;
        for row in entries {
            if !row.has_subject(parameter_count, has_result) {
                return Err("domain membership names a subject outside the signature");
            }
            if !identity_or_order_invalid
                && (!row.has_exact_identity() || previous.is_some_and(|prev| prev >= row))
            {
                identity_or_order_invalid = true;
            }
            previous = Some(row);
        }
        if identity_or_order_invalid {
            return Err("domain memberships must name distinct, ordered projections and domains");
        }
        Ok(())
    }

    pub fn has_subject(&self, parameters: usize, has_result: bool) -> bool {
        match self.subject {
            ServiceMembershipSubject::Input(parameter_index)
            | ServiceMembershipSubject::NormalInput(parameter_index) => {
                (parameter_index as usize) < parameters
            }
            ServiceMembershipSubject::NormalResult => has_result,
        }
    }

    fn has_exact_identity(&self) -> bool {
        !self.domain.is_empty()
            && self.path.iter().all(|step| match step {
                ServiceMembershipProjection::Field(identity)
                | ServiceMembershipProjection::Case(identity) => !identity.is_empty(),
                ServiceMembershipProjection::FixedIndex(_) => true,
            })
    }
}

mod commitment;
pub use commitment::{ServiceContractSink, declared_type_signature};

#[cfg(test)]
mod segment_tests;

#[cfg(test)]
mod receiver_validation_tests {
    use super::*;

    fn build_large_surface(method_count: usize, app_count: usize) -> ServiceSurface {
        let mut identities = ProviderIdentityTable::default();
        let trait_name = identities.intern("BigService");
        let mut methods = Vec::with_capacity(method_count);
        let mut req_ids = Vec::with_capacity(method_count);
        for idx in 0..method_count {
            let req_name = format!("BigService::m_{idx:02}");
            let req_id = identities.intern(&req_name);
            req_ids.push(req_id);
            methods.push(ServiceMethod {
                name: format!("m_{idx:02}").into(),
                requirement_owner: "BigService".into(),
                requirement_identity: req_id,
                terminates_guarantee: true,
                ..ServiceMethod::default()
            });
        }
        let mut receiver_applications = Vec::with_capacity(app_count);
        for idx in 0..app_count {
            let app_id = identities.intern(&format!("BigService<T{idx:02}>"));
            let argument_ids = if idx == 0 {
                Vec::new()
            } else {
                vec![identities.intern(&format!("T{idx:02}"))]
            };
            receiver_applications.push(ServiceReceiverApplication {
                application: app_id,
                trait_name,
                trait_package_identity: None,
                argument_identities: argument_ids,
                lifetime_argument_identities: Vec::new(),
                requirement_identities: req_ids.clone(),
            });
        }
        ServiceSurface {
            trait_name,
            identities,
            trait_package_identity: None,
            receiver_applications,
            methods,
        }
    }

    #[test]
    fn indexed_receiver_validation_preserves_checks_and_error_precedence() {
        let surface = build_large_surface(12, 11);
        assert_eq!(surface.validate_receiver_applications(), Ok(()));
        assert!(surface.matches_receiving_application("BigService::m_00", Some("BigService<T05>")));
        assert!(!surface.matches_receiving_application("BigService::m_00", Some("")));
        assert!(!surface.matches_receiving_application("BigService::m_00", None));
        assert!(
            !surface.matches_receiving_application("BigService::missing", Some("BigService<T05>"))
        );

        // Duplicate application at index 4 must fire before an absent identity at index 9.
        let mut dup_before_bad = surface.clone();
        dup_before_bad.receiver_applications[4].argument_identities = dup_before_bad
            .receiver_applications[2]
            .argument_identities
            .clone();
        dup_before_bad.receiver_applications[9].trait_name = ProviderIdentityId::default();
        assert_eq!(
            dup_before_bad.validate_receiver_applications(),
            Err("receiver application is repeated within one whole schema")
        );

        // Foreign requirement in non-root application is rejected via indexed method lookup.
        let mut extra_req = surface.clone();
        let foreign = extra_req.identities.intern("BigService::zz_foreign");
        extra_req.receiver_applications[5]
            .requirement_identities
            .push(foreign);
        assert_eq!(
            extra_req.validate_receiver_applications(),
            Err("receiver application names a requirement outside its whole schema")
        );

        // Root missing one method requirement (replaced by duplicate) is rejected.
        let mut bad_root = surface;
        bad_root.receiver_applications[0].requirement_identities[1] =
            bad_root.receiver_applications[0].requirement_identities[0];
        assert_eq!(
            bad_root.validate_receiver_applications(),
            Err("receiver roster root omits or adds an original schema requirement")
        );
    }
}
