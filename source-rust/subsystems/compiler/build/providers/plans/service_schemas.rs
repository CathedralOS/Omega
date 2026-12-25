// Support module for `providers::plans`: pairs a target-neutral `ServiceSurface`
// declaration with target calling-plan applications (`ServiceSchema`,
// `ServiceCallingApplication`, `BoundaryCallingPlanCommitment`,
// `BoundaryCallingPlanPromise`) and computes domain-separated BLAKE3
// commitments (`ServiceSchemaDigest`). Requirement coordinates are stored as
// `ProviderIdentityId` handles into `declaration.identities`.

use crate::plans::digest_encoder::ProviderPlanDigestEncoder;
use crate::plans::{ProviderIdentityId, ProviderIdentityTable, ProviderPlanRow};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryCallingPlanCommitment([u8; 32]);

impl BoundaryCallingPlanCommitment {
    pub const fn from_digest(digest: [u8; 32]) -> Self {
        Self(digest)
    }

    pub const fn as_bytes(self) -> [u8; 32] {
        self.0
    }

    pub fn is_zero(self) -> bool {
        self.0 == [0; 32]
    }
}

// The promise an evaluated calling plan makes at the boundary: its convention
// placements and effective machine-state contract
// (`ValidatedBoundaryEntryPlan::contract_commitment_digest`). Unlike
// `BoundaryCallingPlanCommitment` it does not name the selecting owner or the
// policy that produced it, so it is what two owners must agree on to supply the
// same receiver application.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryCallingPlanPromise([u8; 32]);

impl BoundaryCallingPlanPromise {
    pub const fn from_digest(digest: [u8; 32]) -> Self {
        Self(digest)
    }

    pub const fn as_bytes(self) -> [u8; 32] {
        self.0
    }

    pub fn is_zero(self) -> bool {
        self.0 == [0; 32]
    }
}

pub use semantic_vocabulary::provider_identity::{ProviderPlanDigest, ServiceSchemaDigest};

pub use service_surface::ServiceEntryAuthorityFlow;
pub use service_surface::ServiceEntryClaim;
pub use service_surface::ServiceMethod;
pub use service_surface::ServiceProgressEstablishmentRoute;
pub use service_surface::ServiceProgressEstablishmentRouteKind;
pub use service_surface::ServiceProgressPremise;
pub use service_surface::ServiceProgressSubject;
pub use service_surface::ServiceReceiverApplication;
pub use service_surface::ServiceResultClaim;
pub use service_surface::ServiceSurface;

#[derive(Debug, Clone, Default)]
pub struct ServiceSchema {
    pub declaration: std::sync::Arc<ServiceSurface>, // Shared target-neutral contract; target calling attachments never mutate or clone it.
    pub calling_applications: Vec<ServiceCallingApplication>, // Unordered at rest; canonicalized by `(requirement, abi)` during digesting and equality.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ServiceCallingPlan {
    pub report_fingerprint: u64,                   // Nonzero.
    pub commitment: BoundaryCallingPlanCommitment, // Nonzero; owner- and policy-bound calling plan digest.
    pub promise: BoundaryCallingPlanPromise, // Nonzero; owner-independent boundary contract promise.
}

// Which part of the calling evidence two schemas must agree on. Supplying a
// demanded receiver needs the exact owner-bound application; detecting that two
// owners supply the same receiver compares only what the plan promises, so
// distinct policies that publish one promise still conflict.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CallingAgreement {
    ExactApplication,
    PlanPromise,
}

impl ServiceCallingPlan {
    fn agrees_with(&self, other: &Self, agreement: CallingAgreement) -> bool {
        match agreement {
            CallingAgreement::ExactApplication => self == other,
            CallingAgreement::PlanPromise => self.promise == other.promise,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ServiceCallingApplication {
    pub requirement: ProviderIdentityId,
    pub abi: semantic_vocabulary::CallingAbiIdentity,
    pub plan: ServiceCallingPlan,
}

impl ServiceSchema {
    pub fn from_declaration(declaration: std::sync::Arc<ServiceSurface>) -> Self {
        Self {
            declaration,
            calling_applications: Vec::new(),
        }
    }

    pub fn calling_application(
        &self,
        abi: &semantic_vocabulary::CallingAbiIdentity,
    ) -> Option<&ServiceCallingPlan> {
        self.calling_applications
            .iter()
            .find(|application| &application.abi == abi)
            .map(|application| &application.plan)
    }

    pub fn calling_for_requirement(
        &self,
        requirement: ProviderIdentityId,
    ) -> Vec<&ServiceCallingApplication> {
        let mut applications = Vec::new();
        self.calling_for_requirement_into(requirement, &mut applications);
        applications
    }

    pub(crate) fn calling_for_requirement_into<'a>(
        &'a self,
        requirement: ProviderIdentityId,
        out: &mut Vec<&'a ServiceCallingApplication>,
    ) {
        out.clear();
        if self.calling_applications.is_empty() {
            return;
        }
        out.extend(
            self.calling_applications
                .iter()
                .filter(|application| application.requirement == requirement),
        );
        if out.len() > 1 && !out.is_sorted_by(|left, right| left.abi <= right.abi) {
            out.sort_unstable_by(|left, right| left.abi.cmp(&right.abi));
        }
    }

    fn sorted_calling_applications(&self) -> Option<Vec<&ServiceCallingApplication>> {
        (self.calling_applications.len() > 8 && self.declaration.methods.len() > 1).then(|| {
            let mut indexed: Vec<&ServiceCallingApplication> =
                self.calling_applications.iter().collect();
            indexed.sort_unstable_by(|left, right| {
                left.requirement
                    .cmp(&right.requirement)
                    .then_with(|| left.abi.cmp(&right.abi))
            });
            indexed
        })
    }

    fn calling_slice_for_requirement<'a, 'b>(
        indexed: &'b [&'a ServiceCallingApplication],
        requirement: ProviderIdentityId,
    ) -> &'b [&'a ServiceCallingApplication] {
        let start = indexed.partition_point(|app| app.requirement < requirement);
        let len = indexed[start..].partition_point(|app| app.requirement == requirement);
        &indexed[start..start + len]
    }

    fn calling_slices_match(
        left: &[&ServiceCallingApplication],
        right: &[&ServiceCallingApplication],
        agreement: CallingAgreement,
    ) -> bool {
        left.len() == right.len()
            && left.iter().zip(right.iter()).all(|(left, right)| {
                left.abi == right.abi && left.plan.agrees_with(&right.plan, agreement)
            })
    }

    fn calling_matches_with_scratch<'a>(
        &'a self,
        requirement: ProviderIdentityId,
        other: &'a Self,
        other_requirement: ProviderIdentityId,
        agreement: CallingAgreement,
        left_buffer: &mut Vec<&'a ServiceCallingApplication>,
        right_buffer: &mut Vec<&'a ServiceCallingApplication>,
    ) -> bool {
        if self.calling_applications.is_empty() && other.calling_applications.is_empty() {
            return true;
        }
        self.calling_for_requirement_into(requirement, left_buffer);
        other.calling_for_requirement_into(other_requirement, right_buffer);
        Self::calling_slices_match(left_buffer, right_buffer, agreement)
    }

    pub fn identity_text(&self, identity: ProviderIdentityId) -> &str {
        self.declaration.identity_text(identity)
    }

    pub fn root_application_identity(&self) -> Option<&str> {
        self.declaration.root_application_identity()
    }

    pub fn selection_slot_identity(
        &self,
    ) -> (
        Option<semantic_vocabulary::PackageKeyIdentity>,
        &str,
        Option<&str>,
    ) {
        self.declaration.selection_slot_identity()
    }

    pub(crate) fn validate_receiver_applications(&self) -> Result<(), &'static str> {
        self.declaration.validate_receiver_applications()?;
        self.validate_calling_applications()
    }

    pub fn validate_calling_applications(&self) -> Result<(), &'static str> {
        let sorted_method_requirements = (self.calling_applications.len() > 8
            && self.declaration.methods.len() > 8)
            .then(|| {
                let mut reqs: Vec<_> = self
                    .declaration
                    .methods
                    .iter()
                    .map(|method| method.requirement_identity)
                    .collect();
                if !reqs.is_sorted() {
                    reqs.sort_unstable();
                }
                reqs
            });
        let earliest_duplicate_abi = if self.calling_applications.len() > 8 {
            let mut ordered: Vec<usize> = (0..self.calling_applications.len()).collect();
            ordered.sort_unstable_by(|&left, &right| {
                self.calling_applications[left]
                    .abi
                    .cmp(&self.calling_applications[right].abi)
                    .then_with(|| left.cmp(&right))
            });
            let mut earliest: Option<usize> = None;
            for pair in ordered.windows(2) {
                if self.calling_applications[pair[0]].abi == self.calling_applications[pair[1]].abi
                {
                    let duplicate = pair[1];
                    earliest = Some(earliest.map_or(duplicate, |prev| prev.min(duplicate)));
                }
            }
            Some(earliest)
        } else {
            None
        };
        for (position, application) in self.calling_applications.iter().enumerate() {
            let has_method = match &sorted_method_requirements {
                Some(reqs) => reqs.binary_search(&application.requirement).is_ok(),
                None => self
                    .declaration
                    .methods
                    .iter()
                    .any(|method| method.requirement_identity == application.requirement),
            };
            let duplicate_abi = match earliest_duplicate_abi {
                Some(earliest) => earliest == Some(position),
                None => self.calling_applications[..position]
                    .iter()
                    .any(|previous| previous.abi == application.abi),
            };
            if !application.requirement.is_valid() || !has_method || duplicate_abi {
                return Err(
                    "internal compiler error: calling evidence has a foreign or duplicate requirement ID",
                );
            }
            application.abi.validate()?;
            let abi_base = application
                .abi
                .requirement_identity
                .rsplit_once('#')
                .filter(|(_, suffix)| {
                    !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
                })
                .map_or(
                    application.abi.requirement_identity.as_ref(),
                    |(base, _)| base,
                );
            if abi_base != self.identity_text(application.requirement) {
                return Err(
                    "internal compiler error: calling evidence ABI key does not match its requirement ID",
                );
            }
            if application.plan.report_fingerprint == 0
                || application.plan.commitment.is_zero()
                || application.plan.promise.is_zero()
            {
                return Err("calling evidence has an empty fingerprint, commitment or promise");
            }
        }
        Ok(())
    }

    pub fn identity_digest(&self) -> ServiceSchemaDigest {
        let mut encoder = ProviderPlanDigestEncoder::for_service_schema();
        if let Some(indexed) = self.sorted_calling_applications() {
            self.declaration
                .encode_contract(&mut encoder, |method, encoder| {
                    let apps =
                        Self::calling_slice_for_requirement(&indexed, method.requirement_identity);
                    encoder.calling_applications(apps);
                });
        } else {
            let mut calling_buf = Vec::new();
            self.declaration
                .encode_contract(&mut encoder, |method, encoder| {
                    self.calling_for_requirement_into(
                        method.requirement_identity,
                        &mut calling_buf,
                    );
                    encoder.calling_applications(&calling_buf);
                });
        }
        ServiceSchemaDigest::from_digest(encoder.finish())
    }

    pub fn declaration_identity_digest(&self) -> ServiceSchemaDigest {
        ServiceSchemaDigest::from_digest(self.declaration.declaration_commitment())
    }
}

impl PartialEq for ServiceSchema {
    fn eq(&self, other: &Self) -> bool {
        if self.calling_applications.len() != other.calling_applications.len()
            || self.declaration != other.declaration
        {
            return false;
        }
        if self.calling_applications.is_empty() {
            return true;
        }
        if let (Some(left_indexed), Some(right_indexed)) = (
            self.sorted_calling_applications(),
            other.sorted_calling_applications(),
        ) {
            return self
                .declaration
                .methods
                .iter()
                .zip(&other.declaration.methods)
                .all(|(left, right)| {
                    let left_apps = Self::calling_slice_for_requirement(
                        &left_indexed,
                        left.requirement_identity,
                    );
                    let right_apps = Self::calling_slice_for_requirement(
                        &right_indexed,
                        right.requirement_identity,
                    );
                    Self::calling_slices_match(
                        left_apps,
                        right_apps,
                        CallingAgreement::ExactApplication,
                    )
                });
        }
        let mut left_buffer = Vec::new();
        let mut right_buffer = Vec::new();
        self.declaration
            .methods
            .iter()
            .zip(&other.declaration.methods)
            .all(|(left, right)| {
                self.calling_matches_with_scratch(
                    left.requirement_identity,
                    other,
                    right.requirement_identity,
                    CallingAgreement::ExactApplication,
                    &mut left_buffer,
                    &mut right_buffer,
                )
            })
    }
}
impl Eq for ServiceSchema {}

impl ServiceSchema {
    #[cfg(test)]
    pub fn supplies_receiver_schema(&self, demanded: &Self) -> bool {
        self.receiver_application_index(demanded).is_some()
    }

    pub fn receiver_application_index(&self, demanded: &Self) -> Option<usize> {
        let root = demanded.declaration.receiver_applications.first()?;
        let mut left_buffer = Vec::new();
        let mut right_buffer = Vec::new();
        self.declaration
            .receiver_applications
            .iter()
            .position(|application| {
                self.receiver_contract_matches(
                    application,
                    demanded,
                    root,
                    CallingAgreement::ExactApplication,
                    &mut left_buffer,
                    &mut right_buffer,
                )
            })
    }

    // Two selected owners conflict when any receiver they supply agrees on the
    // declaration and on every calling plan's promise. The owner-bound
    // commitment names the selecting owner and its policy, so comparing it here
    // would let two policies that publish the same plan escape the conflict.
    pub fn shares_receiver_application(&self, other: &Self) -> bool {
        let mut left_buffer = Vec::new();
        let mut right_buffer = Vec::new();
        self.declaration.receiver_applications.iter().any(|left| {
            other.declaration.receiver_applications.iter().any(|right| {
                self.receiver_contract_matches(
                    left,
                    other,
                    right,
                    CallingAgreement::PlanPromise,
                    &mut left_buffer,
                    &mut right_buffer,
                )
            })
        })
    }

    fn receiver_contract_matches<'a>(
        &'a self,
        application: &ServiceReceiverApplication,
        other: &'a Self,
        other_application: &ServiceReceiverApplication,
        agreement: CallingAgreement,
        left_buffer: &mut Vec<&'a ServiceCallingApplication>,
        right_buffer: &mut Vec<&'a ServiceCallingApplication>,
    ) -> bool {
        if !application.eq_in(
            &self.declaration.identities,
            other_application,
            &other.declaration.identities,
        ) {
            return false;
        }
        let use_method_indices = application.requirement_identities.len() > 8
            && (self.declaration.methods.len() > 8 || other.declaration.methods.len() > 8);
        let self_methods_by_id = use_method_indices.then(|| {
            let mut indexed: Vec<(ProviderIdentityId, &ServiceMethod)> = self
                .declaration
                .methods
                .iter()
                .map(|method| (method.requirement_identity, method))
                .collect();
            if !indexed.is_sorted_by_key(|(id, _)| *id) {
                indexed.sort_unstable_by_key(|(id, _)| *id);
            }
            indexed
        });
        let other_methods_by_text = use_method_indices.then(|| {
            let mut indexed: Vec<(&str, &ServiceMethod)> = other
                .declaration
                .methods
                .iter()
                .map(|method| (other.identity_text(method.requirement_identity), method))
                .collect();
            if !indexed.is_sorted_by_key(|(text, _)| *text) {
                indexed.sort_unstable_by_key(|(text, _)| *text);
            }
            indexed
        });
        let left_calling_index = if use_method_indices {
            self.sorted_calling_applications()
        } else {
            None
        };
        let right_calling_index = if use_method_indices {
            other.sorted_calling_applications()
        } else {
            None
        };
        application.requirement_identities.iter().all(|identity| {
            let Some(method) = (match &self_methods_by_id {
                Some(indexed) => {
                    let start = indexed.partition_point(|(id, _)| *id < *identity);
                    indexed
                        .get(start)
                        .filter(|(id, _)| *id == *identity)
                        .map(|(_, method)| *method)
                }
                None => self
                    .declaration
                    .methods
                    .iter()
                    .find(|method| method.requirement_identity == *identity),
            }) else {
                return false;
            };
            let mut matches_other = |other_method: &ServiceMethod| {
                if !method.eq_in(
                    &self.declaration.identities,
                    other_method,
                    &other.declaration.identities,
                ) {
                    return false;
                }
                if let (Some(left_idx), Some(right_idx)) =
                    (&left_calling_index, &right_calling_index)
                {
                    let left_apps =
                        Self::calling_slice_for_requirement(left_idx, method.requirement_identity);
                    let right_apps = Self::calling_slice_for_requirement(
                        right_idx,
                        other_method.requirement_identity,
                    );
                    Self::calling_slices_match(left_apps, right_apps, agreement)
                } else {
                    self.calling_matches_with_scratch(
                        method.requirement_identity,
                        other,
                        other_method.requirement_identity,
                        agreement,
                        left_buffer,
                        right_buffer,
                    )
                }
            };
            match &other_methods_by_text {
                Some(indexed) => {
                    let req_text = self.identity_text(method.requirement_identity);
                    let start = indexed.partition_point(|(text, _)| *text < req_text);
                    indexed[start..]
                        .iter()
                        .take_while(|(text, _)| *text == req_text)
                        .any(|(_, other_method)| matches_other(other_method))
                }
                None => other.declaration.methods.iter().any(matches_other),
            }
        })
    }

    pub fn row_binds_method(
        &self,
        row: &ProviderPlanRow,
        method: &ServiceMethod,
        row_identities: &ProviderIdentityTable,
    ) -> bool {
        row.declared_requirement_identity.is_valid()
            && *row.method == *method.name
            && self
                .declaration
                .identities
                .id_at(row_identities.text(row.declared_requirement_identity))
                == Some(method.requirement_identity)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn published_service_contracts_retain_type_signatures_and_target_calling_suffixes() {
        let mut schema = schema("Child", 1, false);
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]);
        let declaration = std::sync::Arc::make_mut(&mut schema.declaration);
        declaration.trait_package_identity = package;
        let after = declaration.identities.intern("Parent::after()");
        let result = declaration.identities.intern("Never");
        let enter = &mut declaration.methods[0];
        let enter_identity = enter.requirement_identity;
        enter.requirement_owner_package_identity = package;
        enter.entry_claims.push(ServiceEntryClaim {
            parameter_index: 0,
            carrier_identity: enter.parameter_type_identities[0],
            domain: "Permitted".into(),
            predicate_presence: language_core::DomainPredicatePresence::Present,
            effective_carry: language_core::CarryPolicy::PERMISSIVE,
            authority_flow: ServiceEntryAuthorityFlow::Accepts,
        });
        enter.completion = semantic_vocabulary::BoundaryCompletion::External(
            semantic_vocabulary::ExternalCompletionKind::ProcessExit,
        );
        enter.has_result = true;
        enter.result_type_identity = result;
        enter.result_claims.push(ServiceResultClaim {
            domain: "Returned".into(),
            effective_carry: language_core::CarryPolicy::STRICT,
        });
        enter.service_reach.push("Svc".into());
        enter
            .synchronous_invocations
            .push(service_surface::ServiceSynchronousInvocation::Service(
                "before_return".into(),
            ));
        enter.may_suspend = true;
        enter.terminates_guarantee = true;
        enter.declared_type_signature = [31; 32];
        enter.termination_premises.push(ServiceProgressPremise {
            profile: "finite".into(),
            subject: ServiceProgressSubject::Parameter(0),
            subject_projections: vec!["length".into()],
            establishment_routes: vec![ServiceProgressEstablishmentRoute {
                kind: ServiceProgressEstablishmentRouteKind::BoundaryRequirement,
                requirement_identity: enter_identity,
            }],
        });
        declaration.methods.push(ServiceMethod {
            name: "after".into(),
            requirement_owner: "Parent".into(),
            requirement_owner_package_identity: package,
            requirement_identity: after,
            declared_type_signature: [32; 32],
            ..Default::default()
        });
        for receiver in &mut declaration.receiver_applications {
            receiver.application = receiver.trait_name;
            receiver.trait_package_identity = package;
            receiver.requirement_identities.push(after);
            receiver.requirement_identities.rotate_right(1);
        }
        schema.calling_applications.push(ServiceCallingApplication {
            requirement: after,
            abi: semantic_vocabulary::CallingAbiIdentity {
                requirement_identity: "Parent::after()".into(),
                declaring_application: "Parent".into(),
                operands: vec![semantic_vocabulary::CallingStaticOperand {
                    ordinal: 0,
                    kind: semantic_vocabulary::CallingOperandKind::Type,
                    identity: "u8".into(),
                }],
            },
            plan: ServiceCallingPlan {
                report_fingerprint: 2,
                commitment: BoundaryCallingPlanCommitment::from_digest([2; 32]),
                promise: BoundaryCallingPlanPromise::from_digest([2; 32]),
            },
        });
        let hexadecimal = |bytes: [u8; 32]| {
            use std::fmt::Write;
            let mut text = String::with_capacity(64);
            for byte in bytes {
                write!(&mut text, "{byte:02x}").unwrap();
            }
            text
        };
        let mut bytes = Vec::new();
        schema.declaration.encode_contract(&mut bytes, |_, output| {
            output.extend_from_slice(&0u64.to_le_bytes())
        });
        let trailer = [vec![32; 32], vec![31; 32]].concat();
        assert_eq!(bytes.len(), 916);
        assert!(bytes.ends_with(&trailer));
        let mut digest = wire::crypto::blake3::Hasher::new();
        digest.update(b"omega.service-schema.blake3.v9\0");
        digest.update(&bytes);
        let declaration_digest = hexadecimal(digest.finalize().into());
        assert_eq!(
            hexadecimal(*schema.declaration_identity_digest().as_bytes()),
            declaration_digest
        );
        let mut encoded = super::ProviderPlanDigestEncoder::for_service_schema_preimage();
        schema
            .declaration
            .encode_contract(&mut encoded, |method, output| {
                output.calling_applications(
                    &schema.calling_for_requirement(method.requirement_identity),
                );
            });
        let preimage = encoded.finish_preimage();
        assert!(preimage.starts_with(b"omega.service-schema.blake3.v10\0"));
        assert_eq!(
            &preimage[preimage.len() - trailer.len()..],
            trailer.as_slice()
        );
        assert_eq!(
            hexadecimal(*schema.identity_digest().as_bytes()),
            hexadecimal(wire::crypto::blake3::hash(&preimage).into())
        );
    }

    #[test]
    fn distinct_phantom_applications_share_a_requirement_without_collapsing() {
        let mut schema = schema("Parent", 1, false);
        let first = schema.calling_applications[0].clone();
        let mut second = first.clone();
        second
            .abi
            .operands
            .push(semantic_vocabulary::CallingStaticOperand {
                ordinal: 0,
                kind: semantic_vocabulary::CallingOperandKind::Type,
                identity: "u64".into(),
            });
        schema.calling_applications.push(second.clone());
        schema.validate_calling_applications().unwrap();
        assert_eq!(schema.calling_application(&first.abi), Some(&first.plan));
        assert_eq!(schema.calling_application(&second.abi), Some(&second.plan));
        let digest = schema.identity_digest();
        schema.calling_applications.reverse();
        assert_eq!(digest, schema.identity_digest());
        let mut changed = schema.clone();
        changed.calling_applications[0].abi.operands[0].identity = "u32".into();
        assert_ne!(digest, changed.identity_digest());
        assert_ne!(schema, changed);
        schema.calling_applications.push(first);
        assert!(schema.validate_calling_applications().is_err());
    }

    fn schema(root: &str, calling: u8, shift_identity_slots: bool) -> ServiceSchema {
        let mut identities = ProviderIdentityTable::default();
        if shift_identity_slots {
            identities.intern("unrelated mint order");
        }
        let root = identities.intern(root);
        let parent = identities.intern("Parent");
        let requirement = identities.intern("Parent::enter(u64)");
        let parameter = identities.intern("u64");
        let receiver = |name| ServiceReceiverApplication {
            application: Default::default(),
            trait_name: name,
            trait_package_identity: None,
            argument_identities: vec![],
            lifetime_argument_identities: vec![],
            requirement_identities: vec![requirement],
        };
        let declaration = std::sync::Arc::new(ServiceSurface {
            trait_name: root,
            identities,
            trait_package_identity: None,
            receiver_applications: vec![receiver(root), receiver(parent)],
            methods: vec![ServiceMethod {
                name: "enter".into(),
                requirement_owner: "Parent".into(),
                requirement_identity: requirement,
                parameter_count: 1,
                parameter_type_identities: vec![parameter],
                ..Default::default()
            }],
        });
        ServiceSchema {
            declaration,
            calling_applications: vec![ServiceCallingApplication {
                requirement,
                abi: semantic_vocabulary::CallingAbiIdentity {
                    requirement_identity: "Parent::enter(u64)".into(),
                    declaring_application: "Parent".into(),
                    operands: vec![],
                },
                plan: ServiceCallingPlan {
                    report_fingerprint: u64::from(calling),
                    commitment: BoundaryCallingPlanCommitment::from_digest([calling; 32]),
                    promise: BoundaryCallingPlanPromise::from_digest([calling; 32]),
                },
            }],
        }
    }

    #[test]
    fn inherited_views_require_their_complete_effective_calling_contract() {
        let first = schema("FirstRoot", 1, false);
        let second = schema("SecondRoot", 2, false);
        assert!(!first.shares_receiver_application(&second));
        assert!(!second.shares_receiver_application(&first));
        let demanded = schema("Parent", 1, true);
        assert_eq!(first.receiver_application_index(&demanded), Some(1));
        assert!(!second.supplies_receiver_schema(&demanded));
    }

    #[test]
    fn equal_shared_parent_contract_still_competes_across_choosing_owners() {
        let first = schema("FirstRoot", 1, false);
        let second = schema("SecondRoot", 1, true);
        assert!(first.shares_receiver_application(&second));
        assert!(second.shares_receiver_application(&first));
    }

    // Two policies that publish one plan promise still commit to different
    // owner-bound applications; the promise alone decides the conflict, while
    // supplying a demanded receiver still needs the exact application.
    #[test]
    fn same_plan_promise_from_different_policies_still_competes() {
        let first = schema("FirstRoot", 1, false);
        let mut second = schema("SecondRoot", 1, true);
        second.calling_applications[0].plan.commitment =
            BoundaryCallingPlanCommitment::from_digest([2; 32]);
        second.calling_applications[0].plan.report_fingerprint = 2;
        assert!(first.shares_receiver_application(&second));
        assert!(second.shares_receiver_application(&first));
        let mut demanded = schema("Parent", 1, true);
        demanded.calling_applications[0].plan = second.calling_applications[0].plan;
        assert!(!first.supplies_receiver_schema(&demanded));
        assert!(second.supplies_receiver_schema(&demanded));
    }

    #[test]
    fn compact_calling_coordinate_cannot_replace_its_exact_commitment() {
        let first = schema("FirstRoot", 1, false);
        let mut changed = schema("Parent", 1, true);
        changed.calling_applications[0].plan.commitment =
            BoundaryCallingPlanCommitment::from_digest([2; 32]);
        assert!(!first.supplies_receiver_schema(&changed));
    }

    #[test]
    fn incomplete_or_weakened_method_roster_cannot_supply_a_receiver() {
        let first = schema("FirstRoot", 1, false);
        let mut changed = schema("Parent", 1, true);
        let declaration = std::sync::Arc::make_mut(&mut changed.declaration);
        declaration.methods[0].parameter_type_identities[0] =
            declaration.identities.intern("address");
        assert!(!first.supplies_receiver_schema(&changed));
        std::sync::Arc::make_mut(&mut changed.declaration)
            .methods
            .clear();
        assert!(!first.supplies_receiver_schema(&changed));
    }

    #[test]
    fn target_attachments_do_not_copy_or_change_the_neutral_declaration() {
        let first = schema("Root", 1, false);
        let mut second = first.clone();
        second.calling_applications[0].plan.commitment =
            BoundaryCallingPlanCommitment::from_digest([2; 32]);
        assert!(std::sync::Arc::ptr_eq(
            &first.declaration,
            &second.declaration
        ));
        assert_ne!(first.identity_digest(), second.identity_digest());
        assert_eq!(
            first.declaration_identity_digest(),
            second.declaration_identity_digest()
        );
        let unselected = ServiceSchema::from_declaration(first.declaration.clone());
        assert_eq!(
            first.declaration_identity_digest(),
            unselected.declaration_identity_digest()
        );
    }

    #[test]
    fn attachment_roster_refuses_duplicate_and_foreign_coordinates() {
        let first = schema("Root", 1, false);
        assert!(first.validate_calling_applications().is_ok());
        let mut duplicate = first.clone();
        duplicate
            .calling_applications
            .push(duplicate.calling_applications[0].clone());
        assert!(duplicate.validate_calling_applications().is_err());
        let mut foreign = first;
        foreign.calling_applications[0].requirement = ProviderIdentityId::from_index(u32::MAX);
        assert!(foreign.validate_calling_applications().is_err());
    }

    #[test]
    fn large_schema_indexed_validation_digest_eq_and_receiver_matching_agree() {
        let build_large = |promise_byte: u8, reverse_apps: bool| {
            let mut identities = ProviderIdentityTable::default();
            let trait_name = identities.intern("LargeTrait");
            let app_name = identities.intern("LargeTrait");
            let mut methods = Vec::new();
            let mut req_ids = Vec::new();
            let mut calling_applications = Vec::new();
            for idx in 0..12u32 {
                let req_str = format!("LargeTrait::op_{idx:02}");
                let req_id = identities.intern(&req_str);
                req_ids.push(req_id);
                methods.push(ServiceMethod {
                    name: format!("op_{idx:02}").into(),
                    requirement_owner: "LargeTrait".into(),
                    requirement_identity: req_id,
                    terminates_guarantee: true,
                    ..ServiceMethod::default()
                });
                calling_applications.push(ServiceCallingApplication {
                    requirement: req_id,
                    abi: semantic_vocabulary::CallingAbiIdentity {
                        requirement_identity: req_str.into(),
                        declaring_application: "LargeTrait".into(),
                        operands: Vec::new(),
                    },
                    plan: ServiceCallingPlan {
                        report_fingerprint: u64::from(idx) + 1,
                        commitment: BoundaryCallingPlanCommitment::from_digest([idx as u8 + 1; 32]),
                        promise: BoundaryCallingPlanPromise::from_digest([promise_byte; 32]),
                    },
                });
            }
            if reverse_apps {
                calling_applications.reverse();
            }
            ServiceSchema {
                declaration: std::sync::Arc::new(ServiceSurface {
                    trait_name,
                    identities,
                    trait_package_identity: None,
                    receiver_applications: vec![ServiceReceiverApplication {
                        application: app_name,
                        trait_name,
                        trait_package_identity: None,
                        argument_identities: Vec::new(),
                        lifetime_argument_identities: Vec::new(),
                        requirement_identities: req_ids,
                    }],
                    methods,
                }),
                calling_applications,
            }
        };

        let left = build_large(7, false);
        let reversed = build_large(7, true);
        let different = build_large(9, false);
        assert_eq!(left.validate_calling_applications(), Ok(()));
        assert_eq!(reversed.validate_calling_applications(), Ok(()));
        assert_eq!(left, reversed);
        assert_eq!(left.identity_digest(), reversed.identity_digest());
        assert!(left.shares_receiver_application(&reversed));
        assert!(left.supplies_receiver_schema(&reversed));
        assert_ne!(left, different);
        assert!(!left.shares_receiver_application(&different));

        // Duplicate ABI at index 3 fires even when a later entry at index 9 has an empty commitment.
        let mut dup_before_empty = left.clone();
        dup_before_empty.calling_applications[3] = dup_before_empty.calling_applications[1].clone();
        dup_before_empty.calling_applications[9].plan.commitment =
            BoundaryCallingPlanCommitment::from_digest([0; 32]);
        assert_eq!(
            dup_before_empty.validate_calling_applications(),
            Err(
                "internal compiler error: calling evidence has a foreign or duplicate requirement ID"
            )
        );
    }
}
