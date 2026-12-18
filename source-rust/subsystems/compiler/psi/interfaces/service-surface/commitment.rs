// Canonical v9 byte encoding and BLAKE3 commitment hashing for target-neutral service contracts.

use super::*;
use ::wire::digest_encoder::DomainDigestEncoder;

/// A destination for the stable, target-neutral bytes of a service contract.
/// Hashing and retained byte controls share the field encoding, not storage.
pub trait ServiceContractSink {
    fn service_contract_bytes(&mut self, bytes: &[u8]);
}

impl ServiceContractSink for DomainDigestEncoder {
    fn service_contract_bytes(&mut self, bytes: &[u8]) {
        self.raw(bytes);
    }
}
impl ServiceContractSink for Vec<u8> {
    fn service_contract_bytes(&mut self, bytes: &[u8]) {
        self.extend_from_slice(bytes);
    }
}

// @Volatile: Domain tag `omega.service-declared-types.v1\0` is coupled to the
// length-prefixed parameter/result encoding below.
/// Bind the ordered, canonical declaration types without interpreting their
/// spelling. The producer and receiver resolve their own identity tables first.
pub fn declared_type_signature<Parameter: AsRef<str>>(
    parameters: impl ExactSizeIterator<Item = Parameter>,
    result: &str,
) -> Result<[u8; 32], &'static str> {
    if result.is_empty() {
        return Err("declared result type has no exact identity");
    }
    let mut digest = DomainDigestEncoder::new(b"omega.service-declared-types.v1\0");
    digest.len(parameters.len());
    for parameter in parameters {
        let parameter = parameter.as_ref();
        if parameter.is_empty() {
            return Err("declared parameter type has no exact identity");
        }
        digest.len(parameter.len());
        digest.raw(parameter.as_bytes());
    }
    digest.len(result.len());
    digest.raw(result.as_bytes());
    Ok(digest.finish())
}

impl ServiceSurface {
    // @Volatile: Domain tag `omega.service-schema.blake3.v9\0` is coupled to the exact
    // field order, sort keys, and byte tags written by `encode_contract` and `ContractEncoder`.
    pub fn declaration_commitment(&self) -> [u8; 32] {
        let mut digest = DomainDigestEncoder::new(b"omega.service-schema.blake3.v9\0");
        self.encode_contract(&mut digest, |_, output| output.len(0));
        digest.finish()
    }

    /// Write the declaration in v9 order. The caller writes its method suffix
    /// at the exact boundary between that method's contract and the next one.
    /// Target-neutral declarations write an empty calling-application count.
    pub fn encode_contract<Output: ServiceContractSink>(
        &self,
        output: &mut Output,
        mut method_suffix: impl FnMut(&ServiceMethod, &mut Output),
    ) {
        let mut encoder = ContractEncoder { output };
        encoder.string(self.identity_text(self.trait_name));
        encoder.package_identity(self.trait_package_identity);
        encoder.len(self.receiver_applications.len());
        for application in &self.receiver_applications {
            encoder.string(self.identity_text(application.application));
            encoder.string(self.identity_text(application.trait_name));
            encoder.package_identity(application.trait_package_identity);
            for identities in [
                &application.argument_identities,
                &application.lifetime_argument_identities,
                &application.requirement_identities,
            ] {
                encoder.len(identities.len());
                for identity in identities {
                    encoder.string(self.identity_text(*identity));
                }
            }
        }
        encoder.len(self.methods.len());
        let compare_methods = |left: &ServiceMethod, right: &ServiceMethod| {
            left.name.cmp(&right.name).then_with(|| {
                self.identity_text(left.requirement_identity)
                    .cmp(self.identity_text(right.requirement_identity))
            })
        };
        // :SortedFastPath — Check whether the slice is already in canonical order so
        // pre-sorted surfaces stream without allocating a temporary sorted pointer Vec.
        if self
            .methods
            .is_sorted_by(|left, right| compare_methods(left, right) != std::cmp::Ordering::Greater)
        {
            for method in &self.methods {
                encoder.service_method(method, &self.identities);
                method_suffix(method, encoder.output);
            }
            for method in &self.methods {
                encoder
                    .output
                    .service_contract_bytes(&method.declared_type_signature);
            }
        } else {
            let mut methods = self.methods.iter().collect::<Vec<_>>();
            methods.sort_by(|left, right| compare_methods(left, right));
            for method in &methods {
                encoder.service_method(method, &self.identities);
                method_suffix(method, encoder.output);
            }
            // The trailer pairs each declaration's canonical type signature
            // with the same sorted method roster as the preceding contract.
            for method in methods {
                encoder
                    .output
                    .service_contract_bytes(&method.declared_type_signature);
            }
        }
    }
}

struct ContractEncoder<'a, Output> {
    output: &'a mut Output,
}

impl<Output: ServiceContractSink> ContractEncoder<'_, Output> {
    fn byte(&mut self, value: u8) {
        self.output.service_contract_bytes(&[value]);
    }
    fn bool(&mut self, value: bool) {
        self.byte(u8::from(value));
    }
    fn len(&mut self, value: usize) {
        self.output
            .service_contract_bytes(&(value as u64).to_le_bytes());
    }
    fn string(&mut self, value: &str) {
        self.len(value.len());
        self.output.service_contract_bytes(value.as_bytes());
    }
    fn strings(&mut self, values: &[String]) {
        self.len(values.len());
        for value in values {
            self.string(value);
        }
    }
    fn package_identity(&mut self, identity: Option<semantic_vocabulary::PackageKeyIdentity>) {
        match identity {
            Some(identity) => {
                self.byte(1);
                self.output.service_contract_bytes(&identity.digest());
            }
            None => self.byte(0),
        }
    }
    fn carry_policy(&mut self, policy: language_core::CarryPolicy) {
        self.byte(match policy.suspension {
            language_core::CarrySuspension::Forbidden => 0,
            language_core::CarrySuspension::Allowed => 1,
        });
        self.byte(match policy.cpu {
            language_core::CarryCpu::Origin => 0,
            language_core::CarryCpu::Any => 1,
        });
        self.byte(match policy.host_thread {
            language_core::CarryHostThread::Origin => 0,
            language_core::CarryHostThread::Any => 1,
        });
        self.byte(match policy.address {
            language_core::CarryAddress::Stable => 0,
            language_core::CarryAddress::Movable => 1,
        });
    }

    fn service_method(&mut self, method: &ServiceMethod, identities: &ProviderIdentityTable) {
        self.string(&method.name);
        self.string(&method.requirement_owner);
        self.package_identity(method.requirement_owner_package_identity);
        self.string(identities.text(method.requirement_identity));
        self.len(method.parameter_count);
        for identity in &method.parameter_type_identities {
            self.string(identities.text(*identity));
        }

        self.len(method.entry_claims.len());
        let compare_entry_claims = |left: &ServiceEntryClaim, right: &ServiceEntryClaim| {
            left.parameter_index
                .cmp(&right.parameter_index)
                .then_with(|| {
                    identities
                        .text(left.carrier_identity)
                        .cmp(identities.text(right.carrier_identity))
                })
                .then_with(|| left.domain.cmp(&right.domain))
        };
        // :SortedFastPath
        if method.entry_claims.is_sorted_by(|left, right| {
            compare_entry_claims(left, right) != std::cmp::Ordering::Greater
        }) {
            for claim in &method.entry_claims {
                self.entry_claim(claim, identities);
            }
        } else {
            let mut entry_claims = method.entry_claims.iter().collect::<Vec<_>>();
            entry_claims.sort_by(|left, right| compare_entry_claims(left, right));
            for claim in entry_claims {
                self.entry_claim(claim, identities);
            }
        }

        self.byte(match method.completion {
            semantic_vocabulary::BoundaryCompletion::NormalReturn => 0,
            semantic_vocabulary::BoundaryCompletion::External(
                semantic_vocabulary::ExternalCompletionKind::ProcessExit,
            ) => 1,
        });
        self.bool(method.has_result);
        if !method.result_type_identity.is_valid() {
            self.byte(0);
        } else {
            self.byte(1);
            self.string(identities.text(method.result_type_identity));
        }
        self.len(method.result_claims.len());
        // :SortedFastPath
        if method
            .result_claims
            .is_sorted_by(|left, right| left.domain <= right.domain)
        {
            for claim in &method.result_claims {
                self.string(&claim.domain);
                self.carry_policy(claim.effective_carry);
            }
        } else {
            let mut result_claims = method.result_claims.iter().collect::<Vec<_>>();
            result_claims.sort_by(|left, right| left.domain.cmp(&right.domain));
            for claim in result_claims {
                self.string(&claim.domain);
                self.carry_policy(claim.effective_carry);
            }
        }
        self.len(method.domain_memberships.len());
        for membership in &method.domain_memberships {
            let input = match membership.subject {
                ServiceMembershipSubject::Input(parameter_index) => Some((4, parameter_index)),
                ServiceMembershipSubject::NormalInput(parameter_index) => {
                    Some((5, parameter_index))
                }
                ServiceMembershipSubject::NormalResult => None,
            };
            self.len(membership.path.len() + usize::from(input.is_some()));
            if let Some((tag, parameter_index)) = input {
                self.byte(tag);
                self.output
                    .service_contract_bytes(&parameter_index.to_le_bytes());
            }
            for projection in &membership.path {
                self.byte(service_member_tag(projection));
                match projection {
                    ServiceMembershipProjection::Field(name)
                    | ServiceMembershipProjection::Case(name) => {
                        self.string(name);
                    }
                    ServiceMembershipProjection::FixedIndex(fixed_index) => {
                        self.output
                            .service_contract_bytes(&fixed_index.to_le_bytes());
                    }
                }
            }
            self.string(&membership.domain);
        }

        self.strings(&method.service_reach);
        self.len(method.synchronous_invocations.len());
        for entry in &method.synchronous_invocations {
            match entry {
                ServiceSynchronousInvocation::Parameter(position) => {
                    self.byte(1);
                    self.output.service_contract_bytes(&position.to_le_bytes());
                }
                ServiceSynchronousInvocation::Service(name) => {
                    self.byte(2);
                    self.string(name);
                }
                ServiceSynchronousInvocation::ProjectedParameter { parameter, path } => {
                    use semantic_vocabulary::InvocationPathSegment as Step;
                    self.byte(3);
                    self.output.service_contract_bytes(&parameter.to_le_bytes());
                    self.len(path.len());
                    for step in path {
                        match step {
                            Step::Field(name) => {
                                self.byte(1);
                                self.string(name);
                            }
                            Step::FixedIndex(fixed_index) => {
                                self.byte(2);
                                self.output
                                    .service_contract_bytes(&fixed_index.to_le_bytes());
                            }
                            Step::Case(name) => {
                                self.byte(3);
                                self.string(name);
                            }
                            Step::Referent => self.byte(4),
                            Step::Element => self.byte(5),
                        }
                    }
                }
            }
        }
        self.bool(method.may_suspend);
        self.bool(method.may_block);
        self.output
            .service_contract_bytes(&method.admitted_same_stack_bytes.to_le_bytes());
        self.bool(method.terminates_guarantee);

        self.len(method.termination_premises.len());
        let compare_premises = |left: &ServiceProgressPremise, right: &ServiceProgressPremise| {
            left.profile
                .cmp(&right.profile)
                .then_with(|| left.subject.cmp(&right.subject))
                .then_with(|| left.subject_projections.cmp(&right.subject_projections))
        };
        // :SortedFastPath
        if method.termination_premises.is_sorted_by(|left, right| {
            compare_premises(left, right) != std::cmp::Ordering::Greater
        }) {
            for premise in &method.termination_premises {
                self.termination_premise(premise, identities);
            }
        } else {
            let mut premises = method.termination_premises.iter().collect::<Vec<_>>();
            premises.sort_by(|left, right| compare_premises(left, right));
            for premise in premises {
                self.termination_premise(premise, identities);
            }
        }
    }

    fn entry_claim(&mut self, claim: &ServiceEntryClaim, identities: &ProviderIdentityTable) {
        self.len(claim.parameter_index);
        self.string(identities.text(claim.carrier_identity));
        self.string(&claim.domain);
        self.byte(match claim.predicate_presence {
            language_core::DomainPredicatePresence::Absent => 0,
            language_core::DomainPredicatePresence::Present => 1,
        });
        self.carry_policy(claim.effective_carry);
        self.byte(match claim.authority_flow {
            ServiceEntryAuthorityFlow::Accepts => 0,
        });
    }

    fn termination_premise(
        &mut self,
        premise: &ServiceProgressPremise,
        identities: &ProviderIdentityTable,
    ) {
        self.string(&premise.profile);
        match premise.subject {
            ServiceProgressSubject::Parameter(parameter_index) => {
                self.byte(1);
                self.len(parameter_index);
            }
        }
        self.strings(&premise.subject_projections);
        self.len(premise.establishment_routes.len());
        let compare_routes =
            |left: &ServiceProgressEstablishmentRoute,
             right: &ServiceProgressEstablishmentRoute| {
                left.kind.cmp(&right.kind).then_with(|| {
                    identities
                        .text(left.requirement_identity)
                        .cmp(identities.text(right.requirement_identity))
                })
            };
        // :SortedFastPath
        if premise
            .establishment_routes
            .is_sorted_by(|left, right| compare_routes(left, right) != std::cmp::Ordering::Greater)
        {
            for route in &premise.establishment_routes {
                self.establishment_route(route, identities);
            }
        } else {
            let mut routes = premise.establishment_routes.iter().collect::<Vec<_>>();
            routes.sort_by(|left, right| compare_routes(left, right));
            for route in routes {
                self.establishment_route(route, identities);
            }
        }
    }

    fn establishment_route(
        &mut self,
        route: &ServiceProgressEstablishmentRoute,
        identities: &ProviderIdentityTable,
    ) {
        self.byte(match route.kind {
            ServiceProgressEstablishmentRouteKind::CheckedRequirement => 0,
            ServiceProgressEstablishmentRouteKind::BoundaryRequirement => 1,
        });
        self.string(identities.text(route.requirement_identity));
    }
}

#[cfg(test)]
mod declared_type_tests {

    #[test]
    fn result_memberships_use_service_wire_order_for_shared_place_segments() {
        use super::{ServiceDomainMembership, ServiceMembershipProjection as Member};

        let membership = |path, domain: &str| ServiceDomainMembership {
            subject: crate::ServiceMembershipSubject::NormalResult,
            path,
            domain: domain.to_owned(),
        };
        let field = Member::Field("z".into());
        let case = Member::Case("a".into());
        let ordered = [
            membership(vec![], "root"),
            membership(vec![field.clone()], "a"),
            membership(vec![field.clone()], "z"),
            membership(vec![field.clone(), case.clone()], "a"),
            membership(vec![case], "a"),
            membership(vec![Member::FixedIndex(2)], "a"),
            membership(vec![Member::FixedIndex(10)], "a"),
        ];
        let mut received = ordered.clone();
        received.reverse();
        received.sort();
        assert_eq!(received, ordered);
    }
    #[test]
    fn input_memberships_keep_their_public_ordinal_and_existing_result_hashes() {
        use super::{
            ServiceDomainMembership, ServiceMembershipProjection, ServiceMembershipSubject,
        };
        use std::hash::{DefaultHasher, Hash, Hasher};

        let result = ServiceDomainMembership {
            subject: ServiceMembershipSubject::NormalResult,
            path: vec![ServiceMembershipProjection::Field("Ticket::number".into())],
            domain: "Ticket::Stamped".into(),
        };
        let hash = |membership: &ServiceDomainMembership| {
            let mut state = DefaultHasher::new();
            membership.hash(&mut state);
            state.finish()
        };
        let mut previous = DefaultHasher::new();
        result.path.hash(&mut previous);
        result.domain.hash(&mut previous);
        assert_eq!(hash(&result), previous.finish());

        let first = ServiceDomainMembership {
            subject: ServiceMembershipSubject::Input(0),
            ..result.clone()
        };
        let second = ServiceDomainMembership {
            subject: ServiceMembershipSubject::Input(1),
            ..result.clone()
        };
        let normal_input = ServiceDomainMembership {
            subject: ServiceMembershipSubject::NormalInput(0),
            ..result.clone()
        };
        assert!(normal_input.has_subject(1, false));
        assert!(!normal_input.has_subject(0, true));
        assert_ne!(hash(&first), hash(&normal_input));
        assert_ne!(hash(&normal_input), hash(&result));
        assert!(first.has_subject(1, false));
        assert!(!second.has_subject(1, true));
        assert!(!result.has_subject(2, false));
        assert_ne!(hash(&first), hash(&second));
        assert_ne!(hash(&first), hash(&result));
    }

    use super::declared_type_signature;

    #[test]
    fn declared_types_keep_owner_order_and_component_boundaries() {
        let signature = |parameters: &[&str], result| {
            declared_type_signature(parameters.iter().copied(), result).unwrap()
        };
        assert_ne!(signature(&["a", "bc"], "d"), signature(&["ab", "c"], "d"));
        assert_ne!(signature(&["a"], "bc"), signature(&["ab"], "c"));
        assert_ne!(signature(&["a", "b"], "c"), signature(&["b", "a"], "c"));
        let first = format!("nominal(package-owner(32:{}),path(Item))", "01".repeat(32));
        let second = format!("nominal(package-owner(32:{}),path(Item))", "02".repeat(32));
        assert_ne!(signature(&[&first], "unit"), signature(&[&second], "unit"));
        assert!(declared_type_signature([""].into_iter(), "unit").is_err());
        assert!(declared_type_signature(std::iter::empty::<&str>(), "").is_err());
    }

    #[test]
    fn declaration_commitment_matches_between_sorted_fast_path_and_unsorted_inputs() {
        use super::*;

        let mut sorted = ServiceSurface::default();
        sorted.trait_name = sorted.identities.intern("Service::Io");
        let req_alpha = sorted.identities.intern("Service::Io::alpha");
        let req_beta = sorted.identities.intern("Service::Io::beta");
        let carrier_a = sorted.identities.intern("CarrierA");
        let carrier_b = sorted.identities.intern("CarrierB");
        let route_a = sorted.identities.intern("Route::a");
        let route_b = sorted.identities.intern("Route::b");

        let method_alpha = ServiceMethod {
            name: "alpha".to_owned(),
            requirement_owner: "Service::Io".to_owned(),
            requirement_identity: req_alpha,
            entry_claims: vec![
                ServiceEntryClaim {
                    parameter_index: 0,
                    carrier_identity: carrier_a,
                    domain: "Dom::A".to_owned(),
                    predicate_presence: language_core::DomainPredicatePresence::Present,
                    effective_carry: language_core::CarryPolicy::default(),
                    authority_flow: ServiceEntryAuthorityFlow::Accepts,
                },
                ServiceEntryClaim {
                    parameter_index: 1,
                    carrier_identity: carrier_b,
                    domain: "Dom::B".to_owned(),
                    predicate_presence: language_core::DomainPredicatePresence::Absent,
                    effective_carry: language_core::CarryPolicy::default(),
                    authority_flow: ServiceEntryAuthorityFlow::Accepts,
                },
            ],
            result_claims: vec![
                ServiceResultClaim {
                    domain: "Res::A".to_owned(),
                    effective_carry: language_core::CarryPolicy::default(),
                },
                ServiceResultClaim {
                    domain: "Res::B".to_owned(),
                    effective_carry: language_core::CarryPolicy::default(),
                },
            ],
            termination_premises: vec![
                ServiceProgressPremise {
                    profile: "a".to_owned(),
                    subject: ServiceProgressSubject::Parameter(0),
                    subject_projections: vec![],
                    establishment_routes: vec![
                        ServiceProgressEstablishmentRoute {
                            kind: ServiceProgressEstablishmentRouteKind::CheckedRequirement,
                            requirement_identity: route_a,
                        },
                        ServiceProgressEstablishmentRoute {
                            kind: ServiceProgressEstablishmentRouteKind::BoundaryRequirement,
                            requirement_identity: route_b,
                        },
                    ],
                },
                ServiceProgressPremise {
                    profile: "b".to_owned(),
                    subject: ServiceProgressSubject::Parameter(1),
                    subject_projections: vec![],
                    establishment_routes: vec![],
                },
            ],
            ..ServiceMethod::default()
        };
        let method_beta = ServiceMethod {
            name: "beta".to_owned(),
            requirement_owner: "Service::Io".to_owned(),
            requirement_identity: req_beta,
            ..ServiceMethod::default()
        };
        sorted.methods = vec![method_alpha, method_beta];

        let mut unsorted = sorted.clone();
        unsorted.methods.reverse();
        unsorted.methods[1].entry_claims.reverse();
        unsorted.methods[1].result_claims.reverse();
        unsorted.methods[1].termination_premises.reverse();
        unsorted.methods[1].termination_premises[1]
            .establishment_routes
            .reverse();

        assert_eq!(
            sorted.declaration_commitment(),
            unsorted.declaration_commitment()
        );
    }
}
