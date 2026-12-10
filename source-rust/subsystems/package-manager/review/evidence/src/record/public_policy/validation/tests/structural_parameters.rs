//! Read a public trait through the same binary and text formats used for saved reviews.
use super::{BYTES_OF_COUNT, U64, api, identity, objective_c, package, type_identity};
use crate::encoding::{
    BASELINE_WITHOUT_STRUCTURAL_PARAMETERS, PACKAGE_POLICY_BASELINE_VERSION,
    PackagePolicyRecoveryError,
};
use crate::record::*;

fn policy(positions: Option<Vec<u32>>) -> PackagePolicyBaseline {
    let package = package();
    let target = target::TargetProfile::LinuxX64;
    let mut shape = objective_c(0);
    shape.is_boundary = false;
    let requirement = &mut shape.requirements[0];
    requirement.return_type = Some(type_identity(BYTES_OF_COUNT));
    requirement.parameters = [
        ("count", U64),
        ("first", BYTES_OF_COUNT),
        ("mode", U64),
        ("second", BYTES_OF_COUNT),
    ]
    .into_iter()
    .map(|(name, ty)| PackageReviewSignatureParameter {
        name: name.into(),
        type_identity: type_identity(ty),
        is_const: false,
        is_mutable: false,
    })
    .collect();
    requirement.contracts.clear();
    let schema_version = if positions.is_some() {
        PACKAGE_POLICY_BASELINE_VERSION
    } else {
        BASELINE_WITHOUT_STRUCTURAL_PARAMETERS
    };
    requirement.structural_parameter_positions = positions;
    let mut public_api = api(shape);
    public_api.type_aliases =
        (schema_version >= crate::encoding::BASELINE_WITH_TYPE_ALIASES).then(Vec::new);
    PackagePolicyBaseline {
        schema_version,
        package,
        target,
        public_api,
        callables: PackagePolicyCallables {
            package,
            target,
            callables: vec![],
        },
        selected_providers: PackagePolicySelectedProviders {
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

fn add_borrow(policy: &mut PackagePolicyBaseline, index: u32) {
    policy.public_api.traits[0].requirements[0]
        .returned_borrow_origins
        .push(PackageReviewReturnedBorrowOrigin {
            origin: PackageReviewBorrowOrigin::Parameter { index },
        });
}

fn add_qualification(policy: &mut PackagePolicyBaseline, index: u32) {
    policy.public_api.traits[0].requirements[0]
        .parameter_qualification_preconditions
        .push(PackageReviewParameterQualification {
            structural_index: index,
            domain: identity("Readable"),
        });
}

fn recover(
    policy: &PackagePolicyBaseline,
) -> Result<PackagePolicyBaseline, PackagePolicyRecoveryError> {
    PackagePolicyBaseline::recover_canonical(&policy.canonical_bytes().unwrap(), Default::default())
}

#[test]
fn saved_traits_check_indices_against_structural_parameters() {
    let mut valid = policy(Some(vec![1, 3]));
    add_borrow(&mut valid, 1);
    add_qualification(&mut valid, 1);
    assert_eq!(recover(&valid), Ok(valid.clone()));
    let text = valid.canonical_text().unwrap();
    assert!(text.contains("field structural_parameter_positions"));
    let (from_text, _) =
        PackagePolicyBaseline::recover_text_with_usage(&text, Default::default()).unwrap();
    assert_eq!(from_text, valid);
    for add in [add_borrow, add_qualification] {
        let mut invalid = valid.clone();
        add(&mut invalid, 3);
        assert_eq!(
            recover(&invalid),
            Err(PackagePolicyRecoveryError::InvalidValue)
        );
    }
}

#[test]
fn saved_callback_result_relations_preserve_the_binder_and_ordered_arguments() {
    use PackageReviewContractExpression as Expression;
    let make = |binder, argument| {
        let mut baseline = policy(Some(vec![1, 3]));
        let requirement = &mut baseline.public_api.traits[0].requirements[0];
        requirement
            .type_parameters
            .push(PackagePolicyTypeParameter {
                kind: PackagePolicyTypeParameterKind::Machine(
                    PackagePolicyMachineParameterContract::RequirementIdentity,
                ),
                bounds: requirement.type_parameters[0].bounds,
            });
        requirement.contracts.push(PackageReviewCallableContract {
            kind: PackageReviewContractKind::Ensures,
            result_case: None,
            binding: None,
            fact: PackageReviewContractFact::Expression(Expression::CallbackResultRelation {
                binder,
                arguments: vec![Expression::Parameter(argument), Expression::Result],
            }),
        });
        baseline
    };
    let valid = make(1, 0);
    assert_eq!(recover(&valid), Ok(valid.clone()));
    let text = valid.canonical_text().unwrap();
    let (from_text, _) =
        PackagePolicyBaseline::recover_text_with_usage(&text, Default::default()).unwrap();
    assert_eq!(from_text, valid);
    // Binder zero is a constant, binder two is absent, and parameter four is outside the signature.
    for invalid in [make(0, 0), make(2, 0), make(1, 4)] {
        assert_eq!(
            recover(&invalid),
            Err(PackagePolicyRecoveryError::InvalidValue)
        );
    }
}

#[test]
fn projected_returned_borrows_round_trip_and_distinguish_sibling_paths() {
    use terminal_psi::{
        BoundaryLifetimeDependency, DeclaredResultLifetime, LifetimeMember::*, StructuralAccess,
    };
    let make = |index, field: &str| {
        let mut policy = policy(Some(vec![1, 3]));
        policy.public_api.traits[0].requirements[0]
            .returned_borrow_origins
            .push(PackageReviewReturnedBorrowOrigin {
                origin: PackageReviewBorrowOrigin::Projected(DeclaredResultLifetime {
                    inputs: vec![BoundaryLifetimeDependency::Stored {
                        argument_index: index,
                        access: StructuralAccess::SharedBorrow,
                        path: vec![Field("entries".into()), AllElements, Field(field.into())],
                    }],
                    results: vec![vec![Case("some".into()), Field("view".into())]],
                }),
            });
        policy
    };
    let first = make(1, "first");
    assert_eq!(recover(&first), Ok(first.clone()));
    let text = first.canonical_text().unwrap();
    assert_eq!(
        PackagePolicyBaseline::recover_text_with_usage(&text, Default::default())
            .unwrap()
            .0,
        first
    );
    assert_ne!(
        first
            .canonical_rows_with_limits(Default::default())
            .unwrap()
            .0,
        make(1, "second")
            .canonical_rows_with_limits(Default::default())
            .unwrap()
            .0
    );
    assert_eq!(
        recover(&make(2, "first")),
        Err(PackagePolicyRecoveryError::InvalidValue)
    );
    let mut legacy = first;
    legacy.schema_version = crate::encoding::BASELINE_WITH_DOMAIN_USES;
    assert!(legacy.canonical_bytes().is_err());
    legacy.public_api.traits[0].requirements[0]
        .returned_borrow_origins
        .clear();
    add_borrow(&mut legacy, 1);
    assert_eq!(recover(&legacy), Ok(legacy.clone()));
}

#[test]
fn saved_structural_positions_are_unique_ordered_source_parameters() {
    for positions in [vec![1, 1], vec![3, 1], vec![1, 4]] {
        assert_eq!(
            recover(&policy(Some(positions))),
            Err(PackagePolicyRecoveryError::InvalidValue)
        );
    }
}

fn domain_without_requirements() -> PackagePolicyDomainShape {
    PackagePolicyDomainShape {
        identity: identity("Initialized"),
        type_parameters: vec![],
        target_type: type_identity(U64),
        index_arguments: vec![],
        predicate_presence: language_core::DomainPredicatePresence::Absent,
        predicate_facts: vec![],
        requirements: crate::record::PackageReviewDomainRequirements::Inherited(Vec::new()),
        classification: None,
        semantic_roles: vec![],
        issuance: None,
        access_plan: None,
        uses: vec![],
    }
}

#[test]
fn a_saved_domain_distinguishes_unrestricted_denied_and_named_issuance() {
    let mut base = policy(Some(vec![1, 3]));
    base.public_api.domains.push(domain_without_requirements());
    let issuers = vec![PackageReviewDomainEstablishmentRoute::BoundaryRequirement {
        trait_identity: identity("TableSource"),
        requirement_identity: identity("TableSource::provide"),
    }];
    let mut encoded = Vec::with_capacity(3);
    for issuance in [None, Some(vec![]), Some(issuers)] {
        base.public_api.domains[0].issuance = issuance;
        assert_eq!(recover(&base), Ok(base.clone()));
        let bytes = base.canonical_bytes().unwrap();
        assert!(!encoded.contains(&bytes));
        encoded.push(bytes);
    }
}

#[test]
fn a_saved_domain_distinguishes_inherited_requirements_aliases_and_legacy_declarations() {
    use PackageReviewDomainRequirements::{Alias, Inherited, Legacy};
    let mut baseline = policy(Some(vec![1, 3]));
    baseline
        .public_api
        .domains
        .push(domain_without_requirements());
    let atom = PackageReviewDomainAtom {
        declaration: identity("Issued"),
        arguments: Vec::new(),
        issuance: Some(vec![PackageReviewDomainEstablishmentRoute::ExactMachine {
            machine_identity: identity("issue"),
        }]),
        access_plan: None,
    };
    let mut encodings = Vec::with_capacity(3);
    for requirements in [
        Inherited(vec![]),
        Inherited(vec![atom.clone()]),
        Alias(vec![atom.clone()]),
    ] {
        baseline.public_api.domains[0].requirements = requirements;
        assert_eq!(recover(&baseline), Ok(baseline.clone()));
        let bytes = baseline.canonical_bytes().unwrap();
        assert!(!encodings.contains(&bytes));
        encodings.push(bytes);
    }
    baseline.public_api.domains[0].requirements = Alias(vec![atom.clone()]);
    baseline.public_api.domains[0].issuance = Some(Vec::new());
    assert_eq!(
        recover(&baseline),
        Err(PackagePolicyRecoveryError::InvalidValue)
    );
    baseline.public_api.domains[0].issuance = None;
    baseline.public_api.domains[0].requirements = Alias(vec![atom.clone(), atom.clone()]);
    assert_eq!(
        recover(&baseline),
        Err(PackagePolicyRecoveryError::InvalidValue)
    );
    baseline.public_api.domains[0].requirements = Alias(vec![]);
    assert_eq!(
        recover(&baseline),
        Err(PackagePolicyRecoveryError::InvalidValue)
    );
    baseline.schema_version = crate::encoding::BASELINE_WITH_DATAGRAM_REPLIES;
    for legacy in [None, Some(vec![atom.declaration])] {
        baseline.public_api.domains[0].requirements = Legacy(legacy);
        assert_eq!(recover(&baseline), Ok(baseline.clone()));
        let bytes = baseline.canonical_bytes().unwrap();
        assert!(!encodings.contains(&bytes));
        encodings.push(bytes);
    }
    let domain_row = |policy: &PackagePolicyBaseline| {
        policy
            .canonical_rows_with_limits(Default::default())
            .unwrap()
            .0
            .into_iter()
            .find(|row| row.kind() == PackagePolicyRowKind::PublicDomain)
            .unwrap()
    };
    let historical = domain_row(&baseline);
    baseline.schema_version = PACKAGE_POLICY_BASELINE_VERSION;
    assert!(baseline.canonical_bytes().is_err());
    baseline.public_api.domains[0].requirements = Inherited(Vec::new());
    let current = domain_row(&baseline);
    assert_eq!(current.key_bytes(), historical.key_bytes());
    assert_ne!(current.canonical_bytes(), historical.canonical_bytes());
}

#[test]
fn an_applied_alias_checks_the_package_owners_of_its_type_arguments() {
    use application_identity::type_identity::{
        encoding::{atom, byte_atom, compound},
        vocabulary::{Label, NameForm, OwnerForm, TypeForm},
    };
    let nominal = |owner, path| {
        compound(
            NameForm::Nominal,
            [
                byte_atom(OwnerForm::Package, &[owner; 32]),
                atom(Label::Path, path),
            ],
        )
    };
    let foreign = compound(
        TypeForm::Named,
        [atom(Label::Name, &nominal(0x42, "Carrier"))],
    );
    let mut policy = policy(Some(vec![1, 3]));
    policy.public_api.traits.clear();
    let mut alias = domain_without_requirements();
    alias.requirements = PackageReviewDomainRequirements::Alias(vec![PackageReviewDomainAtom {
        declaration: identity("Marked"),
        arguments: vec![PackageReviewTypeIdentity { canonical: foreign }],
        issuance: None,
        access_plan: None,
    }]);
    policy.public_api.domains.push(alias);
    assert_eq!(recover(&policy), Ok(policy.clone()));
    assert!(
        policy
            .validate_package_membership(|_| true, Default::default())
            .is_ok()
    );
    let failure = policy
        .validate_package_membership(|owner| owner == package(), Default::default())
        .unwrap_err();
    assert_eq!(
        failure.error(),
        crate::encoding::PackagePolicyMembershipError::UnknownPackage {
            package: semantic_vocabulary::PackageKeyIdentity::from_digest([0x42; 32]).unwrap(),
        }
    );
}

#[test]
fn older_reviews_can_only_make_claims_that_do_not_need_the_missing_positions() {
    let mut old = policy(None);
    old.public_api.traits[0].requirements[0]
        .returned_borrow_origins
        .push(PackageReviewReturnedBorrowOrigin {
            origin: PackageReviewBorrowOrigin::Invocation {
                carrier: type_identity(U64),
            },
        });
    assert_eq!(recover(&old), Ok(old.clone()));
    assert!(
        !old.canonical_text()
            .unwrap()
            .contains("field structural_parameter_positions")
    );
    let rows = |policy: &PackagePolicyBaseline| {
        policy
            .canonical_rows_with_limits(Default::default())
            .unwrap()
            .0
    };
    let old_rows = rows(&old);
    let mut current = old.clone();
    current.schema_version = PACKAGE_POLICY_BASELINE_VERSION;
    current.public_api.type_aliases = Some(Vec::new());
    current.public_api.traits[0].requirements[0].structural_parameter_positions = Some(vec![1, 3]);
    for row in rows(&current) {
        let previous = old_rows
            .iter()
            .find(|old| (old.kind(), old.key_bytes()) == (row.kind(), row.key_bytes()))
            .unwrap();
        if row.kind() == PackagePolicyRowKind::PublicTrait {
            assert_ne!(previous.canonical_bytes(), row.canonical_bytes());
        } else {
            assert_eq!(previous.canonical_bytes(), row.canonical_bytes());
        }
    }
    for add in [add_borrow, add_qualification] {
        let mut unsupported = policy(None);
        add(&mut unsupported, 0);
        assert_eq!(
            recover(&unsupported),
            Err(PackagePolicyRecoveryError::InvalidValue)
        );
    }
}

#[test]
fn adding_an_alias_keeps_existing_trait_and_consent_rows_identical() {
    let mut previous = policy(Some(vec![1, 3]));
    previous.schema_version = crate::encoding::BASELINE_WITH_STRUCTURAL_PARAMETERS;
    previous.public_api.type_aliases = None;
    assert_eq!(recover(&previous), Ok(previous.clone()));
    previous.schema_version = crate::encoding::BASELINE_WITH_PROVIDER_APPLICATION_GRANTS;
    assert_eq!(recover(&previous), Ok(previous.clone()));
    let mut current = previous.clone();
    current.schema_version = PACKAGE_POLICY_BASELINE_VERSION;
    current.public_api.type_aliases = Some(vec![PackagePolicyTypeAlias {
        identity: identity("Word"),
        lifetime_parameter_count: 0,
        type_parameters: Vec::new(),
        conformance_bounds: Vec::new(),
        expansion: type_identity(U64),
    }]);
    assert_eq!(recover(&current), Ok(current.clone()));
    let rows = |policy: &PackagePolicyBaseline| {
        policy
            .canonical_rows_with_limits(Default::default())
            .unwrap()
            .0
    };
    let mut before = rows(&previous);
    let after = rows(&current);
    let alias = after
        .iter()
        .find(|row| row.kind() == PackagePolicyRowKind::PublicTypeAlias)
        .unwrap();
    assert!(alias.canonical_text().contains("Word"));
    let mut narrowed = current.clone();
    narrowed.public_api.type_aliases.as_mut().unwrap()[0].expansion =
        type_identity(&U64.replace("u64", "u32"));
    let changed = rows(&narrowed)
        .into_iter()
        .find(|row| row.kind() == PackagePolicyRowKind::PublicTypeAlias)
        .unwrap();
    assert_eq!(alias.key_bytes(), changed.key_bytes());
    assert_ne!(alias.canonical_bytes(), changed.canonical_bytes());
    assert!(!alias.initial_requires_decision());
    before.push(alias.clone());
    before.sort_by(|left, right| {
        (left.kind(), left.key_bytes()).cmp(&(right.kind(), right.key_bytes()))
    });
    assert_eq!(after, before);
    assert_eq!(
        previous
            .acceptance_rows_with_limits(Default::default())
            .unwrap()
            .0,
        current
            .acceptance_rows_with_limits(Default::default())
            .unwrap()
            .0
    );
    current.schema_version = crate::encoding::BASELINE_WITH_PROVIDER_APPLICATION_GRANTS;
    assert!(current.canonical_bytes().is_err());
}

#[test]
fn carried_nominals_bind_one_supplier_occurrence_and_preserve_earlier_reviews() {
    use semantic_vocabulary::PackageKeyIdentity;
    use source_provenance::PackageSourceConsumptionCommitment;

    let mut reviewed = policy(Some(vec![1, 3]));
    reviewed.schema_version = crate::encoding::BASELINE_WITH_TYPE_ALIASES;
    assert_eq!(recover(&reviewed), Ok(reviewed.clone()));

    let owner = PackageKeyIdentity::from_digest([0x62; 32]).unwrap();
    assert_ne!(owner, reviewed.package);
    let carried = |path: &str, digest, exposure| PackagePolicySemanticDependency::CarriedType {
        dependency: PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(owner),
            path: path.into(),
        },
        supplier_sources: PackageSourceConsumptionCommitment::from_retained_digest([digest; 32]),
        exposure,
    };
    use PackageReviewSemanticDependencyExposure::{PrivateImplementation, PublicInterface};
    reviewed.semantic_dependencies = vec![
        carried("Packet", 1, PublicInterface),
        carried("Token", 1, PrivateImplementation),
    ];
    assert!(reviewed.canonical_bytes().is_err());
    reviewed.schema_version = PACKAGE_POLICY_BASELINE_VERSION;
    assert_eq!(recover(&reviewed), Ok(reviewed.clone()));
    let packet_row = |policy: &PackagePolicyBaseline| {
        policy
            .canonical_rows_with_limits(Default::default())
            .unwrap()
            .0
            .into_iter()
            .find(|row| {
                row.kind() == PackagePolicyRowKind::SemanticDependency
                    && row.canonical_text().contains("Packet")
            })
            .unwrap()
    };
    let acceptance = |policy: &PackagePolicyBaseline| {
        policy
            .acceptance_rows_with_limits(Default::default())
            .unwrap()
            .0
    };
    let before = packet_row(&reviewed);
    let granted = acceptance(&reviewed);
    assert!(!before.initial_requires_decision());
    assert!(!before.update_requires_decision());
    let mut without_types = reviewed.clone();
    without_types.semantic_dependencies.clear();
    assert_eq!(granted, acceptance(&without_types));
    reviewed.semantic_dependencies = vec![
        carried("Packet", 2, PublicInterface),
        carried("Token", 2, PrivateImplementation),
    ];
    let changed_supplier = packet_row(&reviewed);
    assert_eq!(before.key_bytes(), changed_supplier.key_bytes());
    assert_ne!(before.canonical_bytes(), changed_supplier.canonical_bytes());
    assert_eq!(granted, acceptance(&reviewed));
    reviewed.semantic_dependencies[0] = carried("Packet", 2, PrivateImplementation);
    let private_use = packet_row(&reviewed);
    assert_eq!(before.key_bytes(), private_use.key_bytes());
    assert_ne!(
        changed_supplier.canonical_bytes(),
        private_use.canonical_bytes()
    );
    assert_eq!(granted, acceptance(&reviewed));

    reviewed.semantic_dependencies[1] = carried("Token", 1, PrivateImplementation);
    assert!(reviewed.canonical_bytes().is_err());
    reviewed.semantic_dependencies[1] = carried("Packet", 2, PublicInterface);
    reviewed.semantic_dependencies.sort();
    assert!(reviewed.canonical_bytes().is_err());
}

#[test]
fn saved_effects_keep_applications_distinct_and_reject_another_declarations_receiver() {
    use application_identity::type_identity::encoding::{CoordinateTag, atom, compound};
    let declaration = format!(
        "nominal(package-owner(32:{}),path(Sensor))",
        "56".repeat(32)
    );
    let application = |argument: String| {
        let canonical = compound(
            CoordinateTag::TraitApplication,
            [
                atom(CoordinateTag::Declaration, &declaration),
                compound(CoordinateTag::Arguments, [argument]),
                compound(CoordinateTag::Lifetimes, []),
            ],
        );
        PackageReviewServiceIdentity {
            declaration: identity("Sensor"),
            application: Some(type_identity(&canonical)),
        }
    };
    let mut current = policy(Some(vec![1, 3]));
    current.public_api.traits[0].requirements[0].service_reach = Some(vec![
        application("integer-const(17)".into()),
        application("integer-const(29)".into()),
    ]);
    assert_eq!(recover(&current), Ok(current.clone()));
    let rows = |policy: &PackagePolicyBaseline| {
        policy
            .canonical_rows_with_limits(Default::default())
            .unwrap()
            .0
    };
    let trait_row = |policy: &PackagePolicyBaseline| {
        rows(policy)
            .into_iter()
            .find(|row| row.canonical_text().contains("field requirements"))
            .unwrap()
    };
    let first = trait_row(&current);
    let mut only_17 = current.clone();
    only_17.public_api.traits[0].requirements[0]
        .service_reach
        .as_mut()
        .unwrap()
        .pop();
    let second = trait_row(&only_17);
    assert_eq!(first.key_bytes(), second.key_bytes());
    assert_ne!(first.canonical_bytes(), second.canonical_bytes());
    let mut forged = current.canonical_bytes().unwrap();
    let index = crate::encoding::PACKAGE_POLICY_BASELINE_MAGIC.len();
    forged[index..index + 2]
        .copy_from_slice(&crate::encoding::BASELINE_WITH_CARRIED_TYPES.to_le_bytes());
    assert!(PackagePolicyBaseline::recover_canonical(&forged, Default::default()).is_err());
    let mut wrong_owner = current.clone();
    wrong_owner.public_api.traits[0].requirements[0]
        .service_reach
        .as_mut()
        .unwrap()[0]
        .declaration = identity("Neighbor");
    assert!(wrong_owner.validate_canonical_structure().is_err());

    let argument_owner = semantic_vocabulary::PackageKeyIdentity::from_digest([0x42; 32]).unwrap();
    let owned_argument = format!(
        "nominal(package-owner(32:{}),path(Packet))",
        "42".repeat(32)
    );
    let mut imported = current;
    imported.public_api.traits[0].requirements[0].service_reach =
        Some(vec![application(owned_argument)]);
    let missing = imported
        .validate_package_membership(|candidate| candidate != argument_owner, Default::default())
        .unwrap_err();
    assert_eq!(
        missing.error(),
        crate::encoding::PackagePolicyMembershipError::UnknownPackage {
            package: argument_owner
        }
    );
    assert!(
        imported
            .validate_package_membership(|_| true, Default::default())
            .is_ok()
    );
}

#[test]
fn a_network_review_binds_one_endpoint_and_one_payload_limit() {
    use crate::encoding::restricted_build_request_acceptance_text;
    use build_consent::{BuildNetworkPeer, RestrictedBuildBounds, RestrictedBuildRequest};

    let mut policy = policy(Some(vec![1, 3]));
    policy.schema_version = crate::encoding::BASELINE_WITH_UNUSED_GENERIC_IMPORTS;
    assert_eq!(recover(&policy), Ok(policy.clone()));

    let request_at = |peer: &str, maximum, path: &str| {
        RestrictedBuildRequest::for_datagram(
            BuildNetworkPeer::new(peer.parse().unwrap(), maximum).unwrap(),
            path.to_owned(),
            RestrictedBuildBounds::from_retained(None, None, vec![], false),
            Some(policy.target),
        )
        .for_target(Some(policy.target))
    };
    let request = |peer: &str, maximum| request_at(peer, maximum, "entry -> helper -> send");
    let endpoint = "[fe80::1%3]:8080";
    let original = request(endpoint, 512);
    let review = |request: &RestrictedBuildRequest| {
        restricted_build_request_acceptance_text(policy.package, policy.target, request).unwrap()
    };
    let accepted = review(&original);
    let renamed = request_at(endpoint, 512, "entry -> private_helper -> send");
    assert_ne!(original.call_path(), renamed.call_path());
    assert_eq!(accepted, review(&renamed));
    assert_ne!(accepted, review(&request("[fe80::1%4]:8080", 512)));
    assert_ne!(accepted, review(&request("[fe80::1%3]:8081", 512)));
    assert_ne!(accepted, review(&request(endpoint, 513)));
    for loopback in ["127.0.0.2:8080", "[::1]:8080", "[::ffff:127.0.0.2]:8080"] {
        let local = review(&request(loopback, 512));
        assert!(local.contains("host_network_stack"));
        assert!(!local.contains("off_machine_network_transmit"));
    }
    assert!(
        accepted.contains("host_network_stack")
            && accepted.contains("off_machine_network_transmit")
    );
    policy.restricted_build_requests.push((&original).into());
    assert_eq!(
        recover(&policy),
        Err(PackagePolicyRecoveryError::InvalidValue)
    );
    policy.schema_version = PACKAGE_POLICY_BASELINE_VERSION;
    assert_eq!(recover(&policy), Ok(policy.clone()));
    let text = policy.canonical_text().unwrap();
    let (recovered, _) =
        PackagePolicyBaseline::recover_text_with_usage(&text, Default::default()).unwrap();
    assert_eq!(recovered, policy);
    let rows = policy
        .acceptance_rows_with_limits(Default::default())
        .unwrap()
        .0;
    let row = rows
        .iter()
        .find(|row| row.kind() == PackagePolicyRowKind::RestrictedBuildRequest)
        .unwrap();
    assert_eq!(row.canonical_text(), accepted);

    let edited = text.replace(
        "tag off_machine_network_transmit 15",
        "tag process_input 13",
    );
    assert_ne!(edited, text);
    assert!(PackagePolicyBaseline::recover_text_with_usage(&edited, Default::default()).is_err());
    policy.schema_version = crate::encoding::BASELINE_WITH_NETWORK_REQUESTS;
    assert_eq!(recover(&policy), Ok(policy.clone()));
    let historical = policy
        .acceptance_rows_with_limits(Default::default())
        .unwrap()
        .0;
    let old_row = historical
        .iter()
        .find(|row| row.kind() == PackagePolicyRowKind::RestrictedBuildRequest)
        .unwrap();
    assert!(!old_row.canonical_text().contains("physical_authority"));
    assert_ne!(old_row.canonical_text(), accepted);
}

#[test]
fn receiving_a_udp_reply_requires_a_distinct_current_approval() {
    use crate::encoding::restricted_build_request_acceptance_text;
    use build_consent::{
        BuildNetworkPeer, DatagramAccess, RestrictedBuildBounds, RestrictedBuildRequest,
    };
    let mut policy = policy(Some(vec![1, 3]));
    let peer = BuildNetworkPeer::new("127.0.0.1:9000".parse().unwrap(), 32).unwrap();
    let request = |access| {
        RestrictedBuildRequest::for_udp(
            access,
            peer,
            "entry -> datagram".into(),
            RestrictedBuildBounds::from_retained(None, None, vec![], false),
            Some(policy.target),
        )
        .for_target(Some(policy.target))
    };
    let accept = |r: &RestrictedBuildRequest| {
        restricted_build_request_acceptance_text(policy.package, policy.target, r).unwrap()
    };
    let recv = request(DatagramAccess::ReceiveReply);
    let reviewed = accept(&recv);
    assert_ne!(reviewed, accept(&request(DatagramAccess::Send)));
    assert!(reviewed.contains("receive_datagram_reply") && reviewed.contains("host_network_stack"));
    policy.restricted_build_requests.push((&recv).into());
    assert_eq!(recover(&policy), Ok(policy.clone()));
    policy.schema_version = crate::encoding::BASELINE_WITH_NETWORK_AUTHORITY;
    assert_eq!(
        recover(&policy),
        Err(PackagePolicyRecoveryError::InvalidValue)
    );
}

#[test]
fn saved_applied_providers_keep_static_arguments_and_check_owner_membership() {
    use application_identity::type_identity::encoding::{CoordinateTag, atom, compound};
    use application_identity::type_identity::vocabulary::{IndexForm, Label, TypeForm};

    let owner = "56".repeat(32);
    let schema_nominal = format!("nominal(package-owner(32:{owner}),path(Reading))");
    let schema_app = compound(
        CoordinateTag::TraitApplication,
        [
            atom(CoordinateTag::Declaration, &schema_nominal),
            compound(CoordinateTag::Arguments, [atom(IndexForm::Integer, "17")]),
            compound(CoordinateTag::Lifetimes, []),
        ],
    );
    let provider_nominal = format!("nominal(package-owner(32:{owner}),path(FirstReading))");
    let named_type = |owner_hex: &str, path: &str| {
        compound(
            TypeForm::Named,
            [atom(
                Label::Name,
                &format!("nominal(package-owner(32:{owner_hex}),path({path}))"),
            )],
        )
    };
    let provider_app = |argument: String| {
        compound(
            IndexForm::StaticApplication,
            [
                atom(IndexForm::ConstName, &provider_nominal),
                argument,
                atom(IndexForm::Integer, "17"),
            ],
        )
    };
    let mut current = policy(Some(vec![1, 3]));
    let package = current.package;
    let plan = PackagePolicyProviderPlan {
        plan_name: "linux_x86_64::Reading::FirstReading".into(),
        realizing_package: Some(package),
        schema_declaration: identity("Reading"),
        schema_application: Some(type_identity(&schema_app)),
        provider_type: "FirstReading".into(),
        provider_type_declaration: Some(identity("FirstReading")),
        provider_application: Some(type_identity(&provider_app(named_type(&owner, "Holder")))),
        target: current.target.target_name().into(),
        methods: vec![PackagePolicyServiceMethod {
            completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
            name: "total".into(),
            requirement_owner: identity("Reading"),
            requirement: identity("Reading::total"),
            signature: PackagePolicyServiceSignature {
                schema_arguments: vec![type_identity(&atom(IndexForm::Integer, "17"))],
                schema_lifetime_parameter_count: 0,
                schema_lifetime_arguments: Vec::new(),
                application_lifetime_parameter_count: 0,
                requirement_arguments: Vec::new(),
                requirement_lifetime_arguments: Vec::new(),
                requirement_lifetime_parameter_count: 0,
                static_parameters: Vec::new(),
                parameters: Vec::new(),
                result: Some(type_identity(U64)),
            },
            authority: PackagePolicyServiceAuthority {
                service_reach: Vec::new(),
                synchronous_invocations: Vec::new(),
                progress_premises: Vec::new(),
            },
            parameter_count: 0,
            parameter_type_identities: Vec::new(),
            entry_claims: Vec::new(),
            has_result: true,
            result_type_identity: Some(U64.into()),
            domain_memberships: Vec::new(),
            result_claims: Vec::new(),
            service_reach: Vec::new(),
            synchronous_invocations: Vec::new(),
            may_suspend: false,
            may_block: false,
            admitted_same_stack_bytes: 0,
            terminates_guarantee: false,
            termination_premises: Vec::new(),
            identities: Default::default(),
            calling: Vec::new(),
        }],
        rows: vec![PackagePolicyProviderRow {
            method: "total".into(),
            requirement: identity("Reading::total"),
            requirement_application: None,
            realization: Some(identity("FirstReading::total")),
            native_build: None,
            requirement_lifetime_partition: Vec::new(),
            admitted_same_stack_bytes: 0,
            binding: PackagePolicyProviderBinding::CheckedAdapter {
                machine_identity: "FirstReading::total".into(),
                machine_package_identity: Some(package),
            },
            compiler_intrinsic_execution: None,
            installation_reach: None,
        }],
        grants: Vec::new(),
    };
    current.selected_providers.plans.push(plan);
    assert_eq!(recover(&current), Ok(current.clone()));
    let standalone_bytes = current.selected_providers.canonical_bytes().unwrap();
    assert_eq!(
        crate::record::PackagePolicySelectedProviders::recover_canonical(
            &standalone_bytes,
            Default::default()
        ),
        Ok(current.selected_providers.clone())
    );
    let mut forged = current.canonical_bytes().unwrap();
    let index = crate::encoding::PACKAGE_POLICY_BASELINE_MAGIC.len();
    forged[index..index + 2]
        .copy_from_slice(&crate::encoding::BASELINE_WITH_DOMAIN_REQUIREMENTS.to_le_bytes());
    assert!(PackagePolicyBaseline::recover_canonical(&forged, Default::default()).is_err());

    let mut wrong_provider = current.clone();
    wrong_provider.selected_providers.plans[0].provider_type_declaration =
        Some(identity("SecondReading"));
    assert!(wrong_provider.validate_canonical_structure().is_err());

    let foreign = semantic_vocabulary::PackageKeyIdentity::from_digest([0x42; 32]).unwrap();
    let mut foreign_arg = current;
    foreign_arg.selected_providers.plans[0].provider_application = Some(type_identity(
        &provider_app(named_type(&"42".repeat(32), "ForeignHolder")),
    ));
    let missing = foreign_arg
        .validate_package_membership(|candidate| candidate != foreign, Default::default())
        .unwrap_err();
    assert_eq!(
        missing.error(),
        crate::encoding::PackagePolicyMembershipError::UnknownPackage { package: foreign }
    );
}

#[test]
fn a_saved_domain_retains_evaluated_access_plan_rules_and_rejects_invalid_shapes() {
    use crate::record::{
        PackageReviewDomainAccessCaller, PackageReviewDomainAccessCallerRule,
        PackageReviewDomainAccessExposure, PackageReviewDomainAccessPlan,
        PackageReviewDomainAccessRegion, PackageReviewDomainExternalRead,
        PackageReviewDomainFieldObservation, PackageReviewDomainObservationDemand,
        PackageReviewDomainRequirements::Alias,
    };

    let plan = PackageReviewDomainAccessPlan {
        policy: identity("RegisterAccess"),
        readers: vec![PackageReviewDomainAccessCallerRule {
            region: PackageReviewDomainAccessRegion::Subject,
            callers: vec![PackageReviewDomainAccessCaller {
                route: PackageReviewDomainEstablishmentRoute::ExactMachine {
                    machine_identity: identity("observe"),
                },
                application: None,
            }],
        }],
        writers: vec![PackageReviewDomainAccessCallerRule {
            region: PackageReviewDomainAccessRegion::Field {
                case_name: None,
                field_name: "transmit".into(),
            },
            callers: vec![PackageReviewDomainAccessCaller {
                route: PackageReviewDomainEstablishmentRoute::ExactMachine {
                    machine_identity: identity("mutate"),
                },
                application: Some("mutate<u8>".into()),
            }],
        }],
        observations: vec![
            PackageReviewDomainFieldObservation {
                case_name: None,
                field_name: "hidden".into(),
                demand: None,
            },
            PackageReviewDomainFieldObservation {
                case_name: None,
                field_name: "status".into(),
                demand: Some(PackageReviewDomainObservationDemand::External {
                    read: PackageReviewDomainExternalRead::Read,
                    write: false,
                    exposure: PackageReviewDomainAccessExposure::Exported,
                }),
            },
            PackageReviewDomainFieldObservation {
                case_name: None,
                field_name: "transmit".into(),
                demand: Some(PackageReviewDomainObservationDemand::Stable {
                    read: true,
                    take: false,
                    write: true,
                    swap: false,
                    exposure: PackageReviewDomainAccessExposure::BindingPrivate,
                }),
            },
        ],
    };

    let mut baseline = policy(Some(vec![1, 3]));
    let mut domain = domain_without_requirements();
    domain.access_plan = Some(plan.clone());
    baseline.public_api.domains.push(domain);
    assert_eq!(recover(&baseline), Ok(baseline.clone()));

    let mut alias_baseline = policy(Some(vec![1, 3]));
    let mut alias = domain_without_requirements();
    alias.requirements = Alias(vec![PackageReviewDomainAtom {
        declaration: identity("Placed"),
        arguments: Vec::new(),
        issuance: None,
        access_plan: Some(plan.clone()),
    }]);
    alias_baseline.public_api.domains.push(alias);
    assert_eq!(recover(&alias_baseline), Ok(alias_baseline.clone()));

    // An alias cannot declare its own direct access plan.
    alias_baseline.public_api.domains[0].access_plan = Some(plan.clone());
    assert!(alias_baseline.validate_canonical_structure().is_err());

    // An empty access plan (no readers, writers, or observations) is rejected.
    let mut empty_plan = baseline.clone();
    empty_plan.public_api.domains[0].access_plan = Some(PackageReviewDomainAccessPlan {
        policy: identity("EmptyAccess"),
        readers: Vec::new(),
        writers: Vec::new(),
        observations: Vec::new(),
    });
    assert!(empty_plan.validate_canonical_structure().is_err());

    // Older schema versions cannot record domain access plans.
    let mut historical = baseline.clone();
    historical.schema_version = crate::encoding::BASELINE_WITH_PATH_PROGRAM_LAUNCH;
    assert!(historical.validate_canonical_structure().is_err());

    // Unsorted observations fail canonical validation.
    let mut unsorted = baseline.clone();
    unsorted.public_api.domains[0]
        .access_plan
        .as_mut()
        .unwrap()
        .observations
        .reverse();
    assert!(unsorted.validate_canonical_structure().is_err());
}

fn checked_callable(
    path: &str,
    services: Vec<PackageReviewServiceIdentity>,
) -> PackagePolicyCallable {
    PackagePolicyCallable {
        target_context: PackagePolicyTargetContext::TargetIndependent,
        role: PackagePolicyCallableRole::Public,
        identity: identity(path),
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
        declared_service_reach: Some(services.clone()),
        service_reach_dependency: PackagePolicyServiceReachDependency {
            concrete: services.clone(),
            parameters: vec![],
            members: Vec::new(),
        },
        checked_service_reach: PackageReviewCheckedServiceReach::CheckedBody {
            realized: services.clone(),
            concrete: services,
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

#[test]
fn direct_structural_callback_reach_preserves_the_selected_parameter() {
    let mut baseline = policy(Some(vec![1, 3]));
    let mut callable = checked_callable("main.omg::apply", Vec::new());
    let signature = PackagePolicyMachineParameterSignature {
        lifetime_parameter_count: 0,
        type_parameters: vec![],
        conformance_bounds: vec![],
        parameters: vec![],
        return_type: None,
        contracts: vec![],
        published_crash: None,
        service_reach: None,
        service_reach_is_installation_bound: false,
        synchronous_invocations: vec![],
        suspends: false,
        blocks: false,
        termination: PackagePolicyTermination::Terminates { premises: vec![] },
    };
    callable.type_parameters = vec![
        PackagePolicyTypeParameter {
            kind: PackagePolicyTypeParameterKind::Machine(
                PackagePolicyMachineParameterContract::Structural(signature)
            ),
            bounds: PackageReviewDataProperties {
                multiplicity: Default::default()
            },
        };
        2
    ];
    callable.service_reach_dependency.parameters = vec![0];
    baseline.callables.callables.push(callable);
    assert_eq!(recover(&baseline), Ok(baseline.clone()));
    let component = baseline.callables.canonical_bytes().unwrap();
    assert_eq!(
        PackagePolicyCallables::recover_canonical(&component, Default::default()).unwrap(),
        baseline.callables
    );
    let mut stale = component.clone();
    let header = crate::encoding::CALLABLE_POLICY_MAGIC.len();
    stale[header..header + 2]
        .copy_from_slice(&crate::encoding::CALLABLE_POLICY_WITH_REACH_MEMBERS.to_le_bytes());
    assert!(PackagePolicyCallables::recover_canonical(&stale, Default::default()).is_err());
    let mut other = baseline.clone();
    other.callables.callables[0]
        .service_reach_dependency
        .parameters = vec![1];
    assert_ne!(
        baseline
            .canonical_rows_with_limits(Default::default())
            .unwrap()
            .0,
        other
            .canonical_rows_with_limits(Default::default())
            .unwrap()
            .0
    );
    other.schema_version = crate::encoding::BASELINE_WITH_REACH_MEMBERS;
    assert!(other.canonical_bytes().is_err());
    assert!(
        other
            .canonical_rows_with_limits(Default::default())
            .is_err()
    );
    baseline.callables.callables[0].type_parameters[0].kind = PackagePolicyTypeParameterKind::Type;
    assert!(baseline.validate_canonical_structure().is_err());
}

#[test]
fn generic_service_reach_keeps_the_binder_and_applied_member() {
    let mut baseline = policy(Some(vec![1, 3]));
    let mut callable = checked_callable("main.omg::invoke", Vec::new());
    let application = format!(
        r"trait-application(declaration(nominal\(package-owner\(32:{}\)\,path\(main.omg::Reader\)\)),arguments(integer(0)),lifetimes())",
        "56".repeat(32)
    );
    callable.type_parameters = vec![
        PackagePolicyTypeParameter {
            kind: PackagePolicyTypeParameterKind::Const(type_identity(U64)),
            bounds: PackageReviewDataProperties {
                multiplicity: Default::default()
            },
        };
        2
    ];
    baseline.callables.callables.push(callable);
    let mut previous = baseline.clone();
    previous.schema_version = crate::encoding::BASELINE_WITH_PROJECTED_BORROWS;
    assert_eq!(recover(&previous), Ok(previous.clone()));
    let rows = |policy: &PackagePolicyBaseline| {
        policy
            .canonical_rows_with_limits(Default::default())
            .unwrap()
            .0
    };
    assert_eq!(rows(&previous), rows(&baseline));

    let member = PackagePolicyReachMember {
        parameter: 0,
        declaring_trait: identity("main.omg::Reader"),
        trait_application: type_identity(&application),
        requirement: identity("main.omg::Reader::read"),
        arguments: vec![type_identity("integer(1)")],
    };
    baseline.callables.callables[0]
        .service_reach_dependency
        .members
        .push(member.clone());
    assert_eq!(recover(&baseline), Ok(baseline.clone()));
    assert_eq!(
        PackagePolicyCallables::recover_canonical(
            &baseline.callables.canonical_bytes().unwrap(),
            Default::default()
        )
        .unwrap(),
        baseline.callables
    );
    let text = baseline.canonical_text().unwrap();
    assert_eq!(
        PackagePolicyBaseline::recover_text_with_usage(&text, Default::default())
            .unwrap()
            .0,
        baseline
    );
    for other in [
        PackagePolicyReachMember {
            parameter: 1,
            ..member.clone()
        },
        PackagePolicyReachMember {
            requirement: identity("main.omg::Reader::write"),
            ..member.clone()
        },
        PackagePolicyReachMember {
            arguments: vec![type_identity("integer(2)")],
            ..member.clone()
        },
    ] {
        let mut changed = baseline.clone();
        changed.callables.callables[0]
            .service_reach_dependency
            .members[0] = other;
        assert_ne!(rows(&baseline), rows(&changed));
    }
    previous.callables = baseline.callables.clone();
    assert!(previous.canonical_bytes().is_err());
    assert!(
        previous
            .canonical_rows_with_limits(Default::default())
            .is_err()
    );
    for invalid in [
        PackagePolicyReachMember {
            parameter: 2,
            ..member.clone()
        },
        PackagePolicyReachMember {
            declaring_trait: identity("Other"),
            ..member.clone()
        },
        PackagePolicyReachMember {
            arguments: vec![type_identity("garbled")],
            ..member
        },
    ] {
        baseline.callables.callables[0]
            .service_reach_dependency
            .members[0] = invalid;
        assert!(baseline.validate_canonical_structure().is_err());
    }
}

#[test]
fn native_image_load_and_foreign_code_execution_classes_round_trip_distinctly() {
    let mut baseline = policy(Some(vec![]));
    let image_load = PackageReviewServiceIdentity {
        declaration: identity("core::NativeImageLoad"),
        application: None,
    };
    let foreign_exec = PackageReviewServiceIdentity {
        declaration: identity("core::ForeignCodeExecution"),
        application: None,
    };
    let mut services = vec![image_load.clone(), foreign_exec.clone()];
    services.sort();
    baseline
        .callables
        .callables
        .push(checked_callable("main.omg::load_and_init", services));
    baseline.apply_service_classes(&[
        (
            image_load,
            PackageReviewDangerousAuthorityClass::NativeImageLoad,
        ),
        (
            foreign_exec,
            PackageReviewDangerousAuthorityClass::ForeignCodeExecution,
        ),
    ]);
    baseline.validate_canonical_structure().unwrap();
    let bytes = baseline.canonical_bytes().unwrap();
    let recovered = PackagePolicyBaseline::recover_canonical(
        &bytes,
        crate::encoding::PackagePolicyRecoveryLimits::default(),
    )
    .unwrap();
    assert_eq!(
        recovered.dangerous_capabilities(),
        baseline.dangerous_capabilities()
    );
    assert_eq!(recovered.dangerous_capabilities().len(), 2);
    assert_ne!(
        recovered.dangerous_capabilities()[0].class(),
        recovered.dangerous_capabilities()[1].class()
    );
    let text = baseline.canonical_text().unwrap();
    assert!(text.contains("native_image_load"), "{text}");
    assert!(text.contains("foreign_code_execution"), "{text}");
}

#[test]
fn domain_uses_and_issuance_rows_round_trip_and_respect_schema_version() {
    use crate::record::{PackageReviewDomainUse, PackageReviewDomainUsePosition};

    let mut restricted = domain_without_requirements();
    restricted.identity = identity("Ticket::Stamped");
    restricted.issuance = Some(vec![PackageReviewDomainEstablishmentRoute::ExactMachine {
        machine_identity: identity("stamp"),
    }]);
    restricted.uses = vec![
        PackageReviewDomainUse {
            owner: identity("Box"),
            position: PackageReviewDomainUsePosition::Field,
            at_boundary_or_service: false,
        },
        PackageReviewDomainUse {
            owner: identity("Service::accept"),
            position: PackageReviewDomainUsePosition::Parameter,
            at_boundary_or_service: true,
        },
    ];

    let mut open = domain_without_requirements();
    open.identity = identity("Ticket::Open");
    open.uses = vec![PackageReviewDomainUse {
        owner: identity("Service::accept"),
        position: PackageReviewDomainUsePosition::Result,
        at_boundary_or_service: true,
    }];

    let mut baseline = policy(Some(vec![1, 3]));
    baseline.schema_version = PACKAGE_POLICY_BASELINE_VERSION;
    baseline.public_api.domains = vec![open, restricted];
    baseline
        .public_api
        .domains
        .sort_by(|a, b| a.identity.cmp(&b.identity));

    assert_eq!(recover(&baseline), Ok(baseline.clone()));

    let (acceptance_rows, _) = baseline
        .acceptance_rows_with_limits(PackagePolicyRowLimits::default())
        .unwrap();
    let domain_rows: Vec<_> = acceptance_rows
        .iter()
        .filter(|row| row.kind() == PackagePolicyRowKind::DomainIssuance)
        .collect();
    assert_eq!(domain_rows.len(), 1);
    assert_eq!(
        domain_rows[0].key_bytes(),
        crate::encoding::domain_issuance_row_key(&identity("Ticket::Stamped")).unwrap()
    );
    assert!(!domain_rows[0].initial_requires_decision());
    assert!(!domain_rows[0].audit_recommended_when_present());
    assert!(domain_rows[0].audit_recommended_on_change());

    // Pre-domain-uses schema rejects populated `uses`.
    let mut older = baseline.clone();
    older.schema_version = crate::encoding::BASELINE_WITH_DOMAIN_ACCESS_PLANS;
    assert!(older.validate_canonical_structure().is_err());
}

#[test]
fn boundary_callable_retains_and_validates_native_callback_parameters() {
    let mut baseline = policy(Some(vec![1, 3]));
    baseline.schema_version = PACKAGE_POLICY_BASELINE_VERSION;
    let boundary = PackagePolicyCallable {
        target_context: PackagePolicyTargetContext::TargetIndependent,
        role: PackagePolicyCallableRole::Boundary,
        identity: identity("thread_impl.omg::LinuxThreadIo::pthread_create"),
        supply: PackageReviewCallableSupply::Boundary,
        spelling: None,
        lifetime_parameter_count: 0,
        type_parameters: vec![PackagePolicyTypeParameter {
            kind: PackagePolicyTypeParameterKind::Machine(
                PackagePolicyMachineParameterContract::Nominal {
                    trait_identity: identity("thread_impl.omg::LinuxThreadEntry"),
                    requirement_identity: identity("thread_impl.omg::LinuxThreadEntry::run"),
                    trait_arguments: vec![],
                },
            ),
            bounds: PackageReviewDataProperties {
                multiplicity: language_core::Multiplicity::Unrestricted,
            },
        }],
        conformance_bounds: vec![],
        parameters: vec![PackageReviewSignatureParameter {
            name: "thread_out".to_owned(),
            type_identity: PackageReviewTypeIdentity {
                canonical: "named(name(u64))".to_owned(),
            },
            is_const: false,
            is_mutable: false,
        }],
        native_callback_parameters: vec![PackageReviewNativeCallbackParameter {
            name: "start_routine".to_owned(),
            binder: "Entry".to_owned(),
            native_ordinal: 1,
        }],
        return_type: Some(PackageReviewTypeIdentity {
            canonical: "named(name(i32))".to_owned(),
        }),
        conformances: vec![],
        operator_realizations: vec![],
        requirement_realizations: vec![],
        contracts: vec![],
        declared_service_reach: Some(vec![]),
        service_reach_dependency: PackagePolicyServiceReachDependency::default(),
        checked_service_reach: PackageReviewCheckedServiceReach::NoCheckedBody,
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
            inferred: PackagePolicyInferredCrash::Unknown,
        },
        mutation: PackagePolicyMutation {
            completeness: PackageReviewWriteFrameCompleteness::Opaque,
            paths: vec![],
        },
    };
    baseline.callables.callables.push(boundary.clone());
    assert_eq!(recover(&baseline), Ok(baseline.clone()));

    // Negative twin 1: non-boundary callable cannot declare native callback parameters.
    let mut non_boundary = baseline.clone();
    non_boundary.callables.callables[0].role = PackagePolicyCallableRole::Public;
    non_boundary.callables.callables[0].supply = PackageReviewCallableSupply::CheckedBody;
    assert!(non_boundary.validate_canonical_structure().is_err());

    // Negative twin 2: out-of-range native ordinal is rejected.
    let mut bad_ordinal = baseline.clone();
    bad_ordinal.callables.callables[0].native_callback_parameters[0].native_ordinal = 2;
    assert!(bad_ordinal.validate_canonical_structure().is_err());

    // Negative twin 3: callback name colliding with ordinary parameter name is rejected.
    let mut colliding = baseline;
    colliding.callables.callables[0].native_callback_parameters[0].name = "thread_out".to_owned();
    assert!(colliding.validate_canonical_structure().is_err());
}
