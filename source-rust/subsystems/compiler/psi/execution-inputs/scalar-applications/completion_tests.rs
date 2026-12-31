// Unit tests for `CallingAbiStorageDemand`, `ScalarApplicationClosure`, target-context entry binding, and layout range-bound validation.

use super::*;
use numerics::scalar_predicates::ScalarValue;
use semantic_vocabulary::{CallingAbiIdentity, StructuralTypeId};
use semantic_vocabulary::{MachineId, ScalarType};
use terminal_codec::CanonicalTerminalArtifact;
use terminal_psi::{
    CallingAbiDeclaration, CallingAbiStorage, CallingSignatureTelescope, TerminalModule,
};
use terminal_psi::{LayoutMeasurement, ScalarApplication};

fn fixture(
    with_extents: bool,
    false_helper: bool,
) -> (CanonicalTerminalArtifact, Vec<CallingAbiIdentity>) {
    let mut module = TerminalModule::declarations();
    let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let integer = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap(),
    );
    let mut keys = Vec::new();
    for receiver in ["Receiver<u8>", "Receiver<u16>"] {
        let key = CallingAbiIdentity {
            requirement_identity: "Receiver::inspect".into(),
            declaring_application: receiver.into(),
            operands: Vec::new(),
        };
        module
            .interfaces
            .calling_abi_signatures
            .push(CallingAbiDeclaration {
                id: key.id(),
                requirement_identity: identities.intern(&key.requirement_identity),
                declaring_application: identities.intern(&key.declaring_application),
                operands: Vec::new(),
                formals: Vec::new(),
                default_eligible: true,
                physical_owner: Ok(semantic_vocabulary::CallingDeclarationOwner::BoundaryTrait),
                storage: Ok(CallingAbiStorage {
                    parameters: Vec::new(),
                    result: with_extents.then(|| StructuralTypeId::new(3).unwrap()),
                    telescope: CallingSignatureTelescope {
                        parameters: Vec::new(),
                        binders: Vec::new(),
                        direct_callbacks: Vec::new(),
                    },
                }),
            });
        keys.push(key);
    }
    if with_extents {
        for (ordinal, shape) in [
            terminal_psi::StructuralTypeShape::PrimitiveScalar(integer),
            terminal_psi::StructuralTypeShape::FixedArray {
                element: StructuralTypeId::new(1).unwrap(),
                length: terminal_psi::ArrayExtent::Application(
                    ScalarApplicationId::new(1).unwrap(),
                ),
            },
            terminal_psi::StructuralTypeShape::FixedArray {
                element: StructuralTypeId::new(2).unwrap(),
                length: terminal_psi::ArrayExtent::Application(
                    ScalarApplicationId::new(2).unwrap(),
                ),
            },
        ]
        .into_iter()
        .enumerate()
        {
            module
                .types
                .structural_types
                .push(terminal_psi::StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    requires: Vec::new(),
                    id: StructuralTypeId::new(ordinal as u64 + 1).unwrap(),
                    identity: identities.intern(&format!("storage-{ordinal}")),
                    quotient_carrier: None,
                    owns_linear_claim: false,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: true,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    scalar_restriction: None,
                    shape,
                });
        }
        for measurement in [LayoutMeasurement::Size, LayoutMeasurement::Alignment] {
            module
                .scalars
                .scalar_applications
                .insert(ScalarApplication::LayoutObservation {
                    subject: StructuralTypeId::new(1).unwrap(),
                    measurement,
                    semantics_version: LayoutMeasurement::SEMANTICS_VERSION,
                    scalar_type: integer,
                })
                .unwrap();
        }
    }
    if false_helper {
        let helper = MachineId::new(1).unwrap();
        let declaration = terminal_psi::ProofDeclarationId(1);
        let identity = identities.intern("extent-helper");
        module
            .scalars
            .scalar_applications
            .proof_scope
            .declarations
            .insert(terminal_psi::ProofScopeDeclaration::Callable(
                terminal_psi::CheckedMachineDeclaration {
                    crypto_round: None,
                    machine: terminal_psi::NominalDeclarationIdentity::new(identity),
                    state: terminal_psi::NominalDeclarationIdentity::new(identity),
                    semantic_declaration: identity,
                    parameter_types: Vec::new(),
                    callable: identity,
                    result_type: terminal_psi::TerminalIdentityIndex::ABSENT,
                    contract: [1; 32],
                    published_may_suspend: false,
                    published_may_block: false,
                    specialization: None,
                },
            ));
        module
            .scalars
            .scalar_applications
            .proof_scope
            .callables
            .insert(terminal_psi::ProofCallableAssociation::Callable {
                declaration,
                callable: terminal_psi::TargetMachineCallable::Machine(helper),
            });
        module
            .scalars
            .scalar_applications
            .proof_scope
            .plan
            .machines
            .insert(proof_applications::ProofApplicationMachine {
                machine: declaration,
                product_selected: true,
                ..Default::default()
            });
        let mut nodes = Arena::new();
        let root = nodes.insert(terminal_psi::ScalarPredicateNode(
            numerics::scalar_predicates::PredicateNode::Value(ScalarValue::Boolean(false)),
        ));
        module
            .scalars
            .scalar_applications
            .conditions
            .retain_predicate(
                terminal_psi::ScalarConditionSubject::Declaration(declaration),
                semantic_vocabulary::ScalarConditionRole::Prerequisite,
                "actual ABI extent helper debt".into(),
                nodes,
                root,
            )
            .unwrap();
    }
    module.identities = identities.build();
    module
        .interfaces
        .calling_abi_signatures
        .sort_by_key(|row| row.id);
    let optimization =
        terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    (
        CanonicalTerminalArtifact::from_parts(module, optimization, None).unwrap(),
        keys,
    )
}

fn facts(target: &str) -> psi_target_layouts::LayoutTargetFacts {
    psi_target_layouts::LayoutTargetFacts {
        profile: target.into(),
        pointer_size: 8,
        pointer_alignment: 8,
        case_tag_size: 4,
        case_tag_alignment: 4,
        little_endian: true,
    }
}

#[test]
fn abi_storage_request_requires_exact_canonical_roster() {
    let (artifact, keys) = fixture(true, false);
    let demand = CallingAbiStorageDemand::new(artifact.view(), "macos_arm64", &keys[0]).unwrap();
    let expected = [
        ScalarApplicationId::new(1).unwrap(),
        ScalarApplicationId::new(2).unwrap(),
    ];
    assert_eq!(demand.applications(), expected);
    let targets = psi_target_layouts::terminal_target_context(artifact.view(), "macos_arm64");
    let providers =
        psi_provider_selections::admit_provider_installation(artifact.view(), &[]).unwrap();
    let observations = ScalarApplicationObservations::new(
        artifact.view(),
        &targets,
        &providers,
        &facts("macos_arm64"),
    )
    .unwrap()
    .with_abi_storage(&demand)
    .unwrap();
    assert!(observations.conditions("macos_arm64", &expected).is_ok());
    for changed in [
        vec![],
        vec![expected[0]],
        vec![expected[1], expected[0]],
        vec![expected[0], expected[1], expected[0]],
    ] {
        let error = observations
            .conditions("macos_arm64", &changed)
            .err()
            .unwrap();
        assert!(error.contains("canonical extent roster"), "{error}");
    }
}

#[test]
fn abi_storage_receipt_binds_full_key_and_grants_no_entry_or_product_authority() {
    let (artifact, keys) = fixture(false, false);
    let demands = keys
        .iter()
        .map(|key| CallingAbiStorageDemand::new(artifact.view(), "macos_arm64", key).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(demands[0].applications(), demands[1].applications());
    let targets = psi_target_layouts::terminal_target_context(artifact.view(), "macos_arm64");
    let providers =
        psi_provider_selections::admit_provider_installation(artifact.view(), &[]).unwrap();
    let observations = || {
        ScalarApplicationObservations::new(
            artifact.view(),
            &targets,
            &providers,
            &facts("macos_arm64"),
        )
        .unwrap()
        .with_abi_storage(&demands[0])
        .unwrap()
    };
    let observed = observations();
    let conditions = observed.conditions("macos_arm64", &[]).unwrap();
    let mut wrong =
        ScalarApplicationClosure::for_abi_storage(artifact.view(), &demands[1]).unwrap();
    let error = wrong
        .close_scope(observed, conditions, Ok(None))
        .unwrap_err();
    assert!(error.contains("roots differ"), "{error}");
    let observed = observations();
    let conditions = observed.conditions("macos_arm64", &[]).unwrap();
    let mut closure =
        ScalarApplicationClosure::for_abi_storage(artifact.view(), &demands[0]).unwrap();
    closure.close_scope(observed, conditions, Ok(None)).unwrap();
    let completed = closure.finish().unwrap();
    assert!(completed.require_product_formation().is_err());
    assert!(
        !completed
            .primary()
            .admits_machine(artifact.semantic_module(), MachineId::new(1).unwrap())
    );
}

#[test]
fn target_context_binds_artifact_without_selecting_an_entry_body() {
    use psi_target_layouts::{TerminalEntryError, TerminalTargetContext};
    use semantic_vocabulary::TargetMachineCallable;
    let (artifact, _) = fixture(false, false);
    let (other, _) = fixture(true, false);
    let machine = MachineId::new(1).unwrap();
    let block = semantic_vocabulary::BlockId::new(1).unwrap();
    let mut module = artifact.semantic_module().clone();
    module.machines.push(terminal_psi::TerminalMachine {
        id: machine,
        attachment: None,
        ranked_scc: None,
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        call_formations: Default::default(),
        entry: block,
        blocks: vec![terminal_psi::Block::plain(
            block,
            Vec::new(),
            terminal_psi::Terminator::ReturnUnit {
                edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        )]
        .into(),
        contract: terminal_psi::MachineContract::empty(
            semantic_vocabulary::ContractId::new(1).unwrap(),
        ),
    });
    let optimization =
        terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    let artifact =
        terminal_codec::CanonicalTerminalArtifact::from_parts(module, optimization, None).unwrap();

    for target in ["macos_arm64", "linux_arm64"] {
        let context = psi_target_layouts::terminal_target_context(artifact.view(), target);
        assert_eq!(context.target(), target);
        assert_eq!(
            context.entry(
                artifact.view().identity(),
                artifact.semantic_module(),
                TargetMachineCallable::Machine(machine)
            ),
            Ok(machine)
        );
        assert_eq!(
            context.entry(
                other.view().identity(),
                other.semantic_module(),
                TargetMachineCallable::Machine(machine)
            ),
            Err(TerminalEntryError::TerminalIdentityMismatch)
        );
        let missing = MachineId::new(99).unwrap();
        assert_eq!(
            context.entry(
                artifact.view().identity(),
                artifact.semantic_module(),
                TargetMachineCallable::Machine(missing)
            ),
            Err(TerminalEntryError::MissingMachine(missing))
        );
        let boundary = TargetMachineCallable::Boundary(
            semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
        );
        assert_eq!(
            context.entry(
                artifact.view().identity(),
                artifact.semantic_module(),
                boundary
            ),
            Err(TerminalEntryError::NonExecutableEntry(boundary))
        );
    }
    assert_eq!(
        TerminalTargetContext::resolve_entry(
            None,
            artifact.view().identity(),
            artifact.semantic_module(),
            TargetMachineCallable::Machine(machine)
        ),
        Ok(machine)
    );
}

#[test]
fn abi_storage_request_refuses_other_artifact_and_target() {
    let (artifact, keys) = fixture(false, false);
    let (other, _) = fixture(true, false);
    let demand = CallingAbiStorageDemand::new(artifact.view(), "macos_arm64", &keys[0]).unwrap();
    assert!(
        ScalarApplicationClosure::for_abi_storage(other.view(), &demand)
            .err()
            .unwrap()
            .contains("another Terminal artifact")
    );
    let targets = psi_target_layouts::terminal_target_context(artifact.view(), "linux_arm64");
    let providers =
        psi_provider_selections::admit_provider_installation(artifact.view(), &[]).unwrap();
    let error = ScalarApplicationObservations::new(
        artifact.view(),
        &targets,
        &providers,
        &facts("linux_arm64"),
    )
    .unwrap()
    .with_abi_storage(&demand)
    .err()
    .unwrap();
    assert!(error.contains("another selected target"), "{error}");
}

#[test]
fn abi_storage_completion_refuses_actual_false_helper_debt() {
    let (artifact, keys) = fixture(false, true);
    let demand = CallingAbiStorageDemand::new(artifact.view(), "macos_arm64", &keys[0]).unwrap();
    let targets = psi_target_layouts::terminal_target_context(artifact.view(), "macos_arm64");
    let providers =
        psi_provider_selections::admit_provider_installation(artifact.view(), &[]).unwrap();
    let observations = ScalarApplicationObservations::new(
        artifact.view(),
        &targets,
        &providers,
        &facts("macos_arm64"),
    )
    .unwrap()
    .with_abi_storage(&demand)
    .unwrap();
    let mut conditions = observations.conditions("macos_arm64", &[]).unwrap();
    conditions.discharge_ready(&observations).unwrap();
    conditions
        .include_evaluation_entry(MachineId::new(1).unwrap())
        .unwrap();
    let error = conditions.discharge_ready(&observations).unwrap_err();
    assert!(error.contains("actual ABI extent helper debt"), "{error}");
    let mut closure = ScalarApplicationClosure::for_abi_storage(artifact.view(), &demand).unwrap();
    let error = closure
        .close_scope(observations, conditions, Ok(None))
        .unwrap_err();
    assert!(error.contains("actual ABI extent helper debt"), "{error}");
}

#[test]
fn demand_retains_the_exact_declared_extent_roster_and_artifact() {
    let (artifact, keys) = fixture(true, false);
    let demand = CallingAbiStorageDemand::new(artifact.view(), "macos_arm64", &keys[0]).unwrap();
    assert_eq!(demand.declaration(), &keys[0]);
    assert_eq!(demand.target(), "macos_arm64");
    assert_eq!(
        demand.applications(),
        [1, 2].map(|value| ScalarApplicationId::new(value).unwrap())
    );
    assert!(demand.require_artifact(artifact.view()).is_ok());
    let (other, _) = fixture(false, false);
    assert!(demand.require_artifact(other.view()).is_err());
    let mut absent = keys[0].clone();
    absent.declaring_application = "Other".into();
    assert!(CallingAbiStorageDemand::new(artifact.view(), demand.target(), &absent).is_err());
}

#[test]
fn installation_validates_layout_range_bounds_and_rejects_violating_targets() {
    use bignum::BigInt;
    use numerics::integer_bounds::IntegerBoundStep;
    use terminal_psi::{
        ScalarConditionSubject, ScalarRangeObservation, ScalarRangeRequirement,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
    };

    let integer = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap(),
    );
    let build_artifact = |byte_size: u64, byte_alignment: u64, upper_limit: u64| {
        let mut module = TerminalModule::declarations();
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let subject = StructuralTypeId::new(1).unwrap();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: subject,
                identity: identities.intern("AuthoredRecord"),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Authored(
                        semantic_vocabulary::AuthoredRecordStorage {
                            byte_size,
                            byte_alignment,
                        },
                    ),
                },
            });
        let size = module
            .scalars
            .scalar_applications
            .insert(ScalarApplication::LayoutObservation {
                subject,
                measurement: LayoutMeasurement::Size,
                semantics_version: LayoutMeasurement::SEMANTICS_VERSION,
                scalar_type: integer,
            })
            .unwrap();
        let align = module
            .scalars
            .scalar_applications
            .insert(ScalarApplication::LayoutObservation {
                subject,
                measurement: LayoutMeasurement::Alignment,
                semantics_version: LayoutMeasurement::SEMANTICS_VERSION,
                scalar_type: integer,
            })
            .unwrap();
        // Retain `size + align <= upper_limit` as a module installation range condition.
        module
            .scalars
            .scalar_applications
            .conditions
            .retain_range(
                ScalarConditionSubject::Module,
                semantic_vocabulary::ScalarConditionRole::Prerequisite,
                ScalarRangeRequirement::Fixed {
                    minimum: BigInt::from_u64(0),
                    maximum: BigInt::from_u64(upper_limit),
                },
                vec![
                    IntegerBoundStep::Observation(ScalarRangeObservation::Application(size)),
                    IntegerBoundStep::Observation(ScalarRangeObservation::Application(align)),
                    IntegerBoundStep::Add,
                ],
            )
            .unwrap();
        module.identities = identities.build();
        let optimization =
            terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
        (
            CanonicalTerminalArtifact::from_parts(module, optimization, None).unwrap(),
            size,
            align,
        )
    };

    // Positive: 16 + 8 == 24 fits within 0..=24.
    let (valid_artifact, size, align) = build_artifact(16, 8, 24);
    let targets =
        psi_target_layouts::terminal_target_context(valid_artifact.view(), "linux_x86_64");
    let providers =
        psi_provider_selections::admit_provider_installation(valid_artifact.view(), &[]).unwrap();
    let mut observations = ScalarApplicationObservations::new(
        valid_artifact.view(),
        &targets,
        &providers,
        &facts("linux_x86_64"),
    )
    .unwrap();
    observations.observe_layout(size).unwrap();
    observations.observe_layout(align).unwrap();
    let conditions = observations.conditions("linux_x86_64", &[]).unwrap();
    let mut closure = ScalarApplicationClosure::new(valid_artifact.view(), "linux_x86_64");
    closure
        .close_scope(observations, conditions, Ok(None))
        .expect("matching layout bounds pass installation");
    closure.finish().unwrap();

    // Negative 1: target layout violates retained range (16 + 8 == 24 > 20).
    let (overflow_artifact, size, align) = build_artifact(16, 8, 20);
    let targets =
        psi_target_layouts::terminal_target_context(overflow_artifact.view(), "linux_x86_64");
    let providers =
        psi_provider_selections::admit_provider_installation(overflow_artifact.view(), &[])
            .unwrap();
    let mut observations = ScalarApplicationObservations::new(
        overflow_artifact.view(),
        &targets,
        &providers,
        &facts("linux_x86_64"),
    )
    .unwrap();
    observations.observe_layout(size).unwrap();
    observations.observe_layout(align).unwrap();
    let conditions = observations.conditions("linux_x86_64", &[]).unwrap();
    let mut closure = ScalarApplicationClosure::new(overflow_artifact.view(), "linux_x86_64");
    let error = closure
        .close_scope(observations, conditions, Ok(None))
        .unwrap_err();
    assert!(
        error.contains("bounds [24, 24] lie outside [0, 20]"),
        "{error}"
    );

    // Negative 2: invalid non-power-of-two alignment is rejected during layout observation.
    let mut module = TerminalModule::declarations();
    let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let bad_subject = StructuralTypeId::new(1).unwrap();
    module
        .types
        .structural_types
        .push(StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            id: bad_subject,
            identity: identities.intern("BadAlignmentRecord"),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Authored(
                    semantic_vocabulary::AuthoredRecordStorage {
                        byte_size: 12,
                        byte_alignment: 3,
                    },
                ),
            },
        });
    let bad_align = module
        .scalars
        .scalar_applications
        .insert(ScalarApplication::LayoutObservation {
            subject: bad_subject,
            measurement: LayoutMeasurement::Alignment,
            semantics_version: LayoutMeasurement::SEMANTICS_VERSION,
            scalar_type: integer,
        })
        .unwrap();
    module.identities = identities.build();
    let optimization =
        terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    if let Ok(bad_artifact) = CanonicalTerminalArtifact::from_parts(module, optimization, None) {
        let targets =
            psi_target_layouts::terminal_target_context(bad_artifact.view(), "linux_x86_64");
        let providers =
            psi_provider_selections::admit_provider_installation(bad_artifact.view(), &[]).unwrap();
        let mut observations = ScalarApplicationObservations::new(
            bad_artifact.view(),
            &targets,
            &providers,
            &facts("linux_x86_64"),
        )
        .unwrap();
        assert!(observations.observe_layout(bad_align).is_err());
    }
}

#[test]
fn invocation_closure_requires_matching_execution_custody_not_just_semantics() {
    let build_invocation = || {
        let mut module = TerminalModule::declarations();
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::for_invocation();
        let entry_id = MachineId::new(1).unwrap();
        let declaration = terminal_psi::ProofDeclarationId(1);
        let name = identities.intern("invocation-entry");
        module
            .scalars
            .scalar_applications
            .proof_scope
            .declarations
            .insert(terminal_psi::ProofScopeDeclaration::Callable(
                terminal_psi::CheckedMachineDeclaration {
                    crypto_round: None,
                    machine: terminal_psi::NominalDeclarationIdentity::new(name),
                    state: terminal_psi::NominalDeclarationIdentity::new(name),
                    semantic_declaration: name,
                    parameter_types: Vec::new(),
                    callable: name,
                    result_type: terminal_psi::TerminalIdentityIndex::ABSENT,
                    contract: [1; 32],
                    published_may_suspend: false,
                    published_may_block: false,
                    specialization: None,
                },
            ));
        module
            .scalars
            .scalar_applications
            .proof_scope
            .callables
            .insert(terminal_psi::ProofCallableAssociation::Callable {
                declaration,
                callable: terminal_psi::TargetMachineCallable::Machine(entry_id),
            });
        module.identities = identities.build();
        (
            terminal_codec::InvocationTerminalCode::new(module).unwrap(),
            declaration,
        )
    };

    let (first, root) = build_invocation();
    let (second, _) = build_invocation();
    assert_eq!(first.view().identity(), second.view().identity());
    assert_ne!(
        first.view().custody_identity(),
        second.view().custody_identity()
    );

    let first_providers =
        psi_provider_selections::admit_provider_execution_installation(first.view(), &[]).unwrap();
    let second_providers =
        psi_provider_selections::admit_provider_execution_installation(second.view(), &[]).unwrap();

    let wrong_observations =
        ScalarApplicationObservations::new(second.view(), None, &second_providers, None)
            .unwrap()
            .with_invocation_roots(&[root])
            .unwrap();
    let wrong_conditions = wrong_observations.conditions(None, &[]).unwrap();
    let mut closure = ScalarApplicationClosure::for_invocation(first.view(), None, &[root]);
    let err = closure
        .close_scope(wrong_observations, wrong_conditions, Ok(None))
        .unwrap_err();
    assert!(
        err.contains("differs from its artifact or scope inputs"),
        "{err}"
    );

    let matching_observations =
        ScalarApplicationObservations::new(first.view(), None, &first_providers, None)
            .unwrap()
            .with_invocation_roots(&[root])
            .unwrap();
    let matching_conditions = matching_observations.conditions(None, &[]).unwrap();
    closure
        .close_scope(matching_observations, matching_conditions, Ok(None))
        .unwrap();
    closure.finish().unwrap();
}

#[test]
fn entry_result_conflicting_carriers_are_rejected() {
    use bignum::BigInt;
    use numerics::integer_bounds::IntegerBoundStep;
    use semantic_vocabulary::{
        BlockId, ContractId, EdgeId, IntegerSign, IntegerType, IntegerValue, ScalarConditionRole,
        ValueId,
    };
    use terminal_psi::{
        Block, MachineContract, ProofCallableAssociation, ProofDeclarationId,
        ProofScopeDeclaration, RegisterTargetApplicability, ScalarConditionSubject,
        ScalarRangeObservation, ScalarRangeRequirement, TargetMachineCallable, TerminalMachine,
        TerminalMachineResult, Terminator, ValueDeclaration,
    };

    let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let mut module = TerminalModule::declarations();
    let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let entry_id = MachineId::new(1).unwrap();
    let block_id = BlockId::new(1).unwrap();
    let result_val = ValueId::new(1).unwrap();
    let name = identities.intern("const-entry");
    let declaration = ProofDeclarationId(1);
    module.machines.push(TerminalMachine {
        id: entry_id,
        entry: block_id,
        blocks: vec![Block::plain(
            block_id,
            Vec::new(),
            Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: result_val,
                cleanup_actions: Vec::new().into(),
            },
        )]
        .into(),
        contract: MachineContract {
            result: TerminalMachineResult::Scalar(ValueDeclaration {
                id: result_val,
                scalar_type: ScalarType::Integer(u32_ty),
                qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
                secrecy: Default::default(),
            }),
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        attachment: None,
        ranked_scc: None,
        call_formations: Default::default(),
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
    });
    module
        .scalars
        .scalar_applications
        .proof_scope
        .declarations
        .insert(ProofScopeDeclaration::Callable(
            terminal_psi::CheckedMachineDeclaration {
                crypto_round: None,
                machine: terminal_psi::NominalDeclarationIdentity::new(name),
                state: terminal_psi::NominalDeclarationIdentity::new(name),
                semantic_declaration: name,
                parameter_types: Vec::new(),
                callable: name,
                result_type: name,
                contract: [1; 32],
                published_may_suspend: false,
                published_may_block: false,
                specialization: None,
            },
        ));
    module
        .scalars
        .scalar_applications
        .proof_scope
        .callables
        .insert(ProofCallableAssociation::Callable {
            declaration,
            callable: TargetMachineCallable::Machine(entry_id),
        });
    let application = module
        .scalars
        .scalar_applications
        .insert(ScalarApplication::Evaluate {
            entry: TargetMachineCallable::Machine(entry_id),
            scalar_type: ScalarType::Integer(u32_ty),
        })
        .unwrap();
    for scalar_type in [ScalarType::Integer(u32_ty), ScalarType::Integer(u64_ty)] {
        module
            .scalars
            .scalar_applications
            .conditions
            .retain_range(
                ScalarConditionSubject::Application(application),
                ScalarConditionRole::Prerequisite,
                ScalarRangeRequirement::Fixed {
                    minimum: BigInt::from_u64(0),
                    maximum: BigInt::from_u64(100),
                },
                vec![IntegerBoundStep::Observation(
                    ScalarRangeObservation::EntryResult {
                        application,
                        machine: entry_id,
                        result: result_val,
                        scalar_type,
                    },
                )],
            )
            .unwrap();
    }
    module.identities = identities.build();
    let optimization =
        terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    let conflicting_artifact =
        CanonicalTerminalArtifact::from_parts(module, optimization, None).unwrap();

    let providers =
        psi_provider_selections::admit_provider_installation(conflicting_artifact.view(), &[])
            .unwrap();
    let mut observations =
        ScalarApplicationObservations::new(conflicting_artifact.view(), None, &providers, None)
            .unwrap();
    let err = observations
        .record_entry_result(
            application,
            entry_id,
            result_val,
            TerminalScalarValue::Integer {
                scalar_type: u32_ty,
                value: IntegerValue::Unsigned(42),
            },
        )
        .unwrap_err();
    assert!(err.contains("conflicting entry result carriers"), "{err}");
}
