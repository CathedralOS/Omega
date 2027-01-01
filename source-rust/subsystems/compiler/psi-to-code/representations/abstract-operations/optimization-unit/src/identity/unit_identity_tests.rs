// We verify that `recompute_psi_optimization_unit_identity` commits the
// Terminal program fingerprint, boundary roster, independent plan operations,
// lowering inputs, provider candidates, accepted facts, and module attachment.

use crate::{
    PsiOptimizationUnit, RuntimeEvidenceCatalog, recompute_psi_optimization_unit_identity,
};
use optimization_core::OptimizationUnitIdentity;
use semantic_vocabulary::{BoundaryMachineId, MachineId, WorkScheduleIdentity};
use std::sync::Arc;
use terminal_psi::{
    BoundaryCompletion, BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryRequirementKind,
    NominalDeclarationIdentity, SemanticFingerprint, TerminalIdentityIndex, TerminalModule,
    TerminalPsiIdentity, VocabularyMarker,
};

fn psi(byte: u8) -> TerminalPsiIdentity {
    TerminalPsiIdentity {
        vocabulary_marker: VocabularyMarker::CURRENT,
        program_fingerprint: SemanticFingerprint::from_bytes([byte; 32]),
    }
}

fn boundary(id: u64) -> BoundaryMachineDeclaration {
    BoundaryMachineDeclaration {
        id: BoundaryMachineId::new(id).unwrap(),
        declaration: None,
        role: terminal_psi::BoundaryDeclarationRole::Callable,
        kind: BoundaryRequirementKind::Machine,
        completion: BoundaryCompletion::NormalReturn,
        numeric_intrinsic: None,
        unconditional_termination: false,
        identity: TerminalIdentityIndex(1),
        owner: NominalDeclarationIdentity::new(TerminalIdentityIndex(2)),
        attachment: None,
        parameter_order: Vec::new(),
        scalar_parameters: Vec::new(),
        scalar_secret_parameters: Vec::new(),
        crash_routes: Vec::new(),
        structural_parameters: Vec::new(),
        result: BoundaryMachineResult::Unit,
        requires: Vec::new(),
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        normal_qualifications: Vec::new(),
        scalar_domain_requirements: Vec::new(),
        scalar_requires: Vec::new(),
        scalar_ensures: Vec::new(),
        result_lifetimes: None,
        reference_outputs: Vec::new(),
        program_local_root_introductions: Vec::new(),
        content_guarantees: Vec::new(),
        fixed_service_reach: Vec::new(),
        service_reach_is_installation_bound: false,
        owning_service: None,
        published_synchronous_entries: Vec::new(),
        published_service_ceiling: Vec::new(),
    }
}

fn unit() -> PsiOptimizationUnit {
    PsiOptimizationUnit {
        identity: OptimizationUnitIdentity::from_canonical_bytes(b"uncomputed test seed"),
        psi: psi(7),
        work_schedule: WorkScheduleIdentity::new(1).unwrap(),
        scope_provider_closure: None,
        lowering_target: None,
        scalar_values_digest: None,
        entry: MachineId::new(1).unwrap(),
        structural_types: Vec::new().into(),
        structural_domains: Arc::new([]),
        services: Arc::new([]),
        root_service_reach: Default::default(),
        boundary_machines: vec![boundary(1)],
        provider_candidates: Vec::new(),
        callables: Default::default(),
        accepted_obligation_facts: Vec::new(),
        identities: Default::default(),
        runtime_evidence: None,
        functions: crate::OptimizationFunctions {
            rows: Vec::new(),
            row_digests: Box::new([]),
            digest: crate::identity::unit_encoding::function_digest(&[]),
        },
    }
}

#[test]
fn unit_identity_commits_the_terminal_program_fingerprint() {
    let original = recompute_psi_optimization_unit_identity(&unit());
    assert_eq!(original, recompute_psi_optimization_unit_identity(&unit()));
    let mut changed = unit();
    changed.psi = psi(8);
    assert_ne!(original, recompute_psi_optimization_unit_identity(&changed));
}

#[test]
fn unit_identity_commits_the_kept_boundary_declarations() {
    let original = recompute_psi_optimization_unit_identity(&unit());
    let mut renamed = unit();
    renamed.boundary_machines[0] = boundary(2);
    assert_ne!(original, recompute_psi_optimization_unit_identity(&renamed));
    let mut widened = unit();
    widened.boundary_machines.push(boundary(2));
    assert_ne!(original, recompute_psi_optimization_unit_identity(&widened));
    let mut dropped = unit();
    dropped.boundary_machines.clear();
    assert_ne!(original, recompute_psi_optimization_unit_identity(&dropped));
}

#[test]
fn independent_plans_bind_operations_even_when_graph_provenance_and_uses_agree() {
    use abstract_operations::{
        AbstractBlock, AbstractFunction, AbstractFunctionResult, AbstractOperation as Op,
        AbstractOperationPlan,
    };
    use semantic_vocabulary::{BlockId, OperationId, ValueId};

    let id = ValueId::new(1).unwrap();
    let second = ValueId::new(2).unwrap();
    let site = OperationId::new(1).unwrap();
    let machine = MachineId::new(1).unwrap();
    let block = BlockId::new(1).unwrap();
    let functions = |operation| {
        vec![AbstractFunction {
            machine,
            attachment: None,
            entry: block,
            parameters: Arc::from([]),
            structural_parameters: Arc::from([]),
            result: AbstractFunctionResult::Unit,
            entry_claims: Arc::from([]),
            block_entry_claims: Arc::from([]),
            published_service_ceiling: Arc::from([]),
            blocks: vec![AbstractBlock {
                block,
                parameters: vec![],
                structural_parameters: vec![],
                operations: vec![operation],
            }],
            place_facts: Default::default(),
            inlined_origins: Default::default(),
            secret_values: Default::default(),
        }]
    };
    let mut plan = AbstractOperationPlan {
        psi: psi(7),
        entry: machine,
        structural_types: vec![].into(),
        boundary_machines: vec![],
        provider_candidates: vec![],
        callables: Default::default(),
        identities: Default::default(),
        proved_value_ranges: Default::default(),
        functions: functions(Op::IntegerLessThan {
            result_type: semantic_vocabulary::ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            ),
            psi_operation: site,
            result: id,
            left: id,
            right: second,
        }),
    };
    let identity = |plan: &AbstractOperationPlan| {
        crate::reconstruct_psi_optimization_unit_seed(plan, WorkScheduleIdentity::new(1).unwrap())
            .unwrap()
            .identity
    };
    let original = identity(&plan);
    assert_eq!(original, identity(&plan.clone()));
    plan.functions = functions(Op::IntegerLessThan {
        result_type: semantic_vocabulary::ScalarType::boolean_storage_type(9).unwrap(),
        psi_operation: site,
        result: id,
        left: id,
        right: second,
    });
    assert_ne!(original, identity(&plan));
    plan.functions = functions(Op::IntegerLessOrEqual {
        result_type: semantic_vocabulary::ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        ),
        psi_operation: site,
        result: id,
        left: id,
        right: second,
    });
    assert_ne!(original, identity(&plan));
    plan.functions = functions(Op::IntegerLessThan {
        result_type: semantic_vocabulary::ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        ),
        psi_operation: site,
        result: id,
        left: second,
        right: id,
    });
    assert_ne!(original, identity(&plan));
    plan.functions.clear();
    assert_ne!(original, identity(&plan));
}

#[test]
fn unit_identity_binds_schedule_entry_scope_geometry_providers_and_facts() {
    use semantic_vocabulary::{ObligationId, OperationId, StructuralTypeId};
    let original = recompute_psi_optimization_unit_identity(&unit());
    let changed = |edit: fn(&mut PsiOptimizationUnit)| {
        let mut seed = unit();
        edit(&mut seed);
        assert_ne!(original, recompute_psi_optimization_unit_identity(&seed));
    };
    changed(|seed| seed.work_schedule = WorkScheduleIdentity::new(2).unwrap());
    changed(|seed| seed.entry = MachineId::new(2).unwrap());
    changed(|seed| seed.scope_provider_closure = Some([0; 32]));
    let mut scoped = unit();
    scoped.scope_provider_closure = Some([1; 32]);
    let first_scope = recompute_psi_optimization_unit_identity(&scoped);
    scoped.scope_provider_closure = Some([2; 32]);
    assert_ne!(
        first_scope,
        recompute_psi_optimization_unit_identity(&scoped)
    );
    changed(|seed| {
        seed.structural_types = vec![terminal_psi::StructuralTypeDeclaration {
            id: StructuralTypeId::new(1).unwrap(),
            declaration_identity: Default::default(),
            identity: TerminalIdentityIndex(1),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            nominal_cleanup: None,
            shape: terminal_psi::StructuralTypeShape::Record {
                fields: vec![],
                storage: terminal_psi::StructuralRecordStorage::Authored(
                    semantic_vocabulary::AuthoredRecordStorage {
                        byte_size: 16,
                        byte_alignment: 8,
                    },
                ),
            },
            requires: vec![],
            scalar_restriction: None,
        }]
        .into()
    });
    changed(|seed| {
        seed.structural_types = seed
            .structural_types
            .clone()
            .with_owned_sequence_bounds(vec![(StructuralTypeId::new(1).unwrap(), 16)])
    });
    changed(|seed| {
        seed.provider_candidates
            .push(terminal_psi::ProviderCandidateConformance {
                boundary: seed.boundary_machines[0].id,
                requirement_identity: TerminalIdentityIndex(1),
                source_requirement_identity: TerminalIdentityIndex(1),
                declaration_application: Default::default(),
                receiving_application: Default::default(),
                receiving_region_arguments: vec![],
                provider_identity: TerminalIdentityIndex(2),
                provider_declaration: NominalDeclarationIdentity::new(TerminalIdentityIndex(2)),
                candidate_identity: TerminalIdentityIndex(3),
                source_candidate_identity: TerminalIdentityIndex(3),
                source_candidate_package_identity: None,
                candidate: seed.entry,
                signature: terminal_psi::ProviderSignature::empty(),
                refinement: terminal_psi::ProviderRefinement::empty(),
            })
    });
    changed(|seed| {
        seed.accepted_obligation_facts
            .push(crate::AcceptedObligationFact::new(
                seed.psi,
                [1; 32],
                seed.entry,
                OperationId::new(1).unwrap(),
                ObligationId::new(1).unwrap(),
                vec![5],
            ))
    });
}

#[test]
fn unit_identity_commits_module_context_attachment() {
    let seed = unit();
    let mut attached = unit();
    attached.runtime_evidence = Some(Arc::new(RuntimeEvidenceCatalog::from_verified_module_in::<
        crate::function_ranges::SingleRange,
    >(
        attached.psi,
        &TerminalModule::for_entry(attached.entry),
    )));
    assert_ne!(
        recompute_psi_optimization_unit_identity(&seed),
        recompute_psi_optimization_unit_identity(&attached)
    );
}
