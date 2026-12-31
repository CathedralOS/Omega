//! Blocks that fill every rare side column with real elements. The main roster
//! covers each operation once but leaves most of these lists empty.
use super::psi::{
    self, Block, CompletionReceipt, ContentClaimProjection, ContentTransformationCustody,
    ContentTransformationDerivation, CrashPredicateTerm, Operation, OperationKind, OperationResult,
    OutcomeSpecificCallEvidence, RecordFieldInitializer, RecordFieldValue, ScalarCaseField,
    StructuralAccess, StructuralArgument, StructuralCaseSuccessorEdge, StructuralPathSegment,
    StructuralResultClaimBinding, TerminalAffineCleanupAction, TerminalIdentityIndex, Terminator,
};
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, CanonicalStructuralPathSegment, ClaimId, ContentAlgebra,
    ContentAlgebraKind, ContentConservation, ContentDomainId, ContentPlaceVersion,
    ContentProjectionIdentity, ContentStructuralPlace, ContentTerm, CrashCause, EdgeId,
    EvidenceTermId, MachineId, ObligationId, OperationId, PlaceId, Proposition, PropositionId,
    StructuralCaseId, StructuralDomainId, StructuralFieldId, StructuralTypeId, ValueId,
};

fn path() -> Vec<StructuralPathSegment> {
    vec![StructuralPathSegment::Field(TerminalIdentityIndex(9))]
}
fn argument(place: u64) -> StructuralArgument {
    StructuralArgument {
        place: PlaceId::new(place).unwrap(),
        path: path().into(),
        access: StructuralAccess::SharedBorrow,
    }
}
fn cleanup() -> Vec<TerminalAffineCleanupAction> {
    vec![
        TerminalAffineCleanupAction::DiscardRoot(PlaceId::new(21).unwrap()),
        TerminalAffineCleanupAction::RetireHome(PlaceId::new(u64::MAX).unwrap()),
    ]
}
fn evidence() -> OutcomeSpecificCallEvidence {
    OutcomeSpecificCallEvidence {
        guard: psi::OutcomeSpecificGuard {
            result_type: StructuralTypeId::new(1).unwrap(),
            result_case: StructuralCaseId::new(2).unwrap(),
        },
        position: 3,
        callee_obligation: ObligationId::new(4).unwrap(),
        callee_term: EvidenceTermId::new(5).unwrap(),
        output_field: "kept".into(),
        callee_proposition: PropositionId::new(6).unwrap(),
        instantiated_proposition: PropositionId::new(7).unwrap(),
        output: EvidenceTermId::new(8).unwrap(),
        argument_substitutions: Vec::new(),
        result_substitution: None,
        validity: psi::OutcomeSpecificCallEvidenceValidity {
            result: PlaceId::new(9).unwrap(),
            proposition_dependencies: Vec::new(),
            evidence_interface: psi::EvidenceInterfaceIdentity {
                trait_identity: TerminalIdentityIndex(1),
                arguments: Vec::new(),
                requirements: Vec::new(),
            },
            interface_dependencies: Vec::new(),
        },
        expected_use_count: 0,
        uses: Vec::new(),
    }
}
fn derivation() -> ContentTransformationDerivation {
    let projection = ContentProjectionIdentity {
        domain: ContentDomainId::new(1).unwrap(),
        projection_report_fingerprint: 81,
    };
    let binding = |claim: u64| ContentClaimProjection {
        claim: ClaimId::new(claim).unwrap(),
        projection,
        subject: ContentStructuralPlace {
            root: PlaceId::new(claim * 10).unwrap(),
            version: ContentPlaceVersion::Current,
            segments: Vec::new(),
        },
    };
    let term = |claim| ContentTerm::Projection {
        projection,
        subject: binding(claim).subject,
    };
    ContentTransformationDerivation {
        conservation: ContentConservation::new(
            ContentAlgebra {
                kind: ContentAlgebraKind::IntervalSet,
                parameter: "coordinate-space".into(),
            },
            term(1),
            term(2),
        ),
        lineage_roots: vec![ClaimId::new(1).unwrap()],
        ancestry: Vec::new(),
        inputs: vec![binding(1)],
        outputs: vec![binding(2)],
        custody: ContentTransformationCustody::Derived,
    }
}
fn kinds() -> Vec<OperationKind> {
    let value = ValueId::new(31).unwrap();
    let field = StructuralFieldId::new(32).unwrap();
    let case = StructuralCaseId::new(33).unwrap();
    let place = PlaceId::new(34).unwrap();
    let obligation = ObligationId::new(35).unwrap();
    vec![
        OperationKind::BoundaryCall {
            boundary: BoundaryMachineId::new(36).unwrap(),
            arguments: vec![value].into(),
            structural_arguments: vec![argument(37), argument(38)].into(),
            completion_receipts: vec![CompletionReceipt {
                claim: ClaimId::new(39).unwrap(),
                argument_index: 1,
                path: path().into(),
            }]
            .into(),
            requirement_obligations: vec![obligation].into(),
        },
        OperationKind::CallStructural {
            callee: MachineId::new(40).unwrap(),
            structural_arguments: Default::default(),
            claim_transfers: Default::default(),
            requirement_obligations: Default::default(),
            crash_continuations: Default::default(),
            selected_evidence: vec![evidence()].into(),
        },
        OperationKind::TransformContent {
            source: argument(41),
            parents: vec![argument(42)],
            derivations: vec![derivation()],
        },
        OperationKind::EstablishByteSequenceLiteral {
            destination: place,
            bytes: vec![0, 7, 255],
            qualifications: vec![StructuralDomainId::new(43).unwrap()],
        },
        OperationKind::EstablishScalarCase {
            result_case: case,
            fields: vec![ScalarCaseField {
                field,
                value,
                range_obligation: Some(obligation),
            }],
        },
        OperationKind::EstablishRecord {
            fields: vec![
                RecordFieldInitializer {
                    field,
                    value: RecordFieldValue::Structural(argument(44)),
                },
                RecordFieldInitializer {
                    field: StructuralFieldId::new(45).unwrap(),
                    value: RecordFieldValue::Uninitialized,
                },
            ],
        },
        OperationKind::ScalarStructuralField {
            source: place,
            path: vec![CanonicalStructuralPathSegment::Field(field)],
            field,
        },
    ]
}

pub(super) fn cold_blocks() -> Vec<Block> {
    let edge = EdgeId::new(51).unwrap();
    let claims = vec![ClaimId::new(52).unwrap(), ClaimId::new(53).unwrap()];
    let terminators = [
        Terminator::ReturnUnit {
            edge,
            cleanup_actions: cleanup().into(),
        },
        Terminator::Return {
            edge,
            value: ValueId::new(54).unwrap(),
            cleanup_actions: cleanup().into(),
        },
        Terminator::StructuralCase {
            source: PlaceId::new(55).unwrap(),
            path: path(),
            cases: vec![StructuralCaseSuccessorEdge {
                edge,
                target: BlockId::new(1).unwrap(),
                case: StructuralCaseId::new(56).unwrap(),
                payload_fields: vec![StructuralFieldId::new(57).unwrap()],
                structural_arguments: vec![argument(58)],
                cleanup_actions: cleanup().into(),
            }],
        },
        Terminator::ReturnStructural {
            edge,
            source: PlaceId::new(59).unwrap(),
            returned_claims: vec![StructuralResultClaimBinding {
                claim: claims[0],
                path: path().into(),
            }],
            cleanup_actions: cleanup().into(),
        },
        Terminator::Crash {
            edge,
            cause: CrashCause::Trap,
            site_guard: vec![CrashPredicateTerm::new(Proposition::Atom(
                PropositionId::new(60).unwrap(),
            ))],
            frontier_lower_bound: claims,
        },
    ];
    let mut blocks: Vec<_> = terminators
        .into_iter()
        .zip(1..)
        .map(|(terminator, id)| Block::plain(BlockId::new(id).unwrap(), vec![], terminator))
        .collect();
    blocks[1].operations = kinds()
        .into_iter()
        .zip(1..)
        .map(|(kind, id)| {
            Operation::unsuspended(OperationId::new(id).unwrap(), OperationResult::Unit, kind)
        })
        .collect();
    blocks
}
