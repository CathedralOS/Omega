// We test carrier path overlap, scalar-only alias classification, happens-before
// residency-edge verification, and publication-sequence synchronization rules.

use super::*;
use semantic_vocabulary::{
    IntegerSign, IntegerType, OperationId, PlaceId, ScalarType, StructuralCaseId,
    StructuralFieldId, StructuralPlaceKind,
};
use terminal_psi::{
    BindingRelevance, StructuralAccess, StructuralCaseDeclaration, StructuralFieldDeclaration,
    StructuralMultiplicity, StructuralParameterDeclaration, StructuralPathSegment,
    StructuralPlaceDeclaration, TerminalIdentityIndex,
};

#[test]
fn carrier_overlap_preserves_referents_after_a_split_and_uncertain_prefixes() {
    let field = |identity| PathSegment::Field(TerminalIdentityIndex(identity));
    let runtime_index = || PathSegment::RuntimeIndex {
        index: ValueId::new(1).unwrap(),
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    };
    let check = |left: &[PathSegment], right: &[PathSegment], expected| {
        assert_eq!(carrier_paths_may_overlap(left, right), expected);
        assert_eq!(carrier_paths_may_overlap(right, left), expected);
    };

    let fixed = [PathSegment::FixedIndex(0), field(2)];
    let dynamic = [runtime_index(), field(1), PathSegment::Referent];
    check(&fixed, &dynamic[..2], false);
    check(&fixed, &dynamic, true);
    check(&fixed, &fixed[..1], true);
    check(&fixed, &[], true);
    check(&[runtime_index(), field(2)], &dynamic[..2], true);
    check(&fixed, &[PathSegment::FixedIndex(1)], false);
    check(
        &fixed,
        &[PathSegment::FixedIndex(1), PathSegment::Referent],
        true,
    );
    check(
        &[PathSegment::Referent, field(1)],
        &[PathSegment::Referent, field(2)],
        true,
    );
}

fn declaration() -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        id: StructuralTypeId::new(1).unwrap(),
        identity: TerminalIdentityIndex(1),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape: StructuralTypeShape::Sum {
            cases: vec![StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: StructuralCaseId::new(1).unwrap(),
                identity: TerminalIdentityIndex(2),
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: StructuralFieldId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(3),
                    relevance: BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Scalar(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )),
                    storage: None,
                }],
            }],
        },
    }
}

fn may_alias(
    declaration: &StructuralTypeDeclaration,
    fresh: bool,
    path: &[StructuralPathSegment],
) -> bool {
    let query = PlaceId::new(1).unwrap();
    let value = PlaceId::new(2).unwrap();
    let places = vec![StructuralPlaceDeclaration {
        id: value,
        kind: if fresh {
            StructuralPlaceKind::OperationResult {
                producer: OperationId::new(1).unwrap(),
                structural_type: declaration.id,
            }
        } else {
            StructuralPlaceKind::Parameter { position: 1 }
        },
    }];
    let arrivals = vec![StructuralParameterDeclaration {
        place: query,
        position: 0,
        structural_type: declaration.id,
        access: StructuralAccess::SharedBorrow,
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: vec![].into(),
        projected_qualifications: vec![].into(),
        additional_input_qualifications: Vec::new().into(),
    }];
    atomic_projections_may_alias(
        &places,
        std::iter::once(arrivals.as_slice()),
        &AtomicStorageTypes::new(std::slice::from_ref(declaration)),
        query,
        &[],
        value,
        path,
    )
}

#[test]
fn fresh_scalar_values_cannot_lend_separate_atomic_backing() {
    let mut declaration = declaration();
    declaration.descriptor_cleanup = true;
    assert!(
        AtomicStorageTypes::new(std::slice::from_ref(&declaration))
            .contains_only_scalars(declaration.id)
    );
    assert!(!may_alias(&declaration, true, &[]));
    assert!(
        may_alias(&declaration, false, &[]),
        "a mere parameter name proves no fresh storage"
    );
    assert!(
        may_alias(&declaration, true, &[StructuralPathSegment::Referent]),
        "crossing a descriptor is never the scalar home"
    );
}

#[test]
fn atomic_reference_and_unknown_payloads_retain_alias_uncertainty() {
    for mutation in 0..4 {
        let mut declaration = declaration();
        match mutation {
            0 => {
                let StructuralTypeShape::Sum { cases } = &mut declaration.shape else {
                    unreachable!()
                };
                cases[0].fields[0].field_type = StructuralFieldType::Atomic(
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                );
            }
            1 => {
                declaration.shape = StructuralTypeShape::Reference {
                    referent: declaration.id,
                    access: StructuralAccess::SharedBorrow,
                }
            }
            2 => {
                let StructuralTypeShape::Sum { cases } = &mut declaration.shape else {
                    unreachable!()
                };
                cases[0].fields[0].field_type =
                    StructuralFieldType::Structural(StructuralTypeId::new(99).unwrap());
            }
            3 => declaration.owns_linear_claim = true,
            _ => unreachable!(),
        }
        assert!(may_alias(&declaration, true, &[]), "mutation {mutation}");
    }
}

#[test]
fn all_cases_and_closed_children_constrain_storage_reach() {
    let mut outer = declaration();
    let mut child = declaration();
    child.id = StructuralTypeId::new(2).unwrap();
    child.shape = StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
        semantic_vocabulary::BooleanWidth::BYTE,
    ));
    let StructuralTypeShape::Sum { cases } = &mut outer.shape else {
        unreachable!()
    };
    let mut second = cases[0].clone();
    second.id = StructuralCaseId::new(2).unwrap();
    second.fields[0].field_type = StructuralFieldType::Structural(child.id);
    cases.push(second);
    assert!(
        AtomicStorageTypes::new(&[outer.clone(), child.clone()]).contains_only_scalars(outer.id)
    );
    assert!(
        !AtomicStorageTypes::new(std::slice::from_ref(&outer)).contains_only_scalars(outer.id),
        "missing child"
    );
    assert!(
        !AtomicStorageTypes::new(&[outer.clone(), child.clone(), child.clone()])
            .contains_only_scalars(outer.id),
        "ambiguous child"
    );
    child.shape = StructuralTypeShape::Reference {
        referent: outer.id,
        access: StructuralAccess::SharedBorrow,
    };
    assert!(
        !AtomicStorageTypes::new(&[outer.clone(), child.clone()]).contains_only_scalars(outer.id),
        "an inactive case can carry a reference"
    );
    child.shape = StructuralTypeShape::FixedArray {
        element: outer.id,
        length: terminal_psi::ArrayExtent::Literal(1),
    };
    assert!(
        !AtomicStorageTypes::new(&[outer.clone(), child.clone()]).contains_only_scalars(outer.id),
        "recursive graph is unknown"
    );
}

#[test]
fn atomic_alias_queries_share_type_walks_and_still_check_each_path() {
    let mut parent = declaration();
    let mut child = declaration();
    child.id = StructuralTypeId::new(87).unwrap();
    let StructuralTypeShape::Sum { cases } = &mut parent.shape else {
        unreachable!()
    };
    cases[0].fields[0].field_type = StructuralFieldType::Structural(child.id);
    let mut second = cases[0].clone();
    second.id = StructuralCaseId::new(2).unwrap();
    cases.push(second);
    let parent_id = parent.id;
    let child_id = child.id;
    // Deliberately sparse and out of order. Both paths share the same child.
    let declarations = [child, parent];
    let types = AtomicStorageTypes::new(&declarations);
    let left = PlaceId::new(1).unwrap();
    let right = PlaceId::new(2).unwrap();
    let places = [StructuralPlaceDeclaration {
        id: right,
        kind: StructuralPlaceKind::OperationResult {
            producer: OperationId::new(1).unwrap(),
            structural_type: parent_id,
        },
    }];
    let may_alias = |path: &[StructuralPathSegment]| {
        atomic_projections_may_alias(&places, std::iter::empty(), &types, left, &[], right, path)
    };
    assert!(may_alias(&[StructuralPathSegment::Referent]));
    assert!(types.rows.get().is_none());
    assert!(!may_alias(&[]));
    assert_eq!(types.classified.get(), 2);
    assert!(types.contains_only_scalars(child_id));
    assert!(!may_alias(&[]));
    assert!(may_alias(&[StructuralPathSegment::Referent]));
    assert_eq!(types.classified.get(), 2);
}

#[test]
fn failed_scalar_classifications_are_scoped_to_the_exact_roster() {
    let mut parent = declaration();
    let mut child = declaration();
    child.id = StructuralTypeId::new(2).unwrap();
    let parent_id = parent.id;
    let child_id = child.id;
    parent.shape = StructuralTypeShape::FixedArray {
        element: child_id,
        length: terminal_psi::ArrayExtent::Literal(1),
    };
    let mut recursive = child.clone();
    recursive.shape = StructuralTypeShape::FixedArray {
        element: parent_id,
        length: terminal_psi::ArrayExtent::Literal(1),
    };
    let cycle = [parent.clone(), recursive];
    let types = AtomicStorageTypes::new(&cycle);
    assert!(!types.contains_only_scalars(parent_id));
    assert!(!types.contains_only_scalars(child_id));
    assert!(!types.contains_only_scalars(parent_id));
    assert_eq!(types.classified.get(), 2);

    let missing = AtomicStorageTypes::new(std::slice::from_ref(&parent));
    assert!(!missing.contains_only_scalars(parent_id));
    assert!(!missing.contains_only_scalars(parent_id));
    assert_eq!(missing.classified.get(), 1);
    let ambiguous = [child.clone(), parent.clone(), child.clone()];
    assert!(!AtomicStorageTypes::new(&ambiguous).contains_only_scalars(parent_id));
    assert!(AtomicStorageTypes::new(&[parent, child]).contains_only_scalars(parent_id));
}

fn operation(edge: AtomicResidencyEdge) -> AbstractOperation {
    AbstractOperation::AtomicEvent {
        psi_operation: OperationId::new(1).unwrap(),
        event: AbstractAtomicEvent::ReadModifyWrite {
            location: AbstractAtomicLocation {
                root: PlaceId::new(1).unwrap(),
                path: vec![PathSegment::Field(terminal_psi::TerminalIdentityIndex(1))],
            },
            operation: AbstractAtomicReadModifyWrite::FetchAnd,
            ordering: MemoryOrdering::Receive,
            operand: ValueId::new(1).unwrap(),
            prior: AbstractResult {
                value: ValueId::new(2).unwrap(),
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
                ),
            },
        },
        resident_obligation: None,
        reads_from: Some(edge.clone()),
        modification_after: Some(edge),
    }
}

fn alternatives() -> AtomicResidencyEdge {
    AtomicResidencyEdge::PathAlternatives {
        sources: vec![
            AtomicResidencySource::Initial,
            AtomicResidencySource::Write {
                operation: OperationId::new(1).unwrap(),
            },
        ],
    }
}

fn replay(
    edge: AtomicResidencyEdge,
    backedge: impl Fn(PlaceId) -> (PlaceId, Vec<PathSegment>),
) -> Option<(BlockId, usize, AtomicCoherenceViolation)> {
    let entry = BlockId::new(1).unwrap();
    let repeated = BlockId::new(2).unwrap();
    let operation = operation(edge);
    let blocks = [(entry, Vec::new()), (repeated, vec![&operation])];
    let predecessors = [(repeated, vec![entry, repeated])];
    let dominators: [(BlockId, &[BlockId]); 2] =
        [(entry, &[entry]), (repeated, &[entry, repeated])];
    happens_before_atomic_coherence_violation(
        &blocks,
        &predecessors,
        |producer, consumer| {
            dominators
                .iter()
                .find(|(block, _)| *block == consumer)
                .is_some_and(|(_, set)| set.contains(&producer))
        },
        entry,
        |source, _, root| {
            Some(if source == repeated {
                backedge(root)
            } else {
                (root, Vec::new())
            })
        },
        |_, _, _, _| false,
        |_, _, _| None,
    )
}

#[test]
fn reaching_writes_keep_sibling_projections_separate_and_reject_missing_predecessors() {
    let entry = BlockId::new(1).unwrap();
    let left = BlockId::new(2).unwrap();
    let right = BlockId::new(3).unwrap();
    let join = BlockId::new(4).unwrap();
    let missing = BlockId::new(5).unwrap();
    let reader = operation(AtomicResidencyEdge::InitialResidency);
    let blocks = [
        (entry, vec![]),
        (left, vec![]),
        (right, vec![]),
        (join, vec![&reader]),
    ];
    let check = |incoming| {
        let predecessors = [(left, vec![entry]), (right, vec![entry]), (join, incoming)];
        happens_before_atomic_coherence_violation(
            &blocks,
            &predecessors,
            |_, _| false,
            entry,
            |source, target, root| {
                // Both branches reach the same entry coordinate via distinct paths.
                let path = if source == entry {
                    vec![PathSegment::FixedIndex(target.get())]
                } else {
                    Vec::new()
                };
                Some((root, path))
            },
            |_, _, _, _| false,
            |_, _, _| None,
        )
    };
    assert_eq!(check(vec![left, right]), None);
    assert_eq!(
        check(vec![left, missing, right]),
        Some((
            join,
            0,
            AtomicCoherenceViolation::ReadsFrom(AtomicEdgeViolation::InitialResidencyAfterWrite)
        ))
    );
}

#[test]
fn loop_retains_initial_and_previous_iteration_residency() {
    assert_eq!(replay(alternatives(), |root| (root, Vec::new())), None);
}

#[test]
fn loop_cannot_claim_only_its_previous_iteration_write() {
    let edge = AtomicResidencyEdge::Write {
        operation: OperationId::new(1).unwrap(),
    };
    assert!(replay(edge, |root| (root, Vec::new())).is_some());
}

#[test]
fn alternatives_cannot_add_a_non_reaching_writer() {
    let edge = AtomicResidencyEdge::PathAlternatives {
        sources: vec![
            AtomicResidencySource::Initial,
            AtomicResidencySource::Write {
                operation: OperationId::new(99).unwrap(),
            },
        ],
    };
    assert!(replay(edge, |root| (root, Vec::new())).is_some());
}

#[test]
fn alternatives_reject_changed_backedge_storage() {
    assert!(replay(alternatives(), |_| (PlaceId::new(2).unwrap(), Vec::new())).is_some());
    assert!(replay(alternatives(), |root| (root, vec![PathSegment::Referent])).is_some());
}

#[test]
fn residency_claims_require_one_event_per_claimed_operation() {
    let block = BlockId::new(1).unwrap();
    let AbstractOperation::AtomicEvent { event, .. } =
        operation(AtomicResidencyEdge::InitialResidency)
    else {
        unreachable!();
    };
    let row = |number, position| AtomicEventInfo {
        psi_operation: OperationId::new(number).unwrap(),
        block,
        position,
        event: &event,
    };
    let first = row(2, 1);
    let middle = row(3, 2);
    let last = row(4, 0);
    let mut scratch = ReachingWritesScratch::default();
    scratch.reached.extend([
        ReachingWrite::Atomic(block, 0),
        ReachingWrite::Atomic(block, 1),
    ]);
    let edge = AtomicResidencyEdge::PathAlternatives {
        sources: [first, last]
            .map(|writer| AtomicResidencySource::Write {
                operation: writer.psi_operation,
            })
            .into(),
    };
    let mut check = |events: &[AtomicEventInfo<'_>]| {
        residency_edge_violation(&event, &edge, block, 3, events, &mut scratch, &|_, _| false)
    };
    let unresolved = |writer: AtomicEventInfo<'_>| {
        Some(AtomicEdgeViolation::Unresolved {
            claimed: writer.psi_operation,
        })
    };
    assert_eq!(check(&[first, middle, middle, last]), None);
    assert_eq!(check(&[first, first, last]), unresolved(first));
    assert_eq!(check(&[first, last, last]), unresolved(last));
    assert_eq!(check(&[middle, last]), unresolved(first));
    assert_eq!(check(&[first, middle]), unresolved(last));
    assert_eq!(check(&[first, row(5, 3)]), unresolved(last));
}

#[test]
fn residency_claims_cover_the_exact_reaching_set_across_word_boundaries() {
    let block = BlockId::new(1).unwrap();
    let AbstractOperation::AtomicEvent { event, .. } =
        operation(AtomicResidencyEdge::InitialResidency)
    else {
        unreachable!();
    };
    let writer = OperationId::new(2).unwrap();
    let events = [AtomicEventInfo {
        psi_operation: writer,
        block,
        position: 0,
        event: &event,
    }];
    let mut scratch = ReachingWritesScratch::default();
    let check = |scratch: &mut ReachingWritesScratch, sources| {
        residency_edge_violation(
            &event,
            &AtomicResidencyEdge::PathAlternatives { sources },
            block,
            1,
            &events,
            scratch,
            &|_, _| false,
        )
    };
    let invalid = Some(AtomicEdgeViolation::InvalidPathAlternatives);
    let write = AtomicResidencySource::Write { operation: writer };
    let effect = |number| AtomicResidencySource::AfterEffect {
        operation: OperationId::new(number).unwrap(),
    };
    scratch.reached = vec![
        ReachingWrite::Atomic(block, 0),
        ReachingWrite::Effect(OperationId::new(1).unwrap()),
    ];
    assert_eq!(check(&mut scratch, vec![write, effect(1)]), None);
    assert_eq!(check(&mut scratch, vec![effect(1), write]), invalid);
    let unknown = OperationId::new(99).unwrap();
    assert_eq!(
        check(
            &mut scratch,
            vec![
                AtomicResidencySource::Initial,
                AtomicResidencySource::Write { operation: unknown }
            ]
        ),
        Some(AtomicEdgeViolation::Unresolved { claimed: unknown })
    );

    for count in [32, 64, 65, 130, 65] {
        scratch.reached = (1..=count)
            .map(|number| ReachingWrite::Effect(OperationId::new(number).unwrap()))
            .collect();
        assert_eq!(check(&mut scratch, (1..=count).map(effect).collect()), None);
        assert_eq!(
            check(&mut scratch, (1..count).map(effect).collect()),
            invalid
        );
        assert_eq!(
            check(&mut scratch, (1..=count + 1).map(effect).collect()),
            invalid
        );
    }
}

#[test]
fn alternatives_must_be_canonical_and_nontrivial() {
    for sources in [
        vec![AtomicResidencySource::Initial],
        vec![
            AtomicResidencySource::Initial,
            AtomicResidencySource::Initial,
        ],
        vec![
            AtomicResidencySource::Write {
                operation: OperationId::new(1).unwrap(),
            },
            AtomicResidencySource::Initial,
        ],
    ] {
        assert!(
            replay(AtomicResidencyEdge::PathAlternatives { sources }, |root| (
                root,
                Vec::new()
            ))
            .is_some()
        );
    }
}

#[test]
fn alternatives_reject_a_defined_writer_that_cannot_reach_the_loop() {
    let entry = BlockId::new(1).unwrap();
    let repeated = BlockId::new(2).unwrap();
    let exit = BlockId::new(3).unwrap();
    let writer = OperationId::new(99).unwrap();
    let after_loop = AbstractOperation::AtomicEvent {
        psi_operation: writer,
        event: AbstractAtomicEvent::Store {
            location: AbstractAtomicLocation {
                root: PlaceId::new(1).unwrap(),
                path: vec![PathSegment::Field(terminal_psi::TerminalIdentityIndex(1))],
            },
            ordering: MemoryOrdering::Publish,
            value: ValueId::new(1).unwrap(),
        },
        resident_obligation: None,
        reads_from: None,
        modification_after: Some(AtomicResidencyEdge::Write {
            operation: OperationId::new(1).unwrap(),
        }),
    };
    let predecessors = [(repeated, vec![entry, repeated]), (exit, vec![repeated])];
    let dominators: [(BlockId, &[BlockId]); 3] = [
        (entry, &[entry]),
        (repeated, &[entry, repeated]),
        (exit, &[entry, repeated, exit]),
    ];
    let check = |edge| {
        let repeated_operation = operation(edge);
        let blocks = [
            (entry, Vec::new()),
            (repeated, vec![&repeated_operation]),
            (exit, vec![&after_loop]),
        ];
        happens_before_atomic_coherence_violation(
            &blocks,
            &predecessors,
            |producer, consumer| {
                dominators
                    .iter()
                    .find(|(block, _)| *block == consumer)
                    .is_some_and(|(_, set)| set.contains(&producer))
            },
            entry,
            |_, _, root| Some((root, Vec::new())),
            |_, _, _, _| false,
            |_, _, _| None,
        )
    };
    assert_eq!(check(alternatives()), None);
    let claimed = AtomicResidencyEdge::PathAlternatives {
        sources: vec![
            AtomicResidencySource::Initial,
            AtomicResidencySource::Write { operation: writer },
        ],
    };
    assert_eq!(
        check(claimed),
        Some((
            repeated,
            0,
            AtomicCoherenceViolation::ReadsFrom(AtomicEdgeViolation::InvalidPathAlternatives)
        ))
    );
}

#[test]
fn publication_sequence_continues_through_rmws_and_breaks_at_plain_no_ordering_store() {
    let loc = AbstractAtomicLocation {
        root: PlaceId::new(1).unwrap(),
        path: Vec::new(),
    };
    let other_loc = AbstractAtomicLocation {
        root: PlaceId::new(2).unwrap(),
        path: Vec::new(),
    };
    let op = |n| OperationId::new(n).unwrap();
    let value = ValueId::new(1).unwrap();
    let res = AbstractResult {
        value: ValueId::new(2).unwrap(),
        scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap()),
    };

    let publish_store = AbstractAtomicEvent::Store {
        location: loc.clone(),
        ordering: MemoryOrdering::Publish,
        value,
    };
    let relaxed_rmw_add = AbstractAtomicEvent::ReadModifyWrite {
        location: loc.clone(),
        operation: AbstractAtomicReadModifyWrite::FetchAdd,
        ordering: MemoryOrdering::NoOrdering,
        operand: value,
        prior: res,
    };
    let relaxed_swap = AbstractAtomicEvent::Swap {
        location: loc.clone(),
        ordering: MemoryOrdering::NoOrdering,
        value,
        prior: res,
    };
    let relaxed_cmpxchg = AbstractAtomicEvent::CompareExchange {
        location: loc.clone(),
        success: MemoryOrdering::NoOrdering,
        failure: MemoryOrdering::NoOrdering,
        expected: value,
        replacement: value,
        observed: res,
    };
    let plain_relaxed_store = AbstractAtomicEvent::Store {
        location: loc.clone(),
        ordering: MemoryOrdering::NoOrdering,
        value,
    };
    let receive_load = AbstractAtomicEvent::Load {
        location: loc.clone(),
        ordering: MemoryOrdering::Receive,
        result: res,
    };
    let relaxed_load = AbstractAtomicEvent::Load {
        location: loc.clone(),
        ordering: MemoryOrdering::NoOrdering,
        result: res,
    };
    let other_receive_load = AbstractAtomicEvent::Load {
        location: other_loc,
        ordering: MemoryOrdering::Receive,
        result: res,
    };

    // Positive 1: Publish store -> NoOrdering FetchAdd -> NoOrdering Swap ->
    // NoOrdering CompareExchange -> Receive load synchronizes with the heading Publish.
    let rmw_chain = [
        PublicationTraceEvent {
            id: op(1),
            event: &publish_store,
            reads_from: None,
            preceded_by_publish_fence: false,
            followed_by_receive_fence: false,
        },
        PublicationTraceEvent {
            id: op(2),
            event: &relaxed_rmw_add,
            reads_from: Some(op(1)),
            preceded_by_publish_fence: false,
            followed_by_receive_fence: false,
        },
        PublicationTraceEvent {
            id: op(3),
            event: &relaxed_swap,
            reads_from: Some(op(2)),
            preceded_by_publish_fence: false,
            followed_by_receive_fence: false,
        },
        PublicationTraceEvent {
            id: op(4),
            event: &relaxed_cmpxchg,
            reads_from: Some(op(3)),
            preceded_by_publish_fence: false,
            followed_by_receive_fence: false,
        },
        PublicationTraceEvent {
            id: op(5),
            event: &receive_load,
            reads_from: Some(op(4)),
            preceded_by_publish_fence: false,
            followed_by_receive_fence: false,
        },
    ];
    assert!(publication_synchronizes_with(&rmw_chain, op(1), op(5)));

    // Negative 1: a separate plain NoOrdering store breaks the publication sequence.
    let broken_by_store = [
        PublicationTraceEvent {
            id: op(1),
            event: &publish_store,
            reads_from: None,
            preceded_by_publish_fence: false,
            followed_by_receive_fence: false,
        },
        PublicationTraceEvent {
            id: op(2),
            event: &relaxed_rmw_add,
            reads_from: Some(op(1)),
            preceded_by_publish_fence: false,
            followed_by_receive_fence: false,
        },
        PublicationTraceEvent {
            id: op(3),
            event: &plain_relaxed_store,
            reads_from: Some(op(2)),
            preceded_by_publish_fence: false,
            followed_by_receive_fence: false,
        },
        PublicationTraceEvent {
            id: op(4),
            event: &receive_load,
            reads_from: Some(op(3)),
            preceded_by_publish_fence: false,
            followed_by_receive_fence: false,
        },
    ];
    assert!(!publication_synchronizes_with(
        &broken_by_store,
        op(1),
        op(4)
    ));

    // Positive 2: Publish fence + NoOrdering store -> NoOrdering RMW ->
    // NoOrdering load + Receive fence synchronizes.
    let fence_headed = [
        PublicationTraceEvent {
            id: op(1),
            event: &plain_relaxed_store,
            reads_from: None,
            preceded_by_publish_fence: true,
            followed_by_receive_fence: false,
        },
        PublicationTraceEvent {
            id: op(2),
            event: &relaxed_rmw_add,
            reads_from: Some(op(1)),
            preceded_by_publish_fence: false,
            followed_by_receive_fence: false,
        },
        PublicationTraceEvent {
            id: op(3),
            event: &relaxed_load,
            reads_from: Some(op(2)),
            preceded_by_publish_fence: false,
            followed_by_receive_fence: true,
        },
    ];
    assert!(publication_synchronizes_with(&fence_headed, op(1), op(3)));

    // Negative 2: NoOrdering store without a publish fence does not head a publication sequence.
    let no_publish_fence = [
        PublicationTraceEvent {
            id: op(1),
            event: &plain_relaxed_store,
            reads_from: None,
            preceded_by_publish_fence: false,
            followed_by_receive_fence: false,
        },
        PublicationTraceEvent {
            id: op(2),
            event: &receive_load,
            reads_from: Some(op(1)),
            preceded_by_publish_fence: false,
            followed_by_receive_fence: false,
        },
    ];
    assert!(!publication_synchronizes_with(
        &no_publish_fence,
        op(1),
        op(2)
    ));

    // Negative 3: NoOrdering load without a receive fence does not synchronize.
    let no_receive_fence = [
        PublicationTraceEvent {
            id: op(1),
            event: &publish_store,
            reads_from: None,
            preceded_by_publish_fence: false,
            followed_by_receive_fence: false,
        },
        PublicationTraceEvent {
            id: op(2),
            event: &relaxed_load,
            reads_from: Some(op(1)),
            preceded_by_publish_fence: false,
            followed_by_receive_fence: false,
        },
    ];
    assert!(!publication_synchronizes_with(
        &no_receive_fence,
        op(1),
        op(2)
    ));

    // Negative 4: different atomic locations never synchronize.
    let different_location = [
        PublicationTraceEvent {
            id: op(1),
            event: &publish_store,
            reads_from: None,
            preceded_by_publish_fence: false,
            followed_by_receive_fence: false,
        },
        PublicationTraceEvent {
            id: op(2),
            event: &other_receive_load,
            reads_from: Some(op(1)),
            preceded_by_publish_fence: false,
            followed_by_receive_fence: false,
        },
    ];
    assert!(!publication_synchronizes_with(
        &different_location,
        op(1),
        op(2)
    ));
}
