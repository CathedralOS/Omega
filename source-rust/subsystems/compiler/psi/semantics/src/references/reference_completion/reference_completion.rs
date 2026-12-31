// Reference-completion and loan-disposal judgments for Terminal Psi.
//
// This module owns three related checks over descriptor lifetimes and flow
// graphs:
// - `disposed_reference_on_return` walks every path from a loan's formation
//   block to a return cut to verify that every surviving carrier name is
//   explicitly disposed by edge cleanup (without being forwarded across the
//   edge) or has ended past its last use.
// - `validate_reference_result_completion` checks a flat table of
//   `ReferenceCompletionOccurrence` rows for duplicate identities, missing
//   parents, cyclic ancestry, undisposed intermediate parents on paths to
//   returned/caller-storage occurrences, and surviving children of closing
//   parents.
// - `call_lifetimes` and `loan_sources` compute retained post-call input loans
//   and resolve immediate `BorrowedLoanSources` for views, references, and
//   provider outputs.

// We only validate completion and disposal invariants over prepared descriptor
// lifetimes and flow graphs; we never mutate IR, insert cleanup actions, or
// allocate new loans.

mod call_lifetimes;
mod loan_sources;

pub(crate) use call_lifetimes::callee_may_store_references_indexed;
pub(crate) use call_lifetimes::reference_call_lifetimes_indexed_with_flags;
pub use call_lifetimes::{
    CallLifetimeIndex, RetainedCallLoan, callee_may_store_references, reference_call_lifetimes,
    reference_call_lifetimes_indexed,
};
pub(crate) use loan_sources::provider_loan_access_indexed;
pub use loan_sources::{
    BorrowedLoanSource, BorrowedLoanSources, borrowed_contents_loan_sources, borrowed_loan_source,
    borrowed_loan_sources, incoming_view_occurrence, incoming_view_query, provider_write_footprint,
};

use crate::descriptor_lifetimes::{DescriptorLifetime, DescriptorPosition, StructuralTypeIndex};
use crate::descriptor_results::FlatIdSet;
#[cfg(test)]
use crate::{descriptor_lifetimes::DescriptorFlowStep, descriptor_results::FlatIdMap};
#[cfg(test)]
use semantic_vocabulary::StructuralTypeId;
use semantic_vocabulary::{BlockId, PlaceId};
use std::cell::OnceCell;
use terminal_psi::{
    StructuralAccess, StructuralPathSegment, StructuralTypeDeclaration, TerminalAffineCleanupAction,
};

pub struct ReferenceCompletionOccurrence<'a, Identity> {
    pub identity: &'a Identity,
    pub parents: Vec<&'a Identity>, // Immediate parent loan identities this occurrence descends from.
    pub returned: bool, // True when this loan escapes via the machine's normal return value.
    pub in_caller_storage: bool, // True when this loan resides in caller-owned storage across return.
    pub disposed: bool, // True when every path to return disposes this occurrence's carriers.
}

/// Determine whether every path from this loan's formation to this return
/// closes all its remaining carrier names. An edge closes a path by explicit
/// cleanup; an edge captures its arguments before cleanup, so a forwarded name
/// keeps the path open. A path also closes where the loan's last use has
/// passed: no carrier name survives there on any arrival and the loan is no
/// longer live, so its loan has ended (ownership.md: a local's loan closes
/// after its last use).
pub fn disposed_reference_on_return(
    machine: &terminal_psi::TerminalMachine,
    types: &[StructuralTypeDeclaration],
    lifetime: &DescriptorLifetime,
    formed_in: BlockId,
    at: DescriptorPosition,
    cleanup: &[TerminalAffineCleanupAction],
    flow: Option<&impl crate::descriptor_lifetimes::DescriptorSteps>,
) -> bool {
    // An empty intersection at a join proves no release: a different arrival
    // can still owe the loan. A closing cut must name actual authority there
    // and dispose every spelling that can survive on any arrival.
    let type_index = OnceCell::new();
    let closes_names = |position, actions: &[TerminalAffineCleanupAction]| {
        lifetime
            .authorized
            .get(&position)
            .is_some_and(|names| !names.is_empty())
            && lifetime.surviving.get(&position).is_some_and(|names| {
                !names.is_empty()
                    && names.iter().all(|name| {
                        let index = type_index.get_or_init(|| StructuralTypeIndex::new(types));
                        machine
                            .structural_place_type(name.root)
                            .and_then(|root| index.descriptor_path(root, &name.path))
                            .is_some_and(|path| {
                                cleanup_disposes_reference(actions, name.root, &path)
                            })
                    })
            })
    };
    if lifetime
        .surviving
        .get(&at)
        .is_some_and(|names| !names.is_empty())
    {
        return closes_names(at, cleanup);
    }
    // A cut ends the loan without cleanup once no name can carry it there and
    // nothing later demands it.
    let ended = |position: DescriptorPosition| {
        !lifetime.live.contains(&position)
            && !lifetime
                .surviving
                .get(&position)
                .is_some_and(|value| !FlatIdSet::is_empty(value))
            && !lifetime
                .authorized
                .get(&position)
                .is_some_and(|value| !FlatIdSet::is_empty(value))
            && !lifetime
                .demanded
                .get(&position)
                .is_some_and(|value| !FlatIdSet::is_empty(value))
    };
    let Some(flow) = flow else { return false };
    if formed_in == at.0 {
        return ended(at);
    }
    let Some(start) = machine.block_slot(formed_in) else {
        return false;
    };
    let mut pending = crate::slot_worklist::SlotWorklist::default();
    pending.enqueue_slot(start);
    let mut found_end = false;
    while let Some(slot) = pending.pop() {
        let block = &machine.blocks[slot];
        let Ok(end) = u32::try_from(block.operations.len()) else {
            return false;
        };
        let before = (block.id, end);
        if ended(before) {
            found_end = true;
            continue;
        }
        let Some(step) = flow.get(&before) else {
            return false;
        };
        for (identity, target) in block.terminator.successor_edge_iter() {
            let Some(edge) = step
                .successors
                .iter()
                .find(|edge| edge.edge == Some(identity) && edge.target.0 == target)
            else {
                return false;
            };
            let closed = block
                .terminator
                .cleanup_rosters()
                .any(|(id, actions)| id == identity && closes_names(before, actions))
                && lifetime
                    .surviving
                    .get(&before)
                    .is_some_and(|names| edge.transport_locations(names, false, true).is_empty());
            // Every edge needs its own flow and cleanup evidence. Only the
            // remaining walk from an open target can be shared.
            if closed {
                found_end = true;
            } else if target == at.0 {
                if !ended(at) {
                    return false;
                }
                found_end = true;
            } else if let Some(slot) = machine.block_slot(target) {
                pending.enqueue_slot(slot);
            } else {
                return false;
            }
        }
    }
    found_end
}

#[cfg(test)]
#[test]
fn reference_disposal_checks_both_edges_to_a_sparse_block() {
    use crate::descriptor_lifetimes::DescriptorFlowEdge;
    use semantic_vocabulary::{ContractId, EdgeId, MachineId, ScalarType, ValueId};
    use terminal_psi::{
        Block, MachineContract, SuccessorEdge, TerminalMachine, Terminator, ValueDeclaration,
    };

    let entry = BlockId::new(1).unwrap();
    let join = BlockId::new((1u64 << 48) + 1).unwrap();
    let exit = BlockId::new(3).unwrap();
    let condition = ValueDeclaration {
        id: ValueId::new(1).unwrap(),
        scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        qualifications: Default::default(),
        secrecy: Default::default(),
    };
    let successor = |edge, target| SuccessorEdge {
        edge: EdgeId::new(edge).unwrap(),
        target,
        arguments: vec![].into(),
        erased_arguments: vec![].into(),
        erased_proof_arguments: vec![].into(),
        structural_arguments: vec![].into(),
        cleanup_actions: vec![].into(),
    };
    let branch = |when_true, when_false| Terminator::Conditional {
        condition: condition.id,
        when_true,
        when_false,
    };
    let machine = TerminalMachine {
        id: MachineId::new(1).unwrap(),
        contract: MachineContract::empty(ContractId::new(1).unwrap()),
        attachment: None,
        ranked_scc: None,
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        call_formations: vec![].into(),
        structural_places: vec![].into(),
        block_entry_claims: vec![].into(),
        loan_completions: vec![].into(),
        content_identity_reshuffles: vec![].into(),
        content_partition_compositions: vec![].into(),
        entry,
        blocks: vec![
            Block::plain(
                entry,
                vec![condition],
                branch(successor(1, join).into(), successor(2, join).into()),
            ),
            Block::plain(
                join,
                vec![],
                branch(successor(3, entry).into(), successor(4, exit).into()),
            ),
            Block::plain(
                exit,
                vec![],
                Terminator::ReturnUnit {
                    edge: EdgeId::new(5).unwrap(),
                    cleanup_actions: vec![].into(),
                },
            ),
        ]
        .into(),
    };
    let edge = |id, target| DescriptorFlowEdge {
        edge: Some(EdgeId::new(id).unwrap()),
        target: (target, 0),
        borrowed_header_ends: std::sync::Arc::from([]),
        definitions: vec![],
        effects: vec![],
        parameters: vec![],
        bindings: vec![],
    };
    let mut flow = FlatIdMap::new();
    flow.insert(
        (entry, 0),
        DescriptorFlowStep {
            successors: vec![edge(1, join), edge(2, join)],
            ..DescriptorFlowStep::default()
        },
    );
    flow.insert(
        (join, 0),
        DescriptorFlowStep {
            successors: vec![edge(3, entry), edge(4, exit)],
            ..DescriptorFlowStep::default()
        },
    );
    let mut lifetime =
        DescriptorLifetime::retained_live_only([(entry, 0), (join, 0)].into_iter().collect());
    let disposed = |lifetime: &DescriptorLifetime, flow: &FlatIdMap<_, _>| {
        disposed_reference_on_return(&machine, &[], lifetime, entry, (exit, 0), &[], Some(flow))
    };
    assert!(disposed(&lifetime, &flow));
    lifetime.live.insert((exit, 0));
    assert!(!disposed(&lifetime, &flow));
    lifetime.live.remove(&(exit, 0));
    // The target is already pending but the second edge still needs its own evidence.
    flow.get_mut(&(entry, 0)).unwrap().successors.pop();
    assert!(!disposed(&lifetime, &flow));
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReferenceCompletionError {
    DuplicateOccurrence,
    MissingParent,
    CyclicAncestry,
    UndisposedParent,
    SurvivingChild,
}

impl ReferenceCompletionError {
    pub const fn description(self) -> &'static str {
        match self {
            Self::DuplicateOccurrence => "reference completion has duplicate occurrence identities",
            Self::MissingParent => "reference completion lost an immediate parent",
            Self::CyclicAncestry => "reference completion has cyclic ancestry",
            Self::UndisposedParent => {
                "reference completion does not dispose an intermediate parent"
            }
            Self::SurvivingChild => "reference completion leaves a child of a closing parent live",
        }
    }
}

fn lookup_occurrence<'a, Row, Identity: Ord + 'a>(
    rows: &[Row],
    target: &Identity,
    identity: impl Fn(&Row) -> &'a Identity,
) -> Option<usize> {
    match target.cmp(identity(rows.first()?)) {
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => {}
    }
    let last = rows.len() - 1;
    match target.cmp(identity(&rows[last])) {
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Equal => return Some(last),
        std::cmp::Ordering::Less => {}
    }
    if last <= 1 {
        return None;
    }
    rows[1..last]
        .binary_search_by(|row| identity(row).cmp(target))
        .ok()
        .map(|slot| slot + 1)
}

pub fn validate_reference_result_completion<Identity: Ord>(
    occurrences: &[ReferenceCompletionOccurrence<'_, Identity>],
) -> Result<(), ReferenceCompletionError> {
    if occurrences.is_empty() {
        return Ok(());
    }

    // Ordered rows are their own index. For shuffled input keep each identity
    // beside its original position so searches avoid chasing row indices.
    let mut index = Vec::new();
    if !occurrences
        .windows(2)
        .all(|pair| pair[0].identity < pair[1].identity)
    {
        index.extend(
            occurrences
                .iter()
                .enumerate()
                .map(|(position, row)| (row.identity, position)),
        );
        index.sort_unstable_by_key(|&(identity, _)| identity);
        if index.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(ReferenceCompletionError::DuplicateOccurrence);
        }
    }
    let position_of = |target: &Identity| {
        if index.is_empty() {
            lookup_occurrence(occurrences, target, |row| row.identity)
        } else {
            lookup_occurrence(&index, target, |&(identity, _)| identity).map(|slot| index[slot].1)
        }
    };

    let mut visited = vec![0u8; occurrences.len()];
    let mut closing = vec![false; occurrences.len()];
    let mut any_closing = false;
    let mut pending = Vec::new();
    for (position, occurrence) in occurrences
        .iter()
        .enumerate()
        .filter(|(_, occurrence)| occurrence.returned || occurrence.in_caller_storage)
    {
        if occurrence.disposed {
            return Err(ReferenceCompletionError::UndisposedParent);
        }
        pending.clear();
        pending.push((position, false));
        while let Some((position, completed)) = pending.pop() {
            if completed {
                visited[position] = 2;
                continue;
            }
            match visited[position] {
                1 => return Err(ReferenceCompletionError::CyclicAncestry),
                2 => continue,
                _ => {}
            }
            visited[position] = 1;
            pending.push((position, true));
            for parent in occurrences[position].parents.iter().rev() {
                let parent_position =
                    position_of(parent).ok_or(ReferenceCompletionError::MissingParent)?;
                let parent = &occurrences[parent_position];
                if !parent.in_caller_storage && (!parent.disposed || parent.returned) {
                    return Err(ReferenceCompletionError::UndisposedParent);
                }
                let marks_closing = !parent.in_caller_storage;
                closing[parent_position] = marks_closing;
                any_closing |= marks_closing;
                pending.push((parent_position, false));
            }
        }
    }
    if any_closing {
        for child in occurrences {
            if child.returned || child.in_caller_storage || child.disposed {
                continue;
            }
            if child
                .parents
                .iter()
                .any(|parent| position_of(parent).is_some_and(|pos| closing[pos]))
            {
                return Err(ReferenceCompletionError::SurvivingChild);
            }
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn flat_completion_validator_handles_unsorted_ids_and_all_rejections() {
    let id10 = 10u32;
    let id20 = 20u32;
    let id30 = 30u32;
    let id40 = 40u32;
    let id99 = 99u32;

    // Valid out-of-order occurrences: 30 (returned) -> 20 (disposed) -> 10 (caller storage).
    let mut chain = [
        ReferenceCompletionOccurrence {
            identity: &id30,
            parents: vec![&id20],
            returned: true,
            in_caller_storage: false,
            disposed: false,
        },
        ReferenceCompletionOccurrence {
            identity: &id10,
            parents: vec![],
            returned: false,
            in_caller_storage: true,
            disposed: false,
        },
        ReferenceCompletionOccurrence {
            identity: &id20,
            parents: vec![&id10],
            returned: false,
            in_caller_storage: false,
            disposed: true,
        },
    ];
    assert_eq!(validate_reference_result_completion(&chain), Ok(()));

    chain.sort_unstable_by_key(|row| row.identity);
    assert_eq!(validate_reference_result_completion(&chain), Ok(()));
    let gap = 25u32;
    chain[2].parents[0] = &gap;
    assert_eq!(
        validate_reference_result_completion(&chain),
        Err(ReferenceCompletionError::MissingParent)
    );
    // A non-adjacent duplicate takes priority over a missing parent.
    chain[2].identity = &id10;
    assert_eq!(
        validate_reference_result_completion(&chain),
        Err(ReferenceCompletionError::DuplicateOccurrence)
    );

    // Duplicate identity refused.
    let dup = [
        ReferenceCompletionOccurrence {
            identity: &id20,
            parents: vec![],
            returned: false,
            in_caller_storage: true,
            disposed: false,
        },
        ReferenceCompletionOccurrence {
            identity: &id20,
            parents: vec![],
            returned: false,
            in_caller_storage: true,
            disposed: false,
        },
    ];
    assert_eq!(
        validate_reference_result_completion(&dup),
        Err(ReferenceCompletionError::DuplicateOccurrence)
    );

    // Missing parent refused.
    let missing = [ReferenceCompletionOccurrence {
        identity: &id30,
        parents: vec![&id99],
        returned: true,
        in_caller_storage: false,
        disposed: false,
    }];
    assert_eq!(
        validate_reference_result_completion(&missing),
        Err(ReferenceCompletionError::MissingParent)
    );

    // Surviving child of closing parent refused.
    let mut surviving = [
        ReferenceCompletionOccurrence {
            identity: &id30,
            parents: vec![&id20],
            returned: true,
            in_caller_storage: false,
            disposed: false,
        },
        ReferenceCompletionOccurrence {
            identity: &id40,
            parents: vec![&id20],
            returned: false,
            in_caller_storage: false,
            disposed: false,
        },
        ReferenceCompletionOccurrence {
            identity: &id10,
            parents: vec![],
            returned: false,
            in_caller_storage: true,
            disposed: false,
        },
        ReferenceCompletionOccurrence {
            identity: &id20,
            parents: vec![&id10],
            returned: false,
            in_caller_storage: false,
            disposed: true,
        },
    ];
    assert_eq!(
        validate_reference_result_completion(&surviving),
        Err(ReferenceCompletionError::SurvivingChild)
    );
    surviving.sort_unstable_by_key(|row| row.identity);
    assert_eq!(
        validate_reference_result_completion(&surviving),
        Err(ReferenceCompletionError::SurvivingChild)
    );
}

#[cfg(test)]
#[test]
fn owned_cleanup_disposes_only_the_transferred_descriptor_subtree() {
    let carrier = PlaceId::new(1).unwrap();
    let field = StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(1));
    let actions = [TerminalAffineCleanupAction::InvokeOwned(
        terminal_psi::OwnedCleanupInvocation {
            subject: terminal_psi::StructuralArgument {
                place: carrier,
                path: vec![field.clone()].into(),
                access: StructuralAccess::Owned,
            },
            structural_type: StructuralTypeId::new(1).unwrap(),
            cleanup_machine: semantic_vocabulary::MachineId::new(1).unwrap(),
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
        },
    )];
    assert!(cleanup_disposes_reference(
        &actions,
        carrier,
        std::slice::from_ref(&field)
    ));
    assert!(!cleanup_disposes_reference(&actions, carrier, &[]));
    assert!(!cleanup_disposes_reference(
        &actions,
        PlaceId::new(2).unwrap(),
        std::slice::from_ref(&field)
    ));
    assert!(!cleanup_disposes_reference(
        &actions,
        carrier,
        &[field, StructuralPathSegment::Referent]
    ));
}

pub(crate) fn cleanup_disposes_reference(
    actions: &[TerminalAffineCleanupAction],
    carrier: PlaceId,
    path: &[StructuralPathSegment],
) -> bool {
    if path.contains(&StructuralPathSegment::Referent) {
        return false;
    }
    actions.iter().any(|action| match action {
        TerminalAffineCleanupAction::DiscardRoot(place) => *place == carrier,
        TerminalAffineCleanupAction::DiscardResidual(discard) => {
            discard.place == carrier
                && path.starts_with(&discard.path)
                && !discard.path.contains(&StructuralPathSegment::Referent)
        }
        TerminalAffineCleanupAction::InvokeOwned(cleanup) => {
            cleanup.subject.access == StructuralAccess::Owned
                && cleanup.subject.place == carrier
                && path.starts_with(&cleanup.subject.path)
                && !cleanup
                    .subject
                    .path
                    .contains(&StructuralPathSegment::Referent)
        }
        TerminalAffineCleanupAction::RetireHome(_) => false,
    })
}
