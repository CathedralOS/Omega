// Proves when an abstract static-reach requirement call cannot observe a machine's privately
// owned governed input fields.

use super::*;
use crate::descriptor_lifetimes::DescriptorFlowStep;
use crate::slot_worklist::SlotWorklist;
use terminal_psi::static_reach::StaticReachParameter;
use terminal_psi::{InvocationOwner, StructuralAccess};

fn governed(
    module: &TerminalModule,
    whole: &[StructuralDomainId],
    projected: &[StructuralPathQualification],
    additional: &[StructuralPathQualification],
) -> bool {
    whole
        .iter()
        .copied()
        .chain(projected.iter().chain(additional).map(|row| row.domain))
        .any(|id| has_operation_rules(module, id))
}

struct PrivateInputs<'a> {
    types: &'a crate::descriptor_lifetimes::StructuralTypeIndex<'a>,
    graph: &'a DescriptorMachine,
    governed: Vec<(PlaceId, Vec<StructuralPathSegment>)>, // Sorted by `PlaceId`: owned inline storage paths carrying operation rules.
}

impl<'a> PrivateInputs<'a> {
    fn new(
        module: &'a TerminalModule,
        types: &'a crate::descriptor_lifetimes::StructuralTypeIndex<'a>,
        machine: &TerminalMachine,
        graph: &'a DescriptorMachine,
    ) -> Option<Self> {
        let mut governed = Vec::new();
        for formal in &machine.structural_parameters {
            let regions = formal.qualifications.iter().map(|id| (*id, &[][..])).chain(
                formal
                    .projected_qualifications
                    .iter()
                    .chain(&formal.additional_input_qualifications)
                    .map(|row| (row.domain, row.path.as_ref())),
            );
            for (id, path) in regions {
                let Some(policy) = domain(module, id)?
                    .access_policy
                    .as_ref()
                    .filter(|plan| plan.has_operation_rules())
                else {
                    continue;
                };
                // A borrowed subject may alias any other entry loan. A view's
                // element similarly lives outside its owning descriptor.
                if formal.access != StructuralAccess::Owned
                    || !crate::projection_stays_in_inline_storage(
                        types,
                        formal.structural_type,
                        path,
                    )
                {
                    return None;
                }
                let (region, subject) =
                    crate::canonical_static_projection(types, formal.structural_type, path)?;
                // A custom layout or access view may place distinct schema
                // fields on the same backing. Require ordinary inline storage
                // from the owned argument down to the governed subject.
                let ordinary = |ty: &StructuralTypeDeclaration| {
                    matches!(
                        ty.shape,
                        StructuralTypeShape::Record {
                            storage: terminal_psi::StructuralRecordStorage::Packed,
                            ..
                        } | StructuralTypeShape::Mixed { .. }
                            | StructuralTypeShape::Sum { .. }
                            | StructuralTypeShape::FixedArray { .. }
                            | StructuralTypeShape::PrimitiveScalar(_)
                    )
                };
                let root = types.find(formal.structural_type)?;
                let mut inline = ordinary(root);
                let mut depth = 0;
                crate::visit_canonical_inline_carriers(
                    types,
                    |id| types.find(id),
                    root,
                    &region,
                    |level, carrier| {
                        depth = level;
                        inline &= ordinary(carrier);
                    },
                )?;
                if !inline || depth != region.len() {
                    return None;
                }
                let mut paths = policy
                    .readers
                    .iter()
                    .chain(&policy.writers)
                    .map(|(region, _)| region)
                    .chain(policy.observations.iter().map(|(region, _)| region));
                if !paths.all(|(_, path)| {
                    path.as_ref().is_some_and(|path| {
                        crate::projection_stays_in_inline_storage(types, subject.id, path)
                    })
                }) {
                    return None;
                }
                let storage = crate::canonical_structural_storage_path(
                    types,
                    formal.structural_type,
                    &region,
                )?;
                governed.push((formal.place, storage));
            }
        }
        if governed.len() > 1 {
            governed.sort_unstable_by_key(|(root, _)| *root);
        }
        Some(Self {
            types,
            graph,
            governed,
        })
    }

    fn separate(&self, root: PlaceId, path: &[StructuralPathSegment]) -> bool {
        let Some(&ty) = self.graph.place_types.get(&root) else {
            return false;
        };
        let range = super::equal_range_bounds_by_key(&self.governed, &root, |(place, _)| *place);
        let protected = &self.governed[range];
        if protected.is_empty() {
            // Reaching this cut without exposing a private input is what
            // makes other roots independent, even when they contain loans.
            return true;
        }
        // Borrowing a sibling's referent exposes its entry pointer. Before
        // anyone takes a new address, that pointer cannot name inline bytes
        // owned and moved into this activation with the enclosing record.
        let prefix = path
            .split(|step| *step == StructuralPathSegment::Referent)
            .next()
            .unwrap_or_default();
        let Some(region) = crate::canonical_inline_region(self.types, ty, prefix) else {
            return false;
        };
        let Some(storage) = crate::canonical_structural_storage_path(self.types, ty, &region)
        else {
            return false;
        };
        protected
            .iter()
            .all(|(_, private)| !crate::structural_paths_may_overlap(&storage, private))
    }
}

fn abstract_call(
    module: &TerminalModule,
    machine: &TerminalMachine,
    graph: &DescriptorMachine,
    position: DescriptorPosition,
    operation: &Operation,
    bindings: &[StaticReachParameter],
    inputs: &PrivateInputs<'_>,
) -> Option<InvocationOwner> {
    let parameter = operation.static_reach_binding?;
    let call = operation.module_invocation()?;
    let owner = InvocationOwner::Operation(operation.id);
    let invocation = graph.direct_call(position)?;
    let requirement = module.machine(call.callee)?;
    let origin = StaticReachParameter {
        owner: machine.id,
        parameter,
        requirement: call.callee,
    };
    if !super::sorted_contains(bindings, &origin) {
        return None;
    }
    if invocation.owner != owner
        || call.required_contract.is_some()
        || !requirement.blocks.is_empty()
        || requirement.attachment.is_some()
    {
        return None;
    }
    let crate::descriptor_results::DescriptorInvocationTarget::Public {
        effects_machine: None,
        realizations,
        ..
    } = &invocation.target
    else {
        return None;
    };
    if !realizations.is_empty() || !call.arguments.is_empty() || !requirement.parameters.is_empty()
    {
        return None;
    }
    // No service may grant a raw borrow, and no entry or suspension may
    // introduce another actor while the requirement executes.
    let closed = requirement.declared_service_reach.as_deref() == Some(&[])
        && requirement.declared_synchronous_entries.as_deref() == Some(&[])
        && requirement.declared_crash_routes.as_deref() == Some(&[])
        && requirement.declared_suspension == Some(false)
        && requirement.declared_blocking == Some(false)
        && requirement.published_service_ceiling.is_empty()
        && requirement.published_synchronous_entries.is_empty()
        && !requirement.published_may_suspend
        && !requirement.published_may_block;
    if !closed
        || !requirement.membership_requires.is_empty()
        || requirement.structural_parameters.len() != call.structural_arguments.len()
    {
        return None;
    }
    // A requirement may itself impose rules on a bare actual. Checking
    // those accesses needs the selected implementation.
    requirement
        .structural_parameters
        .iter()
        .zip(call.structural_arguments)
        .all(|(formal, actual)| {
            formal.access == actual.access
                && !governed(
                    module,
                    &formal.qualifications,
                    &formal.projected_qualifications,
                    &formal.additional_input_qualifications,
                )
                && inputs.separate(actual.place, &actual.path)
        })
        .then_some(owner)
}

// Flow rows are sorted by position. The worklist retains the exposed set
// after draining, so joins and backedges cost one bit per flow position.
struct Exposure<'a> {
    flow: &'a [(DescriptorPosition, DescriptorFlowStep)], // Sorted by `DescriptorPosition` for binary search and adjacent-slot fast path.
    work: SlotWorklist, // Drained worklist whose visited bitset retains every flow slot where a private input may be exposed.
}

impl Exposure<'_> {
    fn slot(&self, position: DescriptorPosition) -> Option<usize> {
        self.flow.binary_search_by_key(&position, |row| row.0).ok()
    }

    fn expose_successors(&mut self, slot: usize, all: bool) -> Option<()> {
        match self.flow[slot].1.flow_successors() {
            crate::descriptor_lifetimes::FlowSuccessors::Fallthrough(target_pos) => {
                if !all {
                    return Some(());
                }
                let target = if self
                    .flow
                    .get(slot + 1)
                    .is_some_and(|row| row.0 == target_pos)
                {
                    slot + 1
                } else {
                    self.slot(target_pos)?
                };
                self.work.enqueue_slot(target);
            }
            crate::descriptor_lifetimes::FlowSuccessors::Edges(edges) => {
                for edge in edges {
                    if !all && edge.effects.is_empty() {
                        continue;
                    }
                    // Straight-line operation sequences occupy adjacent flow rows.
                    let target = if self
                        .flow
                        .get(slot + 1)
                        .is_some_and(|row| row.0 == edge.target)
                    {
                        slot + 1
                    } else {
                        self.slot(edge.target)?
                    };
                    self.work.enqueue_slot(target);
                }
            }
        }
        Some(())
    }

    fn propagate(&mut self) -> Option<()> {
        while let Some(slot) = self.work.pop() {
            self.expose_successors(slot, true)?;
        }
        Some(())
    }
}

#[test]
fn exposure_follows_repeated_edges_and_backedges_but_spares_siblings() {
    use crate::descriptor_lifetimes::DescriptorFlowEdge;
    use semantic_vocabulary::BlockId;

    let position = |block| (BlockId::new(block).unwrap(), 0);
    let step = |targets: &[u64]| {
        let mut step = DescriptorFlowStep::default();
        for &target in targets {
            step.successors.push(DescriptorFlowEdge {
                edge: None,
                target: position(target),
                parameters: Vec::new(),
                bindings: Vec::new(),
                definitions: Vec::new(),
                effects: Vec::new(),
                borrowed_header_ends: std::sync::Arc::from([]),
            });
        }
        step
    };
    let distant = 1u64 << 48;
    let flow = [
        (position(1), step(&[2, 2, 2, distant])),
        (position(2), step(&[1])),
        (position(3), step(&[])),
        (position(distant), step(&[2])),
    ];
    let mut exposure = Exposure {
        flow: &flow,
        work: SlotWorklist::default(),
    };
    exposure.expose_successors(0, true).unwrap();
    exposure.propagate().unwrap();
    assert!(exposure.work.contains_slot(0));
    assert!(exposure.work.contains_slot(1));
    assert!(!exposure.work.contains_slot(2));
    assert!(exposure.work.contains_slot(3));

    let mut incomplete = Exposure {
        flow: &flow[..3],
        work: SlotWorklist::default(),
    };
    incomplete.work.enqueue_slot(0);
    assert!(incomplete.propagate().is_none());
}

/// Track a possible exposure along every successor, including backedges. A
/// borrow, transfer, or cleanup on any route to the call can expose its home;
/// a sibling operation on a separate branch cannot.
pub(super) fn sites(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    graph: &DescriptorMachine,
    bindings: &[StaticReachParameter],
) -> Option<Vec<(DescriptorPosition, InvocationOwner)>> {
    if !graph.private_storage.typed_memory {
        return None;
    }
    let owner_range = super::equal_range_bounds_by_key(bindings, &machine.id, |row| row.owner);
    let owner_bindings = &bindings[owner_range];
    if owner_bindings.is_empty() {
        return None;
    }
    let inputs = PrivateInputs::new(module, types, machine, graph)?;
    let mut candidates = Vec::new();
    let mut exposure = Exposure {
        flow: graph.flow.as_slice(),
        work: SlotWorklist::default(),
    };
    for block in &machine.blocks {
        // A block receiving newly qualified storage is another access subject.
        if block.structural_parameters.iter().any(|formal| {
            governed(
                module,
                &formal.qualifications,
                &formal.projected_qualifications,
                &formal.additional_input_qualifications,
            )
        }) {
            exposure.work.enqueue_slot(exposure.slot((block.id, 0))?);
        }
        for index in 0..=block.operations.len() {
            let position = (block.id, u32::try_from(index).ok()?);
            let slot = exposure.slot(position)?;
            let may_expose = if let Some(operation) = block.operations.get(index) {
                let candidate = abstract_call(
                    module,
                    machine,
                    graph,
                    position,
                    operation,
                    owner_bindings,
                    &inputs,
                );
                if let Some(owner) = candidate {
                    candidates.push((position, owner));
                }
                let introduces_rules = operation.result.structural().is_some_and(|result| {
                    governed(
                        module,
                        &result.qualifications,
                        &result.projected_qualifications,
                        &result.additional_input_qualifications,
                    )
                }) || matches!(&operation.kind, OperationKind::EstablishByteSequenceLiteral { qualifications, .. } if qualifications.iter().any(|id| has_operation_rules(module, *id)));
                introduces_rules
                    || (candidate.is_none()
                        && (graph.calls.contains_key(&position)
                            || operation
                                .kind
                                .storage_uses()
                                .into_iter()
                                .any(|(storage, _)| match storage {
                                    terminal_psi::StructuralStorageUse::Projection(p) => {
                                        !inputs.separate(p.root, p.path)
                                    }
                                    other => crate::storage::storage_use_root(other)
                                        .is_some_and(|root| !inputs.separate(root, &[])),
                                })))
            } else {
                graph.calls.contains_key(&position)
                    || block
                        .terminator
                        .storage_uses()
                        .into_iter()
                        .any(|storage_use| !inputs.separate(storage_use.root, storage_use.path))
            };
            exposure.expose_successors(slot, may_expose)?;
        }
    }
    if candidates.is_empty() {
        return None;
    }
    exposure.propagate()?;
    candidates.retain(|&(position, _)| {
        exposure
            .slot(position)
            .is_some_and(|slot| !exposure.work.contains_slot(slot))
    });
    if candidates.len() > 1 && !candidates.is_sorted() {
        candidates.sort_unstable();
    }
    (!candidates.is_empty()).then_some(candidates)
}
