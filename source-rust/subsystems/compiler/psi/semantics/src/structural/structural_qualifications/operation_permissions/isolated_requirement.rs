//! An abstract callback can change the storage reachable from its arguments.
//! A caller can still prove that it kept a separate, owned field private.
use super::*;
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
    governed: Vec<(PlaceId, Vec<StructuralPathSegment>)>,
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
                    .map(|row| (row.domain, row.path.as_slice())),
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
        let start = self.governed.partition_point(|(place, _)| *place < root);
        let end = start + self.governed[start..].partition_point(|(place, _)| *place <= root);
        let protected = &self.governed[start..end];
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
    bindings.binary_search(&origin).ok()?;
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
    let owner_start = bindings.partition_point(|row| row.owner < machine.id);
    let owner_end =
        owner_start + bindings[owner_start..].partition_point(|row| row.owner <= machine.id);
    let owner_bindings = &bindings[owner_start..owner_end];
    if owner_bindings.is_empty() {
        return None;
    }
    let inputs = PrivateInputs::new(module, types, machine, graph)?;
    let mut candidates = Vec::new();
    let mut pending = Vec::new();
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
            pending.push((block.id, 0));
        }
        for index in 0..=block.operations.len() {
            let position = (block.id, u32::try_from(index).ok()?);
            let step = graph.flow.get(&position)?;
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
                        .any(|p| !inputs.separate(p.root, p.path))
            };
            pending.extend(
                step.successors
                    .iter()
                    .filter(|edge| may_expose || !edge.effects.is_empty())
                    .map(|edge| edge.target),
            );
        }
    }
    if candidates.is_empty() {
        return None;
    }
    let mut exposed: Vec<DescriptorPosition> = Vec::new();
    while let Some(position) = pending.pop() {
        let inserted = if exposed.last().is_some_and(|&last| last < position) {
            exposed.push(position);
            true
        } else if let Err(index) = exposed.binary_search(&position) {
            exposed.insert(index, position);
            true
        } else {
            false
        };
        if inserted {
            pending.extend(
                graph
                    .flow
                    .get(&position)?
                    .successors
                    .iter()
                    .map(|edge| edge.target),
            );
        }
    }
    candidates.retain(|(position, _)| exposed.binary_search(position).is_err());
    if candidates.len() > 1 {
        candidates.sort_unstable();
    }
    (!candidates.is_empty()).then_some(candidates)
}
