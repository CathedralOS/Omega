// Publishes logical linear claim names, call/cleanup transfers, and boundary
// completion compositions after storage lowering; Stage 06 reconstructs and
// checks them independently.

use crate::{MachineNames, MachineSources};
use arena::IdTable;
use semantic_vocabulary::{MachineId, StructuralTypeId};
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};
use terminal_psi::{
    OperationKind, StructuralFieldType, StructuralTypeShape, TerminalAffineCleanupAction,
    TerminalMachine, TerminalModule, Terminator,
};

// In publication order, one-based machine IDs usually name their slots
// directly. Only sparse or reordered modules need an owned lookup table.
enum MachineOrdinals {
    Dense(usize), // Machine IDs are 1..=len in publication order, so slot = id - 1.
    Sparse(Box<[(MachineId, usize)]>), // Sorted by MachineId for binary search when IDs are sparse or reordered.
}

impl MachineOrdinals {
    fn new(module: &TerminalModule) -> Option<Self> {
        if module
            .machines
            .iter()
            .enumerate()
            .all(|(ordinal, machine)| machine.id.get() == ordinal as u64 + 1)
        {
            return Some(Self::Dense(module.machines.len()));
        }
        let mut pairs: Box<[_]> = module
            .machines
            .iter()
            .enumerate()
            .map(|(ordinal, machine)| (machine.id, ordinal))
            .collect();
        if !pairs.is_sorted_by(|left, right| left.0 < right.0) {
            pairs.sort_unstable_by_key(|&(id, _)| id);
            if pairs.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return None;
            }
        }
        Some(Self::Sparse(pairs))
    }

    fn get(&self, machine: MachineId) -> Option<usize> {
        let candidate = usize::try_from(machine.get() - 1).ok();
        match self {
            Self::Dense(count) => candidate.filter(|ordinal| ordinal < count),
            Self::Sparse(pairs) => {
                if let Some(&(id, ordinal)) = candidate.and_then(|slot| pairs.get(slot))
                    && id == machine
                {
                    return Some(ordinal);
                }
                pairs
                    .binary_search_by_key(&machine, |&(id, _)| id)
                    .ok()
                    .map(|slot| pairs[slot].1)
            }
        }
    }
}

pub(crate) struct ClaimOrigins<'a> {
    pub(crate) sources: &'a IdTable<MachineId, MachineSources>,
    pub(crate) names: &'a IdTable<MachineId, MachineNames>,
}

fn preparation_error(
    machine: MachineId,
    error: terminal_semantics::plain_affine::Error,
    origins: Option<&ClaimOrigins<'_>>,
) -> Refusal {
    let refusal = crate::lower::machine_order::WalkRefusal::new(&error);
    Refusal {
        reason: refusal.reason,
        site: terminal_check_tables::RefusalSite::Machine(machine, refusal.concerns),
        source_span: origins.and_then(|origins| {
            refusal
                .origin(origins.sources.get(machine))
                .and_then(|origin| origin.span())
                .or_else(|| origins.names.get(machine)?.declared)
        }),
        detail: format!("preparing logical claim transport: {}", refusal.detail),
        obligation: None,
    }
}

/// Compute, for each densely-indexed structural type, whether it or any
/// reachable child/referent/element type can carry a linear claim or is an
/// unmonomorphized type parameter. Returns `None` when structural types are
/// not densely indexed so callers fall back conservatively.
fn type_needs_claims(types: &[terminal_psi::StructuralTypeDeclaration]) -> Option<Vec<bool>> {
    if types
        .iter()
        .enumerate()
        .any(|(slot, decl)| decl.id.get() as usize != slot + 1)
    {
        return None;
    }
    let mut needs: Vec<bool> = types
        .iter()
        .map(|decl| {
            decl.owns_linear_claim || matches!(decl.shape, StructuralTypeShape::TypeParameter)
        })
        .collect();
    if !needs.iter().any(|&flag| flag) {
        return Some(needs);
    }
    let type_count = types.len();
    let mut reverse_edges: Vec<(usize, usize)> = Vec::new();
    for (parent_slot, decl) in types.iter().enumerate() {
        if needs[parent_slot] {
            continue;
        }
        let mut hit_missing_child = false;
        let edge_start = reverse_edges.len();
        for (_, field) in decl.shape.fields_with_case() {
            if !field.relevance.is_erased()
                && let StructuralFieldType::Structural(child) = field.field_type
            {
                let child_slot = (child.get() as usize).wrapping_sub(1);
                if child_slot < type_count {
                    reverse_edges.push((child_slot, parent_slot));
                } else {
                    hit_missing_child = true;
                    break;
                }
            }
        }
        if !hit_missing_child {
            let direct_child = match decl.shape {
                StructuralTypeShape::FixedArray { element, .. }
                | StructuralTypeShape::ElementView { element, .. } => Some(element),
                StructuralTypeShape::Reference { referent, .. } => Some(referent),
                _ => None,
            };
            if let Some(child) = direct_child {
                let child_slot = (child.get() as usize).wrapping_sub(1);
                if child_slot < type_count {
                    reverse_edges.push((child_slot, parent_slot));
                } else {
                    hit_missing_child = true;
                }
            }
        }
        if hit_missing_child {
            reverse_edges.truncate(edge_start);
            needs[parent_slot] = true;
        }
    }
    propagate_claim_bearing_types_bfs(type_count, &reverse_edges, &mut needs);
    Some(needs)
}

fn propagate_claim_bearing_types_bfs(
    type_count: usize,
    child_to_parent_edges: &[(usize, usize)],
    needs: &mut [bool],
) {
    if type_count == 0 || child_to_parent_edges.is_empty() {
        return;
    }
    let mut parent_counts = vec![0usize; type_count];
    for &(child_slot, _) in child_to_parent_edges {
        parent_counts[child_slot] += 1;
    }
    let mut parent_offsets = Vec::with_capacity(type_count + 1);
    let mut running_offset = 0usize;
    for &count in &parent_counts {
        parent_offsets.push(running_offset);
        running_offset += count;
    }
    parent_offsets.push(running_offset);
    let mut parent_targets = vec![0usize; running_offset];
    let mut write_cursors = parent_offsets[..type_count].to_vec();
    for &(child_slot, parent_slot) in child_to_parent_edges {
        let cursor = write_cursors[child_slot];
        parent_targets[cursor] = parent_slot;
        write_cursors[child_slot] = cursor + 1;
    }

    let mut worklist: Vec<usize> = needs
        .iter()
        .enumerate()
        .filter_map(|(slot, &flag)| flag.then_some(slot))
        .collect();
    let mut head_index = 0usize;
    while head_index < worklist.len() {
        let child_slot = worklist[head_index];
        head_index += 1;
        for &parent_slot in
            &parent_targets[parent_offsets[child_slot]..parent_offsets[child_slot + 1]]
        {
            if !needs[parent_slot] {
                needs[parent_slot] = true;
                worklist.push(parent_slot);
            }
        }
    }
}

fn type_flag(flags: &[bool], ty: StructuralTypeId) -> bool {
    // Conservatively assume claims may be produced when the type index is absent.
    flags.get((ty.get() as usize).wrapping_sub(1)).copied() != Some(false)
}

/// Conservative static check for whether `machine` can produce any non-empty
/// `ClaimsPlan` row or trigger any claim-specific refusal after `storage_plan`
/// has already succeeded on `module`.
fn machine_needs_claim_walk(
    machine: &TerminalMachine,
    type_flags: &[bool],
    any_claim_type: bool,
    has_stable_accessors: bool,
    ordinals: &MachineOrdinals,
    callee_has_claims: &[bool],
) -> bool {
    if !machine.contract.entry_claims.is_empty()
        || !machine.block_entry_claims.is_empty()
        || !machine.content_entry_claims.is_empty()
        || !machine.loan_completions.is_empty()
    {
        return true;
    }
    if machine
        .contract
        .structural_parameters
        .iter()
        .any(|param| type_flag(type_flags, param.structural_type))
    {
        return true;
    }
    if let terminal_psi::TerminalMachineResult::Structural(result) = &machine.contract.result
        && type_flag(type_flags, result.structural_type)
    {
        return true;
    }
    for place in &machine.structural_places {
        let Some(ty) = machine.structural_place_type(place.id) else {
            return true;
        };
        if type_flag(type_flags, ty) {
            return true;
        }
    }
    let mut result_ops = Vec::new();
    let mut return_edges = Vec::new();
    for block in &machine.blocks {
        if block
            .structural_parameters
            .iter()
            .any(|param| type_flag(type_flags, param.structural_type))
        {
            return true;
        }
        for operation in &block.operations {
            if let terminal_psi::OperationResult::Structural(result) = &operation.result {
                if !result.claims.is_empty() || type_flag(type_flags, result.structural_type) {
                    return true;
                }
                result_ops.push(operation.id);
            }
            match &operation.kind {
                OperationKind::BoundaryCall {
                    completion_receipts,
                    ..
                } => {
                    if !completion_receipts.is_empty() || any_claim_type || has_stable_accessors {
                        return true;
                    }
                }
                OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::CallMachine { .. } => {
                    return true;
                }
                _ => {}
            }
            if !operation.kind.claim_transfers().is_empty() {
                return true;
            }
            if let Some(callee) = operation.kind.direct_callee() {
                let Some(slot) = ordinals.get(callee) else {
                    return true;
                };
                if callee_has_claims[slot] {
                    return true;
                }
            }
        }
        match &block.terminator {
            Terminator::ReturnStructural {
                edge,
                returned_claims,
                ..
            } => {
                if !returned_claims.is_empty() {
                    return true;
                }
                return_edges.push(*edge);
            }
            Terminator::InvokeNoNormal {
                callee,
                claim_transfers,
                ..
            } => {
                if !claim_transfers.is_empty() {
                    return true;
                }
                let Some(slot) = ordinals.get(*callee) else {
                    return true;
                };
                if callee_has_claims[slot] {
                    return true;
                }
            }
            _ => {}
        }
        for (_, actions) in block.terminator.cleanup_rosters() {
            if actions
                .iter()
                .any(|action| matches!(action, TerminalAffineCleanupAction::InvokeOwned(_)))
            {
                return true;
            }
        }
    }
    if result_ops.len() >= 2 {
        result_ops.sort_unstable();
        if result_ops.windows(2).any(|pair| pair[0] == pair[1]) {
            return true;
        }
    }
    if return_edges.len() >= 2 {
        return_edges.sort_unstable();
        if return_edges.windows(2).any(|pair| pair[0] == pair[1]) {
            return true;
        }
    }
    false
}

/// Publish every machine and callable header claim contract before storage
/// planning, then return the conservative per-machine claim-walk roster so
/// `expand_displaced_stores` and `storage_plan` can fuse `claims::Mode::Publish`
/// into their ownership walks against the exact final headers.
pub(crate) fn publish_headers(
    diagnostic: MachineId,
    module: &mut TerminalModule,
    finished_slots: &[bool],
) -> Checked<(Option<Vec<bool>>, Vec<bool>)> {
    let type_flags = type_needs_claims(&module.types.structural_types);
    let headers = module
        .execution
        .declaration_contracts
        .iter_mut()
        .map(|contract| (diagnostic, contract))
        .chain(
            module
                .machines
                .iter_mut()
                .enumerate()
                .filter(|(slot, _)| !finished_slots.get(*slot).copied().unwrap_or(false))
                .map(|(_, machine)| (machine.id, &mut machine.contract)),
        )
        .enumerate();
    let publish_header = |(slot, (machine, contract)): (
        usize,
        (MachineId, &mut terminal_psi::MachineContract),
    )|
     -> Checked<()> {
        // The first header always validates the shared catalogues.
        let needs_contract_claims = slot == 0
            || !contract.entry_claims.is_empty()
            || type_flags.as_deref().is_none_or(|flags| {
                contract.structural_parameters.iter().any(|parameter| {
                    parameter.access == terminal_psi::StructuralAccess::Owned
                        && type_flag(flags, parameter.structural_type)
                })
            });
        if needs_contract_claims {
            terminal_semantics::plain_affine::publish_contract_claims(
                contract,
                &module.types.structural_types,
            )
            .map_err(|error| preparation_error(machine, error, None))?;
        }
        terminal_semantics::content_transformations::entry_claims::publish_declared_entry_contents(
            &module.types.structural_types,
            &module.types.structural_domains,
            &module.identities,
            contract,
        )
        .map_err(|detail| Refusal {
            reason: RefusalReason::ForeignIdentity,
            site: terminal_check_tables::RefusalSite::Machine(machine, Construct::Machine),
            source_span: None,
            detail: detail.into(),
            obligation: None,
        })
    };
    for header in headers {
        publish_header(header)?;
    }
    terminal_semantics::plain_affine::publish_callable_claims(
        &mut module.execution.callables.contracts,
        &module.types.structural_types,
    )
    .map_err(|error| preparation_error(diagnostic, error, None))?;
    let needs_walk = compute_needs_walk_with_flags(module, type_flags.as_deref());
    Ok((type_flags, needs_walk))
}

fn compute_needs_walk_with_flags(
    module: &TerminalModule,
    type_flags: Option<&[bool]>,
) -> Vec<bool> {
    let machine_ordinals = MachineOrdinals::new(module);
    match (type_flags, &machine_ordinals) {
        (Some(flags), Some(ordinals)) => {
            let any_claim_type = flags.iter().any(|&flag| flag);
            let has_stable_accessors = !module.access.access_view_plans.is_empty();
            let callee_has_claims: Vec<bool> = module
                .machines
                .iter()
                .map(|machine| {
                    !machine.contract.entry_claims.is_empty()
                        || matches!(
                            &machine.contract.result,
                            terminal_psi::TerminalMachineResult::Structural(result)
                                if type_flag(flags, result.structural_type)
                        )
                })
                .collect();
            module
                .machines
                .iter()
                .map(|machine| {
                    machine_needs_claim_walk(
                        machine,
                        flags,
                        any_claim_type,
                        has_stable_accessors,
                        ordinals,
                        &callee_has_claims,
                    )
                })
                .collect()
        }
        _ => vec![true; module.machines.len()],
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn publish(
    diagnostic: MachineId,
    origins: ClaimOrigins<'_>,
    module: &mut TerminalModule,
    nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
    carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    dirty: &[usize],
    finished_slots: &[bool],
    prepublished_headers: Option<Option<Vec<bool>>>,
    mut saved_claims: Vec<Option<terminal_semantics::plain_affine::ClaimsPlan>>,
    parallel: bool,
) -> Checked<Option<terminal_semantics::ReusableModuleAnalyses>> {
    let _ = parallel;
    let type_flags = match prepublished_headers {
        Some(flags) => flags,
        None => publish_headers(diagnostic, module, finished_slots)?.0,
    };
    let needs_walk = compute_needs_walk_with_flags(module, type_flags.as_deref());
    // Every caller sees the published contract above. Installing its callee's
    // plan only fills local claim bindings, transfers and receipts. These are
    // outputs of the ownership walk, never inputs to another machine's walk.
    // Keep that boundary explicit by checking the header before installation.
    let active: Vec<_> = needs_walk
        .iter()
        .enumerate()
        .filter_map(|(slot, &needed)| {
            (needed && !finished_slots.get(slot).copied().unwrap_or(false)).then_some(slot)
        })
        .collect();
    let mut carried_out = carried;
    if !active.is_empty() {
        let mut plans: Vec<Option<Checked<terminal_semantics::plain_affine::ClaimsPlan>>> =
            Vec::with_capacity(active.len());
        let mut missing_positions: Vec<usize> = Vec::new();
        let mut missing_slots: Vec<usize> = Vec::new();
        for (pos, &slot) in active.iter().enumerate() {
            if let Some(plan) = saved_claims.get_mut(slot).and_then(Option::take) {
                plans.push(Some(Ok(plan)));
            } else {
                plans.push(None);
                missing_positions.push(pos);
                missing_slots.push(slot);
            }
        }
        if !missing_slots.is_empty() {
            let (computed, returned_carried): (
                Vec<_>,
                Option<terminal_semantics::ReusableModuleAnalyses>,
            ) = {
                let walks = crate::lower::machine_order::ModuleWalks::from_reusable(
                    module,
                    nominal_calls,
                    carried_out.take(),
                    dirty,
                );
                let plan = |&slot: &usize| walks.affine(module.machines[slot].id)?.plan_claims();
                let out: Vec<_> = missing_slots.iter().map(plan).collect();
                (out, walks.into_reusable())
            };
            carried_out = returned_carried;
            for (pos, result) in missing_positions.into_iter().zip(computed) {
                let machine_id = module.machines[active[pos]].id;
                plans[pos] = Some(
                    result.map_err(|error| preparation_error(machine_id, error, Some(&origins))),
                );
            }
        }
        for (slot, planned) in active.into_iter().zip(plans) {
            let machine = &mut module.machines[slot];
            let machine_id = machine.id;
            let refused = |error| preparation_error(machine_id, error, Some(&origins));
            let plan = planned.expect("every active claim slot resolved")?;
            if plan.entry_claims != machine.contract.entry_claims {
                return Err(crate::publication::identity(
                    machine.id,
                    "claim walk disagrees with the published entry claims",
                ));
            }
            plan.install(machine).map_err(refused)?;
        }
    }
    if !terminal_semantics::content_transformations::boundary_calls::has_declared_conservation(
        module,
    ) {
        return Ok(carried_out);
    }
    for ordinal in 0..module.machines.len() {
        let caller = &module.machines[ordinal];
        let mut rows = Vec::new();
        for operation in caller.operations() {
            // An affine value may carry a declared mathematical law without owning
            // any resource claim. That case still lowers for declaration checking.
            // Stage 06 independently requires evidence at each actual invocation.
            if !matches!(&operation.kind, terminal_psi::OperationKind::BoundaryCall { completion_receipts, .. } if !completion_receipts.is_empty())
                || !operation
                    .result
                    .as_structural()
                    .is_some_and(|result| !result.claims.is_empty())
            {
                continue;
            }
            rows.extend(
                terminal_semantics::content_transformations::boundary_calls::compositions(
                    module, caller, operation,
                )
                .map_err(|detail| Refusal {
                    reason: RefusalReason::Unsupported,
                    site: terminal_check_tables::RefusalSite::Machine(
                        caller.id,
                        Construct::Operation(operation.id),
                    ),
                    source_span: None,
                    detail: detail.into(),
                    obligation: None,
                })?,
            );
        }
        rows.sort_unstable();
        module.machines[ordinal]
            .content_partition_compositions
            .extend(rows);
    }
    Ok(carried_out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use arena::NumericId;
    use semantic_vocabulary::{BlockId, EdgeId, OperationId};
    use terminal_psi::{
        Block, MachineContract, Operation, OperationResult, StructuralFieldDeclaration,
        StructuralMultiplicity, StructuralRecordStorage, StructuralTypeDeclaration,
        TerminalMachine,
    };

    fn id<T: NumericId>(raw: u64) -> T {
        T::new(raw).unwrap()
    }

    #[test]
    fn claim_refusals_locate_the_walk_before_falling_back_to_its_declaration() {
        use crate::{SourceOrigin, Unpositioned};
        use source_text::{SourceId, SourceSpan, Span};
        use terminal_semantics::plain_affine::{Error, Site};

        let source = SourceId(2);
        let declared = SourceSpan::new(source, Span::new(1, 8));
        let branch = SourceSpan::new(source, Span::new(10, 15));
        let call = SourceSpan::new(source, Span::new(30, 34));
        let mut body = MachineSources::default();
        let edge = body.edges.push(SourceOrigin::Authored(branch).into());
        let operation = body.operations.push(SourceOrigin::Authored(call).into());
        let synthetic = body
            .edges
            .push(SourceOrigin::Unpositioned(Unpositioned::SpanAbsent).into());
        let mut sources = IdTable::default();
        let machine = sources.push(body);
        let mut names = IdTable::default();
        names.push(MachineNames {
            declared: Some(declared),
            ..Default::default()
        });
        let origins = ClaimOrigins {
            sources: &sources,
            names: &names,
        };

        for (site, expected) in [
            (Some(Site::Edge(edge)), branch),
            (Some(Site::Operation(operation)), call),
            (Some(Site::Edge(synthetic)), declared),
            (None, declared),
        ] {
            let error = || Error::Unsupported {
                detail: "claim disagreement",
                site,
            };
            let refusal = preparation_error(machine, error(), Some(&origins));
            assert_eq!(refusal.source_span, Some(expected));
            // Module contracts use a diagnostic id which need not own the contract.
            assert_eq!(preparation_error(machine, error(), None).source_span, None);
        }
    }

    fn unit_machine(machine_id: u64, ops: Vec<Operation>) -> TerminalMachine {
        let mut block = Block::plain(
            id::<BlockId>(1),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: id::<EdgeId>(1),
                cleanup_actions: Vec::new(),
            },
        );
        block.operations = ops;
        TerminalMachine {
            call_formations: Vec::new(),
            assembly_target_requirement: Default::default(),
            id: id::<MachineId>(machine_id),
            attachment: None,
            ranked_scc: None,
            structural_places: Vec::new(),
            block_entry_claims: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: id::<BlockId>(1),
            blocks: vec![block],
            contract: MachineContract::empty(id(machine_id)),
        }
    }

    #[test]
    fn callers_receive_the_same_claims_before_and_after_the_callee() {
        use terminal_psi::{
            BoundaryParameterKind, StructuralAccess, StructuralArgument,
            StructuralParameterDeclaration, StructuralPlaceDeclaration,
        };
        let mut module = TerminalModule::declarations();
        module.types.structural_types.push(structural_type(
            1,
            StructuralMultiplicity::Affine,
            true,
            false,
            true,
            StructuralTypeShape::Opaque,
        ));
        let call = |callee| {
            Operation::unsuspended(
                id::<OperationId>(1),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee: id(callee),
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    structural_arguments: vec![StructuralArgument {
                        place: id(1),
                        path: Vec::new(),
                        access: StructuralAccess::Owned,
                    }],
                    claim_transfers: Vec::new(),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
            )
        };
        module.machines = vec![
            unit_machine(1, vec![call(2)]),
            unit_machine(2, vec![call(3)]),
            unit_machine(3, vec![call(1)]),
        ];
        for machine in &mut module.machines {
            machine
                .contract
                .parameter_order
                .push(BoundaryParameterKind::Structural);
            machine
                .contract
                .structural_parameters
                .push(StructuralParameterDeclaration {
                    place: id(1),
                    position: 0,
                    structural_type: id(1),
                    access: StructuralAccess::Owned,
                    multiplicity: StructuralMultiplicity::Affine,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                });
            machine.structural_places.push(StructuralPlaceDeclaration {
                id: id(1),
                kind: semantic_vocabulary::StructuralPlaceKind::Parameter { position: 0 },
            });
        }
        let run = |module: &mut TerminalModule, parallel| {
            publish(
                id(1),
                ClaimOrigins {
                    sources: &IdTable::default(),
                    names: &IdTable::default(),
                },
                module,
                &[],
                None,
                &[],
                &[],
                None,
                Vec::new(),
                parallel,
            )
            .unwrap();
        };
        let mut sequential = module.clone();
        run(&mut sequential, false);
        run(&mut module, true);
        assert_eq!(module, sequential);
        for machine in &module.machines {
            let transfers = machine.blocks[0].operations[0].kind.claim_transfers();
            assert_eq!(transfers.len(), 1);
            assert_eq!(transfers[0].claim, machine.contract.entry_claims[0].claim);
        }
        run(&mut module, false);
        assert_eq!(module, sequential);
    }

    fn structural_type(
        raw_id: u64,
        multiplicity: StructuralMultiplicity,
        no_code_affine_cleanup: bool,
        descriptor_cleanup: bool,
        owns_linear_claim: bool,
        shape: StructuralTypeShape,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: terminal_psi::TerminalIdentityIndex::default(),
            quotient_carrier: None,
            id: id(raw_id),
            identity: terminal_psi::TerminalIdentityIndex::default(),
            owns_linear_claim,
            multiplicity,
            no_code_affine_cleanup,
            descriptor_cleanup,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    #[test]
    fn machine_needs_claim_walk_distinguishes_claim_free_from_claim_bearing_machines() {
        use semantic_vocabulary::StructuralFieldId;
        let plain_ty = structural_type(
            1,
            StructuralMultiplicity::Unrestricted,
            true,
            true,
            false,
            StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
        );
        let claimed_leaf = structural_type(
            2,
            StructuralMultiplicity::Linear,
            false,
            false,
            true,
            StructuralTypeShape::Opaque,
        );
        let wrapper = structural_type(
            3,
            StructuralMultiplicity::Linear,
            false,
            false,
            false,
            StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: terminal_psi::TerminalIdentityIndex::default(),
                    inline_carrier: None,
                    id: id::<StructuralFieldId>(1),
                    identity: terminal_psi::TerminalIdentityIndex::default(),
                    field_type: StructuralFieldType::Structural(id(2)),
                    relevance: language_core::BindingRelevance::Relevant,
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
        );
        let flags = type_needs_claims(&[plain_ty, claimed_leaf, wrapper]).expect("dense types");
        assert_eq!(flags, vec![false, true, true]);

        let plain = unit_machine(1, Vec::new());
        let mut claiming = unit_machine(2, Vec::new());
        claiming
            .contract
            .entry_claims
            .push(terminal_psi::EntryClaim {
                claim: id(1),
                input: id(1),
                path: Vec::new(),
            });
        let call_claiming = Operation::unsuspended(
            id::<OperationId>(1),
            OperationResult::Unit,
            OperationKind::Call {
                callee: id(2),
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        );
        let caller = unit_machine(3, vec![call_claiming]);
        let ordinals = MachineOrdinals::Dense(3);
        let callee_has_claims = vec![false, true, false];

        let any_claim_type = flags.iter().any(|&flag| flag);
        assert!(!machine_needs_claim_walk(
            &plain,
            &flags,
            any_claim_type,
            false,
            &ordinals,
            &callee_has_claims
        ));
        assert!(machine_needs_claim_walk(
            &claiming,
            &flags,
            any_claim_type,
            false,
            &ordinals,
            &callee_has_claims
        ));
        assert!(machine_needs_claim_walk(
            &caller,
            &flags,
            any_claim_type,
            false,
            &ordinals,
            &callee_has_claims
        ));
    }

    #[test]
    fn boundary_call_skips_claim_walk_only_without_claim_types_or_stable_accessors() {
        let boundary_op = Operation::unsuspended(
            id::<OperationId>(1),
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: id(1),
                arguments: Vec::new(),
                structural_arguments: Vec::new(),
                requirement_obligations: Vec::new(),
                completion_receipts: Vec::new(),
            },
        );
        let machine = unit_machine(1, vec![boundary_op]);
        let flags = vec![false];
        let ordinals = MachineOrdinals::Dense(1);
        let callee_has_claims = vec![false];

        assert!(!machine_needs_claim_walk(
            &machine,
            &flags,
            false,
            false,
            &ordinals,
            &callee_has_claims
        ));
        assert!(machine_needs_claim_walk(
            &machine,
            &flags,
            true,
            false,
            &ordinals,
            &callee_has_claims
        ));
        assert!(machine_needs_claim_walk(
            &machine,
            &flags,
            false,
            true,
            &ordinals,
            &callee_has_claims
        ));
    }

    #[test]
    fn dense_claim_ids_need_no_table_and_duplicates_disable_filtering() {
        let mut module = TerminalModule::declarations();
        module.machines = vec![unit_machine(1, Vec::new()), unit_machine(2, Vec::new())];
        let ordinals = MachineOrdinals::new(&module).unwrap();
        assert!(matches!(ordinals, MachineOrdinals::Dense(2)));
        assert_eq!(ordinals.get(id(1)), Some(0));
        assert_eq!(ordinals.get(id(2)), Some(1));
        assert_eq!(ordinals.get(id(3)), None);
        assert_eq!(ordinals.get(id(u64::MAX)), None);

        module.machines.push(unit_machine(1, Vec::new()));
        let ordinals = MachineOrdinals::new(&module);
        assert!(ordinals.is_none());
    }

    #[test]
    fn claim_bearing_type_bfs_propagates_reverse_chains_and_cycles() {
        // Reverse chain 5 (seed) <- 4 <- 3 <- 2 <- 1 <- 0; clean cycle 6 <-> 7.
        let edges = [(5, 4), (4, 3), (3, 2), (2, 1), (1, 0), (6, 7), (7, 6)];
        let mut needs = [false, false, false, false, false, true, false, false];
        propagate_claim_bearing_types_bfs(8, &edges, &mut needs);
        assert_eq!(needs, [true, true, true, true, true, true, false, false]);
    }
}
