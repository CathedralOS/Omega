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

// The sorted type table doubles as the pending stack. Links are one-based
// positions in this table. Zero is the empty stack and the unused stamp.
struct CleanupSlot<'module> {
    declaration: &'module terminal_psi::StructuralTypeDeclaration,
    stamp: usize,    // Current caller stamp; 0 means unvisited.
    previous: usize, // 1-based index of the next slot on the intrusive pending stack; 0 terminates.
}

fn cleanup_slots(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
) -> Option<Box<[CleanupSlot<'_>]>> {
    if !declarations
        .iter()
        .any(|declaration| declaration.nominal_cleanup.is_some())
    {
        return Some(Box::default());
    }
    let mut slots: Box<[_]> = declarations
        .iter()
        .map(|declaration| CleanupSlot {
            declaration,
            stamp: 0,
            previous: 0,
        })
        .collect();
    if !slots
        .windows(2)
        .all(|pair| pair[0].declaration.id < pair[1].declaration.id)
    {
        slots.sort_unstable_by_key(|slot| slot.declaration.id);
        if slots
            .windows(2)
            .any(|pair| pair[0].declaration.id == pair[1].declaration.id)
        {
            return None;
        }
    }
    Some(slots)
}

fn schedule_cleanup_type(
    slots: &mut [CleanupSlot<'_>],
    type_id: StructuralTypeId,
    stamp: usize,
    pending: &mut usize,
) -> bool {
    let index = if let Ok(index) = usize::try_from(type_id.get() - 1)
        && slots
            .get(index)
            .is_some_and(|slot| slot.declaration.id == type_id)
    {
        index
    } else if let Ok(index) = slots.binary_search_by_key(&type_id, |slot| slot.declaration.id) {
        index
    } else {
        return false;
    };
    let slot = &mut slots[index];
    if slot.stamp != stamp {
        slot.stamp = stamp;
        slot.previous = *pending;
        *pending = index + 1;
    }
    true
}

fn collect_type_cleanup_machines(
    slots: &mut [CleanupSlot<'_>],
    ordinals: &MachineOrdinals,
    root_type: StructuralTypeId,
    stamp: usize,
    record: &mut impl FnMut(usize),
) -> bool {
    let mut pending = 0;
    if !schedule_cleanup_type(slots, root_type, stamp, &mut pending) {
        return false;
    }
    while let Some(index) = pending.checked_sub(1) {
        let declaration = slots[index].declaration;
        pending = slots[index].previous;
        if let Some(cleanup_machine) = declaration
            .nominal_cleanup
            .as_ref()
            .and_then(|selection| selection.cleanup_machine)
        {
            let Some(target) = ordinals.get(cleanup_machine) else {
                return false;
            };
            record(target);
        }
        for (_, field) in declaration.shape.fields_with_case() {
            if !field.relevance.is_erased()
                && let StructuralFieldType::Structural(child) = field.field_type
                && !schedule_cleanup_type(slots, child, stamp, &mut pending)
            {
                return false;
            }
        }
        if let StructuralTypeShape::FixedArray { element, .. } = declaration.shape
            && !schedule_cleanup_type(slots, element, stamp, &mut pending)
        {
            return false;
        }
    }
    true
}

// Each row starts at the preceding end. An incomplete row consumes no
// storage, but must stay distinguishable from a complete leaf.
struct ClaimReadRow {
    end: usize, // Exclusive end index into ClaimRows::entries; start is the previous row's end.
    complete: bool, // False when an unresolved call or missing dependency forces whole-module fallback.
}

struct ClaimRows<T> {
    rows: Box<[ClaimReadRow]>,
    entries: Box<[T]>,
}

impl<T> ClaimRows<T> {
    fn build(count: usize, mut collect: impl FnMut(usize, &mut Vec<T>) -> bool) -> Self {
        let mut entries = Vec::new();
        let rows = (0..count)
            .map(|ordinal| {
                let start = entries.len();
                let complete = collect(ordinal, &mut entries);
                if !complete {
                    entries.truncate(start);
                }
                ClaimReadRow {
                    end: entries.len(),
                    complete,
                }
            })
            .collect();
        Self {
            rows,
            entries: entries.into_boxed_slice(),
        }
    }

    fn get(&self, ordinal: usize) -> Option<&[T]> {
        let row = self.rows.get(ordinal)?;
        if !row.complete {
            return None;
        }
        let start = if ordinal == 0 {
            0
        } else {
            self.rows[ordinal - 1].end
        };
        Some(&self.entries[start..row.end])
    }
}

// Both links and stamps are one-based machine positions. Zero ends the
// pending stack and marks a slot that has never been scheduled.
#[derive(Clone, Copy, Default)]
struct ClaimVisit {
    stamp: usize,    // 1-based root ordinal; 0 means never scheduled.
    previous: usize, // 1-based machine index forming the intrusive DFS stack; 0 ends the stack.
}

fn collect_machine_reads(
    machines: &[TerminalMachine],
    direct: &ClaimRows<usize>,
    root: usize,
    visits: &mut [ClaimVisit],
    reads: &mut Vec<MachineId>,
) -> bool {
    let stamp = root + 1;
    visits[root] = ClaimVisit { stamp, previous: 0 };
    let mut pending = stamp;
    while let Some(machine) = pending.checked_sub(1) {
        let Some(edges) = direct.get(machine) else {
            return false;
        };
        pending = visits[machine].previous;
        for &callee in edges {
            if visits[callee].stamp != stamp {
                visits[callee] = ClaimVisit {
                    stamp,
                    previous: pending,
                };
                pending = callee + 1;
                reads.push(machines[callee].id);
            }
        }
    }
    true
}

// Store each direct target once per caller, including targets shared by
// ordinary calls, terminators and structural cleanup.
fn direct_claim_edges(
    module: &TerminalModule,
    ordinals: &MachineOrdinals,
    visits: &mut Box<[ClaimVisit]>,
) -> ClaimRows<usize> {
    let mut cleanup_types = cleanup_slots(&module.types.structural_types);
    ClaimRows::build(module.machines.len(), |caller, edges| {
        let machine = &module.machines[caller];
        let stamp = caller + 1;
        let mut record = |target: usize| {
            if visits.is_empty() {
                *visits = vec![ClaimVisit::default(); module.machines.len()].into_boxed_slice();
            }
            if visits[target].stamp != stamp {
                visits[target].stamp = stamp;
                edges.push(target);
            }
        };
        for block in &machine.blocks {
            for operation in &block.operations {
                if let Some(callee) = operation.kind.direct_callee() {
                    let Some(target) = ordinals.get(callee) else {
                        return false;
                    };
                    record(target);
                } else if matches!(operation.kind, OperationKind::CallMachine { .. }) {
                    return false;
                }
            }
            if let Terminator::InvokeNoNormal { callee, .. } = &block.terminator {
                let Some(target) = ordinals.get(*callee) else {
                    return false;
                };
                record(target);
            }
            for (_, actions) in block.terminator.cleanup_rosters() {
                for action in actions {
                    if let TerminalAffineCleanupAction::InvokeOwned(cleanup) = action {
                        let Some(target) = ordinals.get(cleanup.cleanup_machine) else {
                            return false;
                        };
                        record(target);
                    }
                }
            }
        }
        match cleanup_types.as_deref_mut() {
            None => machine.structural_places.is_empty(),
            Some([]) => true,
            Some(slots) => machine.structural_places.iter().all(|place| {
                machine.structural_place_type(place.id).is_some_and(|root| {
                    collect_type_cleanup_machines(slots, ordinals, root, stamp, &mut record)
                })
            }),
        }
    })
}

/// Build the static transitive callee/cleanup closure that
/// `MachineAffine::plan_claims` can read from `module` for each machine.
/// An incomplete row falls back to reading the whole module. This includes
/// unresolved calls and missing or ambiguous cleanup dependencies.
fn static_claim_read_sets(
    module: &TerminalModule,
    ordinals: Option<&MachineOrdinals>,
    needs_walk: impl Fn(usize) -> bool,
) -> ClaimRows<MachineId> {
    let count = module.machines.len();
    let Some(ordinals) = ordinals else {
        return ClaimRows {
            rows: Box::default(),
            entries: Box::default(),
        };
    };
    let mut visits = Box::default();
    let direct = direct_claim_edges(module, ordinals, &mut visits);
    // Transitive visits use the same stamps as direct edge collection.
    visits.fill(ClaimVisit::default());
    ClaimRows::build(count, |root, reads| match direct.get(root) {
        // An inactive machine never plans claims. Keep its direct edges so active
        // ancestors still see every transitive read through it.
        _ if !needs_walk(root) => true,
        None => false,
        Some([]) => true,
        Some(_) => {
            let start = reads.len();
            if !collect_machine_reads(&module.machines, &direct, root, &mut visits, reads) {
                return false;
            }
            reads[start..].sort_unstable();
            true
        }
    })
}

/// One claim list in a machine's blocks that `ClaimsPlan::install`
/// overwrites. Installing never changes the blocks' operations or
/// terminators, so the walk visits the same slots, in the same order, before
/// and after an install.
enum ClaimSlot<'m> {
    Results(&'m mut Vec<terminal_psi::StructuralResultClaimBinding>),
    Transfers(&'m mut Vec<terminal_psi::ClaimTransfer>),
    Receipts(&'m mut Vec<terminal_psi::CompletionReceipt>),
}

/// A claim list moved out of its slot before an install.
enum PriorClaims {
    Results(Vec<terminal_psi::StructuralResultClaimBinding>),
    Transfers(Vec<terminal_psi::ClaimTransfer>),
    Receipts(Vec<terminal_psi::CompletionReceipt>),
}

impl ClaimSlot<'_> {
    fn is_empty(&self) -> bool {
        match self {
            Self::Results(claims) => claims.is_empty(),
            Self::Transfers(claims) => claims.is_empty(),
            Self::Receipts(claims) => claims.is_empty(),
        }
    }

    fn take(self) -> PriorClaims {
        match self {
            Self::Results(claims) => PriorClaims::Results(std::mem::take(claims)),
            Self::Transfers(claims) => PriorClaims::Transfers(std::mem::take(claims)),
            Self::Receipts(claims) => PriorClaims::Receipts(std::mem::take(claims)),
        }
    }

    fn holds(&self, prior: &PriorClaims) -> bool {
        match (self, prior) {
            (Self::Results(claims), PriorClaims::Results(prior)) => **claims == *prior,
            (Self::Transfers(claims), PriorClaims::Transfers(prior)) => **claims == *prior,
            (Self::Receipts(claims), PriorClaims::Receipts(prior)) => **claims == *prior,
            _ => false,
        }
    }
}

/// Visit every claim list of `machine`'s blocks that `ClaimsPlan::install`
/// overwrites, in block order.
fn for_each_claim_slot(machine: &mut TerminalMachine, mut visit: impl FnMut(ClaimSlot<'_>)) {
    for block in &mut machine.blocks {
        for operation in &mut block.operations {
            if let terminal_psi::OperationResult::Structural(result) = &mut operation.result {
                visit(ClaimSlot::Results(&mut result.claims));
            }
            match &mut operation.kind {
                OperationKind::CallUnit {
                    claim_transfers, ..
                }
                | OperationKind::CallStructuralScalar {
                    claim_transfers, ..
                }
                | OperationKind::CallStructural {
                    claim_transfers, ..
                }
                | OperationKind::CallStructuralWithScalarArguments {
                    claim_transfers, ..
                }
                | OperationKind::CallMachine {
                    claim_transfers, ..
                } => visit(ClaimSlot::Transfers(claim_transfers)),
                OperationKind::BoundaryCall {
                    completion_receipts,
                    ..
                } => visit(ClaimSlot::Receipts(completion_receipts)),
                _ => {}
            }
        }
        for (_, actions) in block.terminator.cleanup_rosters_mut() {
            for action in actions {
                if let TerminalAffineCleanupAction::InvokeOwned(cleanup) = action {
                    visit(ClaimSlot::Transfers(&mut cleanup.claim_transfers));
                }
            }
        }
        match &mut block.terminator {
            Terminator::InvokeNoNormal {
                claim_transfers, ..
            } => visit(ClaimSlot::Transfers(claim_transfers)),
            Terminator::ReturnStructural {
                returned_claims, ..
            } => visit(ClaimSlot::Results(returned_claims)),
            _ => {}
        }
    }
}

/// Install `plan` and report whether it changed `machine`, which tells
/// `plan_then_apply` to plan again any machine whose walk read this one.
/// The old non-empty claim lists are moved out rather than copied: the
/// install overwrites every slot, and an unchanged machine is the common
/// case, so the comparison costs no clone of any claim list.
fn install_claims_plan(
    machine: &mut TerminalMachine,
    plan: terminal_semantics::plain_affine::ClaimsPlan,
) -> Result<bool, terminal_semantics::plain_affine::Error> {
    let header_same = machine.contract.entry_claims == plan.entry_claims
        && machine.block_entry_claims == plan.block_entry_claims;
    if !header_same {
        plan.install(machine)?;
        return Ok(true);
    }
    let prior_loan_completions = std::mem::take(&mut machine.loan_completions);
    let mut prior: Vec<(usize, PriorClaims)> = Vec::new();
    let mut slot_index = 0;
    for_each_claim_slot(machine, |slot| {
        if !slot.is_empty() {
            prior.push((slot_index, slot.take()));
        }
        slot_index += 1;
    });
    plan.install(machine)?;
    let mut changed = machine.loan_completions != prior_loan_completions;
    let mut prior = prior.into_iter().peekable();
    let mut slot_index = 0;
    for_each_claim_slot(machine, |slot| {
        let unchanged = match prior.next_if(|(index, _)| *index == slot_index) {
            Some((_, old)) => slot.holds(&old),
            None => slot.is_empty(),
        };
        changed |= !unchanged;
        slot_index += 1;
    });
    Ok(changed)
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
    flags
        .get((ty.get() as usize).wrapping_sub(1))
        .copied()
        .unwrap_or(true)
}

/// Conservative static check for whether `machine` can produce any non-empty
/// `ClaimsPlan` row or trigger any claim-specific refusal after `storage_plan`
/// has already succeeded on `module`.
fn machine_needs_claim_walk(
    machine: &TerminalMachine,
    type_flags: &[bool],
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
            if matches!(
                operation.kind,
                OperationKind::BoundaryCall { .. }
                    | OperationKind::ReleaseActivationClaim { .. }
                    | OperationKind::DecomposeStructuralValue { .. }
                    | OperationKind::TransformContent { .. }
                    | OperationKind::CallMachine { .. }
            ) {
                return true;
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

pub(crate) fn publish(
    diagnostic: MachineId,
    origins: ClaimOrigins<'_>,
    module: &mut TerminalModule,
    nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
    carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    dirty: &[usize],
    parallel: bool,
) -> Checked<()> {
    let type_flags = type_needs_claims(&module.types.structural_types);
    // Complete every public header before deriving call rows. The body and a
    // selected requirement can expose different contracts; neither borrows the
    // other's private promises. Boundary custody is separately authenticated.
    let parallel_headers = parallel && module.machines.len() >= 32;
    let headers = module
        .execution
        .declaration_contracts
        .iter_mut()
        .map(|contract| (diagnostic, contract))
        .chain(
            module
                .machines
                .iter_mut()
                .map(|machine| (machine.id, &mut machine.contract)),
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
    if parallel_headers {
        use worker_budget::prelude::*;
        let work: Vec<_> = headers.collect();
        let results: Vec<_> = work.into_par_iter().map(publish_header).collect();
        // Report failures in declaration order regardless of worker completion.
        for result in results {
            result?;
        }
    } else {
        for header in headers {
            publish_header(header)?;
        }
    }
    terminal_semantics::plain_affine::publish_callable_claims(
        &mut module.execution.callables.contracts,
        &module.types.structural_types,
    )
    .map_err(|error| preparation_error(diagnostic, error, None))?;
    // Each machine's claim rows come from its own ownership walk over the
    // module; the walks run on the invocation's workers (`plan_then_apply`).
    // A walk reads only this machine and its transitive callees/cleanups,
    // falling back to `None` (all machines) only when an unresolved/dynamic
    // callable or missing target is encountered.
    let machine_ordinals = MachineOrdinals::new(module);
    let needs_walk: Vec<bool> = match (&type_flags, &machine_ordinals) {
        (Some(flags), Some(ordinals)) => {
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
                    machine_needs_claim_walk(machine, flags, ordinals, &callee_has_claims)
                })
                .collect()
        }
        _ => vec![true; module.machines.len()],
    };
    if needs_walk.iter().any(|&flag| flag) {
        let read_sets =
            static_claim_read_sets(module, machine_ordinals.as_ref(), |slot| needs_walk[slot]);
        struct PlannedClaims<'a> {
            reads: Option<&'a [MachineId]>,
            plan: Result<
                Option<terminal_semantics::plain_affine::ClaimsPlan>,
                terminal_semantics::plain_affine::Error,
            >,
        }
        crate::lower::machine_order::plan_then_apply_speculative(
            crate::lower::machine_order::MachineOrderPass {
                module,
                nominal_calls,
                parallel,
                carried,
                dirty,
            },
            |walks, machine| {
                let slot = machine_ordinals
                    .as_ref()
                    .and_then(|ordinals| ordinals.get(machine.id));
                if let Some(slot) = slot
                    && !needs_walk[slot]
                {
                    return PlannedClaims {
                        reads: Some(&[]),
                        plan: Ok(None),
                    };
                }
                let reads = slot.and_then(|slot| read_sets.get(slot));
                let plan = walks
                    .affine(machine.id)
                    .and_then(|walks| walks.plan_claims())
                    .map(Some);
                PlannedClaims { reads, plan }
            },
            |planned| planned.reads,
            |machine, planned| {
                planned
                    .plan
                    .and_then(|plan| match plan {
                        Some(plan) => install_claims_plan(machine, plan),
                        None => Ok(false),
                    })
                    .map_err(|error| preparation_error(machine.id, error, Some(&origins)))
            },
        )?;
    }
    if !terminal_semantics::content_transformations::boundary_calls::has_declared_conservation(
        module,
    ) {
        return Ok(());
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
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use arena::NumericId;
    use semantic_vocabulary::{BlockId, CallableContractId, EdgeId, OperationId, ValueId};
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
    fn static_claim_read_sets_tracks_transitive_callees_and_callable_values() {
        let mut module = TerminalModule::declarations();
        let call_m2 = Operation::unsuspended(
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
        let call_m3 = Operation::unsuspended(
            id::<OperationId>(1),
            OperationResult::Unit,
            OperationKind::Call {
                callee: id(3),
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        );
        let call_machine_val = Operation::unsuspended(
            id::<OperationId>(1),
            OperationResult::Unit,
            OperationKind::CallMachine {
                callee: id::<ValueId>(1),
                contract: id::<CallableContractId>(1),
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        );

        module.machines = vec![
            unit_machine(1, vec![call_m2]),
            unit_machine(2, vec![call_m3]),
            unit_machine(3, Vec::new()),
            unit_machine(4, vec![call_machine_val]),
        ];

        let sets =
            static_claim_read_sets(&module, MachineOrdinals::new(&module).as_ref(), |_| true);
        assert_eq!(sets.get(0).unwrap(), [id(2), id(3)]);
        assert_eq!(sets.get(1).unwrap(), [id(3)]);
        assert!(sets.get(2).unwrap().is_empty());
        assert_eq!(sets.get(3), None);
        let active =
            static_claim_read_sets(&module, MachineOrdinals::new(&module).as_ref(), |slot| {
                slot == 0 || slot == 3
            });
        assert_eq!(active.get(0), sets.get(0));
        assert!(active.get(1).unwrap().is_empty());
        assert_eq!(active.get(3), None);
    }

    #[test]
    fn direct_claim_edges_store_each_target_once_and_drop_incomplete_rows() {
        let call = |operation_id, callee| {
            Operation::unsuspended(
                id::<OperationId>(operation_id),
                OperationResult::Unit,
                OperationKind::Call {
                    callee: id(callee),
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
            )
        };
        let mut operations: Vec<_> = (1..=128).map(|index| call(index, 2)).collect();
        operations.push(call(129, 3));
        let mut module = TerminalModule::declarations();
        module.machines = vec![
            unit_machine(1, operations),
            unit_machine(2, Vec::new()),
            unit_machine(3, Vec::new()),
            unit_machine(4, vec![call(1, 2), call(2, 99)]),
            unit_machine(5, vec![call(1, 2)]),
        ];
        let ordinals = MachineOrdinals::new(&module).unwrap();
        let mut visits = Box::default();
        let direct = direct_claim_edges(&module, &ordinals, &mut visits);
        assert_eq!(direct.get(0).unwrap(), [1, 2]);
        assert!(direct.get(1).unwrap().is_empty());
        assert_eq!(direct.get(3), None);
        assert_eq!(direct.get(4).unwrap(), [1]);
        assert_eq!(&*direct.entries, &[1, 2, 1]);
        let reads = static_claim_read_sets(&module, Some(&ordinals), |_| true);
        assert_eq!(reads.get(0).unwrap(), [id(2), id(3)]);
        assert_eq!(reads.get(3), None);
    }

    #[test]
    fn packed_claim_reads_discard_partial_rows_and_exclude_the_root_in_cycles() {
        let calls = |callee| {
            Operation::unsuspended(
                id::<OperationId>(1),
                OperationResult::Unit,
                OperationKind::Call {
                    callee: id(callee),
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
            )
        };
        let mut module = TerminalModule::declarations();
        module.machines = vec![
            unit_machine(1, vec![calls(4)]),
            unit_machine(2, vec![calls(3)]),
            unit_machine(3, vec![calls(9)]),
            unit_machine(4, vec![calls(1)]),
            unit_machine(5, Vec::new()),
        ];

        let sets =
            static_claim_read_sets(&module, MachineOrdinals::new(&module).as_ref(), |_| true);
        assert_eq!(sets.get(0).unwrap(), [id(4)]);
        assert_eq!(sets.get(1), None);
        assert_eq!(sets.get(2), None);
        assert_eq!(sets.get(3).unwrap(), [id(1)]);
        assert!(sets.get(4).unwrap().is_empty());
        assert_eq!(&*sets.entries, &[id(4), id(1)]);
    }

    #[test]
    fn install_claims_plan_reports_exact_mutation_on_claim_free_and_claim_bearing_machines() {
        let mut plain = unit_machine(1, Vec::new());
        let plan = terminal_semantics::plain_affine::ClaimsPlan::default();
        assert!(!install_claims_plan(&mut plain, plan).unwrap());

        let mut mutating = unit_machine(2, Vec::new());
        let mut non_empty = terminal_semantics::plain_affine::ClaimsPlan::default();
        non_empty.entry_claims.push(terminal_psi::EntryClaim {
            claim: id(1),
            input: id(1),
            path: Vec::new(),
        });
        assert!(install_claims_plan(&mut mutating, non_empty.clone()).unwrap());
        assert!(!install_claims_plan(&mut mutating, non_empty).unwrap());
    }

    /// A call's claim transfers sit in the machine's blocks, not its header:
    /// installing them changes the machine, installing them again does not,
    /// and installing a plan without them changes it back.
    #[test]
    fn install_claims_plan_compares_block_claims_it_overwrites() {
        let call = Operation::unsuspended(
            id::<OperationId>(1),
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: id(2),
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        );
        let mut machine = unit_machine(1, vec![call]);
        let mut transferring = terminal_semantics::plain_affine::ClaimsPlan::default();
        transferring.record_call_transfers(
            semantic_vocabulary::InvocationSite::Operation(id(1)),
            vec![terminal_psi::ClaimTransfer {
                claim: id(1),
                argument_index: 0,
                path: Vec::new(),
            }],
        );
        let empty = terminal_semantics::plain_affine::ClaimsPlan::default();
        assert!(!install_claims_plan(&mut machine, empty.clone()).unwrap());
        assert!(install_claims_plan(&mut machine, transferring.clone()).unwrap());
        assert!(!install_claims_plan(&mut machine, transferring).unwrap());
        assert!(install_claims_plan(&mut machine, empty).unwrap());
        let OperationKind::CallUnit {
            claim_transfers, ..
        } = &machine.blocks[0].operations[0].kind
        else {
            unreachable!()
        };
        assert!(claim_transfers.is_empty());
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
    fn cleanup_slots_coalesce_repeated_fields_across_place_roots() {
        let fields = [2, 2, 2, 7]
            .into_iter()
            .enumerate()
            .map(|(index, child)| StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                inline_carrier: None,
                id: id(index as u64 + 1),
                identity: Default::default(),
                field_type: StructuralFieldType::Structural(id(child)),
                relevance: language_core::BindingRelevance::Relevant,
                storage: None,
            })
            .collect();
        let record = structural_type(
            1,
            StructuralMultiplicity::Linear,
            false,
            false,
            false,
            StructuralTypeShape::Record {
                fields,
                storage: StructuralRecordStorage::Packed,
            },
        );
        let array = structural_type(
            2,
            StructuralMultiplicity::Linear,
            false,
            false,
            false,
            StructuralTypeShape::FixedArray {
                element: id(7),
                length: terminal_psi::ArrayExtent::Literal(4),
            },
        );
        let mut leaf = structural_type(
            7,
            StructuralMultiplicity::Linear,
            false,
            false,
            true,
            StructuralTypeShape::Opaque,
        );
        leaf.nominal_cleanup = Some(terminal_psi::NominalCleanupSelection {
            declaration: terminal_psi::NominalDeclarationIdentity::new(leaf.identity),
            cleanup_machine: Some(id(9)),
            authorized_consumers: vec![id(9)],
        });
        assert!(
            cleanup_slots(std::slice::from_ref(&array))
                .unwrap()
                .is_empty()
        );
        assert!(cleanup_slots(&[leaf.clone(), leaf.clone()]).is_none());
        let declarations = [leaf, record, array];
        let mut slots = cleanup_slots(&declarations).unwrap();
        let ordinals = MachineOrdinals::Sparse(Box::new([(id(9), 0)]));
        let mut targets = Vec::new();
        for root in [1, 2, 7] {
            assert!(collect_type_cleanup_machines(
                &mut slots,
                &ordinals,
                id(root),
                1,
                &mut |target| targets.push(target)
            ));
        }
        assert_eq!(targets, [0]);
        assert!(slots.iter().all(|slot| slot.stamp == 1));
        assert!(collect_type_cleanup_machines(
            &mut slots,
            &ordinals,
            id(2),
            2,
            &mut |target| targets.push(target)
        ));
        assert_eq!(targets, [0, 0]);
        assert!(!collect_type_cleanup_machines(
            &mut slots,
            &ordinals,
            id(3),
            3,
            &mut |target| targets.push(target)
        ));
        assert!(!collect_type_cleanup_machines(
            &mut slots,
            &MachineOrdinals::Dense(0),
            id(1),
            4,
            &mut |target| targets.push(target)
        ));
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

        assert!(!machine_needs_claim_walk(
            &plain,
            &flags,
            &ordinals,
            &callee_has_claims
        ));
        assert!(machine_needs_claim_walk(
            &claiming,
            &flags,
            &ordinals,
            &callee_has_claims
        ));
        assert!(machine_needs_claim_walk(
            &caller,
            &flags,
            &ordinals,
            &callee_has_claims
        ));
    }

    #[test]
    fn dense_claim_ids_need_no_table_and_duplicates_disable_static_reads() {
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
        let reads = static_claim_read_sets(&module, ordinals.as_ref(), |_| true);
        assert!((0..module.machines.len()).all(|root| reads.get(root).is_none()));
    }

    #[test]
    fn static_claim_read_sets_handles_reordered_sparse_ordinals_and_leaves() {
        let m1 = unit_machine(1, Vec::new());
        let call_m1 = Operation::unsuspended(
            id::<OperationId>(1),
            OperationResult::Unit,
            OperationKind::Call {
                callee: id(1),
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        );
        let m2 = unit_machine(2, vec![call_m1]);
        let call_m2 = Operation::unsuspended(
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
        let m5 = unit_machine(5, vec![call_m2]);
        let mut module = TerminalModule::declarations();
        module.machines = vec![m5, m1, m2];
        let index = MachineOrdinals::new(&module).expect("unique machine IDs");
        assert_eq!(index.get(id(5)), Some(0));
        assert_eq!(index.get(id(1)), Some(1));
        assert_eq!(index.get(id(2)), Some(2));
        assert_eq!(index.get(id(9)), None);

        let sets = static_claim_read_sets(&module, Some(&index), |_| true);
        assert_eq!(sets.get(0).unwrap(), [id(1), id(2)]);
        assert!(sets.get(1).unwrap().is_empty());
        assert_eq!(sets.get(2).unwrap(), [id(1)]);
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
