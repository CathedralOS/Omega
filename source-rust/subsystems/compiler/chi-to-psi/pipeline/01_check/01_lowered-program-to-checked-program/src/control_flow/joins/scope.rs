// Tracks per-block invariant rows and defines join-parameter scope, place/value availability, and proposition projection/renaming.

use semantic_vocabulary::{
    BlockId, EdgeId, PlaceId, Proposition, ScalarTerm, ScalarType, StructuralPlaceKind, ValueId,
};
use terminal_check_tables::values::{Justification, KnowledgeRow, ValueOrigin};
use terminal_check_tables::{KnowledgeId, MachineTables, ProgramPoint, PropId};
use terminal_psi::{ScalarBlockInvariant, SuccessorEdge, TerminalMachine, Terminator};

use crate::arrivals::block;
use crate::graph::Graph;

/// The arguments an edge passes to its destination, and that destination.
pub(super) fn arrival(terminator: &Terminator, edge: EdgeId) -> Option<(BlockId, &[ValueId])> {
    fn successor(successor: &SuccessorEdge, edge: EdgeId) -> Option<(BlockId, &[ValueId])> {
        (successor.edge == edge).then_some((successor.target, successor.arguments.as_slice()))
    }
    match terminator {
        Terminator::Jump {
            edge: jump,
            target,
            arguments,
            ..
        } if *jump == edge => Some((*target, arguments.as_slice())),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => successor(when_true, edge).or_else(|| successor(when_false, edge)),
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Jump { .. }
        | Terminator::StructuralCase { .. }
        | Terminator::Return { .. }
        | Terminator::ReturnUnit { .. }
        | Terminator::ReturnStructural { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => None,
    }
}

/// The first invariant row and the mandatory predicate for each block in this check.
/// Row IDs stay stable as inference strengthens a predicate or a wave weakens it.
pub(crate) struct BlockPredicates<'a> {
    blocks: Vec<BlockPredicate<'a>>, // Indexed by dense block slot (BlockId - 1).
    pub(super) truth: PropId,        // Interned Proposition::Truth in the current MachineTables.
    edge_arm_hints: Vec<(EdgeId, BlockId, u32)>, // Sorted by EdgeId: exact disjunct index produced for an incoming edge.
    edge_arm_hints_sorted: bool,
    // Only the ranked head reached directly from machine entry can
    // propose ordered result bounds. Keep its exact pre-trial predicate
    // and the individual candidate bounds so multi-bound trials can drop
    // only failed bounds without losing any pre-trial facts.
    recurrence_trial: Option<RecurrenceTrial>,
}

struct RecurrenceTrial {
    head: BlockId,
    trial: PropId,
    previous: PropId,
    bounds: Vec<Proposition>,
}

#[derive(Clone, Default)]
struct BlockPredicate<'a> {
    row: Option<KnowledgeId>, // First BlockInvariant knowledge row for this block; stable across weakening.
    required: Option<PropId>, // Mandatory declared predicate floor; defaults to truth if absent.
    authored: Option<&'a ScalarBlockInvariant>, // First authored invariant row for this block, if any.
}

pub(super) fn block_position(block: BlockId) -> usize {
    usize::try_from(block.get() - 1).unwrap_or(usize::MAX)
}

/// Returns the contiguous slice of authored `ScalarBlockInvariant` rows fo
/// `machine` in O(log I) when `invariants` follows canonical `(machine, header)`
/// order (guaranteed by lowering and `canonical_order`), falling back to a
/// linear scan only if a synthetic caller supplied unsorted rows.
pub(super) fn machine_invariants(
    invariants: &[ScalarBlockInvariant],
    machine: semantic_vocabulary::MachineId,
) -> Option<&[ScalarBlockInvariant]> {
    if invariants.is_empty() {
        return Some(&[]);
    }
    if invariants.len() <= 16 && !invariants.is_sorted_by_key(|row| row.machine) {
        return None;
    }
    let start = invariants.partition_point(|row| row.machine < machine);
    let end = start
        + invariants[start..]
            .iter()
            .take_while(|row| row.machine == machine)
            .count();
    let mid = invariants[invariants.len() / 2].machine;
    let ordered_around = (start == 0 || invariants[start - 1].machine < machine)
        && (end == invariants.len() || invariants[end].machine > machine)
        && invariants[0].machine <= mid
        && mid <= invariants[invariants.len() - 1].machine;
    ordered_around.then_some(&invariants[start..end])
}

/// Iterates every authored `ScalarBlockInvariant` row belonging to `machine` in
/// O(log I + k) on canonical modules without scanning other machines' rows.
pub(super) fn for_each_machine_invariant<'proof>(
    invariants: &'proof [ScalarBlockInvariant],
    machine: semantic_vocabulary::MachineId,
    mut visit: impl FnMut(&'proof ScalarBlockInvariant) -> terminal_check_tables::Checked<()>,
) -> terminal_check_tables::Checked<()> {
    if let Some(slice) = machine_invariants(invariants, machine) {
        for invariant in slice {
            visit(invariant)?;
        }
    } else {
        for invariant in invariants.iter().filter(|row| row.machine == machine) {
            visit(invariant)?;
        }
    }
    Ok(())
}

/// Returns true iff `invariants` contains any authored row for `machine` in
/// O(log I) on canonical modules (eliminating O(M * I) scans across modules).
pub(super) fn has_machine_invariants(
    invariants: &[ScalarBlockInvariant],
    machine: semantic_vocabulary::MachineId,
) -> bool {
    match machine_invariants(invariants, machine) {
        Some(slice) => !slice.is_empty(),
        None => invariants.iter().any(|row| row.machine == machine),
    }
}

/// Finds the first authored `ScalarBlockInvariant` for `(machine, header)` in
/// O(log I) on canonical modules.
#[cfg(test)]
pub(super) fn find_machine_invariant(
    invariants: &[ScalarBlockInvariant],
    machine: semantic_vocabulary::MachineId,
    header: BlockId,
) -> Option<&ScalarBlockInvariant> {
    if let Some(slice) = machine_invariants(invariants, machine) {
        let start = slice.partition_point(|row| row.header < header);
        if let Some(row) = slice.get(start)
            && row.header == header
        {
            return Some(row);
        }
        slice.iter().find(|row| row.header == header)
    } else {
        invariants
            .iter()
            .find(|row| row.machine == machine && row.header == header)
    }
}

impl<'a> BlockPredicates<'a> {
    pub(super) fn new(block_count: usize, tables: &mut MachineTables) -> Self {
        let mut index = Self {
            blocks: vec![BlockPredicate::default(); block_count],
            truth: tables.propositions.intern(Proposition::Truth),
            edge_arm_hints: Vec::new(),
            edge_arm_hints_sorted: true,
            recurrence_trial: None,
        };
        if !index.blocks.is_empty() {
            for (id, row) in tables.knowledge.iter() {
                index.record_row(id, row.justification);
            }
        }
        index
    }

    pub(super) fn try_recurrence_bounds(
        &mut self,
        tables: &mut MachineTables,
        head: BlockId,
        bounds: Proposition,
    ) -> bool {
        let row = self.row(head);
        let previous = row.map_or(self.truth, |row| {
            tables
                .knowledge
                .get(row)
                .expect("recorded join row")
                .proposition
        });
        let base = tables
            .propositions
            .get(previous)
            .expect("interned join predicate");
        let combined = connective(vec![base, bounds.clone()], true);
        if proof_admission::check_predicate_evaluation_size([&combined]).is_err() {
            return false;
        }
        let trial = tables.propositions.intern(combined);
        if trial == previous {
            return false;
        }
        let mut raw_bounds = Vec::new();
        crate::proofs::conjuncts::append(&bounds, &mut raw_bounds);
        let mut bound_clauses: Vec<Proposition> = raw_bounds
            .into_iter()
            .filter(|clause| **clause != Proposition::Truth)
            .cloned()
            .collect();
        if bound_clauses.len() > 1 {
            bound_clauses.sort_unstable();
            bound_clauses.dedup();
        }
        if let Some(row) = row {
            tables
                .knowledge
                .get_mut(row)
                .expect("recorded join row")
                .proposition = trial;
        } else {
            self.append(tables, head, trial);
        }
        self.recurrence_trial = Some(RecurrenceTrial {
            head,
            trial,
            previous,
            bounds: bound_clauses,
        });
        true
    }

    pub(super) fn recurrence_trial_info(
        &self,
        block: BlockId,
        current: PropId,
    ) -> Option<(PropId, &[Proposition])> {
        let trial = self.recurrence_trial.as_ref()?;
        (trial.head == block && trial.trial == current)
            .then_some((trial.previous, trial.bounds.as_slice()))
    }

    pub(super) fn narrow_recurrence_trial(
        &mut self,
        tables: &mut MachineTables,
        head: BlockId,
        previous: PropId,
        kept_bounds: Vec<Proposition>,
    ) -> Option<PropId> {
        let base = tables.propositions.get(previous)?;
        let narrowed_bounds = connective(kept_bounds.clone(), true);
        let combined = connective(vec![base, narrowed_bounds], true);
        if proof_admission::check_predicate_evaluation_size([&combined]).is_err() {
            return None;
        }
        let next_trial = tables.propositions.intern(combined);
        if next_trial == previous {
            return None;
        }
        self.recurrence_trial = Some(RecurrenceTrial {
            head,
            trial: next_trial,
            previous,
            bounds: kept_bounds,
        });
        Some(next_trial)
    }

    pub(super) fn record_edge_arm_hint(&mut self, edge: EdgeId, block: BlockId, arm_index: u32) {
        if let Some(&(last_edge, _, _)) = self.edge_arm_hints.last()
            && last_edge > edge
        {
            self.edge_arm_hints_sorted = false;
        }
        self.edge_arm_hints.push((edge, block, arm_index));
    }

    pub(super) fn clear_edge_arm_hints_for_block(&mut self, block: BlockId) {
        self.edge_arm_hints
            .retain(|&(_, target, _)| target != block);
    }

    pub(super) fn finalize_edge_arm_hints(&mut self) {
        if !self.edge_arm_hints_sorted && self.edge_arm_hints.len() > 1 {
            self.edge_arm_hints
                .sort_unstable_by_key(|&(edge, _, _)| edge);
        }
        self.edge_arm_hints_sorted = true;
    }

    pub(super) fn edge_arm_hint(&self, edge: EdgeId) -> Option<usize> {
        if self.edge_arm_hints.is_empty() {
            return None;
        }
        if self.edge_arm_hints_sorted {
            self.edge_arm_hints
                .binary_search_by_key(&edge, |&(candidate, _, _)| candidate)
                .ok()
                .map(|pos| self.edge_arm_hints[pos].2 as usize)
        } else {
            self.edge_arm_hints
                .iter()
                .find(|&&(candidate, _, _)| candidate == edge)
                .map(|&(_, _, arm)| arm as usize)
        }
    }

    pub(super) fn record_authored(&mut self, invariant: &'a ScalarBlockInvariant) {
        if let Some(entry) = self.blocks.get_mut(block_position(invariant.header)) {
            entry.authored.get_or_insert(invariant);
        }
    }

    pub(super) fn record_row(&mut self, id: KnowledgeId, justification: Justification) {
        if let Justification::BlockInvariant { block } = justification
            && let Some(entry) = self.blocks.get_mut(block_position(block))
        {
            entry.row.get_or_insert(id);
        }
    }

    pub(super) fn append(
        &mut self,
        tables: &mut MachineTables,
        block: BlockId,
        proposition: PropId,
    ) -> KnowledgeId {
        let justification = Justification::BlockInvariant { block };
        let id = tables.knowledge.push(KnowledgeRow {
            proposition,
            available_from: ProgramPoint::BlockEntry(block),
            justification,
            premises: Vec::new(),
        });
        self.record_row(id, justification);
        id
    }

    pub(super) fn row(&self, block: BlockId) -> Option<KnowledgeId> {
        self.blocks.get(block_position(block))?.row
    }

    pub(super) fn authored(&self, block: BlockId) -> Option<&'a ScalarBlockInvariant> {
        self.blocks.get(block_position(block))?.authored
    }

    pub(super) fn record_required(&mut self, block: BlockId, proposition: PropId) {
        if let Some(entry) = self.blocks.get_mut(block_position(block)) {
            entry.required.get_or_insert(proposition);
        }
    }

    pub(super) fn required(&self, block: BlockId) -> PropId {
        self.blocks
            .get(block_position(block))
            .and_then(|entry| entry.required)
            .unwrap_or(self.truth)
    }

    pub(super) fn can_weaken(&self, tables: &MachineTables, block: BlockId) -> bool {
        self.row(block)
            .and_then(|row| tables.knowledge.get(row))
            .is_some_and(|row| {
                row.proposition != self.required(block)
                    && tables.propositions.value_inputs(row.proposition).is_some()
            })
    }

    /// Saved facts can be restored into a different proposition table.
    pub(super) fn declarations(&self, tables: &MachineTables) -> Vec<(BlockId, Proposition)> {
        self.blocks
            .iter()
            .enumerate()
            .filter_map(|(position, entry)| {
                let predicate = tables
                    .propositions
                    .get(entry.required?)
                    .expect("required predicate interned in this check");
                Some((
                    BlockId::new(position as u64 + 1).expect("dense block"),
                    predicate,
                ))
            })
            .collect()
    }
}

/// Fallback for forming a single goal outside the join-checking pass.
pub(super) fn predicate_row(tables: &MachineTables, block: BlockId) -> Option<KnowledgeId> {
    tables
        .knowledge
        .iter()
        .find(|(_, row)| row.justification == Justification::BlockInvariant { block })
        .map(|(row, _)| row)
}

/// Whether the inferred predicate uses values bound on every arrival.
/// A dominating block parameter is already bound when the join runs, and
/// any use the join dominates must revisit the join after a new binding.
/// The authored invariant roster keeps its scope in `arrivals::admit`.
///
/// `entry_reads` are results of reads at the top of the join, before any
/// write of the block. Each is fixed when control arrives, like a parameter,
/// so the predicate may name it although the read runs after the entry.
fn contains_structural_proposition(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
            parts.iter().any(contains_structural_proposition)
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            contains_structural_proposition(premise) || contains_structural_proposition(conclusion)
        }
        Proposition::Atom(_)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::ContentConservation(_) => true,
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => false,
    }
}

pub(super) fn in_scope_indexed(
    lowered: &TerminalMachine,
    tables: &MachineTables,
    dominating_bindings: Option<&Graph>,
    block: BlockId,
    entry_reads: &[ValueId],
    proposition: &Proposition,
    value_scope_table: &mut Vec<u8>,
) -> bool {
    let mut inside = true;
    let scalar_only = proposition.visit_value_ids(|value| {
        if !inside {
            return;
        }
        let slot = usize::try_from(value.get() - 1).unwrap_or(usize::MAX);
        if slot < value_scope_table.len() {
            let state = value_scope_table[slot];
            if state != 0 {
                inside = state == 2;
                return;
            }
        }
        let ok = entry_reads.contains(&value)
            || available_value(lowered, tables, dominating_bindings, block, value);
        if slot != usize::MAX {
            if slot >= value_scope_table.len() {
                value_scope_table.resize(slot + 1, 0);
            }
            value_scope_table[slot] = if ok { 2 } else { 1 };
        }
        inside = ok;
    });
    if !inside || scalar_only {
        return inside;
    }
    proposition.visit_scalar_terms(|term| {
        if !inside {
            return;
        }
        if let semantic_vocabulary::scalar_term_predicate_quint_pattern!(root, ..)
        | ScalarTerm::StructuralRead { root, .. } = term
        {
            inside = available_place(lowered, dominating_bindings, block, *root);
        }
    });
    inside && !contains_structural_proposition(proposition)
}

pub(super) fn in_scope(
    lowered: &TerminalMachine,
    tables: &MachineTables,
    dominating_bindings: Option<&Graph>,
    block: BlockId,
    entry_reads: &[ValueId],
    proposition: &Proposition,
) -> bool {
    let mut inside = true;
    let scalar_only = proposition.visit_value_ids(|value| {
        if !inside {
            return;
        }
        inside = entry_reads.contains(&value)
            || available_value(lowered, tables, dominating_bindings, block, value);
    });
    if !inside || scalar_only {
        return inside;
    }
    proposition.visit_scalar_terms(|term| {
        if !inside {
            return;
        }
        if let semantic_vocabulary::scalar_term_predicate_quint_pattern!(root, ..)
        | ScalarTerm::StructuralRead { root, .. } = term
        {
            inside = available_place(lowered, dominating_bindings, block, *root);
        }
    });
    // Structural propositions have no scalar-term traversal. They are not
    // candidates for this scalar arrival protocol, even when they name no
    // ValueId that the check above could reject.
    inside && !contains_structural_proposition(proposition)
}

/// A raw storage term needs an actual formal at a binding that is in scope.
/// An operation-created or branch-local place cannot become a destination
/// fact merely because visiting its term finds no scalar IDs.
fn available_place(
    lowered: &TerminalMachine,
    dominating_bindings: Option<&Graph>,
    destination: BlockId,
    place: PlaceId,
) -> bool {
    let Some(root) = usize::try_from(place.get() - 1)
        .ok()
        .and_then(|position| lowered.structural_places.get(position))
        .filter(|root| root.id == place)
    else {
        return false;
    };
    let (formals, position) = match root.kind {
        StructuralPlaceKind::Parameter { position } => {
            (lowered.structural_parameters.as_slice(), position)
        }
        StructuralPlaceKind::BlockParameter {
            block: owner,
            position,
        } if owner == destination
            || dominating_bindings.is_some_and(|graph| {
                graph
                    .dominates(
                        ProgramPoint::BlockEntry(owner),
                        ProgramPoint::BlockEntry(destination),
                    )
                    .is_ok_and(|dominates| dominates)
            }) =>
        {
            let Some(owner) = block(lowered, owner) else {
                return false;
            };
            (owner.structural_parameters.as_slice(), position)
        }
        StructuralPlaceKind::BlockParameter { .. }
        | StructuralPlaceKind::Result
        | StructuralPlaceKind::OperationResult { .. }
        | StructuralPlaceKind::ByteSequenceLiteral { .. }
        | StructuralPlaceKind::ProviderAttachment { .. }
        | StructuralPlaceKind::TrivialAffineLocal { .. } => return false,
    };
    usize::try_from(position)
        .ok()
        .and_then(|position| formals.get(position))
        .is_some_and(|formal| formal.place == place && formal.position == position)
}

/// An arrival may name a dominating integer or float, the case at an established
/// storage boundary, or a dominating Boolean whose identity is not defined by
/// a pure scalar comparison (an external call, a byte-view comparison or
/// predicate, or a read of a Boolean field). Pure scalar comparisons expand
/// directly into facts about their operands so joins do not accumulate
/// redundant intermediate Boolean alternatives.
pub(super) fn available_value(
    lowered: &TerminalMachine,
    tables: &MachineTables,
    dominating_bindings: Option<&Graph>,
    block: BlockId,
    value: ValueId,
) -> bool {
    let dominates = |point: ProgramPoint| {
        dominating_bindings.is_some_and(|graph| {
            graph
                .dominates(point, ProgramPoint::BlockEntry(block))
                .is_ok_and(|dominates| dominates)
        })
    };
    match tables
        .values
        .get(value)
        .map(|row| (row.origin, row.scalar_type))
    {
        Some((ValueOrigin::MachineParameter { .. }, _)) => true,
        Some((
            ValueOrigin::StorageContent { place, after: None }
            | ValueOrigin::StorageCase {
                place, after: None, ..
            },
            _,
        )) => match crate::places::content_root_kind(lowered, tables, place) {
            Some(StructuralPlaceKind::Parameter { .. }) => true,
            Some(StructuralPlaceKind::BlockParameter { block: owner, .. }) => {
                owner == block || dominates(ProgramPoint::BlockEntry(owner))
            }
            _ => false,
        },
        Some((
            ValueOrigin::Operation(operation),
            ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_),
        )) => {
            let point = ProgramPoint::AfterOperation(operation);
            dominates(point)
                && dominating_bindings
                    .and_then(|graph| graph.locate(point).ok())
                    .and_then(|(owner, after)| {
                        crate::arrivals::block(lowered, owner)?
                            .operations
                            .get(after.checked_sub(1)?)
                    })
                    .is_some_and(|operation| {
                        operation.kind.external_reach().is_some()
                            || matches!(
                                operation.kind,
                                terminal_psi::OperationKind::ByteSequenceEqual { .. }
                                    | terminal_psi::OperationKind::ByteSequencePredicate { .. }
                                    | terminal_psi::OperationKind::ScalarStructuralField { .. }
                            )
                    })
        }
        Some((ValueOrigin::BlockParameter { block: owner, .. }, _)) => {
            owner == block || dominates(ProgramPoint::BlockEntry(owner))
        }
        Some((
            ValueOrigin::StorageCase {
                after: Some(operation),
                ..
            },
            ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_),
        ))
        | Some((
            ValueOrigin::Operation(operation),
            ScalarType::Integer(_) | ScalarType::IeeeFloat(_),
        ))
        | Some((
            ValueOrigin::StorageContent {
                after: Some(operation),
                ..
            },
            ScalarType::Integer(_) | ScalarType::IeeeFloat(_),
        )) => dominates(ProgramPoint::AfterOperation(operation)),
        _ => false,
    }
}

pub(crate) fn connective(mut parts: Vec<Proposition>, conjunction: bool) -> Proposition {
    let (unit, zero) = if conjunction {
        (Proposition::Truth, Proposition::Falsehood)
    } else {
        (Proposition::Falsehood, Proposition::Truth)
    };
    if parts.is_empty() {
        return unit;
    }
    if parts.len() == 1 {
        let only = &parts[0];
        if *only == zero {
            return zero;
        }
        if *only == unit {
            return unit;
        }
        let is_nested_same = (conjunction && matches!(only, Proposition::Conjunction(_)))
            || (!conjunction && matches!(only, Proposition::Disjunction(_)));
        if !is_nested_same {
            return parts.pop().unwrap_or(unit);
        }
    }
    let mut flat = Vec::with_capacity(parts.len());
    let mut pending = parts;
    while let Some(mut part) = pending.pop() {
        if part == zero {
            return zero;
        }
        if part == unit {
            continue;
        }
        match &mut part {
            Proposition::Conjunction(nested) if conjunction => {
                pending.extend(std::mem::take(nested));
            }
            Proposition::Disjunction(nested) if !conjunction => {
                pending.extend(std::mem::take(nested));
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => flat.push(part),
        }
    }
    if flat.len() > 1 {
        if !flat.is_sorted() {
            flat.sort_unstable();
        }
        flat.dedup();
    }
    match flat.len() {
        0 => unit,
        1 => flat.pop().unwrap_or(unit),
        _ => {
            if flat.capacity() > 2 * flat.len() {
                flat.shrink_to_fit();
            }
            if conjunction {
                Proposition::Conjunction(flat)
            } else {
                Proposition::Disjunction(flat)
            }
        }
    }
}

/// Two-pointer O(S + L) sorted intersection matching `control_flow/joins/scope.omg`.
/// Retains entries of strictly sorted `shared` that also appear in sorted `leaves`.
fn intersect_sorted_refs<'a>(shared: &mut Vec<&'a Proposition>, leaves: &[&'a Proposition]) {
    let mut shared_read = 0usize;
    let mut shared_write = 0usize;
    let mut leaf_read = 0usize;
    let shared_len = shared.len();
    let leaf_len = leaves.len();
    while shared_read < shared_len && leaf_read < leaf_len {
        match shared[shared_read].cmp(leaves[leaf_read]) {
            std::cmp::Ordering::Equal => {
                shared[shared_write] = shared[shared_read];
                shared_write += 1;
                shared_read += 1;
                leaf_read += 1;
            }
            std::cmp::Ordering::Less => {
                shared_read += 1;
            }
            std::cmp::Ordering::Greater => {
                leaf_read += 1;
            }
        }
    }
    shared.truncate(shared_write);
}

/// State what every arrival proves before the alternatives. The prover can
/// then use a common fact without splitting on how control reached the block.
#[cfg(test)]
pub(crate) fn joined_predicate(arrivals: Vec<Proposition>) -> Proposition {
    joined_predicate_with_arm_map(arrivals).0
}

/// Like [`joined_predicate`], also returning for each input arrival its exact
/// arm index in the resulting `Disjunction` (or `None` when the disjunction
/// collapsed to a non-disjunction or the arrival expanded into multiple arms).
pub(crate) fn joined_predicate_with_arm_map(
    arrivals: Vec<Proposition>,
) -> (Proposition, Vec<Option<u32>>) {
    let raw_arrivals = arrivals.clone();
    let mut joined = connective(arrivals, false);
    let arms = match &mut joined {
        Proposition::Disjunction(arms) if arms.len() >= 2 => std::mem::take(arms),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => return (joined, Vec::new()),
    };
    fn residual(mut predicate: Proposition, common: &[Proposition]) -> Proposition {
        match &mut predicate {
            Proposition::Conjunction(parts) => connective(
                std::mem::take(parts)
                    .into_iter()
                    .map(|part| residual(part, common))
                    .collect(),
                true,
            ),
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => {
                if common.binary_search(&predicate).is_ok() {
                    Proposition::Truth
                } else {
                    predicate
                }
            }
        }
    }

    let mut shared = Vec::new();
    crate::proofs::conjuncts::append(&arms[0], &mut shared);
    if shared.len() > 1 {
        if !shared.is_sorted() {
            shared.sort_unstable();
        }
        shared.dedup();
    }
    let mut leaves = Vec::new();
    for arm in &arms[1..] {
        leaves.clear();
        crate::proofs::conjuncts::append(arm, &mut leaves);
        if leaves.len() > 1 && !leaves.is_sorted() {
            leaves.sort_unstable();
        }
        intersect_sorted_refs(&mut shared, &leaves);
        if shared.is_empty() {
            let edge_arms = raw_arrivals
                .iter()
                .map(|raw| {
                    arms.iter()
                        .position(|arm| arm == raw)
                        .and_then(|pos| u32::try_from(pos).ok())
                })
                .collect();
            return (Proposition::Disjunction(arms), edge_arms);
        }
    }
    let mut common: Vec<_> = shared.into_iter().cloned().collect();
    let alternatives = arms.into_iter().map(|arm| residual(arm, &common)).collect();
    let disj = connective(alternatives, false);
    let edge_arms = if let Proposition::Disjunction(final_arms) = &disj {
        raw_arrivals
            .into_iter()
            .map(|raw| {
                let res = residual(raw, &common);
                final_arms
                    .iter()
                    .position(|arm| arm == &res)
                    .and_then(|pos| u32::try_from(pos).ok())
            })
            .collect()
    } else {
        Vec::new()
    };
    common.push(disj);
    (connective(common, true), edge_arms)
}

/// Forget atoms whose values cannot cross this boundary. Both connectives
/// are monotone: replacing an unavailable atom with `Truth` weakens the
/// predicate, including inside a disjunction. Dropping a disjunct instead
/// would strengthen it and incorrectly lose a possible arrival.
pub(crate) fn project(
    mut proposition: Proposition,
    atom: &mut impl FnMut(Proposition) -> Option<Proposition>,
) -> Proposition {
    let conjunction = matches!(proposition, Proposition::Conjunction(_));
    match proposition {
        Proposition::Conjunction(ref mut parts) | Proposition::Disjunction(ref mut parts) => {
            let mut projected = Vec::with_capacity(parts.len());
            for part in std::mem::take(parts) {
                let result = project(part, atom);
                if (conjunction && result == Proposition::Falsehood)
                    || (!conjunction && result == Proposition::Truth)
                {
                    return result;
                }
                projected.push(result);
            }
            connective(projected, conjunction)
        }
        other @ Proposition::Truth
        | other @ Proposition::Falsehood
        | other @ Proposition::Atom(_)
        | other @ Proposition::CpuSupports(_)
        | other @ Proposition::Equal(..)
        | other @ Proposition::LessThan(..)
        | other @ Proposition::LessOrEqual(..)
        | other @ Proposition::IntegerMathEqual(..)
        | other @ Proposition::IntegerMathLessThan(..)
        | other @ Proposition::IntegerMathLessOrEqual(..)
        | other @ Proposition::IeeeFloatComparison { .. }
        | other @ Proposition::ScalarIeeeFloatComparison { .. }
        | other @ Proposition::StructuralCaseMembership { .. }
        | other @ Proposition::Implication { .. }
        | other @ Proposition::ContentConservation(_)
        | other @ Proposition::FloatIntegerConversion(_)
        | other @ Proposition::IeeeFloatIntegerExact { .. }
        | other @ Proposition::IntegerIeeeFloatExact { .. }
        | other @ Proposition::DeclarationIdentity(_)
        | other @ Proposition::IsMere(_)
        | other @ Proposition::Squash(_)
        | other @ Proposition::Boxed(_)
        | other @ Proposition::Universal { .. }
        | other @ Proposition::PortWritten { .. }
        | other @ Proposition::ModelSpecificWritten { .. } => {
            atom(other).unwrap_or(Proposition::Truth)
        }
    }
}

/// Simultaneous substitution for one arrival. Several parameters may take
/// the same argument. Its first binding wins, even when that is an identity.
/// Each worker only clears the slots written by the preceding edge.
#[derive(Default)]
pub(super) struct Renaming {
    targets: Vec<Option<ValueId>>,
    written: Vec<usize>,
}

impl Renaming {
    pub(super) fn reset(
        &mut self,
        value_count: usize,
        bindings: impl IntoIterator<Item = (ValueId, ValueId)>,
    ) -> Result<(), &'static str> {
        for slot in self.written.drain(..) {
            self.targets[slot] = None;
        }
        for (from, to) in bindings {
            let slot = usize::try_from(from.get() - 1)
                .ok()
                .filter(|&slot| slot < value_count)
                .ok_or("an arrival argument is outside the machine value table")?;
            // The storage observation tail can dwarf the bound arguments.
            if slot >= self.targets.len() {
                self.targets.resize(slot + 1, None);
            }
            if self.targets[slot].is_none() {
                self.targets[slot] = Some(to);
                self.written.push(slot);
            }
        }
        Ok(())
    }

    #[inline]
    pub(super) fn target(&self, value: ValueId) -> ValueId {
        usize::try_from(value.get() - 1)
            .ok()
            .and_then(|slot| self.targets.get(slot).copied().flatten())
            .unwrap_or(value)
    }

    #[inline]
    pub(super) fn hits(&self, inputs: &[ValueId]) -> bool {
        !self.written.is_empty() && inputs.iter().any(|&value| self.target(value) != value)
    }

    pub(super) fn mentions_change(&self, proposition: &Proposition) -> bool {
        !self.written.is_empty() && proposition.any_value_id(|value| self.target(value) != value)
    }

    pub(super) fn remap(&self, proposition: Proposition) -> Result<Proposition, &'static str> {
        proposition.remapped_value_ids(|value| self.target(value))
    }
}

/// Storage observations keep their subjects and resolve at the arrival point.
pub(super) fn rename(
    proposition: Proposition,
    target: impl Fn(ValueId) -> ValueId,
) -> Result<Proposition, &'static str> {
    if proposition.any_value_id(|value| target(value) != value) {
        proposition.remapped_value_ids(target)
    } else {
        Ok(proposition)
    }
}

pub(super) fn rename_if_changed(
    proposition: &Proposition,
    inputs: &[ValueId],
    renaming: &Renaming,
) -> Result<Option<Proposition>, &'static str> {
    if !renaming.hits(inputs) {
        return Ok(None);
    }
    let renamed = renaming.remap(proposition.clone())?;
    Ok((renamed != *proposition).then_some(renamed))
}

#[test]
fn renaming_only_grows_through_the_last_bound_argument() {
    let source = ValueId::new(3).unwrap();
    let last = ValueId::new(65_536).unwrap();
    let mut renaming = Renaming::default();
    renaming.reset(65_536, []).unwrap();
    assert!(renaming.targets.is_empty());
    renaming.reset(65_536, [(source, last)]).unwrap();
    assert_eq!(renaming.targets.len(), 3);
    assert_eq!(renaming.target(source), last);
    assert_eq!(renaming.target(last), last);
    assert!(renaming.reset(2, [(source, last)]).is_err());
    assert_eq!(renaming.target(source), source);
    assert_eq!(renaming.targets.len(), 3);
}

#[test]
fn first_binding_wins_and_reset_forgets_the_previous_edge() {
    let source = ValueId::new(1).unwrap();
    let destination = ValueId::new(2).unwrap();
    let mut renaming = Renaming::default();
    renaming
        .reset(2, [(source, source), (source, destination)])
        .unwrap();
    assert!(!renaming.hits(&[source]));
    renaming
        .reset(2, [(source, destination), (source, source)])
        .unwrap();
    assert_eq!(renaming.target(source), destination);
    renaming.reset(1, []).unwrap();
    assert!(!renaming.hits(&[source, destination]));
    assert!(renaming.reset(1, [(destination, source)]).is_err());
}
